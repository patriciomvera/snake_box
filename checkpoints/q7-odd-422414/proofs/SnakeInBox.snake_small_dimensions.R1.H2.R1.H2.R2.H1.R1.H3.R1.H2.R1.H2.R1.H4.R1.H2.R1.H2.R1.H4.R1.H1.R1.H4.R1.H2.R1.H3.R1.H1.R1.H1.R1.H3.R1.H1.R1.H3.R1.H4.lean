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
private def s2456489 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 10604216350) (lf 286727) (lf 286727)) (lf 15637749897) (lf 12322848423588720623630) (lf 68727329169461)) (node (node (lf 7674638247921714299016) (lf 119860592590926) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 133053122248883) (lf 48934106587159) (lf 3309867)) (node (lf 17044376608787) (lf 103366643826858) (lf 105181121517887267174711324) (lf 3408225)) (node (lf 1318945) (lf 126458200129735) (lf 66528037642313) (lf 100065222246416))) (node (node (node (lf 1171597) (lf 1425475) (lf 1171597) (lf 1171597)) (lf 4094009387) (lf 62127843434513) (lf 68727329366109)) (node (node (lf 116560313385109) (lf 14362280022) (lf 116560313385109) (lf 116560313385109)) (lf 16443187381) (lf 1777753) (lf 3359035)) (node (lf 14698127515) (lf 103916399665309) (lf 6375989279) (lf 3342697)) (node (lf 88521223381137) (lf 14027399305) (lf 129758144512170) (lf 10200834072))) (node (node (node (lf 112710479126669) (lf 119858981978166) (lf 112710479126669) (lf 112710479126669)) (lf 97318524477583) (lf 63228026216531) (lf 3326211)) (node (node (lf 47832447049751) (lf 16241279077) (lf 47832447049751) (lf 47832447049751)) (lf 101167352135830) (lf 119311441666201) (lf 3293509)) (node (lf 103914386186389) (lf 103366442483872) (lf 106994141370980030466244642) (lf 3391859)) (node (lf 1482925) (lf 129207314784459) (lf 130307430383788) (lf 86871887822876))) (node (node (node (lf 13892837519) (lf 128655343566906) (lf 13892837519) (lf 13892837519)) (lf 11879653521) (lf 7852433491) (lf 3408159)) (node (node (lf 84122774184073) (lf 983152) (lf 84122774184073) (lf 84122774184073)) (lf 12416639129) (lf 120960977551514) (lf 3277139)) (node (lf 18144022454287) (lf 56630151028807) (lf 1612345848116297798) (lf 3416479)) (node (lf 126456052433063) (lf 100344827939109294114947084) (lf 1666395090623021106) (lf 10469998620)))) (node (node (node (node (lf 2617368583) (lf 13825064995) (lf 2617368583) (lf 2617368583)) (lf 1342130966025822242) (lf 114912858267791) (lf 134706483601589)) (node (node (lf 1543675923) (lf 128656685744206) (lf 1543675923) (lf 1543675923)) (lf 3825639475) (lf 12617996333166656897046) (lf 3244337)) (node (lf 50029725442067) (lf 1548349) (lf 121510666338460) (lf 3514795)) (node (lf 2214846489) (lf 7047028807) (lf 1049465172316979368) (lf 117657408552976))) (node (node (node (lf 1269903) (lf 1425509) (lf 1269903) (lf 1269903)) (lf 7315365933) (lf 7583965201) (lf 1711436585663037532)) (node (node (lf 30238247673875) (lf 126458467762266) (lf 30238247673875) (lf 30238247673875)) (lf 1499191) (lf 8120901719) (lf 3178813)) (node (lf 120409073901723) (lf 851282596235411612) (lf 6241787937) (lf 3457387)) (node (lf 725166411895472272) (lf 8560262142083443769480) (lf 1941613) (lf 10201096216))) (node (node (node (lf 17043571204103) (lf 128655075131446) (lf 17043571204103) (lf 17043571204103)) (lf 96768768688270) (lf 102158438002440724053245970) (lf 3514795)) (node (node (lf 118209782161559) (lf 1015909) (lf 118209782161559) (lf 118209782161559)) (lf 31339772813337) (lf 51133398278171) (lf 3342663)) (node (lf 103914386137229) (lf 811075) (lf 133056612303075) (lf 3342709)) (node (lf 1368103) (lf 14698537163) (lf 1657386792527921232) (lf 102265050841116))) (node (node (node (lf 26939175854093) (lf 12483264570) (lf 26939175854093) (lf 26939175854093)) (lf 63225610018867) (lf 7852433429) (lf 3522847)) (node (node (lf 119307280507017) (lf 1015928) (lf 119307280507017) (lf 119307280507017)) (lf 1531963) (lf 6241869909) (lf 3408215)) (node (lf 86441664369572614550798358) (lf 56630687948871) (lf 128108608413863) (lf 3359103)) (node (lf 7046766631) (lf 14832771277) (lf 134156727894194) (lf 102265185058846)))) (node (node (node (node (lf 4765048839) (lf 15435874339) (lf 4765048839) (lf 4765048839)) (lf 12550774955) (lf 114363102445710) (lf 66528306077785)) (node (node (lf 3422773267) (lf 13825441870) (lf 3422773267) (lf 3422773267)) (lf 7852204085) (lf 119311441748119) (lf 3408183)) (node (lf 50031738740763) (lf 68723570860061) (lf 778327) (lf 3342691)) (node (lf 2214830097) (lf 7047028745) (lf 59930564976683) (lf 126453501706256))) (node (node (node (lf 1663131) (lf 1425520) (lf 1663131) (lf 1663131)) (lf 15906218155) (lf 114912791199888) (lf 778303)) (node (node (lf 47830836387863) (lf 14630715482) (lf 47830836387863) (lf 47830836387863)) (lf 30239992635415) (lf 8120901717) (lf 3277119)) (node (lf 33537319477275) (lf 1432179320012849182) (lf 1585318752055656480) (lf 3285391)) (node (lf 811043) (lf 58829979623499) (lf 68726792478765) (lf 10201374744))) (node (node (node (lf 1216014781417381894) (lf 12214829110) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 62125695672337) (lf 133605361361107) (lf 3244303)) (node (node (lf 117659959230615) (lf 133056342933606) (lf 117659959230615) (lf 117659959230615)) (lf 66524279136281) (lf 12765570287955625000986) (lf 3244363)) (node (lf 6936696433977169445004) (lf 1679561) (lf 893029) (lf 3424633)) (node (lf 10847144904496058220550) (lf 5436448843) (lf 13577312604388730732592) (lf 119857237147676))) (node (node (node (lf 97316511015049) (lf 1876035) (lf 97316511015049) (lf 97316511015049)) (lf 63225610002451) (lf 14295916693) (lf 3260709)) (node (lf 119309428007049) (lf 33539064487963) (lf 68725718605853) (lf 3359067)) (node (lf 88521357615255) (lf 98530627489893313900199942) (lf 127558852591782) (lf 3473791)) (node (lf 11879653543) (lf 14832738445) (lf 2007157) (lf 119857371365406)))) (node (node (node (node (lf 92919001391241) (lf 983075) (lf 92919001391241) (lf 92919001391241)) (lf 15772016811) (lf 62127843434573) (lf 1693419988130267224)) (node (node (lf 29139004497941) (lf 126458199326806) (lf 29139004497941) (lf 29139004497941)) (lf 12148170901) (lf 118761685926038) (lf 3522871)) (node (lf 10671595675) (lf 11658900734476825231388) (lf 6376087631) (lf 3457383)) (node (lf 10805829789) (lf 15638012103) (lf 1630361895557480490) (lf 9664659472))) (node (node (node (lf 10537279629) (lf 102266795671606) (lf 10537279629) (lf 10537279629)) (lf 15906218125) (lf 50033618231379) (lf 3195139)) (node (node (lf 47830836371475) (lf 15704342629) (lf 47830836371475) (lf 47830836371475)) (lf 11437260579116744491030) (lf 5973286937) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 1548449) (lf 1859683) (lf 3457393)) (node (lf 10773348927599370633250) (lf 12175328519691929477186) (lf 110016382146554406048989228) (lf 10201464856))) (node (node (node (lf 96217938927759) (lf 119859250413626) (lf 96217938927759) (lf 96217938927759)) (lf 97318524526737) (lf 133055538430163) (lf 3244315)) (node (node (lf 84628054144109948558278664) (lf 133056611369066) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 11511308765289616048152) (lf 121510733373595) (lf 3408207)) (node (lf 8117414155484147122316) (lf 1876181) (lf 1941733) (lf 3187075)) (node (lf 127005875364007) (lf 7315529805) (lf 63228563054643) (lf 128653330300956))) (node (node (node (lf 114910844559497) (lf 16241279043) (lf 114910844559497) (lf 114910844559497)) (lf 133602945179827) (lf 16443482325) (lf 3309863)) (node (lf 7969822186296669536392) (lf 11584834534455804051482) (lf 6241755165) (lf 3490139)) (node (lf 87971601793174) (lf 127008023060679) (lf 62129454243913) (lf 85771570872336)) (node (lf 12416589993) (lf 44535523106831) (lf 68727329415253) (lf 128653464518686))))) (node (node (node (node (node (lf 548871) (lf 1425443) (lf 548871) (lf 548871)) (lf 1400875) (lf 12322848423588720590862) (lf 112434528969722038816768052)) (node (node (lf 7674638256168252850316) (lf 13825253454) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 133053390684339) (lf 48934106488855) (lf 3326251)) (node (lf 32437673631771) (lf 103366643826842) (lf 121510733455517) (lf 3440993)) (node (lf 18144022470673) (lf 1646665) (lf 66528037642281) (lf 102264245534736))) (node (node (node (lf 1269901) (lf 13825851470) (lf 1269901) (lf 1269901)) (lf 7315234859) (lf 7583965261) (lf 68727329366077)) (node (node (lf 116560313417877) (lf 14362312790) (lf 116560313417877) (lf 116560313417877)) (lf 16443220149) (lf 5973401685) (lf 3391803)) (node (lf 120409073885339) (lf 103916399599773) (lf 6376104025) (lf 3359083)) (node (lf 10805813401) (lf 15638143177) (lf 129758144315562) (lf 11678187544))) (node (node (node (lf 112711552966797) (lf 12214640694) (lf 112711552966797) (lf 112711552966797)) (lf 792729753094504590) (lf 50033618214931) (lf 3350935)) (node (node (lf 84023517546404981246148614) (lf 16242221170) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 101167352037526) (lf 119311374647496) (lf 3342661)) (node (lf 103914386186381) (lf 581699) (lf 133606435250403) (lf 3424627)) (node (lf 1876141) (lf 14698520779) (lf 62129722695761) (lf 10469269532))) (node (node (node (lf 13892968591) (lf 12483166266) (lf 13892968591) (lf 13892968591)) (lf 797232803100295312) (lf 6241853525) (lf 3440927)) (node (node (lf 101715094462613) (lf 1015920) (lf 101715094462613) (lf 101715094462613)) (lf 12416622745) (lf 990912328639266970) (lf 3293523)) (node (lf 34636831121435) (lf 43435608825863) (lf 1612345848116297766) (lf 3441021)) (node (lf 1384489) (lf 14027432139) (lf 134706483716275) (lf 10603487262)))) (node (node (node (node (lf 4764852231) (lf 14362001443) (lf 4764852231) (lf 4764852231)) (lf 102816082665643) (lf 114363102478534) (lf 134706416615636)) (node (node (lf 1812127763) (lf 13825343566) (lf 1812127763) (lf 1812127763)) (lf 4094074931) (lf 12617996333166656798742) (lf 3326257)) (node (lf 50031738724379) (lf 68723570860085) (lf 121510666272924) (lf 3539297)) (node (lf 2214846481) (lf 5973352521) (lf 128108407095464) (lf 119856431841296))) (node (node (node (lf 1400975) (lf 1876142) (lf 1400975) (lf 1400975)) (lf 11879686315) (lf 114912858316945) (lf 1711436585663037500)) (node (node (lf 47830433718291) (lf 128657491050586) (lf 47830433718291) (lf 47830433718291)) (lf 34638441930803) (lf 5973401625) (lf 3244349)) (node (lf 14698373275) (lf 4228341815) (lf 5973352481) (lf 3506539)) (node (lf 319523) (lf 1663051) (lf 68727060930667) (lf 113259898847256))) (node (node (node (lf 43431850270727) (lf 12214730806) (lf 43431850270727) (lf 43431850270727)) (lf 96768768655502) (lf 102158438020455122562727954) (lf 3547567)) (node (node (lf 118209782210711) (lf 1876092) (lf 118209782210711) (lf 118209782210711)) (lf 66524279136309) (lf 51133398212635) (lf 3424585)) (node (lf 121506572181645) (lf 630857) (lf 1876069) (lf 3252619)) (node (lf 56628540153895) (lf 15772278987) (lf 1657386792527921200) (lf 10469531676))) (node (node (node (lf 26939175837705) (lf 13825065027) (lf 26939175837705) (lf 26939175837705)) (lf 63225878454323) (lf 14564368595) (lf 3178789)) (node (lf 119309428007063) (lf 34638710399027) (lf 6241869901) (lf 3424599)) (node (lf 86441664369572614550798350) (lf 47834057990151) (lf 127008828350631) (lf 3383707)) (node (lf 3825606697) (lf 15906513101) (lf 134156727763122) (lf 10603749406)))) (node (node (node (node (lf 13745036271623) (lf 15704342563) (lf 13745036271623) (lf 13745036271623)) (lf 129205167038635) (lf 113813011087502) (lf 66528306077753)) (node (node (lf 5570256915) (lf 119861129461846) (lf 5570256915) (lf 5570256915)) (lf 7852236853) (lf 119311441649815) (lf 3424567)) (node (lf 50031738707987) (lf 68723570810909) (lf 778319) (lf 3359079)) (node (lf 2214797329) (lf 99135754527527676485877768) (lf 1630362445917470794) (lf 128652524994576))) (node (node (node (lf 1663147) (lf 16241770610) (lf 1663147) (lf 1663147)) (lf 12685025453) (lf 114912791167120) (lf 25636356158)) (node (node (lf 30238247673863) (lf 14630748250) (lf 30238247673863) (lf 30238247673863)) (lf 11437260579666835947558) (lf 5973385241) (lf 3326271)) (node (lf 33537051025429) (lf 1548473) (lf 1585318752055590944) (lf 3375473)) (node (lf 335907) (lf 58829979639883) (lf 68727060930637) (lf 15369175064))) (node (node (node (lf 10671497359) (lf 12482797626) (lf 10671497359) (lf 10671497359)) (lf 62125695639569) (lf 133605361377491) (lf 3522833)) (node (node (lf 117659959279767) (lf 15436021862) (lf 117659959279767) (lf 117659959279767)) (lf 66524279119897) (lf 12765570287955624935450) (lf 3342667)) (node (lf 8117288054694580748428) (lf 1745097) (lf 958565) (lf 3449251)) (node (lf 100617059377319) (lf 6241755211) (lf 1990771) (lf 10469810204))) (node (node (node (lf 114910844559503) (lf 15435874371) (lf 114910844559503) (lf 114910844559503)) (lf 92484965266054652776169490) (lf 14832836821) (lf 3309861)) (node (lf 6789122479188201341064) (lf 33539064422427) (lf 8389369941) (lf 3391835)) (node (lf 88521357615247) (lf 98531217785703672605851654) (lf 127008761233574) (lf 3506559)) (node (lf 12416524455) (lf 8707854109071898132620) (lf 68727597867123) (lf 10604027934)))) (node (node (node (node (lf 110511187435657) (lf 1015843) (lf 110511187435657) (lf 110511187435657)) (lf 15772115115) (lf 5436465225) (lf 1693419988130267192)) (node (node (lf 46731190542357) (lf 128657222615126) (lf 46731190542357) (lf 46731190542357)) (lf 16443154611) (lf 972895731106496662) (lf 3211577)) (node (lf 102815008792731) (lf 12685107381) (lf 6376087583) (lf 3506535)) (node (lf 88521357598865) (lf 13490512009) (lf 130307900334283) (lf 9664692240))) (node (node (node (lf 11611119757) (lf 12214362166) (lf 11611119757) (lf 11611119757)) (lf 8707709976289488486540) (lf 63228026200147) (lf 3227907)) (node (node (lf 47832446984211) (lf 15705350250) (lf 47832446984211) (lf 47832446984211)) (lf 101717107957927) (lf 8120901657) (lf 3195205)) (node (lf 85837127663781805736280076) (lf 1515697) (lf 63229100089443) (lf 3482023)) (node (lf 1417385) (lf 120410416455883) (lf 110016824868412175078228012) (lf 133051108442136))) (node (node (node (lf 113810124972175) (lf 12483076154) (lf 113810124972175) (lf 113810124972175)) (lf 11879702697) (lf 1744981) (lf 3490077)) (node (node (lf 84628054252200188107210772) (lf 15704457322) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416639157) (lf 120960977617098) (lf 3457359)) (node (lf 8117414157133615890572) (lf 125358554317000) (lf 2007269) (lf 3219847)) (node (lf 100067236446375) (lf 5436448781) (lf 1666395641519816786) (lf 10469900316))) (node (node (node (lf 114910844690577) (lf 983107) (lf 114910844690577) (lf 114910844690577)) (lf 133603213615283) (lf 14832803989) (lf 3326247)) (node (lf 7969822190145161576584) (lf 11584834534455803985946) (lf 8389369885) (lf 3244381)) (node (lf 87971601793166) (lf 127008023109831) (lf 62129454243881) (lf 86871082516496)) (node (lf 11879653513) (lf 43435743043599) (lf 68727329415221) (lf 10604118046))))) (node (node (node (node (node (lf 1161964990027153414) (lf 12214255651) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 58827831877675) (lf 12322848423038629232654) (lf 112434676543674628493180980)) (node (node (lf 7674638256168252850312) (lf 15369617486) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 133053390700723) (lf 12617996333166656897094) (lf 3178801)) (node (lf 50029859676187) (lf 103366643761306) (lf 121510733389981) (lf 3473761)) (node (lf 2214846493) (lf 5436416071) (lf 62129453998121) (lf 9664225296))) (node (node (node (lf 1400973) (lf 14362722390) (lf 1400973) (lf 1400973)) (lf 4094042157) (lf 7583965257) (lf 68727329235005)) (node (node (lf 1237015) (lf 14630559834) (lf 1237015) (lf 1237015)) (lf 16443154581) (lf 66526426882133) (lf 3506491)) (node (lf 12550660251) (lf 12685058205) (lf 6241853521) (lf 3391851)) (node (lf 10805813393) (lf 14564270217) (lf 1062978719843958954) (lf 100065759117336))) (node (node (node (lf 918828892453732493) (lf 15369420854) (lf 918828892453732493) (lf 918828892453732493)) (lf 96768768688294) (lf 63228026183699) (lf 3449251)) (node (node (lf 100615985504407) (lf 983141) (lf 100615985504407) (lf 100615985504407)) (lf 100617260679318) (lf 119311240331416) (lf 3162439)) (node (lf 103914654638221) (lf 614467) (lf 128658297356515) (lf 3473779)) (node (lf 1876149) (lf 15772262603) (lf 62129722695729) (lf 11678220316))) (node (node (node (lf 113811198828687) (lf 133053390143546) (lf 113811198828687) (lf 113811198828687)) (lf 1466419) (lf 7852466261) (lf 3473695)) (node (node (lf 119307280507029) (lf 16241328242) (lf 119307280507029) (lf 119307280507029)) (lf 12416524441) (lf 120410617757850) (lf 3342675)) (node (lf 18144022421519) (lf 56630687899719) (lf 1612345848116068390) (lf 3473789)) (node (lf 3288670247) (lf 14832738507) (lf 133605898215603) (lf 11678236702)))) (node (node (node (node (lf 2617434119) (lf 14630469667) (lf 2617434119) (lf 2617434119)) (lf 11745468587) (lf 936862535504150670) (lf 134706416615604)) (node (node (lf 3422740499) (lf 133054732320846) (lf 3422740499) (lf 3422740499)) (lf 7852171315) (lf 12617996332616565440534) (lf 3162419)) (node (lf 32437673615379) (lf 33539064438813) (lf 121510263619740) (lf 3162467)) (node (lf 18143888220177) (lf 7047094345) (lf 1925227) (lf 9664503824))) (node (node (node (lf 1663119) (lf 15436464230) (lf 1663119) (lf 1663119)) (lf 12684992683) (lf 114912858284177) (lf 1711436585662906428)) (node (node (lf 17044108140551) (lf 14630649946) (lf 17044108140551) (lf 17044108140551)) (lf 34638441930791) (lf 66526426882121) (lf 3277117)) (node (lf 981886983952629915) (lf 4228341791) (lf 1585318752055656528) (lf 3244397)) (node (lf 352291) (lf 50033081294923) (lf 62129722712109) (lf 117657945423896))) (node (node (node (lf 43432789811215) (lf 133053121708086) (lf 43432789811215) (lf 43432789811215)) (lf 96218677297294) (lf 120410953392339) (lf 3383707)) (node (node (lf 100066162573463) (lf 128658296356966) (lf 100066162573463) (lf 100066162573463)) (lf 31339772715033) (lf 50033349713947) (lf 3162443)) (node (lf 121508719730837) (lf 696393) (lf 827491) (lf 3375481)) (node (lf 56628540137479) (lf 15772377291) (lf 1657386792527724592) (lf 113260167282716))) (node (node (node (lf 82209907429036952849072136) (lf 14362001475) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 32439284424723) (lf 14832804051) (lf 3195173)) (node (lf 101715094446217) (lf 34638710399019) (lf 8389369947) (lf 3473751)) (node (lf 86441664369572614550765582) (lf 56630151012359) (lf 127558852821190) (lf 3408255)) (node (lf 7046832169) (lf 14027432077) (lf 1099011914909499570) (lf 113260301500446)))) (node (node (node (node (lf 22541666230281) (lf 917539) (lf 22541666230281) (lf 22541666230281)) (lf 12550791339) (lf 1712209) (lf 66528305946681)) (node (node (lf 5570453523) (lf 14362124374) (lf 5570453523) (lf 5570453523)) (lf 12416622771) (lf 118211661586583) (lf 3473719)) (node (lf 10404224882845128286226) (lf 68723570745373) (lf 778271) (lf 3408231)) (node (lf 88521357631641) (lf 14027399367) (lf 1630362445917470762) (lf 9664593936))) (node (node (node (lf 909820593553129612) (lf 1425528) (lf 909820593553129612) (lf 909820593553129612)) (lf 15906250925) (lf 114912656949392) (lf 3162371)) (node (node (lf 47832447000599) (lf 15435874405) (lf 47832447000599) (lf 47832447000599)) (lf 11437260579666835947542) (lf 66526426865689) (lf 3350935)) (node (lf 85835946946058649289785356) (lf 12685025441) (lf 1585318751787155488) (lf 3408241)) (node (lf 434217) (lf 12175256455500821782594) (lf 68727060930605) (lf 126454038577176))) (node (node (node (lf 11745239183) (lf 113262180548666) (lf 11745239183) (lf 11745239183)) (lf 1369121227708629008) (lf 119861130461395) (lf 3211543)) (node (node (lf 1253401) (lf 15436054630) (lf 1253401) (lf 1253401)) (lf 66524279021593) (lf 12765570287405265141786) (lf 3457357)) (node (lf 8117414157133615939732) (lf 1745101) (lf 1876195) (lf 3473785)) (node (lf 127005338443943) (lf 7315497035) (lf 64329148555347) (lf 15369207836))) (node (node (node (lf 97316510998665) (lf 15704342595) (lf 97316510998665) (lf 97316510998665)) (lf 92487031319405306755432466) (lf 16443449557) (lf 3326245)) (node (lf 7969714099905612644488) (lf 32439015923739) (lf 6241820701) (lf 3440987)) (node (lf 720663361889681550) (lf 98531217821732469624815622) (lf 1908841) (lf 3539327)) (node (lf 11342766217) (lf 1695823) (lf 66528306159701) (lf 15369224222)))) (node (node (node (node (lf 109962438246537) (lf 12215238710) (lf 109962438246537) (lf 109962438246537)) (lf 1417261) (lf 7583965263) (lf 1693419988130136120)) (node (node (lf 99516339658901) (lf 14362214486) (lf 99516339658901) (lf 99516339658901)) (lf 12685090997) (lf 118761685827734) (lf 3277113)) (node (lf 120407194837147) (lf 12685107373) (lf 6376054863) (lf 3211625)) (node (lf 10805829785) (lf 14564335817) (lf 130307900334251) (lf 85772107743256))) (node (node (node (lf 13758603405) (lf 113261912113206) (lf 13758603405) (lf 13758603405)) (lf 97318524510375) (lf 50033483997203) (lf 3260675)) (node (node (lf 30238650327047) (lf 917605) (lf 30238650327047) (lf 30238650327047)) (lf 100617327796375) (lf 66526426767385) (lf 3227973)) (node (lf 85837127663781805736230924) (lf 1515681) (lf 106993846205060452603936802) (lf 3506545)) (node (lf 1482921) (lf 129206509478091) (lf 130307900154029) (lf 10201530392))) (node (node (node (lf 113811198713999) (lf 15369453626) (lf 113811198713999) (lf 113811198713999)) (lf 11879702673) (lf 5973385299) (lf 3522845)) (node (node (lf 84628054252200188107210760) (lf 15704490090) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107974297) (lf 990912328639266970) (lf 3490127)) (node (lf 1302559) (lf 1630279) (lf 1892455) (lf 3375485)) (node (lf 126455515512999) (lf 7315628109) (lf 1666395641519816754) (lf 133051376877596))) (node (node (node (lf 6493974569610265067656) (lf 1015875) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133603213631667) (lf 16443416725) (lf 3162411)) (node (lf 7969822190145161560200) (lf 11584834533905444192282) (lf 68725718556701) (lf 3318163)) (node (lf 87971601760398) (lf 117661570236615) (lf 66527500755017) (lf 9663963152)) (node (lf 15637815465) (lf 12322848423588720623686) (lf 68727597867093) (lf 133051511095326))))) (node (node (node (node (node (lf 1543626759) (lf 12482723875) (lf 1543626759) (lf 1543626759)) (lf 1342104577746755618) (lf 114912858300615) (lf 112434676557187076642734132)) (node (node (lf 7674638256168252833928) (lf 126457662455886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 103366625961301253300994070) (lf 3211569)) (node (lf 32437539397651) (lf 102816283967642) (lf 121510666338508) (lf 3490145)) (node (lf 18144022437905) (lf 5973286983) (lf 108807751456828358694338600) (lf 113259361976336))) (node (node (node (lf 1663117) (lf 14631157850) (lf 1663117) (lf 1663117)) (lf 7315267629) (lf 5436416017) (lf 68726792364093)) (node (node (lf 17044108140563) (lf 15369715802) (lf 17044108140563) (lf 17044108140563)) (lf 9002857885867424759956) (lf 5973401673) (lf 3522875)) (node (lf 14698143899) (lf 12684992669) (lf 6241853473) (lf 3441003)) (node (lf 10805780625) (lf 15638012041) (lf 129207784521898) (lf 102264782405656))) (node (node (node (lf 1171471) (lf 126456051843126) (lf 1171471) (lf 1171471)) (lf 792729753094504590) (lf 102157552558725185994768402) (lf 3482023)) (node (node (lf 118208171548823) (lf 1876088) (lf 118208171548823) (lf 118208171548823)) (lf 1515577) (lf 1794139) (lf 3211591)) (node (lf 121506840682637) (lf 680003) (lf 133056343867619) (lf 3309941)) (node (lf 125356406571176) (lf 129207314800843) (lf 62129454063665) (lf 100066027552796))) (node (node (node (lf 1187857) (lf 12483231802) (lf 1187857) (lf 1187857)) (lf 32439284441139) (lf 7852499029) (lf 3490079)) (node (node (lf 101715094462601) (lf 16241361010) (lf 101715094462601) (lf 101715094462601)) (lf 833265998702641304) (lf 1810525) (lf 3359063)) (node (lf 17044242358287) (lf 56629748359175) (lf 1612345298024710182) (lf 3506557)) (node (lf 3825541159) (lf 15906480331) (lf 134156727894226) (lf 100066161770526)))) (node (node (node (node (lf 4764917767) (lf 1876003) (lf 4764917767) (lf 4764917767)) (lf 129204361732267) (lf 114363102478478) (lf 134705476960436)) (node (node (lf 5570224147) (lf 13825409102) (lf 5570224147) (lf 5570224147)) (lf 4094107701) (lf 119311441748167) (lf 3359031)) (node (lf 50029859659795) (lf 68723570860077) (lf 778331) (lf 3309923)) (node (lf 2214830105) (lf 7047159881) (lf 59930565173323) (lf 15369109520))) (node (node (node (lf 1400987) (lf 15704899690) (lf 1400987) (lf 1400987)) (lf 11611234445) (lf 114912791199944) (lf 1711436585126035516)) (node (node (lf 30238650343447) (lf 133055537627226) (lf 30238650343447) (lf 30238650343447)) (lf 31339772698647) (lf 66526426882073) (lf 3309885)) (node (lf 1286173) (lf 4228309023) (lf 12986931216839938277408) (lf 3309933)) (node (lf 417827) (lf 58829174317131) (lf 68726792478797) (lf 119856968712216))) (node (node (node (lf 43432789794823) (lf 12214796342) (lf 43432789794823) (lf 43432789794823)) (lf 1450033) (lf 133605092925651) (lf 3211535)) (node (node (lf 117658348617879) (lf 15435956326) (lf 117658348617879) (lf 117658348617879)) (lf 66524279136297) (lf 12765570287955625001034) (lf 3195211)) (node (lf 121508719730829) (lf 11953940565911115726914) (lf 860261) (lf 3408249)) (node (lf 10846928731713944436742) (lf 1679437) (lf 1657386792259289136) (lf 117658213859356))) (node (node (node (lf 79724190736521) (lf 14630469699) (lf 79724190736521) (lf 79724190736521)) (lf 63225878470707) (lf 16443416787) (lf 3227941)) (node (lf 119309428007061) (lf 34638710399003) (lf 6241869853) (lf 3490135)) (node (lf 86441664369572064459407374) (lf 56630687883271) (lf 127558852821158) (lf 3441023)) (node (lf 7046897705) (lf 15906611405) (lf 133605831098546) (lf 117658348077086)))) (node (node (node (node (lf 40133852274697) (lf 16241279011) (lf 40133852274697) (lf 40133852274697)) (lf 129205167055019) (lf 5436465229) (lf 66527500640313)) (node (node (lf 15944596496403) (lf 15369683030) (lf 15944596496403) (lf 15944596496403)) (lf 12685058227) (lf 118761685926086) (lf 3506487)) (node (lf 10404369013426366930962) (lf 11658617006051033448476) (lf 6376087639) (lf 3424615)) (node (lf 88521357631633) (lf 14564270279) (lf 1630362445917274154) (lf 133050571571216))) (node (node (node (lf 42333143965709) (lf 1425532) (lf 42333143965709) (lf 42333143965709)) (lf 15906349229) (lf 1728595) (lf 3187075)) (node (node (lf 30238650327059) (lf 15436914790) (lf 30238650327059) (lf 30238650327059)) (lf 11437260579666835849238) (lf 8120901705) (lf 3547567)) (node (lf 85837127537679366701088780) (lf 1548465) (lf 1585317652275527712) (lf 3441009)) (node (lf 434221) (lf 12175328513094859710530) (lf 68726792233005) (lf 128653061865496))) (node (node (node (lf 13892722831) (lf 117660227125306) (lf 13892722831) (lf 13892722831)) (lf 11879702701) (lf 133055269994707) (lf 3522841)) (node (node (lf 31338296188951) (lf 15704391786) (lf 31338296188951) (lf 31338296188951)) (lf 11511025036863824265240) (lf 121510733439131) (lf 3359055)) (node (lf 8117414157133615939724) (lf 1876173) (lf 1908965) (lf 3506553)) (node (lf 127005875314855) (lf 6241787981) (lf 64329148424243) (lf 126454307012636))) (node (node (node (lf 114910844559501) (lf 917571) (lf 114910844559501) (lf 114910844559501)) (lf 102816619602099) (lf 14564368533) (lf 3211559)) (node (lf 7969822190145161576596) (lf 11584834534455804051498) (lf 8389369933) (lf 3473755)) (node (lf 720663361889681550) (lf 118211393167559) (lf 66528037642343) (lf 83572547584016)) (node (lf 15637749927) (lf 44535523139599) (lf 66528306159669) (lf 126454441230366)))) (node (node (node (node (lf 109962438312073) (lf 12483674170) (lf 109962438312073) (lf 109962438312073)) (lf 3288703019) (lf 5436465169) (lf 1693419987324829752)) (node (node (lf 117108525703317) (lf 133055269191766) (lf 117108525703317) (lf 117108525703317)) (lf 12416622741) (lf 118211594469526) (lf 3326265)) (node (lf 12550643867) (lf 12685107357) (lf 6376054815) (lf 3309929)) (node (lf 10805829777) (lf 15638077641) (lf 129758144512202) (lf 86871619387416))) (node (node (node (lf 95118293082253) (lf 117659958689846) (lf 95118293082253) (lf 95118293082253)) (lf 97318524510351) (lf 63227623530515) (lf 3293443)) (node (node (lf 47830836371463) (lf 1876080) (lf 47830836371463) (lf 47830836371463)) (lf 101167352135846) (lf 119311441764505) (lf 3260741)) (node (lf 86322065875085) (lf 1450145) (lf 106994141352965631956762658) (lf 3359091)) (node (lf 1876137) (lf 13893214411) (lf 130307833233580) (lf 10201563160))) (node (node (node (lf 11745353871) (lf 126456320278586) (lf 11745353871) (lf 11745353871)) (lf 11879686289) (lf 6241820755) (lf 3359007)) (node (node (lf 84628054252200188107194376) (lf 16241279088) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12416639145) (lf 120960977617050) (lf 3162451)) (node (lf 18144022454295) (lf 47834058006599) (lf 57731273482311) (lf 3391869)) (node (lf 126456052383911) (lf 7315496973) (lf 1666395641519685682) (lf 10469965852))) (node (node (node (lf 7674566190327676371080) (lf 117661569302606) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 102266796671155) (lf 1761367) (lf 3244331)) (node (lf 1269787) (lf 102816351084699) (lf 68725718491165) (lf 3375457)) (node (lf 87421510402190) (lf 126457663258823) (lf 66527500754985) (lf 11678122000)) (node (lf 15637881001) (lf 100948774286038799349235726) (lf 68727597867061) (lf 10604183582))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff2475c453092d 0x23be20e88ed8a26 0x23c61a183490ac1 0x23ce0d581b10ac5) (w 0x103a47ac39d06b5 0x1c4a47bc413072a 0x1dac32f48f98ed6 0x23ee25d87b48cbf)) (q (w 0x12ec3dc48fd8aee 0x10ac20748ff91c2 0x23ee47d88d29203 0x1cda481c7530ea1) (w 0x173c482c7510ea6 0x24261ce84c4920f 0xd6a485c5430ad9 0x1d4c381490d8982))) (q (q (w 0x14d4488c751121f 0x186248ac61d1227 0x44442f49178aee 0x197c37f49199152) (w 0x24763b986329237 0x2486333891f8c92 0x1da4319492382da 0x249e3a689258c9a)) (q (w 0x1bfa494c76b0e99 0x1dac3b4492b8ed6 0x24be319892d8dfe 0x23e43a649318a6a) (w 0x15dc48b85611267 0x1a863b586a0926b 0x24de46784290f21 0x1fec49cc4290ef5)))) (q (q (q (w 0x1b0437e86729277 0x187249ec34f0372 0x191c38c493f924e 0x245a4a1c5671283) (w 0x24a43474927924e 0x251e1e384da928b 0x136a4a4c1f70b15 0xf8c47a494b88a6)) (q (w 0x1cca4a7c411129b 0x254e3b489518ed6 0x2556215842d06b5 0x18724abc3f306b5) (w 0x23dc1c049599222 0x192c334495b8826 0x1af43a5872c8cd3 0x9322ddc34f0b76))) (q (q (w 0x241c48b472d842e 0x257613e8300920f 0x257e45684ef0fb5 0x1fa24b0c35d0821) (w 0x14d24b1c7e5042e 0x5aa4b2c4290326 0x253c20949678222 0x104c01484e0929f)) (q (w 0x14543f849698792 0xdec454496b8a1e 0x1d64346496d9126 0x25be065817e8d1b) (w 0x15a61cc85690b11 0x18aa2c4c2a10c1d 0x12724b8c5ff0616 0x1c4a4b9c395073a))))) (q (q (q (q (w 0x25de2e4897592a2 0x25e62d585770aca 0x15dc30f89050b95 0xb42d1497b8b56) (w 0xa5413f497d8492 0x260619e817c92ff 0x15ba4c1c46b1299 0xb8c0e3498583b2)) (q (w 0x1d7c3b08700930f 0x262e063817c9313 0x1f9441280c702f1 0x263e032817a931b) (w 0x20da4c8c05f1039 0x19343ae499380be 0x265e3848706932b 0x1b7236dc73b0db5))) (q (q (w 0x191434946dd8e12 0x266648d85328d27 0x1bc24cdc32b0fd1 0x267e37f899d8ed6) (w 0x21624d0c7610d45 0x1d724d1c11f0242 0x190c36149a5933a 0x26a61bd840a934f)) (q (w 0x261a4d5c76f0c65 0x12fc486498785ca 0x1a3e3b5868e921b 0x1a5a4d6c26505f1) (w 0x1d4c37549af8c92 0x26ce3b586e69363 0x1a4c33149b58e9a 0x199c4d782b8936f)))) (q (q (q (w 0x26ee39d87709373 0x213a4dec20d0491 0x1bfa4dfc83f0952 0x1d843af49c19366) (w 0x192632486669387 0x6e434d875b0cd9 0x271e12b81c6938b 0x20da4e4c8cb106e)) (q (w 0x71a4e4c9c904b6 0x1ae41a749cb912e 0x273e46581c6939b 0x190e0dc86430ce9) (w 0x5ea33ac0630499 0x156c2f449d180be 0x125420949d38aaa 0xbc18049d589ca))) (q (q (w 0x17c41149d78606 0x17c0bf49d980c2 0x168a4eec12513b7 0x1940bf49df842e) (w 0xbe44d0869093c3 0x262429b46918572 0x27962a185a093c7 0x1b5a4f3c5110a65)) (q (w 0x27ae37f89e98ed6 0x1d8437949ed8806 0x19924f8c6e913df 0x250437646658db6) (w 0x207a4f9c48b0aca 0x136a4fac7e5065a 0x7642b849f78792 0x27ee0ec824c93f3)))))) (q (q (q (q (q (w 0x27f646884411151 0x1fec4ffc5770ac9 0x25d42e74a018fee 0x1fdc3fd85771402) (w 0x144428a87ee92eb 0x280e28a87f69403 0x1ff4502c53b0ff1 0x28a504c515140f)) (q (w 0x14543fa4a0b8532 0x25d64ba87fe941b 0x283e2aa855b0bcd 0x284603182150491) (w 0xc02509c7090ee5 0x1ce250ac31b04ee 0x168c2a44a178c8e 0x12a441a4a198062))) (q (q (w 0xfac2e04a1b904a 0xd5421a4a1d8ab2 0x1dac3914a1f86a6 0x1724482861e9443) (w 0x6ec0e082e6920b 0xeac21b84e49447 0x289e3a98742944b 0x28a6012802b00f9)) (q (w 0x1cfa515c9510e45 0x6540bc4a2d8ed6 0x1cca518c0c7145f 0x265439f4a33945a) (w 0x28d64888536932b 0x165a51bc74d0c3d 0x1d8a515c5cd1456 0x19163a8862d0c8a)))) (q (q (q (w 0xc0a51cc4150821 0x1d3a51dc295053a 0x1a3c3ae4a3d9386 0x28fe3ac86348d1f) (w 0x29060dc80050cd6 0x21543f4805b0f05 0x291625d861c9487 0x1d02523c5f30ffd)) (q (w 0x28b43a647418ec2 0xe9400e4a498bba 0x291e52388009497 0x18d631b86350009) (w 0x18de32687230b29 0x177a391c9c30e69 0x11b42864a4d8be6 0x2946289888c949f))) (q (q (w 0x2202529c5131079 0x1a9a52ac50f0a26 0x16a4317464b8c96 0x295e1e3859e8d4f) (w 0x28d4522c2d11489 0x2940bf4a358976 0x151e2aa854694b3 0xbe452dc6a10eb9)) (q (w 0x297e27d862894bb 0x169a323c6470d29 0x169a34ac02f0062 0x187a530c02b005a) (w 0x299629b8a639222 0x1b5a533c5770c3d 0x14543f6495192a2 0x25ac1e38a698a26))))) (q (q (q (q (w 0x724101824c94d7 0x29be10b824894db 0x1f9a538c4290b9d 0x9bc2f04a738a2a) (w 0xbc015817a94eb 0x29e609384e494ef 0x18c53dc5150fc9 0x29fe28a87f894fb)) (q (w 0x922394c73b0e51 0x922540c22d0466 0x191c38c4a8383e2 0x2a1613782f88c8f) (w 0x1c92543c50f104d 0x6743d647258ec2 0x1d4c3934a8985a2 0x18452947278e86))) (q (q (w 0x1b7e3ac86de8e87 0x15dc5324a8b8d72 0x1d643664a658852 0xd3c1da86b90d9b) (w 0x2a3e2f98890951b 0x1cca548c5ab0c5d 0xe5c1bf4a939366 0x139254ac49f0932)) (q (w 0x16ac2e64a9788a6 0x2a6e3a987169533 0x103a54ec37b0825 0xbc0bd4a9f8052) (w 0x11cc1ad4aa18492 0x2a96032840e9547 0x1b5a553c02f0491 0xf9426f49299252)))) (q (q (q (w 0x260e4c1849c9553 0x176a162c2650589 0xd6a326c64d0e7e 0x1d84374473f88da) (w 0x2ab6257861c9557 0x165a557c2190499 0x1942094ab18e52 0x1451f86b89567)) (q (w 0x5c0098a3f869e 0x36c06e809b012e 0xa8c3074ab5831a 0xec1938150956f) (w 0x2aee029817a9573 0x209255ec5390bd1 0xc1a55fc8230a3a 0xc741824ac184fa))) (q (q (w 0x209428b88269587 0x15162aa8544958b 0x208a563c5131111 0xe5c1be4ac98a26) (w 0x14241aa850a9597 0x142e21485348a13 0x1cf2566c0310825 0x114c24c4acf8e12)) (q (w 0x2b4e23c85e695a3 0x102a56ac45109be 0x9741244ad7878e 0x2b6e48d853095b3) (w 0x2aa42724add82d2 0x147c05881689553 0x2b8613e85ee95bf 0x1982571c56b0a8d))))))) (q (q (q (q (q (q (w 0x17cc49f4ae58ec2 0x2ba6497853095cf 0x133c575c9ef0ed9 0x143c2768aed8c66) (w 0x5416a80dc95df 0x2bce1d68a3e95e3 0x2bd61cf83950ae1 0x137c57bc03109b5)) (q (w 0xad44db816c95f3 0x15d42f8861895f7 0x14b257ec56d0bce 0x2bfe20e840113d6) (w 0x7a580c5ab0b25 0x270429a4b038736 0xcb40b44b058916 0x2b943794b078222))) (q (q (w 0x110c21c8a3e8de7 0xecc08284d295cb 0xa6c15183009613 0x2c3648d85349617) (w 0x2c3e196810302d1 0x15dc25d89130c3d 0x2c461bd849e9227 0x932589c4ed09a5)) (q (w 0xc454f4a839506 0x13444cf8530953f 0x247e48f86f8962b 0xedc32086b50da5) (w 0x66c0be4b17800a 0x1c1a58dc05b1633 0xeec4804acf959e 0x2c7613e85e89203)))) (q (q (q (w 0x2c7e2bc84250b91 0x5ea590c11b02f5 0x31c58d4b23823a 0x14d44f583fc964b) (w 0x26be4d786ee964f 0x2ca615082950bd5 0x14c24dbc9b70569 0x24ba375c6eb121e)) (q (w 0x2c340b4490f865e 0x2cae20e85c8961b 0x63c3f281190f89 0x86c5604b2d8312) (w 0x2cc620d8534965f 0x14d2599c4bb0a61 0x1dac1a786ff084e 0x18cc574876909d6))) (q (q (w 0x1432086b50d86 0x200c41080bf0172 0x67c0ba4b359052 0x15042b0417580a6) (w 0x284c3774b378e1e 0x2ce62458a138c66 0x18ca59dc921160d 0x13ec5744b3d8eda)) (q (w 0x207c4fa8b3a967f 0x13b45744b418fca 0x1d7c3b0876c9687 0x18a45a3c633168b) (w 0x17c441b84ed1693 0x1b0e361834e9697 0x35c0c080f70f45 0x14c424582c7169b))))) (q (q (q (q (w 0x1d3c38086e90c3a 0x13b4314875f0ec2 0x17c423a847d106e 0x1d7c555848a969f) (w 0x13b45a78629014a 0x18aa555c5f1106e 0xcbc40e4b4f8eba 0x14e449a883096a3)) (q (w 0x6245a04ae195c2 0x2b845a9c7e50a36 0x32c3d184bb105a 0x12641ae80a50192) (w 0x20d42f88475092e 0x2c5c48f84d495c3 0x1b942248b1509d6 0x29c00286410d6a))) (q (q (w 0x1e8c5a98189015a 0x200c4108499097e 0x143c23f845b0b1a 0x207c3f2811113ea) (w 0x3245a987a2814f 0x10d2053c0a7014a 0x32c0be840f033e 0xfd41aa80a700c2)) (q (w 0x18cc4dd8718814f 0x2b641885770ac2 0x12ec24c80c90f45 0x17ac13e80a70942) (w 0x29e2e9883515c2 0x31c3f2832f1695 0x1d843a78a450f46 0x143c27686290ebe)))) (q (q (q (w 0x20dc2f8881d0b52 0x187a4ddc4750932 0x20c42bb85611266 0x1840bf4ae1905a) (w 0x127c1ae8ae0962f 0x1842094b4b85a2 0x2d2c24980cd16ab 0x207425084bf0f46)) (q (w 0x2d2e4dd85e70a72 0x20b25abc7710c65 0xcbc28780ad815a 0x2b825acc7e5103a) (w 0x2d6406387a305a2 0x126424b835d103a 0x103c023816c96b3 0x1ccc2e484150a56))) (q (q (w 0x1c2438986670ed6 0x20c42bb891d0ac2 0xcbc287882d0b52 0x12ec3d180c70fca) (w 0x12641ae80a516b2 0x14e440e8b4b092e 0x29c41a89bb0bce 0x25dc2b040a7904e)) (q (w 0x14b44c486288ccf 0x25de2f8883709da 0x1dfc0c5890f0a69 0x243e20a87e500ae) (w 0x243c4ddc05b0869 0x2d02487ca1b103a 0x27d43bf818b166a 0x9f44ec80570fca)))))) (q (q (q (q (q (w 0x116c1aa85eb121e 0x286c4bb882507ea 0x102c20985a9082a 0x209c0538ac50702) (w 0x15dc20e8904814f 0x16a440e82d11062 0x32c5a9445b8f46 0x1e8c41a845b04fa)) (q (w 0x128423a84bf0bd6 0x20b424f8497014a 0x1da4495852c88b7 0x15dc20e8666920b) (w 0x1bbe38486ee8ccf 0x243e060832f1671 0x18ba495c6671061 0x24aa4bbc633168a))) (q (q (w 0xda455585e70a72 0x286c495c5a90a32 0xdfc22d8835104a 0x20b441380a71046) (w 0xbf43258774814f 0x18442b042fd8c66 0x1d4c3ae87170c52 0x116e3b4876f0ed6)) (q (w 0xc4417c8a5b0c5d 0x994095881f13ea 0x4843e280ff024e 0x139c23c88370bd6) (w 0x16a405384e509b6 0x125c1e5837e814f 0x2aae1e5882293b3 0x209c41688351256)))) (q (q (q (w 0x27641e688251436 0x29c2cd85e708ea 0x166e0bc87e4814f 0x1dd434cc6b70d31) (w 0xb44495c633056a 0x116e22d8632958b 0x1d3c59ac9171061 0x13b4314875f0ec2)) (q (w 0x2ce641b88350be2 0x1c1c38487670c5d 0xbe25a2c5311683 0x2b3c2964b4b8622) (w 0x17025acc5c916a7 0x23bc4184b5b8462 0x18a43af87610db2 0x169c1d585a909da))) (q (q (w 0xd741bd882316b6 0x17c44158355092e 0x150c2f3883708ea 0xf2c1be4b5b814e) (w 0x8c42c585a70ada 0x17042a18b5d8376 0x20ac1aa882716b6 0x2bdc56a4b5b814e)) (q (w 0x150c2f3847916b6 0xdfc24b40a7814e 0x17bc14d860e95ef 0x2d7e4158b5b8bce) (w 0xcbc3bf805b0fc9 0x1dc42e486330852 0x1c643b5873b0e66 0x20d42bb85610e26))))) (q (q (q (q (w 0x20c4205840f06ba 0x125a5b0c82d103a 0x199c5ac835d0942 0x10745b1c8350aee) (w 0x20b44188b611046 0x2d961c0840a96c3 0x2d9e1b486671069 0x2d844128b651046)) (q (w 0x5aa5b0c82d1062 0x10a40c585331236 0x1f944fa877f0222 0x103c023806100ae) (w 0x20b25b4c81f0a1e 0x208c20e850f16c6 0x2d8c5b3882496c7 0x2d8413e8b691046))) (q (q (w 0x13b4287882d1062 0x2c2c3074b618a72 0x2074319832b103e 0x2a7c5974b639056) (w 0x15dc41a4b6796d2 0x2d9c411841d0b92 0x1d843b6873516c6 0x17ac2f886290ebe)) (q (w 0x16a45af859d16c2 0x20b441883eb07ce 0xd6c41b84ed0a1e 0xafa2cec82b014e) (w 0x9f440e4b5f83ba 0x7725b0c9f5065e 0x209a0eec2bf037a 0xfbc1f3859d09b6)))) (q (q (q (w 0x167641580a706b6 0x13b450d841d16b1 0x2dae2a18b5a96c7 0x29e41580a70b3a) (w 0x2d622cec99f0a65 0x14e4214832f08b6 0x1842d3877f0fca 0xd745b4821b00ae)) (q (w 0x143c2d4840b081e 0x15dc41b84ed07d6 0x6044c6445b905a 0x1344299832f01fe) (w 0x1dc437b87050c66 0x1ce425d873b0f46 0x2d8c2e48b5908fe 0x16a422d8823083a))) (q (q (w 0x15dc28780a7086e 0x20dc276882d106a 0x3241bf849c88b7 0x2d6425084bb0f46) (w 0x2d9c411841d16c6 0x20dc276845b103a 0x15dc28785a907d6 0x116e4168831106a)) (q (w 0xda42e48a930909 0x2945a64a93883a 0x187c2448535058e 0x1cec3aa86ed0e0a) (w 0x2d9420a85c90e72 0x209450d8a931046 0xd6c227847108d6 0x20c441a857708b6)))))))) (q (q (q (q (q (q (q (w 0x29c21b85a91056 0x1f1222dc50f105a 0xc2407f813102aa 0x2a4c5554b4d8302) (w 0x20c441a8a1b0aee 0x209428784370b52 0x20ac1f3835b089e 0x1f92555c82d014e)) (q (w 0x116a5b1c77f0316 0x3040b4445b9556 0x2a4c5b288229557 0x20c441a8a1b0aee) (w 0xd6c28883e707d6 0x209c2298451104a 0x10dc2d4882b08b6 0x18ca22dc82d014e))) (q (q (w 0x1d6435c495392a6 0x134235cc34f0e1a 0x1bc4319853302c6 0x1d843b5876d0e02) (w 0x15820b1c75f0eba 0x26c4244476d8aee 0xb7c15f4a938e06 0x1af635e834e96cf)) (q (w 0x134440f82ef0c65 0x1d9c378821b0c5e 0x1bfc384876b0ee6 0x208c20e852d0e0e) (w 0x131c21b84551352 0x13b42a185a70a1e 0x60407b42ef906e 0x15b438084950a66)))) (q (q (q (w 0x6f43af858b0ec2 0x162430782a50c52 0x1c8c31446f18be2 0x9e40ed47238b92) (w 0x1d7e2c581c70ade 0x75c5b6c21b04fd 0x2dbe0de85430ade 0x15cc24a82c316d9)) (q (w 0x6f44c38b6f03ee 0x107437885e90ebe 0x12ec4d487a31046 0x13b417784a11436) (w 0xfac2de85a7106e 0x16a4415835b07ce 0x20c422d8543014e 0x14b2177c50f106a))) (q (q (w 0x2da43b584150dfe 0xd74242821b0dce 0x1d7c5b781f70ae6 0x169c28788311056) (w 0xdf42b645bd8a86 0x10745ac85750de3 0xf2c2de4b699046 0x20c421b85a916d2)) (q (w 0x17a450d88250a1e 0xbbc2278b5d08de 0x20ac22d8543014e 0x1bfc0c085348b7b) (w 0x943b5841502a6 0xac373840f005e 0x7dc2b9835d090a 0xf2c2a185a716de))))) (q (q (q (q (w 0x12123afc5430ebe 0x1ce41ae873b0dda 0x162c0fb85c90ae6 0x208c20e86f10aea) (w 0x16f427787c50ebe 0x209450d85e916ba 0x113c238846f08da 0x10dc2d4882b05de)) (q (w 0x20c422d8543014e 0x25242b942ef8a1e 0xbc27045bd8ada 0xd6c1f385a707de) (w 0xbbc413854308a2 0x29e415845b014e 0xbbe35187611679 0xeac5b2445b85f6))) (q (q (w 0x1bf459b46a3882a 0x14572863f0af2 0x12142458443000e 0x1c6c36b86e70806) (w 0x1c1c37f87090ed6 0x10741b485110a5a 0x1b9e08884d28daf 0x1bc624589c10a59)) (q (w 0xd7424b802b129d 0x1dbc3a987170ac2 0x20ac3f2832f0c66 0xcac10d881e8e73) (w 0x127c06384c48ebf 0x1c5c2b0835d092e 0x1d7c319876f0ea6 0x167c29c85a30e72)))) (q (q (q (w 0x29c415835b077a 0x1ce610d89f48e2f 0x125c24f80c90989 0x1d86214877e8ebf) (w 0x1284262852d164a 0x18cc39c80cb0932 0x1dac39d86ff0ee2 0xd742b087130e32)) (q (w 0x13b438b881d0ebe 0x168c41a85770a1e 0xd6c1de859f0a72 0x2aa238bc0a71056) (w 0x168c38b8827005e 0x20ac1ad80a7077a 0x1b06360834e8e2f 0x19cc2b086fd06c2))) (q (q (w 0x7ac2f381b90a72 0x173c2f885fd0bfe 0x1c6c39e89170c3e 0x16d438387090eae) (w 0x10742bb8b590a5a 0x209c1e084da8e73 0x128439c84e709da 0x1c5c4118ac915ee)) (q (w 0x20b441488031042 0x20c4415835b079e 0x146c3194717906a 0x1dbe29c85e68ebf) (w 0x73c1a789a70cf5 0xd941b782ad03ce 0x18cc2b085630bfa 0x1dcc38d89170c3e)))))) (q (q (q (q (q (w 0x14b438387090eae 0x208c1de8b65082a 0x208450d84ed0e72 0x15dc1e788291006) (w 0x209428b882d106a 0x2d6c29c883106b6 0x1ce23b8c7171056 0x2d944118abf1436)) (q (w 0xf0426d84e707d2 0x208438b8771104e 0xf3c41688291006 0x20d4418882b06b6) (w 0x89c2dd4717906e 0x1dce48886188ee3 0x14ca482c9050c65 0x1344a4c40113d6))) (q (q (w 0x2a2e545834e934f 0x1be24f6c9ed0a69 0x4ac27246f98e12 0xbfc17e881e957f) (w 0x168c272820301fe 0x30415a4b3784ca 0x2da64ec859e96bb 0x1b5a5b6c9271061)) (q (w 0x20b236bc4ed0b66 0x24a448b4b6d96da 0x16cc5ac492991de 0xeac5728aee96df) (w 0x14b420a842316ca 0xdbc3b4876b0dfe 0x20c4056863306ca 0x20b441488031042)))) (q (q (q (w 0x199a3b4c4ed104a 0x200c4108a1b0dae 0x20941b488351052 0x2d865b087e496e3) (w 0x20c25b9c32b103d 0x2dc641685d316e2 0x26ee5b289bb0825 0x1e8a5bac35d0796)) (q (w 0x35c052877f1636 0x14b4298848b0852 0x1dac39d86ff0dda 0x2b842b087130e32) (w 0x35e41688310aee 0xd543b48b6116ea 0x208c50d84ed0e2e 0x179c29c858d16e2))) (q (q (w 0x20dc41a88250bd6 0x1684019859e8e33 0x208c36b88308ed3 0x163441488031042) (w 0x2c4c5a6862c8daf 0x1c0c37a87630a62 0x1d4459a46f589da 0x1a8c29647518ea6)) (q (w 0x1d4427687030dea 0x20dc50d8b390dae 0x1c642f8847d08f2 0x20b441a87170ba6) (w 0xbbc17c46a3904a 0x178e2f18b6885df 0x1b5e06389f50159 0x1bd6416876d1061))))) (q (q (q (q (w 0x14b438387090e36 0x105436b87a30976 0x168c10d802b081e 0x126424b835d13b2) (w 0x14e441a80a715ee 0x10745b746d78bce 0x1dfa383c5770e72 0x14c44b28b2d02ea)) (q (w 0x20743b580cb0dfe 0x2b8437a82d10e26 0xf2c5aa41759062 0x2d0a0bac17506ba) (w 0x5d43f28b610312 0x208441887071046 0x20b441a88291006 0x128448687a309da))) (q (q (w 0x179c2f585390dae 0x13b438b83551056 0x2d443f241758d46 0x1e8c06380c90daf) (w 0x20c405689350976 0x17bc1ae8539105a 0x11d42f18499092e 0x1c5c05381750be2)) (q (w 0x5d641b86a3106a 0x1c1c33386211269 0xd744dd45e386d2 0x139c59b8b6101ae) (w 0x178c4118947078e 0x29c41488031042 0x14e42f5882d06aa 0x209c4128a1b0bce)))) (q (q (q (w 0x20c438b883502ea 0x24a441840d7906e 0xeac41183691436 0x17c423c84db128e) (w 0x20b441a871701ae 0x35e4128175104e 0x136a2f1c94715ed 0x35c57b8473079a)) (q (w 0x199e38b8175104e 0xbfc09389f5166d 0x199c1e385a309ca 0x17ac0ba8827014e) (w 0x11d423c85e285ff 0x5d441380d705fe 0xf1c53c40d78e2e 0x2b2453d850f104e))) (q (q (w 0x24b429940d781ae 0x13420bac4ed0ebe 0xc0a17fc63315d6 0xda41fe45e3863e) (w 0x1a8e1bd84968ccf 0x150c2cf803313c9 0x35e06b80a70e0f 0x5f2389c1c90ac5)) (q (w 0x1c660bc87178052 0x100a39cc04d02d5 0x156c305475186ba 0x15a62ab85688c17) (w 0x1622306c55b0c19 0x156c30745898ab6 0x162e2ab858a8c1f 0x16fa2e0c5590b81))))))) (q (q (q (q (q (q (w 0x11e455b45bf8ab2 0x8260d682088ebf 0xdd2302c5530c09 0xd141dc43758686) (w 0xede1a283b68773 0x161a1dac3450769 0x154c30345878a9e 0x180e2a986028c0f)) (q (w 0x9ca13ac1af04e9 0x6ac0e74273835e 0x16e62a885b8839f 0x111a225c3470895) (w 0xd1c2244447868e 0x81e0d682068893 0xdca0e8c1ab03a1 0xd0c1b843738686))) (q (q (w 0x14fe0d8853e86e3 0x150229ec1b10a79 0x1d0c53945418362 0x1dae28d8b068e87) (w 0x2c4a494c05f155d 0x2a24450492d8a1e 0x26ee1978aaa926b 0x2bea348c32b0d21)) (q (w 0x144458249d9865e 0x29ce1a28af293cb 0x2d0a53cc513164d 0xd1c5724a898a1e) (w 0x1bc628886f09557 0x2c5255bc5151619 0x14540ba4ae18a1e 0x61e0c3876a82eb)))) (q (q (q (w 0x1231fc63f0009 0x18e400246418c82 0x18ee31d80048c73 0x6e2002c63d0009) (w 0x19b40dc463d8cd6 0x19b633781b88cd7 0x6e2337c6710371 0x1acc19841b98ce6)) (q (w 0xcc635883308ce3 0xd3a339c6bb069d 0x1b2c1c9434f8d7e 0xf8636a83e08727) (w 0xe4a319c7750c65 0x1cec1f043938ea6 0x196e384865a87c3 0x195a329c6b70ca5))) (q (q (w 0x1adc32e46578d6e 0x1ac63ac870c8cbb 0x19f2359c7590d89 0x1d6c367467d8eb2) (w 0x18e63ad86388d6f 0x19ca335c75b0cd5 0x1d2c31d46738eb6 0x19b63a5866c8c77)) (q (w 0x1235dc74b0d79 0x1cc433740058e62 0xd3e398834e8cdf 0x18fa35ec6fd0dc5) (w 0x1bf4360463f8dfa 0x19ee35a867a8d7f 0x1a2a341c6b50d05 0x1ad434f468b8d6a))))) (q (q (q (q (w 0x190635a86408d3f 0x14fa338c6b50ce1 0xd2429e453f8692 0x15061a485408a7b) (w 0x14f229fc54d0a7d 0x15342a0453d8a9a 0x15262aa85488a83 0x1d7a2b4c1f70ad1)) (q (w 0x147c4dd46b58ab6 0x1b162898afe8d83 0x243a365c02f1431 0x18842e446cf8a3e) (w 0x1b8e1ae840a8dab 0x2d2a333c3b30ccd 0x32c40e46fd8216 0xe2c49e47098656))) (q (q (w 0x15f42bf893c8e1b 0x1cc64a985cc8afb 0x1cee30e89b50911 0x2b4a3a5c3bb16c9) (w 0x11bc2f7475388da 0x5ac3f247598bd2 0x1044016840a8eb7 0x2c043948b568ebf)) (q (w 0x19023bac82f1062 0x5b4487c0bf0172 0x18bc4d284d2936b 0x26ee18884f10216) (w 0x28661b5835f147d 0x1dba569c4f11611 0x134200476f886e 0x2bae32086e495cb)))) (q (q (q (w 0x15c2579c4370bd5 0x2940bb4afb8392 0x20c42d5897695ff 0x16ac3984977905e) (w 0x2c1621b84888e63 0x137a583c5390ee9 0x2c3624480ff086e 0x2c4e48e864902d1)) (q (w 0x2c56025836d0805 0x122238ac9c30e29 0x123258dc4d113e2 0x2d439d4b27814a) (w 0x1c2638489f48e77 0x133c2ed858f0c51 0x1c2440f4b2d9386 0x2cd611885c08e13))) (q (q (w 0x2ce62cf8b378b4e 0x125c35184070a8e 0x2d2e052849c9687 0x24f25a6c0b50911) (w 0x25c42c08583044a 0x1d742e485cd0c56 0xb4439d4b518e66 0x1916322861c8e77)) (q (w 0x1cba38fc6bf0e3d 0x8a42dcc5b90d7e 0x295e2d48a568e5f 0x25825b0c12909c1) (w 0x20b24b0c48b008e 0x15243ba85bd0a76 0x251c1d58407105e 0x2d96419882b09b6)))))) (q (q (q (q (q (w 0x2be25b4c03109bd 0x16cc49e4b6f889a 0x254c2e44b718b6a 0x2dd62d585c892a7) (w 0x2dde32086c906e5 0x2de61d580ff09c1 0x126259cc3c71671 0xd342244b7b886e)) (q (w 0x2df641581c6869b 0x2bb2224ca8b0891 0x2c1ba4a8b8766 0x2dfe0e4856e95db) (w 0x12625c0c41d1209 0x5843f24b83818e 0x134c20085331706 0x27bc36e8997086e))) (q (q (w 0xecc59e891d1516 0x167c1d584ce970b 0x2e1e06b8543086e 0x10041fe86c715d9) (w 0x2e2625b85250ce6 0x29c41985f31691 0x7ac30d4b8b8b52 0x14f25c6c5830b9e)) (q (w 0xa3c2ee861b0aee 0x1c3c5c681b90516 0x18b42da85b30d7e 0x285c25b84b10c52) (w 0x2e0451389031386 0x17cc4d58b3d16ae 0xb2c15a4b8f883a 0x29cc0dc808b0122)))) (q (q (q (w 0x16d41b681e5039e 0x17242e780ad0ac6 0x19dc38785770a82 0x134433986bf105a) (w 0x12dc25883ad170e 0x1a6454d89ef142e 0x2cf45ab8b8115de 0x2e2c20e86331356)) (q (w 0x2e3c41980d7086e 0x208440184ed1062 0x18a25c3c82f1052 0x17cc5c78b8b8b56) (w 0x20dc59e89c309da 0x20a44108803106a 0x1f140d187a29723 0x10dc24b4b938976))) (q (q (w 0x23bc2678b9586ba 0x2e6622c8496972f 0x13425cdc5390bb9 0x2e0c5cec0ff086e) (w 0x17725cfc7e5131a 0x2e444184ba18a7a 0x150c1bc856c9723 0x17242ba8577105a)) (q (w 0x2d5c5c28a17105e 0xb2c30d4ba3883a 0x7940e781b90bfe 0x15dc1b685630b9e) (w 0x200c414882d015a 0x285c4d589031536 0x150c33b883116ae 0x1da433986bf0a72))))) (q (q (q (q (w 0x2e8c2d485b50b66 0x20a45c2882f170e 0x20dc418841d1042 0x286c25884b70942) (w 0x12ec3d18b911066 0x2bb41fe40ad906a 0x2b45c04aed8802 0x150c2cf40ad9062)) (q (w 0x2b42768836970b 0x187c1488604815b 0xf4c1fe46058c32 0x1c3204b8787ae) (w 0x23c2254b918806 0x13825d1c4850916 0x2e9e0908ba5879a 0x1b8406b8383069d))) (q (q (w 0x20a42428ba3086e 0x35a5d1c8331042 0x2ea6415835b08a2 0x5ec5d5c02d09c1) (w 0x1734112862a975b 0xa240dc85b5175f 0x1afc387853d0bba 0x2b9c5c686190b02)) (q (w 0x26ac4818a270be6 0x2d5c50b8b3d1386 0x172431086189763 0x2e8c1ae890a9767) (w 0x20a42c68bb11066 0x26ac4d888031042 0x89418b4bb5905a 0x2b9c3158b51051e)))) (q (q (q (w 0x25c41034b518be6 0x165410f81b9176f 0x16ac2e68b510a7e 0x20844148bb5105e) (w 0x270c39289251006 0x20c45ab8a17167a 0x19fc35585770e1e 0x160c2c086bb0d7e)) (q (w 0x13dc2798bb30aea 0x240c410882909f6 0x10745ab8a171356 0x1bec2804bb39062) (w 0x2ecc41b45018d76 0x2b441a88251436 0x176c04a84468df7 0x1c3c29e4bb38bba))) (q (q (w 0x2ee609084e0976b 0xff25ddc325038d 0x114c57c4bbd8772 0x20c25e0c4e7177f) (w 0x2d442e64bc3883a 0x2ec435d85ab0d56 0x2f0c41889170b02 0x2f0441985f30c32)) (q (w 0x20a427d84f709e6 0x209c41a88031042 0x240c49286fb015a 0x285c59e89c31356) (w 0x2ee25a8c83716ae 0x20844148b890756 0x2e2627384b108fe 0x2e2429d8ba7105d))))))))) (q (q (q (q (q (q (q (q (w 0x1f1427b882709ce 0x289c36e8bb309f6 0x273436f89ab123a 0x208441484f70be6) (w 0x1b7e25884b708fe 0x17242e783dd0ee1 0xd7424e47718aee 0xf741e985929713)) (q (w 0x1bec36f88369763 0x20cc41a8b51015a 0x209c27386fb177e 0x190c39046df815a) (w 0x1b7c5c088308df7 0x2a5c090850c8e43 0x26264c4853096a3 0xd4c06b4bb38c5a))) (q (q (w 0x2d425b5c82b16d6 0x35c1e6835106a6 0x2e3c41b4b5188a6 0x200c41088290b1a) (w 0x20cc41886df106a 0x2efe2f98b8a971f 0x2e3c4178bc1906e 0x2cf44e188351066)) (q (w 0x2a5a5c7c8310dbe 0xeac3e28bc38242 0xd743f288ef030a 0x2e3c22984971706) (w 0x247436e89970a66 0x128436f8831083a 0x1e8c05688271436 0x2b641a87210976)))) (q (q (q (w 0x170236fca0b01f1 0x169c053823106a2 0x15ba390c543170a 0x76a1ccc5730732) (w 0x2a4c2984b8f8376 0x183c2c481dc9527 0x2f16151860e83bb 0xc1c18282970501)) (q (w 0x26664cc8168978f 0x86c5e4c11f0609 0x2f365a3862c9797 0x137c2f580ff1359) (w 0x2f461b48484979f 0x2f4e18e82130609 0x10645eac5b30b91 0xd4c1bc8b988833))) (q (q (w 0x2f660528b7a97af 0x2f6e13284370bbd 0x176a5eec3ab09c1 0x9f415f4bdf8a7a) (w 0x2f8e27d853297c3 0x137c0bc8437164d 0x1414281835a964f 0x169c1f78b3497cb)) (q (w 0x24bc2994b358b3e 0x14c0c9877e97cf 0x1f944c6817b0f46 0x1b344e6498d8302) (w 0x1c7c2c34bbd977a 0xe3c27984f70e3f 0x1734299853503da 0x247450b89970b92))))) (q (q (q (q (w 0x65c5d64be996ae 0x2d042994bad823a 0x15ba5a0c4fb0622 0x11c3a84beb83b6) (w 0x2fb60bf8751893a 0x23d25f7c43709b5 0x136a47ac47307d2 0xf0c5dc4bf188ae)) (q (w 0x2fd6140830097e7 0x2fde0c480b113c9 0x2fe631e867d040d 0x2fee4d58a270bb5) (w 0x134a5fec5750ad9 0x2f425ffc531133e 0x3fc0bc4bd18882 0x284e5098bd09803))) (q (q (w 0x84e13e82130601 0x300e20e85ab16b1 0x2e5e4f4899d172d 0x1caa602c6b90a7d) (w 0xfa41ad4c07932e 0x302e20e8b749813 0x1f2606c6b90a81 0x11542f34c0f807e)) (q (w 0x304e358863c9823 0xeac3714c158a82 0x16c0cb817a8dc7 0x121437184ce982f) (w 0x2fc2371c9b3133a 0x2fc659c8b3506aa 0x2940af80ff0b35 0x1bbc37c848909a2)))) (q (q (q (w 0xdec2b6415f8302 0x306602d817a8b37 0x57e48e815f15d1 0x49c3ad4c1b8882) (w 0x121421b84e501fe 0x102c207835d008e 0xd7429d85608eb7 0x307e3358686983b)) (q (w 0x30864e686cd076d 0x176c2f0828d0c0d 0x11e42378946851b 0x181e2558b4c88df) (w 0x14ca5a6c057081d 0x1042611c4290322 0xdec612c9a9005a 0x10a45a6877e984f))) (q (q (w 0x2fc61e38bf09853 0x14cc615cacf0b99 0x30be5f284e0985b 0x1224242800f06e5) (w 0x30ce015840e9863 0x193261ac3cb0b4e 0x16f421b86ff0a72 0xe7447a8b650a5a)) (q (w 0x2db41bd89a9082a 0x2b4411882b0942 0x193641a88330be6 0x2d960568c271045) (w 0xdec5cc8057143d 0x30dc2508904986f 0x2d9420a80ad1046 0x30dc1e58a9c986f)))))) (q (q (q (q (q (w 0x208a61bc0ad1046 0x151c0568c39986a 0x16a41e5859e9877 0x1ccc61d84150b92) (w 0x20b42a38577124a 0x208c41a8831186e 0x2e3c2e04c37815a 0xfa421a85a315ea)) (q (w 0x25a402b802b0192 0x241424e84bb0f46 0x2a741bd88350c9a 0x30dc1e389a9082a) (w 0x193641b80ad1046 0x169c1188a1d1869 0xf1c32685470b3e 0x19360568823186e))) (q (q (w 0x2b44118c291209 0xf1c54f84e092d3 0xf1c4b48830971f 0x208c4198c1b104e) (w 0x24124b4c825015a 0x193450d8969082a 0x24161e489a88c9b 0x16f24b4c5f30c59)) (q (w 0xe7c2de43a38746 0x24943ae8bc09837 0x14c25e0c82f1062 0x2f0441a49119222) (w 0x1b1a326c8330c9a 0x72c2b14bc18ce6 0x3040b6457f8afe 0x1b8e22086e29853)))) (q (q (q (w 0x2bbc02b83ab081d 0x1d7c1bb80d7086e 0x35e1bb80d6986f 0x1dbe580876f099d) (w 0x30ee35f87470c05 0x2a8a1b9c00b06e5 0x306c5b24c3d87ca 0xdec41585431216)) (q (w 0x1d7a5b2c0ad1046 0x249437f852d082a 0x306e056882306f6 0x20945b5843702bd) (w 0x122c05f87e496d7 0x103c320835d00b6 0x1b0c3b783ab0816 0x108c21285f10efe))) (q (q (w 0x14b431484150852 0x1d7437786f90e4a 0x2cf421c84430dfe 0x16ac0af8925123a) (w 0x20844148b6b105e 0x208c41b88311006 0x1c823b7c825015a 0xed43ba4721878e)) (q (w 0x273435886cd0a7e 0x18a421184250bfa 0x249437f875d0a5a 0x209c390882f0b56) (w 0x20a42ae8c1b0ede 0x174c05688231042 0x193441a88371062 0x8940f582548edf))))) (q (q (q (q (w 0x20bc4bb85ab0b96 0x1dfc3618c370d16 0x10542148423084a 0x1ccc3a6852d0c3e) (w 0x2db449285fd0dfe 0x2b441188211052 0x2dae418882d0aee 0x2d462298b51128d)) (q (w 0x15142f385f116d9 0x2dac413845316a2 0x20d441b80ad1046 0x172a5b5c76f0c9a) (w 0x2dc40dc862f044a 0x10942b186bf03ce 0x14b430f85390846 0x1d343ae8a9b0bce))) (q (q (w 0x17c42ff86ff0e66 0x24944d584370872 0x2084414815f16da 0x20c441685771006) (w 0x102c1ae8ba282bf 0x1bbc29684150846 0x249448e85fd0dfe 0x209c1e3883116da)) (q (w 0x2e8e2e980ad1046 0x187c11281eb0c85 0x108c21286c30b96 0x17fc2fe87330e9a) (w 0x2db4492897716b2 0x57c5d1882f0b56 0x20b42bb8b6b104a 0x208441488370ede)))) (q (q (q (w 0x20d4418864d1006 0xa4c2328c3a82bf 0x2dae1e5840e8edf 0x10a43bf8b6d80ae) (w 0x1dbc3144ba3882a 0x35c24b476f8c5e 0x20ac4aa8c3681af 0x1dfc0c5898c9837)) (q (w 0x3fc5d185331836 0x35c21b844f09a2 0x2d44413891d0df2 0x19340568823104a) (w 0x20dc0af84a11062 0x26362168b6c81af 0x2634207842b1751 0x17224c6c3c700ae))) (q (q (w 0x249431487330c22 0x2d9441785ab02c6 0x105435184371062 0x1f944758827184e) (w 0x208c1bd849d018e 0x12ec3d184a1015a 0x35a0b1c8371436 0x57c41a84a9125e)) (q (w 0x209c0b68b9e81af 0xdc4475800f0016 0x7940d3856506ba 0x1afc33981b90d8e) (w 0x108c11285ff0efe 0x172c314852b0852 0x192437c8a9b0b92 0x26ac4bb87330eba))))))) (q (q (q (q (q (q (w 0x20bc2d58925123a 0x2084414883701ae 0x12c425484b71006 0x128450d84bb0f46) (w 0x58c4168577015a 0x20d4418864d02be 0x57e018817a81af 0x3043b541638826)) (q (w 0x24be1bb875e8c9b 0x1f124bbc29704fd 0xeac2094b518332 0x2e7e54f817a96cb) (w 0x1d1a39fc3e50e7d 0x2b3c29a4ba38d7e 0x2c7c5464ba98b92 0x14ec5ab8775142e))) (q (q (w 0x16ac05688211052 0x248a3bac82f1062 0x26ac4d8848b06e6 0x1b0c4e686b3121e) (w 0x13dc2798525084a 0x243e254853486e7 0xd6a546c3c71771 0x2dbc613839f17e6)) (q (w 0x15243ba882d0b36 0x13cc273882b151a 0x209c27d87c509ee 0x208c06b883709da) (w 0x14d25b7c833015a 0x200c410882906e6 0x249437f80ad01ae 0x209454687751436)))) (q (q (q (w 0x2b4411883116de 0x209c27b84f309ce 0x35c27d87c509da 0x27da1b9c8371066) (w 0x12a45f44bb9886e 0x249437f84290a16 0x20a441887750b56 0x12225f4c82f1042)) (q (w 0x1bbc02d819715fe 0x208c5f4891d0efe 0x2094413811d015a 0xf1c26f843716de) (w 0x209c273811d09c2 0xdcc3f280ad1046 0x13dc27d87c51066 0x20dc06b84ed09e6))) (q (q (w 0x27da1b9cb6f1436 0x2b441184e708a6 0x20dc276882706e6 0xf243ad437381ae) (w 0x19243778535082a 0x2094492891d0dfe 0x209c056882306e6 0x286c06b883709da)) (q (w 0x11ac22c437386e6 0xe8e1d1856c8eb7 0x3623b9c7730a69 0x2b3c2e74aff8026) (w 0x2fa6214850b16df 0x24041ad83c911ed 0x2406415845100ae 0x2fce0c58b230fc9))))) (q (q (q (q (w 0x15b41ae8bb90909 0x1bbc39985c90aea 0x20942d5891d124a 0x14a429389051062) (w 0x139c5c7882f06e6 0x208c06b84ed104e 0x1dd44164bb9815a 0x2e3c2a48bb90eeb)) (q (w 0x209c27b84f309ce 0x2b441180d709da 0x2fbc2424bb99066 0x166c1ae8407104a) (w 0x1ccc2e485750ada 0x16ac48e89250dde 0x20c4546882f0a92 0x1f14294852709ce))) (q (q (w 0x13b4413837309f6 0x2ee4056882301ae 0x208c5468775106e 0x13dc27984e7015a) (w 0x13ec3e284ed104e 0x1dd641980d7106e 0x2d8a546c3c9081d 0x2bf25b1c05700c2)) (q (w 0xeac2038903160e 0x240426d89ab106a 0x2c8c3f2818b0efe 0x2a3429381810e42) (w 0x1f143ba837316c6 0x13b441384e709f6 0x2b441180d7106e 0x209c5b18a8c880f)))) (q (q (q (w 0xdcc06b883709da 0x952390c0ad1046 0x15ec361821f0d16 0x17242e68b1f0b2e) (w 0x249459e87330e4a 0x16ac22884db0756 0x10ac216882f06b6 0x20a4415877f131a)) (q (w 0x13dc27985291042 0x2b4411877506e6 0x139c41b84ed104e 0x6045f9445181ae) (w 0x20c422887208d17 0x1f141b98b630d16 0x20dc276882709f6 0x20b4056882301ae))) (q (q (w 0x110424440ad880e 0xdce220848481af 0x101e2f984410e75 0x9d2228c265057d) (w 0x13ec5a242758d1a 0x1c865a985ce8d17 0x1dd62148c2b0a15 0x2eca480c4fb1765)) (q (w 0x241a4c6c4fb0322 0xaac13949078aee 0x14f42ed85dd087e 0x190c31e87110d1a) (w 0x14e42b1427396e2 0x10fe2f986448557 0x1652346c05b02f9 0x2f6c1814afd840e)))))) (q (q (q (q (q (w 0x2dc2583c12309be 0x9ca5a2c5ff0bfa 0xc4c18885830b02 0x187430c8917062a) (w 0x17cc3168bbf0c52 0x1c044e186ff145a 0x2e82139c7031206 0x27345b886b10512)) (q (w 0x13cc27b85810b56 0x187430c89170c56 0x1bfc51685f30c5a 0x1c0c48187011386) (w 0x160c16a861e96c7 0x10942c085ce9743 0x2f6e08584d09773 0x5fa5f7c5430b79))) (q (q (w 0x20fc09383c913aa 0x294c28785111082 0x168c42447438e86 0x21225f9c5a90b56) (w 0xa3c0dc4c1b842e 0x30ee06387a4986f 0x213a61fc217060d 0x4744204c418976)) (q (w 0x2b6440e4c438f8e 0x12ec61d4c459322 0x311261dc84f137e 0x150c2d34c45805e) (w 0x31166228780988f 0x2fca624c3110c5d 0x310a60dc5ab1836 0x2dc2621c4fb09da)))) (q (q (q (w 0x2072625c5810b06 0x2a9e4c8824f154e 0xc4c426843b1895 0x2d14423862d170a) (w 0x173c2d485810aee 0x210c402883b0b9a 0x173c2c18a991092 0x1c1450b884f154e)) (q (w 0x134c1d587011386 0x3fc093884109a2 0x10a429986ff133a 0x21446218c451096) (w 0x2a9c08c87c6954f 0x143c0938840954f 0x93440e4aa7954e 0x4640c887c69887))) (q (q (w 0x211a553cc45154e 0x25c5f7863f06ce 0x5c1c980d906ba 0x312c42481b90706) (w 0x16ac2da8b45109a 0x18bc2fe85f30bfe 0x201441d8845131a 0x1c044e187031086)) (q (w 0x14dc385865715e2 0x1f1c27d884b0852 0x6743d288510332 0x213c0cf8781014a) (w 0x5ec0c0817f1876 0x2072578c991154e 0x2bc261dc305042a 0xce461d88390622))))) (q (q (q (q (w 0x5ec42881990f8e 0x1d0e3a18991154e 0x18b24c8c10d0c81 0x85c56c4aa78522) (w 0x30ee087863e95e3 0x31161828297060d 0xc12626c845038d 0x13bc5704c4f8246)) (q (w 0x2ff629c8bfc98a3 0x104a629c2170609 0x77c1264c5580c6 0x316610c8c579506) (w 0x15ba62dc5d315c5 0x1d0c3f34c5d83aa 0x3186481861898bf 0x318e298899f099d))) (q (q (w 0x1812632c27b0601 0xe4c38146059746 0x5e00b81930a6a 0x2c0a1c9c25d1039) (w 0x2e8e03f808303f6 0x319e19383251899 0x24ce30f89330ac9 0x2cde5c28543166d)) (q (w 0x912634c6110c51 0xc6c6264c6b83aa 0x1745784c6d863a 0xc245c68b6295e3) (w 0x17cc2ee82650602 0x20ec29c8543109a 0x1bfc5168843100a 0x265c39e87031206)))) (q (q (q (w 0x20f457287e698df 0x24b442083c70252 0x27a41d5863101fe 0x48c3e34ae5933a) (w 0x14cc27684fb1082 0x2b963188ae50dfe 0x31c617182e51899 0x104a639c1c90499)) (q (w 0x29a4500837b0052 0x31de0c887c098eb 0x17ac317826514b9 0x168c5a185a914bb) (w 0x72412782469687 0x285c2b38a9914f6 0x1d743b28a0911f2 0x29fc2a28a910ea6))) (q (q (w 0xbc3f483111686 0x280c1ae84090256 0x31d424b88010f82 0x11cc23c8be501fe) (w 0x18c426d84e509ce 0xd6c22687fb082a 0x28345008a6912d6 0x10b44b58a690792)) (q (w 0x29a2204ca690856 0x15ca204c409169a 0xf24204442d8392 0x1372204c96b14d2) (w 0x102c20988f50052 0x25ac5348a0d0792 0x2a42205ca01092e 0x25aa4f1c42913c6)))))))) (q (q (q (q (q (q (q (w 0xfa421a4a0389ca 0x10245018a9f086b 0x2804534840b06ee 0xf244b58a6913ee) (w 0x1772205ca6912d6 0x28cc2e44a0384de 0x1ffc52385770bb6 0x2d0e27d89e294f7)) (q (w 0x16ac53d4c758622 0x1ff450487fb0852 0x29fc205843708a6 0x10243bd896b1402) (w 0xfac61a44099002 0x28341bb835b0817 0x29ac534859f1402 0x282450e8ad69413))) (q (q (w 0x151c2cf85a70462 0x29a45008453089a 0x125a118ca6b12d6 0x28264a38ad711ea) (w 0x151c2d4831114b9 0x4ac2d385a30fd2 0xfa41ad846f005e 0x139407f84e70c62)) (q (w 0xddc5f287c114d6 0x29a44a38a011412 0x139454f8a0d12d6 0x20042048a6b0462) (w 0x8c62ae896b14d2 0xdde53483c912d5 0xdec1bb8a7d0825 0x29a411887f71402)))) (q (q (q (w 0xdde23984de8463 0x8c2204c6470acd 0xddc1ad42318a2a 0x127c24c83971552) (w 0x11be02f823086ef 0x2952323c33f0495 0x9224b5c231024e 0xaf41834a01867e)) (q (w 0x2836092817e9413 0x5ea3adc75b0939 0x11b46044a5d824a 0xe54534c4e509c2) (w 0x179c14d827e94d7 0x49c0bf4a7b8bde 0x29fe0178c5694fb 0x28060be802f1401))) (q (q (w 0x11be237823102fe 0x18aa4c1c9830821 0x6640bd4c098b62 0xdec62b4c358232) (w 0xc40178ab318f3 0x49c0bd4c7b82f6 0x17c52a823118fb 0x114c2f74c7f8462)) (q (w 0x179c14d85ee9903 0x9fc2f7429b88a6 0x2f1a641c4530536 0x191c63f4c85842a) (w 0x321e214888a8c8f 0x191e118805f0c8d 0x144c0cc8c750f99 0x15ac2a24c758302))))) (q (q (q (q (w 0x322e64188eb1913 0xc4415c868f1521 0x66452887cd04de 0x31d425085231916) (w 0x21fc31887871116 0xaa463f8a550a22 0x5fc05286470392 0x21544b5823100be)) (q (w 0x2992291cac70a26 0x148c44846478976 0x144c1188c7f033e 0x8d40a380448a47) (w 0x924270803507de 0x148c1e682190b46 0x17c63f8a55033e 0xc1201ac23112d6))) (q (q (w 0x51e10a80458672 0xd663f896b006a 0x25ac291c05f12dd 0x21fc118803514a6) (w 0xb0a01ac5110a26 0x225c534468f83b2 0x5fc24a84e492d7 0x25ac1e48ab300ca)) (q (w 0xf245598aa5072a 0x49c11880350a22 0x11d4307496b8462 0xdec0198c5694a3) (w 0xae2529c411081e 0x22bc137853b0812 0x15140de827f0bde 0x25b41bd849503be)))) (q (q (q (w 0xcc4558ab306ba 0x92442c81c90432 0x18c419f8a110496 0x32c42080a500ca) (w 0x25ac288889308de 0x31ec11880350a1e 0x25ac449846f0196 0x1444287803500ca)) (q (w 0x1840b140358462 0x15cc0fb81da82c7 0xcec03e44098ada 0x143c01a882688df) (w 0x25b629c859892d7 0x295628980351045 0x15ca532c0610461 0x299452a4ac786f6))) (q (q (w 0x144401a882494ab 0x104c535840e94cb 0x31d61bc835a94d7 0x2a1a63dc37b0811) (w 0x2a1e1188035024e 0x14de54c8acf0a6d 0x168a63fc26f0bbd 0xb443234c8b8b52)) (q (w 0xd0c5e083708c8f 0x32363a085de9783 0x25ac54383c913a9 0x275613782b292d7) (w 0x2a1c118896b02fd 0x155c2cd88b68463 0x260c588496b8aaa 0x253a4c1c37b153a)))))) (q (q (q (q (q (w 0x2902247c46b091e 0x15c2543c3490a9a 0x8c45644c8f86f6 0x28942f04035806a) (w 0xfbc2d242318b32 0x17021e0c3c109c2 0x17cc30d45a5846e 0xd652a8034944b)) (q (w 0x24ba52ac42911bd 0xd4532492f92e6 0x115c23684e0806b 0x139c2704a65957e) (w 0x28f651e862a9593 0x71a162c1c90589 0x16ac3154c918476 0x325614b82829927))) (q (q (w 0x4e264bc3970701 0x177264cc109012e 0xf9c2d34c9b8a76 0xda420143e78b42) (w 0x327e20e8786993b 0x2ea2650c4210b9d 0x3042444ba9883a 0x329602080869947)) (q (w 0x21543f681030f99 0x1fec08187da994f 0x13ec2984ca990c6 0x276606089d89957) (w 0xc12656c41d0801 0x16961f385a10b4a 0x18c4277859d09a5 0x81c31f8680995f)))) (q (q (q (w 0x32ce12e87969963 0x271a65ac8c3038d 0x21740e349c784b6 0x21641958840996f) (w 0x266e4cd87e69973 0x2b8265dc0290491 0xcb441c4cbd8882 0x8541824cbf865e)) (q (w 0xc12661c1251983 0x2df41088cc5824a 0x83465d4cc39986 0x330c5b98cb713a2) (w 0x266a661c7430656 0x32ec1824cc7997e 0x71c665c20b1993 0x332c6384ccd8fea))) (q (q (w 0x1b5c6638ccd065e 0xcec199833d1986 0x330e17082e305ca 0x333e26b846d08b1) (w 0x1002668c7f5038d 0x10841d98a9912a2 0x2926524861a92a3 0x9f43fe8a07148e)) (q (w 0x186a669c7ff04ca 0x17a43fe4a3d947a 0xc2451e85f1148e 0x20042d58cd30602) (w 0x334e3ff85770ff2 0x28f24a8c63112a1 0x162251ec5ab0aee 0x32ba2c4c5e90eb2))))) (q (q (q (q (w 0x335608583b3083e 0x2522488c9110c39 0x2526318841f0766 0xc0266bc39906f9) (w 0x7cc1224cd9853a 0x23e42b14cdb83f2 0x337e236845499bb 0x2a061058a810609)) (q (w 0x321a66cc29519b1 0x13bc3f04c87883e 0x327c29a4ce189da 0x1e8a64fc6310a16) (w 0x1f22671c7c5031e 0x1e72672c7a7031e 0x1eba673c7df0976 0x2a52674c8b10976))) (q (q (w 0x33ae06581d9154a 0x260606580291301 0x2604065833d02f1 0x18c420f89ec9303) (w 0x33b625d886693db 0x64c677c4291225 0x1dfc416883119e3 0x3132679c8350f46)) (q (w 0x1f2267accb70656 0xcac3a14cf789de 0x2cc55a4cf99302 0x2e1457e886099f7) (w 0xc5c01b83e10756 0xf3c27b85c10c5e 0x19fc35886bf0a7e 0x19b431e81b90d5a)))) (q (q (q (w 0x312c3ba82510cde 0x17cc2fe858110ca 0x291430f8ba10bfe 0x1c0c51089c31206) (w 0x217c37f87050e02 0x21a4677842912ca 0xb1c31884bb10c6 0x201c42d88531446)) (q (w 0x20e44338cc30f4e 0x14fa337c98119f2 0xff2356c6430e22 0x64c33743fd8766) (w 0x19be67c8cc30f4e 0x67c12e80591541 0x20e45b9866f0f06 0x8c2337c98119f2))) (q (q (w 0x1782118ca21145a 0xeac21b85990e4e 0x14cc27384e109be 0x18c429d82310dfe) (w 0x1c9e2f98a348463 0xc0a4c0c1290609 0x22ca51dca3b0502 0x2bf667087d109f6)) (q (w 0x33be3cd85f30f2d 0x244267cc5f3115d 0xac18249118c62 0xccc67ec12502f6) (w 0x101a337c66f067a 0x2c6a203c4af0c62 0xda441e4b1b8c62 0x1bae37580d699ff))))))) (q (q (q (q (q (q (w 0x2f1a680c53b108d 0x18c45494d038056 0x10dc0c88a1b1527 0x138455f877f09ce) (w 0xc7c3e2802d00a6 0x1b5c0bc817b014a 0xb454b4d0588fe 0x1b5c0bd8d031a0f)) (q (w 0x340c68288249a07 0x1a9a681c6d719fa 0x20bc38085a31386 0x10a40c889490a66) (w 0x33843e2877f1046 0xb403080531326 0x5ec41880470056 0x1b5c3188309063e))) (q (q (w 0x1b5c67e8d03104e 0x2aaa353c6d7024a 0x12c46374d03875a 0x16a410b85a1108e) (w 0x173442485771896 0x1c1450b8a990b9e 0x31be14384290a66 0x2982682c2150489)) (q (w 0x1bfc3fc88f90556 0x6443f885331292 0x321420e877b152e 0x1fb40238055005a) (w 0x85450882491976 0x200427d863101a6 0x1ffc3fd87f70aee 0x3cc23b80a28557)))) (q (q (q (w 0x7540fa82ab01f6 0xc6c6688d050392 0x1f043538341063a 0x9cc3fe40a39986) (w 0x12c44b185a10a86 0x312c3fc85a90fee 0x173c54c85cd0aee 0x10a42998705142e)) (q (w 0x1ffc40084fb0322 0x1fec3bd8cd1050e 0x93c12d825d04ae 0x1fcc3e0879f0146) (w 0x18c417487e30fd6 0x31bc62640a38d4e 0x96c12e82570f02 0x201441d8631049e))) (q (q (w 0xb45f942ab9086 0x20f4578878088ef 0x285c2e48b2b0852 0x15dc23b862f0eca) (w 0x85c1248c6b108e 0x1a9c428884f1096 0x11de1a08c6d0612 0x1e0402e80190109)) (q (w 0x105420e8429107a 0x2a443b389970a66 0xc2463684771092 0x61427d82ab0682) (w 0x330c425884f10a2 0x28c19787c70f4a 0x1a9a051c6a70c62 0x11de52e82ab80be))))) (q (q (q (q (w 0x28a155c2ab0145 0x2742051c2ab14ba 0x1e94197879f0236 0x27b2155c0a30d4e) (w 0xcbc626494986d2 0x8fc5e44a5d99a2 0x28c353831f0682 0x28a11fc2ab1986)) (q (w 0x9ec6428af1823e 0xd0412b825b14ba 0xaac3538cc3063e 0x2bc418142ab8146) (w 0x2c84051831f0556 0x2bca051c0a3047e 0x1084515423f8be2 0x2d44f242ab8766))) (q (q (w 0x2bc62d489de9457 0x2bce425832f0ff5 0x1fe2578caf10ff1 0x2b941824b218b56) (w 0x16ac424821713be 0x12ec21487750b52 0x213c42887810312 0xd04127825d15e6)) (q (w 0x11dc05186a70c62 0xa544eb4ae5865e 0x2b9618d8ae517e7 0xb9c637c21519b5) (w 0x2b9405186a701aa 0x277c01682489a0b 0x2a442d48849042e 0x14c438089c30c5e)))) (q (q (q (w 0x1f1c0c484bb09f6 0xc2418f8af3109e 0x1a9c3188d050682 0x214419784770146) (w 0x96c52e4d05865e 0x1a9c5728d0504ae 0x64c3ba4ae588ee 0x33424c4d058976)) (q (w 0x18745d08b449a13 0x1c0c50b89031772 0x12ec68289650e0a 0x2bcc40087ff05a2) (w 0x18c4127825d0ef6 0x1f8c3f380a30d4e 0x11dc57287f30fd6 0xc6c5f983409a17))) (q (q (w 0x85402a824897e7 0xd046378ccc9a1b 0x1afc27b862f0612 0x312c68282510372) (w 0x187c2fe85ff0b02 0x270c481861d1742 0x1dec4b287010e06 0xb4425d8bf31a1a)) (q (w 0x18c457987ff1002 0x1f8c3f380a30d4e 0x11dc57287f30fd6 0x2bc42e640a39a16) (w 0x70466644779532 0x1a9e11b82350376 0xc0418382331975 0x1c325f9c27d15e3)))))) (q (q (q (w 0x8940f5828f07ae 0x172c31586290b92 0x10c41a884328e1b 0x10ce20e85328863) (w 0x92a603cb01180e 0x7e40f98cdb0056 0x336e2bb85ca98df 0x1002685c01b01e9)) (q (w 0x14641d9891d0dba 0x2cf439285949a1f 0x344e1d987f09a23 0x137a68ac3b309a5) (w 0x16ac4a94d178246 0x346627687f092a7 0x150c1de840b1709 0x169c10c87e4877b))) (w 0x8dc0ac87c08817 0x16a42e089bb0472 0x1599002 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741134342),(11,257519941175107326044566396945),(26,95),(34,102815747023002),(81,102816552321087),(83,1094505017351143598),(86,11677712446),(107,103367400751576146292432918),(163,102816082567322),(172,322624241748936543296243643989020331434014),(175,111611168940174),(177,113812742340767),(186,4612095889978104741919),(195,86441553675596823252877329),(220,14905419600110310195234),(231,1324087979945549830),(232,1324114368224616454),(238,9039940540592490430638),(259,163831125213227),(260,163834346438699),(265,8966176069101918019757),(280,36390740160449585979688762501423775776),(287,133602609111123),(313,3936251688831021646868733900778557884997058589),(314,14352080331592878678034),(326,921139219441970303187357958226),(333,1094498968963571893),(341,279807093823638639888784769041),(354,100615380688935),(375,3468267142023601340442),(382,3468267141473241481242),(383,3468402267056396288026),(408,1801474489457229854),(422,12470512451469747757074),(423,14794739153262386675778),(440,12027664488512367419398),(441,103367400751576146292432966),(442,12027736550504451858438),(443,8412701704141543784598),(457,100067437584438),(460,127008761258150),(465,1040456873416532166),(474,1486237360290627659),(475,1486246156383649867),(476,1486246157188956235),(478,1094503917571137741),(480,8670987648569556943002),(496,128452353245149422426865676),(499,129207784546474),(510,100949253964441708053258310),(515,309521584070549423609587621913),(516,1040455772025569454),(517,1058470170803290142),(524,13577366650333038239821),(534,127008761233447),(536,14027440272),(537,12987016786332638371872),(538,121510062260368),(543,37783396492987540009615416),(547,12470404365078758055954),(548,2312442308819152052944432278290450),(549,12470512453668838203410),(552,101167352037427),(557,3468267142023601274906),(567,6826015962937036996744),(571,61148585315888538818075264329737175070),(583,8412692696942356586638),(640,2515266406971510306941989988876316),(644,14832844956),(645,12987016786332369551377),(657,968374536943952026),(667,309519165923766793322409361440),(670,194620672491619),(671,194621209362531),(672,194621209395299),(674,15705358563),(675,16242229475),(676,16242262243),(692,15637995687),(702,20106703344301110340738612848971055138),(703,13208413748962376736809),(707,13282196222757367775272),(708,133605830893746),(709,15638003880),(717,1044962122311327951),(718,1562800753918738464),(722,1058470169796755610),(732,2271899778577775247328590166507564),(733,2515288693821595292415957181939756),(734,1040456873416392902),(735,15906717868),(736,15906472108),(753,102816283861146),(769,13724918087124272185396),(770,511805285337479959051515661745160391819330),(771,12617996332616565317657),(773,16443654356),(774,16443654324),(775,16443408564),(793,28991799358),(794,1751936541212688390),(795,1860046026913366058),(796,1769950939722170374),(797,1787965338231652358),(798,14315123789751604543522),(799,1823994135250616326),(800,1842008533760098310),(801,15089887040847405711394),(802,37783396497491139636985912),(803,299615645461909780388376682513),(804,3514655),(805,3547451),(806,86441553801713007995387935),(809,3547409),(811,3547417),(813,3514653),(814,3547421),(815,3383583),(818,2744607),(819,826976288808761382545797021775),(820,3547423),(821,14499591230488700059682),(822,14647165183078376472610),(823,118209916428351),(824,1842006886103564318),(825,14499591248083033849922),(826,113811198918822),(829,3350823),(830,3186987),(833,3350827),(837,37782916783063830483959837),(838,932333094467453073),(839,1040432681274695830),(840,18136064257745605194104854),(841,3449143),(842,15772434587),(844,3547447),(847,3350841),(848,3383611),(849,1040450275608510671),(851,8744598960287524306974),(854,282281160255261575416230772770),(856,3187043),(857,3187015),(858,16443482301),(859,3219787),(860,13097638698481107927106),(861,14647165200672710262850),(862,3318099),(863,14942313105852063088706),(864,10551929453568162258970),(865,15052993570294320398402),(866,4169378540207890579470),(869,1090000867498418331),(870,3187019),(871,396364600662482975),(874,111225787617547597250273360),(875,100067236364351),(877,3481935),(878,3514703),(879,534854176828931903333271257224),(881,8377150211930636942867534420050007),(883,104575551798932479471476767),(885,284754622187009192525402734614),(887,3514711),(888,3394597274163891191830),(889,2842911),(890,13208904680355966763078),(892,3514715),(893,13318999609771288756258),(894,94905288935628472513347613),(899,133606502392039),(900,968376186144219199),(902,34714767393885933500583382057903757640672481845282),(905,1612380482799722594),(906,3121511),(907,87971601801366),(908,10738720918),(911,2434149150677748508063339809095720),(912,34155991750269554186125360),(913,37783212016548400826384464),(914,3416427),(915,309521584070553923360387235865),(916,3481963),(918,1058448728514674830),(919,2271899778577775247328590166507581),(920,37783101309054662612598832),(924,708130115142863265445177409553),(925,299616551824215101230518034457),(927,1026942225236975816),(928,3416435),(929,12215115830),(933,69521315265630145689002184),(936,827009236169668783868652159055),(937,133605831188693),(940,133605831123122),(941,8929206034605851328662),(943,13960339654),(944,95667176218705),(948,15839617250),(949,10551947470165694996502),(950,13208413754460270772294),(951,517249969341432039186687935647780430217282),(952,4103505916690493054526937070523963172245274690),(953,36574286156393677350109216),(954,34156139324219942154534929),(1141,1094495120471548102),(1142,1504246261309063238),(1143,1504264403250921542),(1144,196819561537603),(1145,196819561537571),(1146,125359158403281),(1147,113813011112078),(1148,3383655),(1149,126454038577241),(1150,8486186887577791701081),(1151,10201464921),(1152,37783211930969009836785693),(1153,3449209),(1154,1040451924875935951),(1155,36574286196931021798768688),(1156,119311240405144),(1157,1094503917638443206),(1158,1026940026482163865),(1159,12987052815129321799712),(1160,36574286102347181608861728),(1161,299615645461918801333137440793),(1162,36574286111354382004453408),(1163,13872496542763753201752),(1164,8486484160886587252763),(1165,2892063),(1166,28723363902),(1167,23287545918),(1168,19261014078),(1169,3468267126628559273998),(1170,27716730942),(1171,36574286196931022201487422),(1172,129204361674911),(1173,3468267139824309649430),(1174,1558314196654440474),(1175,118211393167510),(1176,423386748853665824),(1177,36573843430029008950460454),(1178,7895931630504640978999),(1179,126453501706321),(1180,711647913545703454),(1181,86871082934302),(1182,2028448957264014187371642338213922),(1183,4464634535077439062072),(1184,3481959),(1185,1914086473058533414),(1186,3088695),(1187,1058466873409683663),(1188,255042247670909146303851274254),(1189,1094495670428688586),(1190,1026940026280878283),(1191,8412692695292820635790),(1192,2535581007247460636867287574519822),(1193,37783101309060161110409278),(1194,1026937277300465809),(1195,584376615431939793531317059724),(1196,1589837196700614712),(1197,1035945575932575886),(1198,1094478076094898346),(1199,119857237327965),(1200,846813858651195502013163159567),(1201,1058439931279917086),(1202,12987016786332369494033),(1203,708130115585585138057680773134),(1204,14020088512500852293692),(1205,125908511481958),(1206,1630427866859126826),(1207,968374535870169230),(1208,14020088512500382261301),(1209,118211527385238),(1210,69519064159294926082064414),(1211,103916332564659),(1212,309521583996834513706021339174),(1213,309521583996834513706558095408),(1214,1062978716488294570),(1215,102266998014131),(1216,986391685037899935),(1217,8523422700980246069390),(1218,1044962122311065775),(1219,125356742115481),(1220,1715923141249400864),(1221,968361891486441614),(1222,37783211930969009836761105),(1223,932341340871843994),(1224,123615100291544634567647238),(1225,10671480956),(1226,3121523),(1227,3514721),(1228,232760535631260920716745457686),(1229,837769596852756510),(1230,3383643),(1231,2892123),(1232,3416379),(1233,86322065391674),(1234,3121499),(1235,232760535631337505000222089233),(1236,1040449725382910154),(1237,28186492990),(1238,11585361456711785209882),(1239,2810167),(1240,3449175),(1241,3383639),(1242,67962582286409492337425954336688824334),(1243,10588710352276196573206),(1244,10588710351726105116694),(1246,96768768712846),(1247,117659958714422),(1248,2892119),(1249,3416445),(1250,11548112178695171801122),(1251,125356406612143),(1252,12081045628),(1253,963869287847886934),(1254,14315123807345938333762),(1255,98967590600828),(1256,96218006151322),(1257,16309330098),(1258,93695994050526330485137446),(1259,12617998514),(1260,232759023588511171590498803726),(1261,96217939001494),(1262,102816082550934),(1263,1062978718233223343),(1264,932341340804694166),(1265,309519165923766793321067053073),(1266,3247018814125625311254),(1267,1585317652208418848),(1268,3383631),(1269,2892111),(1270,26599282932372098632523790),(1271,3416411),(1272,2842967),(1273,257522661479598424338324570134),(1274,102266259619903),(1275,120960977617103),(1276,1044962120432017583),(1277,1040432130981970062),(1278,8929260079443331440723),(1279,13208413754460270542886),(1280,788217356367347854),(1281,13651113095330338922551),(1282,8633787858466026315806),(1283,8929278060856559296542),(1284,6899906535768877908119),(1285,116560246309013),(1286,102815008735374),(1287,16309330130),(1288,113812004274351),(1289,284757342343890301735884415038),(1290,102816619602090),(1291,3481969),(1292,2028456387322359838346025126608914),(1293,14362722393),(1294,15906513068),(1295,14295900304),(1296,3383659),(1297,101717040799896),(1298,13872514559911175979064),(1299,3449203),(1300,792727553399988360),(1301,26599578125317124093378585),(1302,3383667),(1303,716158662750707862),(1304,968361341596418201),(1305,3039601),(1306,36574286102342783025283097),(1307,1855549573910167608),(1308,113812742193233),(1309,8929070911222122463386),(1310,309521584107542001946609549368),(1311,247613398103517356855681761286),(1312,247607957051759260403119570950),(1313,6862832853051513225232),(1314,1693419988129865753),(1315,86869271273502),(1316,36574286205938771480215602),(1317,119308287082633),(1318,13651153631026661179442),(1319,121510196510876),(1320,16443449524),(1321,7933036814229268979854),(1322,133048558034961),(1323,1058470171944542317),(1324,87421510336535),(1325,3121467),(1326,6715425585332479049791),(1327,1711436585663037469),(1328,15772434575),(1329,1589837195895308344),(1330,8929210537655118815386),(1331,13872496541113814548536),(1332,8412701700842472407194),(1333,8412701699742960402574),(1334,96216797241383),(1335,1058448728581857422),(1336,1657386792259026961),(1337,2028466290842674116885172300431366),(1338,13651108582383788974135),(1339,11476926623),(1340,3246987288378746650656),(1341,1094498968359354550),(1342,120407194779790),(1343,1035927981598662798),(1344,842269349196808334),(1345,96218677321870),(1346,94904919870141509616984090),(1347,29922832695026113986052102),(1348,562999987106463776),(1349,32342234076958386819817534),(1350,120410483581070),(1351,927808051544481870),(1352,14020088508102268911676),(1353,27808540869951695685419030),(1354,1035946125889749142),(1355,1094495120404332698),(1356,13577366650333239574576),(1357,3449191),(1358,1040449725315760270),(1359,13960339611),(1360,792729752423358606),(1361,1026942225639637192),(1362,936862535503962271),(1363,14020088496554242416693),(1364,120410617782426),(1365,247615514129579597174357114886),(1366,13872496542762007986201),(1367,129204361674894),(1368,1914089222441615402),(1369,932356186829086879),(1370,381132868086438622484051445136945460723729),(1371,26599319789814406535397398),(1372,779210707002671252),(1373,87971601793169),(1374,134156727500899),(1375,120410617757883),(1376,1094477526070542490),(1377,102815948423322),(1378,36573474310481806752948246),(1379,1040455773166624934),(1380,120410080493661),(1381,119311374598343),(1382,113812742299790),(1383,3023201),(1384,1094495120471548054),(1385,856692290065372727563801321501),(1386,1094498968963555482),(1387,1058466322915647686),(1388,96218677125262),(1389,1292584776276574240),(1390,232760535926408825896098283542),(1391,86441406115155582617075737),(1392,3394610785512663023642),(1393,133056142303399),(1394,842273196614344735),(1395,37783396492988639521259576),(1396,423388948413792288),(1397,1526756559844163590),(1398,6775131975356348764950071230414920),(1399,562999986703908926),(1400,842270998598623402),(1401,100066162245695),(1402,127007620407462),(1403,8486475169637500305608),(1404,14765744338),(1405,127558852591655),(1406,14631010397),(1407,693273019548548698589418889223),(1408,13356005721448725102666),(1409,109412682498185),(1410,12618523257621661278230),(1411,916142128071780891859564265587),(1412,856686849419560108616812060701),(1413,134702725243050),(1414,846817485871376203669716557846),(1415,86441664356061815668711446),(1416,1040449725517127830),(1417,3468267126628559306774),(1418,100949106390483070995275783),(1419,113810125045910),(1420,716156463458951310),(1421,227808473537925018619830550550),(1422,1099011914909311159),(1423,1657386792527913033),(1424,8633787863964255625246),(1425,986376289995956366),(1426,968387730009694353),(1427,6937128844260749150472459382349894),(1428,133604757151925),(1429,1657386792527921231),(1430,567652471836953652352421959925243681923154),(1431,1094503914618151066),(1432,12986931214640310984736),(1433,12987052815129656950809),(1434,129207784677578),(1435,1094503917571113162),(1436,1058470171944542412),(1437,28413114347620815381717014),(1438,27918057534),(1439,4612109405175033364509),(1440,37782916783059432370339869),(1441,309519165923748763527515709457),(1442,20771641895413477735266988153133924386),(1443,25569247294),(1444,4612208495364099768382),(1445,118761685827607),(1446,114363102478481),(1447,1855551773738893372),(1448,95668317446172),(1449,1661879945720954960),(1450,113813011087519),(1451,28454928446),(1452,34156139369259239916372048),(1453,1094500068944937170),(1454,93694961032856553415655455),(1455,8486331036855090659496),(1456,990912328102273183),(1457,480499473734255572127530975720889014091810),(1458,113812742193227),(1459,100617260703910),(1460,120960977617099),(1461,129206576603278),(1462,129206576603281),(1463,1589832797848731696),(1464,20771479616325677961960456857401491490),(1465,102266258841655),(1466,13577366650333239771216),(1467,252563344724350999822212415494),(1468,120960976511003),(1469,118761685434451),(1470,98967724851368),(1471,127558852821031),(1472,4169387549606772596798),(1473,972895731106177177),(1475,12322848430735546228806),(1476,118761685434439),(1477,14020088509751939129436),(1478,113652604392412726822567977),(1479,1058466873409667279),(1480,67963555842068352477073370509482319890),(1481,783714853969403932),(1482,118761684885575),(1483,8377170021389043361204896317169738),(1484,8929206035155875692742),(1485,1666456664482406450),(1486,12766097243746845032539),(1487,936862532685258894),(1488,13872496541112807530521),(1489,62871485144761566481203340),(1490,129207382007962),(1491,129207382007965),(1492,34156139369259239647862816),(1493,120960977158287),(1494,990912325216346257),(1495,940945655644502052921225642029),(1496,1630361895557636173),(1497,37783211930971210739318816),(1498,222108463186019),(1499,940924499442681312156334784555),(1500,1657391190909722672),(1501,1026924630433398941),(1502,3724368744495445259213762556098501381221564482),(1503,114852565094406983399596124),(1504,247614002861602096447494873094),(1505,1094495120404332701),(1506,16443408573),(1507,1089973926376063130),(1508,103366643761309),(1509,129205234262173),(1510,4612208487667383910460),(1511,6369280803736156874078513518837819),(1512,846785747288966696202599587919),(1513,129205167038618),(1514,13577366650333038248013),(1515,8929264583050610270409),(1516,118761684885527),(1517,104575551798932480008347677),(1518,120960977158219),(1519,111838699131638170830815314),(1520,1094477526137757862),(1521,12987070829527361126429),(1522,1026942225773822109),(1523,423388947876921376),(1524,34155991750267352478122001),(1525,8560329705972183711912),(1526,6774859662702258768415708425093199),(1527,8966176092744169619654),(1528,8929282601847367581903),(1529,8965959893570219778218),(1530,8929070911221921120426),(1531,3247018814125625303065),(1532,30225285546889652440727586),(1533,4280162592940142247998),(1534,127006881423459),(1535,28413151371729297731747866),(1536,87971601760283),(1537,309519165923820839817278324815),(1538,282281160255261593010564563010),(1539,2535581007247718958854258918244384),(1540,14020088509751536091181),(1541,13577366650333239771215),(1542,282282369181081207639739269186),(1543,53199119357155448965939336),(1544,9003105606939157643476),(1545,13097638680886774136866),(1546,282282369181081190045405478946),(1547,932332544577454225),(1548,932333094467485841),(1549,500184299868763656465291255862),(1550,13208765036330985783399),(1551,11252964273515818975266),(1552,262473514573395310948597170242),(1553,12987016786332637962257),(1554,1040449725382910150),(1555,127008023118031),(1556,708130115438011183268981104654),(1557,1589832798117167152),(1558,34156139324222143325405216),(1559,8412701696994047139994),(1560,6937391252185562137352696987500616),(1561,114363102478507),(1562,10671595662),(1563,122105197404643204859756578),(1564,1058470171206074446),(1565,122407096840658888262115334),(1566,1026942225639629000),(1567,1058448728716075162),(1568,100061531258905),(1569,819748601811025974),(1570,102816485294234),(1571,1094503917571096746),(1572,14020088505352482938909),(1573,20771641885508748347590385332159676450),(1574,819754099772031030),(1575,986391685037899933),(1576,3357703783264471457818),(1577,1058449279075868826),(1578,113813011087535),(1579,1035927981598785678),(1580,1058472368484507790),(1581,124807925784691),(1582,1044962122311000233),(1583,12214255646),(1584,1896081971361939544),(1585,28413151371729298268962848),(1586,1094478076094881962),(1587,851280396406726710),(1588,114852565094403134571905113),(1589,1040428282691272873),(1590,851283146125410358),(1591,12416573609),(1592,833265998165647414),(1593,96218677100583),(1594,8523422700980582056135),(1595,711654505246343185),(1596,64987400652649227045126286),(1597,8523413693780991590574),(1598,120407261962382),(1599,13651113095329265180727),(1600,1094498968963571890),(1601,8966135553749580988598),(1602,1089973926376104090),(1603,13825089553),(1604,128658095792295),(1605,129206173646957),(1606,1878064824006098994),(1607,1044962121573064870),(1608,584376614251204040031496110220),(1609,14020088509751939129404),(1610,133053592060083),(1611,126458401571015),(1612,703177750965524787600633831443),(1613,13651113095330943262770),(1614,100949106390486919353589774),(1615,106393072833226210363826208),(1616,13577312602188029493265),(1617,103366625961301253300871199),(1618,62871706577752443885592712),(1619,7600896314770914394139),(1620,837756402579406875),(1621,12987070829527897997341),(1622,12322933999678222057486),(1623,27506014208585616442236954),(1624,19949416044135957076787206),(1625,1089968428347703312),(1626,1089970077414260850),(1627,837768498281513018),(1628,981886985562701887),(1629,96768768688283),(1630,34760011924706101771370522),(1631,102266795712543),(1632,103366643802266),(1633,12416393279),(1634,103366643761311),(1635,102266796490815),(1636,846779546095444138),(1637,846779546095444141),(1638,465521978694990563564387024926),(1639,133055739748507),(1640,810742502202261534),(1641,38884503164324103881536376620697714718),(1642,264946674384336934502511386641),(1643,8523413693231168807078),(1644,102816753819818),(1645,13577348635934797389872),(1646,1860043827621675046),(1647,121510666354899),(1648,10469744731),(1649,95667981844513),(1650,837755302798901281),(1651,85772108242972),(1652,119856968712281),(1653,532377693172998648643257163935),(1654,102260554547225),(1655,1089950282781990928),(1656,36574175471425633317494801),(1657,8486285983814104367160),(1658,6863008549519725232191),(1659,837755298839748666),(1660,8929205985121787617370),(1661,3122240455364105195389350213347628507411390471),(1662,103366643679391),(1663,7600878270131204579382),(1664,8486321992267675230262),(1665,2028466291749516073564784185065478),(1666,36574175493943630917476369),(1667,1094495120403939471),(1668,7969961829223346978968),(1669,65289410570967669760229521),(1670,102816149790865),(1671,3948013103325701980174),(1672,3984978658963770294314),(1673,8043492043707663343646),(1674,104576031423286146071388186),(1675,990912328639144093),(1676,981871588574732318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456489,get4 s2456489 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456489 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8e61de83cb166d 0xde45ad83cd08a9 0xef62a187f506a6 0x1fa4353827d17d5) (w 0x1684668858b02b2 0xf9c1ad87590ea6 0x17020acc5430fea 0x182423e81590376)) (q (w 0xc41be844f0bce 0xd6c1e687f10a32 0xcc2d083e7077a 0x1fb42a187f50756) (w 0x5662a1840b0472 0x2cda11cc4af0e75 0x7dc019858b06a2 0x56448585430ae6))) (q (q (w 0x764353827e877b 0x183c2f487e50382 0x15cc0fb858b06a6 0x17040e081591216) (w 0x150c1de85a107ce 0xef602e840e82b3 0x102e1cd80250101 0x11f629d894316ad)) (q (w 0x1e9a304ccc301ed 0x162a39dc867095e 0x1d0c6634943873e 0x1ef24ddc32b05d2) (w 0x1eb259bc4a90956 0x2cdc4508b858976 0x10a42ce8bda97d7 0x167631887df09de)))) (q (q (q (w 0x18aa68dc7330b91 0x25042b14d1d932a 0x1c542b14d1f8e8a 0x348625587b68e2b) (w 0xafa691c02b0489 0x12ec3ff42838506 0x17c5004d258f3e 0x34945f580cb0a46)) (q (w 0x20d2291c9bb065a 0x148e29187a30976 0x674500c0c50e31 0x17c0be4d27903a) (w 0x349c3a180c5033a 0x2f8a693c32b0a46 0x68c3bd87c10852 0xd025f1c181034e))) (q (q (w 0x282c66889c7064e 0x2f8c30484710532 0x15dc2b2871b132e 0x7240e981d90fee) (w 0xb0424e82c306ba 0x12a43f780c90932 0x1fd440087ff0ff6 0x330c693899b13ea)) (q (w 0x1284318832d0a46 0xc94668452385d2 0x18c529471b864e 0x25f610c897c9337) (w 0x1ff2529cd230495 0x7dc1254d2382b2 0x4944b74d2783fa 0x134c4cf89e69a53))))) (q (q (q (q (w 0x2acc20883ab082a 0x2792695c51700ca 0x7540e34d2d86d2 0x2bf2697c5550a8a) (w 0x1c7a698c4e709be 0x1c7e2a7834306be 0x127407d839b0039 0x2d14167861e9a67)) (q (w 0x18b431784250b86 0x107441e4d358a5a 0x9846264d379096 0x27407e4d3984be) (w 0x2b965728cbe9a77 0x2e12638c2e118e1 0x146c3734b858952 0x328e28f8ca28dcf))) (q (q (w 0x331a06bc51701ad 0x15543654cbf80be 0x2c2628c8b088d97 0x1ce2333c5190ccd) (w 0x146456947398a42 0x146e28d896695a7 0x30a24b3c51917a1 0x144c5d44bd18a3e)) (q (w 0x2a1e0d88a869753 0x11225adca0f16b5 0x12ac5fb4449868e 0x30861a28c2097ef) (w 0x191a509c5191425 0x6b465846478326 0x32c60c88cd49853 0x1d2a38fc3690e3d)))) (q (q (q (w 0x144c601474b86a2 0x2dc62a88b709807 0x2d12625c54f1895 0x109c00b4b458aa2) (w 0x15f62a7857c802f 0x26d266ac03519e5 0x144430349b58a3e 0x146e196851a8c0f)) (q (w 0x2f421b9c51706e5 0x144c6564bd1865e 0x10ce2898432995b 0x2a2a5c0c5131701) (w 0x12e400b4a8b8a32 0x301e2898c06802f 0x1b8a5f1c19d17c5 0x194402845178a2e))) (q (q (w 0x6143f046e38c76 0x1d6430785e899e7 0x34fe2208c509a7b 0x18c4025836b0805) (w 0x27940238a589a83 0x139c26f4d4393da 0x13e4114893c9a8b 0x25c09b813509ea)) (q (w 0x42c65e4107820e 0x14ec2b141358a46 0x32f61e38a6a826f 0x1e6a345c6310d15) (w 0x1f326a3c891083e 0x1a2a6a4c779083e 0x71a6a5c5230622 0x92a6a6c2df05b6)))))) (q (q (q (q (q (w 0x15026a7c0470392 0x259c2b38d518e22 0x27a44d988f91722 0x18c429686f10dfe) (w 0x15542ac87689aa7 0xb7c16d8b7c8ed3 0x22441b488d496fb 0x240631889009aab)) (q (w 0x17b26abc9c31521 0x350a6acc4370a72 0xcc4ad4d4386d2 0x4d627781349ab7) (w 0x14d464f8c870f29 0xbc65d4c9f8c62 0x27ce31889f29abb 0x357e2b783990b15))) (q (q (w 0x35862ba835d13f1 0x223c45089490f31 0x32c6a1889c9293 0x6044dd852302e2) (w 0x1a6c16b4d43883e 0x83c11d4d638cd6 0x16ac38d803f0ff2 0x1dec0c788010f82)) (q (w 0x17242d489650a6a 0x285c2918631083a 0x15dc3ab89970eaa 0x7643fb87fb0ffe) (w 0xb6c6688cc30f3e 0xcb44dd8a5303a6 0x16ac10787f89acb 0x1dec02e88010492)))) (q (q (q (w 0x1fec291863112ca 0x1d5450b85c9065a 0x330c3cf8757132e 0x1fb40e982db19a2) (w 0x1fec2bb861f1aca 0x26ec52981d90fee 0x359e19687ff0a46 0x174124822f0105)) (q (w 0x359c20a89650ef6 0x1e7c6688d650fda 0x74c3188cc305b6 0x148c30f8757132e) (w 0x1fdc3fd87ff0aee 0xcb44dd8a5303b2 0x15041c286b8845f 0x10fc2968a910bfa))) (q (q (w 0x13ec31785b30c8a 0xc2438d88010f82 0x158c2b2822f0682 0x1d5c47c89c3132e) (w 0x18c430f874d0e9e 0x1fac0e981c90a46 0x1fec3ff85770fe6 0x26ec52981d90fee)) (q (w 0xcc207422f865a 0x1fb43bd805d15b2 0x10fe20a841d0852 0x15040f582911825) (w 0x270c2b185cf0c5a 0x16ac2da88f9142e 0x1bfc382870104e6 0x13ec21f852d16b2))))) (q (q (q (q (w 0xc2438d88010f82 0x15dc11782c70682 0x1fcc3fd87ff0fee 0xcb431887eb0fc6) (w 0x7640e981c90a46 0x3052117c9bb14a6 0x240c48b8b630522 0x15dc474443f8e06)) (q (w 0x4640bd464591aa 0x2a825b1c05f0d73 0x8be1178aa180be 0x2a94609c0330491) (w 0x10a43c38d6580ca 0x1054117819f083a 0x1e546b28c869acf 0x8bc0cf84151ace))) (q (q (w 0x22741b48d529acb 0x32bc21b83ab19d6 0x32c40858c5109de 0x21dc40a81c90a46) (w 0x32c64dd81d9119e 0x354e0938d4302fd 0xeac2218ceb1139 0x31446578cb1086e)) (q (w 0x222c6a988ad0216 0x233c0c085230862 0x32c63ca89bb03b2 0x104c47b896f0701) (w 0x354e1248033005e 0x7643ed805f1962 0x67c0cc89bb14a6 0x354a658cd65045e)))) (q (q (q (w 0x26ec52981d900ca 0xc442f9898c9aa7 0x234446a85230c62 0xf7c0834d678f22) (w 0x227c2fa863f0d86 0x49c4b743df8aa6 0x1274235805f08b2 0x35a60ec80cb152a)) (q (w 0x21fc1b08b1507bd 0x1a6c12a82d71ad2 0x6e4321866b0d0e 0xd7411381eb0522) (w 0x23cc2e785c90c3e 0x285c48189ff11e2 0x154c32e89e911f2 0x1c2c37f87050e06))) (q (q (w 0x148c31885350ee6 0x15dc4dd81c90656 0x35a66ae896e87bf 0x294c0ec889900be) (w 0x16744584d6b9376 0x25bc0938d6d886e 0x1e6402f80cb152a 0x7646b583df1142)) (q (w 0x6640c089bb14a6 0x32c46b2822f033e 0x29f445843df9aa6 0x17c6968135014a) (w 0x148c469888f11ca 0x122209ac9bb03b2 0x6e42ea863f0156 0x7ac14887ab111a))))))) (q (q (q (q (q (q (w 0xda41b78553044e 0x172430f88f111e6 0x27fc48b85630b9e 0x23e44d986310aee) (w 0x240c3828a170dfe 0x18c429a8d670e06 0x26ec0ec81c90a46 0x6740c083df026a)) (q (w 0x354c6588d6514a6 0x224209ac22f033e 0xd941b481eb168a 0x23cc2e785c90c3e) (w 0x15dc4ff891711e2 0x26345a28d4a86df 0x148c31888d50622 0x5a1efc81110e6))) (q (q (w 0x2e841ef858106be 0xdbc3da88870f22 0x1c0c47c8a171206 0x18c429a86ff0e0a) (w 0x35940c081c90a46 0x8bc0ce819f1962 0x26ec5298d5303b2 0x163c5a088e886df)) (q (w 0x23e438785670a82 0x29e405586ff0c7e 0xda46968535000e 0x234c3de888f1292) (w 0x11fc1b7881910f6 0x7640e485230c62 0x6740c089bb14a6 0x354c6b2822f033e)))) (q (q (q (w 0x35b2055c1350ba6 0x1e640658a9508a6 0x26ea1b7c9bb1142 0x10021efc05f1ad2) (w 0x41c2a080690b1e 0x89c3218a870e22 0x27fc2b185cf06c2 0x27a447c8a17162a)) (q (w 0x1c1416a82d30cba 0x2ea4489870b0dfe 0x1eb443f87890a6a 0xf7c405886d112a) (w 0x6740e485230c62 0xdbc2bb85d31aca 0x6640cf8d53026a 0x294c0ec822f0302))) (q (q (w 0x32c40558d6b1376 0xd845a287e080d3 0xb5437f88f913fe 0x244c29a87731752) (w 0x1e743eb87cd0aee 0x1a43ef87cb0f86 0x6746b28cb11aa6 0x72429186310332)) (q (w 0x6044dd8a5303b2 0x2d144004069845e 0x173c30f836103d6 0x23e450b890313fe) (w 0x2ea437f87050e06 0x148c31885350ee6 0x1f8c3f581810392 0x7643fb87ff0aee))))) (q (q (q (q (w 0x8bc20e89bb14a6 0x1fb419680690ff6 0x1042055c32d00d2 0x10543bd810780ba) (w 0x265c29a850b026b 0x187c499875706ba 0x604291832d0c62 0xd7409a43618aee)) (q (w 0x265c4ff85350a16 0x18c43a6875711f2 0x337209ac523065a 0x16ac2da86ff087e) (w 0xc4427d8d4b0a62 0xdbe2bb85230c62 0x285c0d389390b9d 0x2e840f587050f3e))) (q (q (w 0x4d427d836f0a62 0x1fac0c085230c62 0x15dc19687f30fc6 0xd945a2413586c2) (w 0x188c21f43df8b92 0x173c2e482510b56 0x1c1447c8a170ac6 0x259416a87730dfe)) (q (w 0x68c3bd879f0852 0x18c409a87c1034a 0x1f8c3f581810a46 0x20042bb832d0fe6) (w 0x1fdc3ff822f0392 0x26ec3fd8a5303b2 0xd84055832d00d2 0x1fec3ff87f70156)))) (q (q (q (w 0x7240ec822f00d2 0x1a64dd832d14a6 0x208c3bf805b16d5 0x14b420a841d0852) (w 0xba44fa85230c62 0x2e3a055c0691062 0x17244138823082a 0x139c31084ed1656)) (q (w 0x4d603488310156 0x13b43e28bad104d 0x165a117c4e709f6 0x103c31783ab05da) (w 0x10a4030877f045e 0x302c2e48823082a 0x27d409a882f0b56 0x4d6034883105d2))) (q (q (w 0x18a42e4822f0ec1 0x474062817886c3 0x1f144138cd50332 0x2ac27d84ed045e) (w 0x4d41b085ab105e 0x28844e18a17132e 0x1d343a787550eae 0x148c2ae85770c3e)) (q (w 0x20c417489f51376 0x2c8a09ac069106a 0x209c0cc811d1756 0x139c27d84ed0f8a) (w 0xaec0cc834086c3 0xc442b785e90f8a 0x20cc31785430612 0x16042f885f3168a)))))) (q (q (q (q (q (w 0x187c30e85750b06 0x1c0438189c31206 0x200c41885230156 0x4d441688351042) (w 0x1a417489f506c2 0x2e8435647619376 0x1c0c51089030b2a 0x16c04149338dfe)) (q (w 0x105420e803f1046 0x24cc4b2852d0efe 0xd046618b7d0f46 0x25c418482ed061e) (w 0x148c3188bbf1522 0x20d441488031376 0x27d40cc88310b56 0x305a176c2e900d2))) (q (q (w 0x10a4411877f153e 0x265c2968415083a 0x148c31882ed0ece 0xba44fa83611062) (w 0x280467142ed80d2 0xbb43e28d4b0302 0x27d43b0882f0b56 0x1a409a883105d2)) (q (w 0x1ac09e41359376 0x4d441b406b81be 0x19dc0e7413580d2 0x19ac00b813d86ce) (w 0x24042da8b4506de 0xc446a582d505a6 0x67c3e287a30efe 0x18c40c08199033a)))) (q (q (q (w 0x20a4401832b0a46 0x27d409a88371042 0x20c441a857705d2 0x4f42b141cf80d2) (w 0x2d1421f866b0dea 0x20a4401832b0a46 0x16d441a85771042 0x18b414886ff11f2)) (q (w 0x20bc05587011386 0xd0418488310b56 0xb1c1b0882d039e 0x1a417489f5106e) (w 0x2ee4606413d826a 0x4f40f381eb0ac6 0x270c4b4862d0bfa 0x1c1438088f9142e))) (q (q (w 0x16ac41780ab0dfe 0xd8441088290b66 0x15dc17489f5106e 0xd041848831106a) (w 0xb1c034882d039e 0x16c5cf40ab826a 0x107421488230efe 0x2ac5ac813d882a)) (q (w 0x18c44168577039e 0xd8441a88310a46 0x1a417489f5106e 0x16c0cf8b9e8157) (w 0x107421488230efe 0xd7400b41cf882a 0x1a6c5f7825505ae 0x19ac41983830d0e))))) (q (q (q (q (w 0x7ac14885f3168a 0x16d441785cf0c32 0x20ac1958b590b56 0x20d441088291006) (w 0x1c0c4818705142e 0x20c405581cf0a5a 0x4d4318883706c2 0x148c03482e913ea)) (q (w 0xc445a88340802f 0x5c309862d0612 0x73c29687011386 0x4d4163883706c2) (w 0x1a44fa8831106a 0x5e29182e90c62 0x14f42ee87071065 0xbac147863d0d62))) (q (q (w 0x2a642da862d105e 0x16a42ae88291006 0x1a600b824f0b9a 0x20da036c04b00d9) (w 0x1bfc516861300d2 0x1c1450b87011386 0x160c29186310a5a 0x18745a2883680d3)) (q (w 0x200c2c1858100d2 0x173438189031042 0x18c42968705142e 0x1a600b824f0a46) (w 0x20d2055c6fb0b0d 0x8bc41b406980d2 0x27941ae8570826b 0x31441287a30326)))) (q (q (q (w 0x7c416180a50e12 0x73c2918b7d04c6 0x26ec00b82e913ea 0xd844e4422f8efe) (w 0x1a409a822f0382 0xba44fa8017039e 0x173a034c8310aea 0x27d400b824f039e)) (q (w 0x73c5a9806905d2 0x18c441b883106c2 0x1a617489f50a46 0x93c29186310e41) (w 0x27d441b8361002e 0x20b441a857705d2 0x20c409e883100d2 0x5c17489f5067e))) (q (q (w 0x1940af8aa480d3 0x97419f877b0f0e 0x4f62778bfe826b 0x1a400b832d0269) (w 0x4d620a8429083a 0xdec0198c7312e9 0x5c09a824f065a 0x1a2117c35d00d2)) (q (w 0x2740ad426380c6 0x139c3e0879f0e36 0x1bc40c081910326 0x9c11787ef13ca) (w 0x98c208840f06ba 0x1dec09a8523014a 0x96c12b8cd104ba 0x8be034832d002e)))))))) (q (q (q (q (q (q (q (w 0xb0c0e481d912e9 0x334416d8135049e 0x5c034825b04ae 0xd74175c9bb065a) (w 0x1a4031822f0822 0x14b42768800845f 0xbb619685230c62 0xd741b489f90fed)) (q (w 0x122c05282ea8657 0x285c2e785750656 0xbb437f87051366 0x26ec291832d0c62) (w 0x4d40348017049e 0x1fdc1b482ea86cf 0x95c66882db0d1e 0xcb400b806904b6))) (q (q (w 0x4840aa42eb9376 0x1e7c38d809d06df 0x6440c984e70f82 0x148c4f286f10302) (w 0x95c668825d0ef6 0xcb400b806904b6 0x291c2ee443f814a 0x99413c8a2d0ffa)) (q (w 0x173c15f85390e66 0x1fdc2ba81d90ae6 0x10fc1ae83690656 0x93c1b387f105d6) (w 0x95c66882db026a 0xcb400b806904b6 0x15dc3ff42eb9376 0x15d44fc87f70657)))) (q (q (q (w 0x25943828a170b9e 0x148c31880c90f3e 0x9743bd8135049e 0x26ec196801700d2) (w 0x243409083c086cf 0x1e7c3f887c10c12 0xbb450381810322 0x265c2b1853512ca)) (q (w 0x173c399873d11f2 0x72411e85470656 0xb0c3fb82790532 0x148c318868f0582) (w 0x1dec3fa8135049e 0x95c66882db04ba 0xcb400b806904b6 0x9e42a443c19376))) (q (q (w 0x7642b782bf155e 0x15d43ff85770fee 0x27b450b80470b9e 0xd744b281930e0a) (w 0xf0406483670f3e 0x148c31882eb0fde 0x9743bd8135049e 0x96c12b8cd105b6)) (q (w 0x26ec196801700d2 0x8be196822f0fda 0x158a175cabd0ac5 0x26cc47c84891ab2) (w 0xd9c2e787ef0e66 0x25d43fb835d0aee 0xafc05281c903b2 0x148c31882790582))))) (q (q (q (q (w 0x334416d8135049e 0x5c034825b04ae 0x10fe19687ff1376 0x12242b185d50c31) (w 0x1cdc4d988f91206 0xd9c2e787ef0e66 0x25d43fb835d0aee 0x148c31881c903b2)) (q (w 0x1a400b824f1376 0x29419687ff026a 0x32422b89f686cf 0xbb4273879f0fe2) (w 0x148c318852d12ca 0xcb44dd877b026a 0x9741178a1f0862 0x1522304c069002e))) (q (q (w 0x15dc3fb8d5f155e 0x18243828a170b9e 0x4d4127826306ce 0x974218825b0ffe) (w 0x1ff4034822f002e 0x251c3f84263865a 0x14b41768a0709ce 0x1cf447c89970ac6)) (q (w 0x115c2bb85cf0e66 0xb0c1e087f70392 0x148c31882630d1e 0x334416d8135049e) (w 0x1ffc4dd825b04ae 0x8bc50f8431065a 0x8be034801704ba 0x17c40ec89070fed)))) (q (q (q (w 0x8bc13c843f057e 0x4d412785230ffe 0x96c12b8cd105b6 0x26ec196801700d2) (w 0x98e6308736845f 0xbb62d083e70b81 0xd9e468857711c9 0xf06466857711b5)) (q (w 0x93c29182630b9d 0x71a131c135002e 0x95c16d83e7918e 0x335c2b941f983f2) (w 0x5c0fc89ba887f 0xcfc0bd41f980d2 0x1a402f812708af 0x236a304c017045e))) (q (q (w 0x2bf429b87751916 0x46401780310326 0x148c318817b11d2 0x17c3048135049e) (w 0x1a400b825d0f32 0x8bc4dd80c50f7a 0x223c0f7871e8a6f 0x285c6958ab50b9e)) (q (w 0x1c141ae83d50cae 0x42c2778caf0e16 0x10e44b289e50eea 0x6040cc859d0fbe) (w 0x22c43de88a10a6e 0x206443d88c50f32 0x18c405280c50196 0x4d412789bb0a46)))))) (q (q (q (q (q (w 0x1a400b825d045e 0x287c48443d58c12 0xeac67585378932 0x11040858caf1142) (w 0x6742ce87df086e 0xb0c09a81810332 0x1824458825d0f32 0x71c13c88e5045e)) (q (w 0x1a412d8257118e 0x26ec1ea82c1002e 0x1a402f817d03f2 0x5f20fcc3d5045e) (w 0xcec19f82c30482 0xf5603480171376 0x25943cb459d845e 0x14e42ea85ed0f76))) (q (q (w 0x97411780c50ac6 0xaf403480170392 0x1cf44cb88f91376 0x1ccc4d98489086e) (w 0x148c318859d014a 0x98e0fc82630be2 0x17563c889650f69 0x97411780c504c6)) (q (w 0x26ec034801703b2 0x18c42ce873d132e 0x2d1431742638a46 0x15dc2ea45ed8c5a) (w 0x18c439e899704c6 0x8bc06281f90a46 0x1a400b81d904ba 0x22a2131c9bb0b3a)))) (q (q (q (w 0x233421c85a3079a 0x21cc2d48a991896 0xa1c32285771022 0x26cc37f89648873) (w 0x22dc4e384390912 0x17342bb87910f6a 0x148c31882630b9e 0x2940fc8135049e)) (q (w 0x76412e822f018a 0x26ec0348017047a 0x265c4b242638b3a 0x22642bb85cf0e7a) (w 0x76413187890f5a 0x4d412785230c62 0x167406580c503f2 0x1a412e822f1376))) (q (q (w 0x17cc4514135802e 0xbc22b41f9913e 0x1a400b805f049a 0x357a09ac135045e) (w 0xb6c15f82790a92 0x22fc0ec8929038e 0x1662117c25704b6 0x8bc4dd42638766)) (q (w 0x8be09a8069002e 0x5f209ec6310279 0xc44ad80cb067e 0x5c0348065045e) (w 0x42c09e44399376 0x1f6c1d583c9115a 0x5ec0c0819912b6 0x148c032843912de))))) (q (q (q (q (w 0x1a411781351376 0x5fc6a1817a827b 0x8bc467825d0f2a 0x5c034813d1116) (w 0x5fe034805f026a 0x122c4d986ff193d 0x1ee444e818d06d2 0xf5405280c50196)) (q (w 0x222c0bf81190fb6 0x9743ca88cf027a 0x26ec2918631045e 0x1fec09a8069002e) (w 0x332200bc32d026a 0x12ec4884069842e 0x4f61d3801e826b 0x5fe18e831b038d))) (q (q (w 0x24f20c6c31b13ad 0x324160422f85aa 0xcb613e858885ab 0xe9e69e81d70a89) (w 0x137a1eac4410bb5 0x6943e0443991ea 0x12ec27d891088af 0x14ec38a862a8a47)) (q (w 0xc540dc459d8b56 0x18262aa8d4c8bab 0x231c46185f31195 0x71a34dc1c70cd7) (w 0x9dc0e346f58aaa 0x1e5c210888c8df7 0x238c2f988de8e13 0x1f7c27888b08e2b)))) (q (q (q (w 0x177451985ca8e43 0x2fe23b0c53b0aee 0x1aac18b49078442 0xcbc3e346ab8cda) (w 0x34943ba49118f82 0x2bcc0c086310ef6 0x331c05181a3034a 0x1e94682884e9273)) (q (w 0x68c49c832f0f02 0x16d418a8911034a 0x331c0518631044a 0xa1c140493995e6) (w 0x1abc1818453062e 0x210435f81231a2e 0x139c27684f7107e 0x14cc25584b90966))) (q (q (w 0x60400b863112ca 0x210c41d83090146 0x17ec05549498852 0x8c42ef8bbf0706) (w 0x213421b84e717ca 0x94c54b84e509c2 0x165c54c85c90756 0x85c13288490b56)) (q (w 0x48c18283030406 0x210c40280a30302 0x1aaa055c429108a 0x2a6431482530526) (w 0x2122118c0170b56 0x13b42fdc2311796 0xc2436b80ab1082 0x28842148843100a))))))) (q (q (q (q (q (q (w 0x1c1450b86ff145a 0x1e944a487011386 0x28c0d287810346 0x331c57989391222) (w 0xeac2cb88488d57 0xc142718203042e 0x13b431388410246 0x10dc2fd830909ce)) (q (w 0x20fc25580b10912 0x288450b89c30d56 0x1bfc38287011366 0x1e043d284291292) (w 0x18c43f388051086 0x24e41848af30dae 0x28c48881a3034a 0xeac26945fb998e))) (q (q (w 0x3fc09184770fe2 0x85c0348305049e 0x285c4e182310ff2 0x1bfc3828701133a) (w 0x60436b86310a66 0x1fcc3f189390612 0x17ec197877b0852 0x331c0518911034a)) (q (w 0x48c660423195e6 0xcbc11884ed0fe2 0x331c36b89110bf6 0xcbc42042318612) (w 0x13ec11844778fe2 0x1aae2f9884e8bf7 0x291c3fe4949909a 0x25264a4832f12eb)))) (q (q (q (w 0x1fb24c6c0310609 0x186a4ddc83d065e 0xebc42449f78aee 0x211c0dc890b0d7e) (w 0x15dc2c189490bfa 0x8c41898939109e 0xd7442188051076 0x15d438089c30c52)) (q (w 0xeac60d8b2b0712 0x1c1450b86d7195a 0x1bfc4f486310806 0x331c05181810866) (w 0x134579841d0bf6 0x952485c32f0f02 0x2cac2e681ed183e 0x1a44244949883a))) (q (q (w 0x19c12e89490b56 0xcbc40288431216 0xc4c49c83090dae 0x10cc3828a170462) (w 0x17ec66380a30302 0x9ec3fe490b95e6 0x99429c89c70bba 0x85c18085a100d2)) (q (w 0x16a42d586230ff2 0x1bfc51683090dae 0x331c05181810866 0x242c3fa8af30bf6) (w 0x301c1d786be9293 0x14fc3fc85fd0b02 0xcac03487ff148e 0x7b40dc86430e22))))) (q (q (q (q (w 0x2cac2e68629049e 0x1fac3f187f31292 0x1c0450b89c31216 0x1b5c20e84330e0a) (w 0x2bcc66380a30302 0x8c418989390612 0x2844663432b8bf6 0x242e19589bb0dae)) (q (w 0x1dec5f184291855 0x242c127825d0352 0x331c05186d70c62 0x8c6118812f15e6) (w 0x9743c084291859 0xcbc5088631049e 0x28c0c08af30462 0xcac4dd8cc70dae))) (q (q (w 0xcbc42442318bf6 0x26344ef432b8ff2 0x16a42d5832b042e 0x1b5c66383090462) (w 0xcd44be423195e6 0xcd636b8cc70146 0xcd42fdc33f1991 0x16a42d5832b042e)) (q (w 0x2bcc66380a30dae 0x331c19f80a2866b 0x24e619c80a29217 0x242c66386d71992) (w 0x252610f8c289217 0x1902500c4530bcd 0xef43c041018202 0xeac4dd84150852)))) (q (q (q (w 0x265c2cb84330a66 0x2a443ae87671442 0x2bcc05181810c62 0xcac10183350462) (w 0x1b5c663890b042e 0x28845ee85969467 0x2c45824a7d8eba 0x2ac1d5883f09c6)) (q (w 0x28845168a170b2e 0x1bfc38282511366 0x29f462085350eea 0x48c3c087a50852) (w 0x11dc18f81a50346 0x139c27d84ed1222 0x28c0c086311466 0xcac101833515e6))) (q (q (w 0x1b5c663890b042e 0x48c27040ab8fce 0x28c3188be29467 0x2ac1978af3198e) (w 0x10541de89ba94fb 0x1b5c31885330866 0x2bcc66380a30302 0x1dec2148532877b)) (q (w 0x28842cb83ab077a 0x6043188a910eba 0xcd41188af30146 0x242c10b832b0406) (w 0x2ac19786d7198e 0x1dec692850a877b 0x28c0c08631034a 0x2ac1978cc715e6)))))) (q (q (q (q (q (w 0x13ec1de49bb81aa 0x24421dec9bb1222 0x13b427d84771466 0x165c54883ab09ce) (w 0x1bfc3808a211386 0xcd41188af3077a 0x242c10b832b0406 0x355a19ac6d7198e)) (q (w 0x29f4488870109f6 0xcbc19a879f0346 0x242c10b832b0156 0x1b5c0518af30462) (w 0x18c461140ab998e 0xcae1e68abe8463 0xcd612f82610df5 0x2a621dec2730a61))) (q (q (w 0xb44fd490b959e 0x277c2d08bf30a8e 0x5c3f482170d4e 0x357c66987f69223) (w 0x25743fd82c70a92 0x334418e83010576 0x26ee00b87e905b6 0x1f92222c4450c69)) (q (w 0x177429c85a10d4e 0x349430e874d145a 0xc0413289bb148e 0x1ff43ff8cc3058e) (w 0xb6c668831d12ba 0x1f92353c0170fd2 0xb6c66886a70416 0x2cca353c0170fd2)))) (q (q (q (w 0xe5c55149bb8c62 0x35a519c499093e 0xb7c3534a7d895e 0x12ec21489148d4f) (w 0x1a9c19e80a2950f 0x2a1a353c0170fd2 0x2ac4004a878c62 0x2bc418d8cd0957b)) (q (w 0x1f940e980170fd2 0x1a9e3538abd057e 0x1fd4578c9c70489 0x5c3f48abd04ee) (w 0x16ac3b04af38d4e 0x2c562bb87fa960b 0x17743a289410ac6 0x1bec3fb8911140e))) (q (q (w 0x2bcc0e481d303b2 0x9943ff87f5148e 0x2af4353827d0ffa 0x1a9e3f280170fd2) (w 0x16762f985770b39 0xc02488cb150ffd 0x2bce00b87e90d4e 0x16ac5df84630e19)) (q (w 0x1d343ae89171002 0x29243a28a2d142e 0x1fac3fc8a070bba 0x1ff43ff87f30fc6) (w 0x1fa455e86a712ba 0x1fec5798265002e 0x8d42d0470d9222 0x32ec3f2491185da))))) (q (q (q (q (w 0x1a9c00b87e9060a 0x15742a3870d1222 0x1fa455e86a712ba 0xa44fd470d802e) (w 0x1fdc18287e5157a 0x5c3f486a70e1a 0x2bce0fe8d5e8e1b 0x25743fe8a470e19)) (q (w 0x5c3f48abd0d4e 0x33440e987e48d4f 0x10dc6a2470d8636 0x1a9c10a87e4962b) (w 0x25a2353c0170fd2 0x2d1c4b44b33932a 0x134411f862c9683 0x249437c875d047f))) (q (q (w 0x15dc2b14b47923a 0xc743864a07940e 0xc6c66882df057e 0x2d043ff470d863a) (w 0x9f43fe803509f6 0x1f0418486a70e1a 0x31aa386c801063e 0xda43f64b5184b6)) (q (w 0x1d343ae8d3496a7 0x1f8c3f589250dfe 0x17b25acc6a70fe6 0x2d6425b89250eba) (w 0x33440f187e30fd6 0x1f9c3fd831d0636 0xc7c3e084fb0ffe 0x1c3435383091002)))) (q (q (q (w 0x5643fc41e3806a 0x85c5a841598ffa 0x1c3613782b48bdb 0x2a5a5accd1d0bb9) (w 0x1e9a5bec02f0066 0x13925cfc0170146 0x1ecc0e34bab805a 0x2ee645d81c6975b)) (q (w 0xb7c5eec6f51a79 0x2fce44281c697df 0x2ffe0568017103d 0x22a2603c1030fa1) (w 0x4446034c178a76 0x306e0ef8a52980f 0x307e0e482030489 0x12ac06b89c10a5d))) (q (q (w 0x2bc3d6452f816a 0x29424c4c238182 0x1e9c25d8ae89857 0x63c3bb4c2d806a) (w 0x5c4ea4c418322 0x42c08887c093ab 0x1e94058883e98c3 0x12ec2964c239846)) (q (w 0x322e45b81c698e7 0xdda64fc3ab0b2d 0x5c5ab437788a6 0xbbe00b82ee9963) (w 0x30fc18083371975 0x16d43154cd3842e 0x17a438885f10c86 0xbda66ac5390a82))))))))) (q (q (q (q (q (q (q (q (w 0x6e266bc0170412 0xa462a981e70522 0x5540a880410a0d 0x31fe2208c7e99bb) (w 0x324601580211921 0x338e18082bb0489 0x84618e821112b9 0x33ae00b80a310a9)) (q (w 0x16a42c7859f1135 0x2ce22c7c3ab0a72 0x105420e887f0e96 0x17fc60a459f913a) (w 0x18bc113874b8be6 0x13cc35f4c158c5a 0x16de2db862e9a3b 0x2d0431685fd0891))) (q (q (w 0xd0412e88249a57 0x249c1638beb034e 0x34ac18486230c36 0x13b4577892d0126) (w 0x10a42c788930f12 0x172c21284230b3e 0x226c29c88950b9e 0x285c45188a10aee)) (q (w 0x270c48e86f916ae 0x15744d58903167a 0x2f522c7c89d006a 0x17cc60646238846) (w 0x187c30d84b1096e 0xc7c17b885697ab 0x68c5b883410512 0x249c1018beb096e)))) (q (q (q (w 0x17242d486210b42 0x13cc44987cf0b3e 0x202c60a84ed09f6 0x18cc325889b0a72) (w 0xb1c1278b3d1386 0x285c3118bd503d6 0xd44d5890316ae 0x228444e85771146)) (q (w 0x163c43688950aba 0x12c425b86be8b3f 0x8940dc874b124e 0x2f540f5859f051e) (w 0x285c481858f0c46 0x22544368b571356 0x228444e85771016 0x33222c7c8a3006a))) (q (q (w 0x16841768911046e 0x2c740fc459f842e 0x167c412474b8be2 0x163c00b8857181b) (w 0x20fa2c7c5391136 0x6e417081e50566 0xc2411282650682 0x69c35f8a910bd2)) (q (w 0x12c429285f10bfe 0x21b430f861b17d6 0x1094450880b112a 0x254c21487890846) (w 0x327a60ac24f006a 0x9242078c9f8406 0x93c4128d2b80ba 0x1ca443f87890b96))))) (q (q (q (q (w 0x105420e8429142e 0x16ac01a895316ae 0x22842bb858f1146 0x6740514d2d913a) (w 0x1d2e3a58beb0156 0x5c42b861b12f6 0x15dc2e587371206 0x227445185ab1142)) (q (w 0x34f410a8b0a92f7 0x28a69acb1d04fa 0x34d441f80ab126a 0x34d6451801710ae) (w 0x228430d874b0c3d 0x1d2e451801710ae 0x350e43f8d2b0f11 0x172459584150852))) (q (q (w 0x1d343aa8a21142e 0x34d44bd824f0e96 0x22742d588250aee 0x14ec44f8d2d1146) (w 0x163e29c88a10b1e 0x1d2e27b84f30d85 0xbdc10e820305d9 0xf342d3497b99ae)) (q (w 0x34f410d8b0a9a5b 0x2cc2585cb1d04fa 0x13dc68e4b31896e 0x34d60ec8a529a3b) (w 0x24926a2c58f1132 0x17cc6024d4b806a 0x172c1c683d708ce 0x16ac54c8a910c56)))) (q (q (q (w 0x17cc2ff86ac980b 0x26140ec8af28d5b 0x327c18249859a6a 0x742579c12309c2) (w 0x96c6a24c9f801a 0x226429c81d91abe 0x108c2e84d458b1e 0x62c3f74d5397aa)) (q (w 0x355e02e80650f12 0x349e2b78d271abd 0x354e6a985b317a9 0x190a634cc690a59) (w 0x99c44f8cd5061e 0x72415989d504ca 0x1c442ba85830ade 0x14e4405853d1aa6))) (q (q (w 0x1d7431986991132 0x22846a587330e9a 0x21b444a858f113a 0x34aa6a9c0351146) (w 0x21fc3c48d2b84ba 0x105420e8d598852 0x20fc6a985ab1532 0x1ccc65887291a8a)) (q (w 0x228c01a889d1a96 0x10942e84d53904a 0x18bc3158d1d0c26 0x190a2e8c30f0b6a) (w 0x349a6b2c2cf0596 0x2094693c1d914c2 0x1c442e88d65107e 0x21b444d853d0e1e)))))) (q (q (q (q (q (w 0x226429c880b112a 0x228444e88a30b1e 0x354c6a5875d0e66 0x359e68e8b488ba3) (w 0xc3c2c186130372 0x30144b885cb084a 0x354c2e885ab1532 0x21b46a587330eba)) (q (w 0xd42c7880b112a 0x1746450889d1146 0x215c29c8c0d1135 0x20922e8c5d1180b) (w 0x10a443f87891a56 0x1ca454c8415083a 0x16ac4928b570e66 0x174444e88a3006a))) (q (q (w 0x2f563118bd48ba3 0x347429686111691 0x2f542c085c50b8e 0x2254436853d0e1e) (w 0x227445180350b1e 0x1ccc37f85d11142 0x359a5eacd4b0e9a 0x1c3c2f485810be2)) (q (w 0x227c29f8265182a 0x294c0e489d50566 0x14e444a886d10ae 0x174412788a10b1e) (w 0x1a6444e85ab0eba 0xd44518bd50c66 0x352c3a68d45107e 0x30540fc861a981b)))) (q (q (q (w 0x3056450889d1146 0xacc0bf826513ad 0x351441f8c0d03aa 0x15d42b781c9112e) (w 0xd43198699182a 0x352c3a6875d17aa 0x163c44c85390ba2 0x33540fc4bd5904a)) (q (w 0x25ec315826504de 0xb2c6b282250b6a 0x215c319883f0c96 0x202c44a859f1a4e) (w 0x228c01a88990a72 0x352c3ae88a1113a 0x226c2e88bd503d6 0x163c29e87110d06))) (q (q (w 0x10546ac497b904a 0x22742d589531816 0xd44518b570e52 0x34741128c36981b) (w 0x16043098b490c56 0x30344124c1583d6 0x21b44bd85ab182a 0x228c01a880b112a)) (q (w 0x1d7439988a1113a 0x17462e88bd51a96 0x25ee2e880171809 0x1e225eac9851049) (w 0x6740cf87ad1a0a 0x215c31880ab0146 0x226429c8bd5002e 0x16ac45085d10b1e))))) (q (q (q (q (w 0x1ab24bdc8a312f6 0x1e24543825304a2 0x24d40ce819f0f5a 0x20fc05580a30302) (w 0x5c42b880b112a 0x14e44bd8bd51142 0x228c2e8858f1132 0xe40a8458f913a)) (q (w 0x19d610c86748ba3 0x10a4208805d0f11 0x7e4501497b882a 0x48c3e74a03913e) (w 0x301607f892c97ab 0x5ea61bc0470821 0xf742dd4cd580b2 0x341610c82488b77))) (q (q (w 0x1741be4d2794c2 0xe6612583990ae6 0x1d322b9c4ef17cd 0x1544de46378c6e) (w 0x35161848340937b 0x105420e8d2b10fd 0x32c450b87291532 0xd4693889b0b56)) (q (w 0x1ca42ca4d539146 0x16ac1018d109ab3 0x167c0bf889b1992 0xe640ea8d5310ae) (w 0x228c01a858f112e 0xd744bd887e8733 0x25042e7876d083a 0x2d5c2bb858f142e)))) (q (q (q (w 0x14ca4bdc8a1006a 0x349c44d4d1189da 0xe643c484290e62 0x25ec44c88a3006a) (w 0x2444398889a8733 0x357c3c4823d0852 0x22641cc825b04ba 0xe66451803512f6)) (q (w 0x1d045018d35107d 0x163c4508035167a 0x17b40bf8cc89aa7 0x150c6a94d67842e) (w 0x225c6b388570732 0x354e03182488733 0x107421487291a85 0x16ac3988b57082a))) (q (q (w 0x228c01a83991136 0x12c4279852c8733 0x265c2e785cd1896 0x21b45ab891d142e) (w 0x228445180351016 0xa1c12e87890852 0xe6412d82571396 0xe644bd88988733)) (q (w 0xe641278d268733 0x9141078d4c92f7 0x20fc13281d9057e 0x2cf43a08a030bba) (w 0x25ec2a1889f03f2 0x163c44b8d6710ae 0xe6412788a1006a 0x2f4320874a92f7))))))) (q (q (q (q (q (q (w 0x1946ab87ef17ce 0x280e405889510da 0x3c32086c906e9 0x234501887f0806) (w 0x11c41f82b3056e 0x91412481c903b2 0x171c60a85810406 0x1ca44e18c0d0b2a)) (q (w 0x2cf434c8a170db6 0x226c2d5863316ae 0x202c44a886d12f6 0x228445180350b1e) (w 0x3e2ae8399049e 0x294a1bacd610805 0x2d5c4a085630392 0xe6412780350b1e))) (q (q (w 0x228400788990aee 0xb845c2861c801f 0x32b21ccc2bf058e 0x13ec3e745c78756) (w 0x21b6184831f1522 0x13b427d8bd51125 0x3e007882492f7 0x2272501c1191575)) (q (w 0xce42fd400f801e 0x2f5613e8cd28bf7 0x17b4606c2570de9 0x28545ea85471ace) (w 0x85c2cf85fb0146 0x215c44b882517ab 0x2d0a60ac00f002e 0x6743c487cf170a)))) (q (q (q (w 0x28c0c0819f0332 0x2d0e00b88570156 0xcdc18e8d2f0489 0x9f450a895d1a7a) (w 0x18bc4bd830292bb 0x1654510875d10da 0x163c13e895d0406 0x2d0c2d5801710ae)) (q (w 0x22744508c151136 0x7241cc486d801e 0x1d8c132859d1206 0x26143158b591132) (w 0x21b444f854903f2 0x226c5a185ab0b1e 0x3c44e88a1182a 0x21b60c7868a8733))) (q (q (w 0x24ca1ccc3991049 0xc541898cf10be6 0x80c2d58965150e 0x1e243e787ad170a) (w 0x17ec44d889d1142 0x67c0cc819d126a 0x2ac0518bd50302 0x225c44a883f104a)) (q (w 0x5c42b86311016 0x1eb64518399001e 0x3c00b89d710ad 0x202e45183990612) (w 0x33243a282031ab1 0x227c0fc89c70bba 0x202c132827d04ee 0x2274450889b0b56))))) (q (q (q (q (w 0x215c2c7889717aa 0xe64184800f002e 0x3e41287ad1146 0x7e62d58d591961) (w 0x2f9a1ccc57d0ac5 0x1f3c27d858f883e 0x18bc2c884d28e8b 0x270c4f7823e8b23)) (q (w 0x1eb668e81b8847f 0x3442405ca171961 0x13ec5f348258852 0x18d241fc0350852) (w 0xe2c51f4897817a 0xf6c2348089000e 0x5a429885330c5a 0x1d7409d813902d6))) (q (q (w 0x1a8432d8649132e 0x40c27d82f90d4a 0x22628a80170622 0x5c08884ed1331) (w 0x1bcc58441398a2a 0x5c492413b8e72 0x11a62778bda87b7 0x2a1232dc4290b99)) (q (w 0x10d420746a1802e 0x248439c443591ee 0x15ce00b85728d4b 0x2dc05e82cf1481) (w 0x248608686349133 0x14b244bc0b7112d 0x17dc2ee4935896e 0x257638781b90a7a)))) (q (q (q (w 0x8fa3f7cc230fdd 0xb0211fc4ed0222 0x26b411f497b8b12 0x1b9a11fc0170222) (w 0x8d42d149ad8766 0x14ec0fc422b8456 0x29061d5840c942b 0x14ec59e87250b31)) (q (w 0xa5c14e82be950b 0xa760e98282852f 0x1f82543c0e900fd 0x22c2584c7dd0be6) (w 0x2f225a1c8e909da 0x107c4474bc9842a 0x2f5629885330952 0x45e31d8659022d))) (q (q (w 0x30561b4847d11b5 0x1b02669c4371945 0x2a0a4dbc0c1136e 0x13b43164d1180c6) (w 0x129c20d89e49a87 0x12a43cc4d4d86be 0x243a5eacbd50a62 0x243a6abc7df1a92)) (q (w 0x355c27d88e91a8e 0x10743ca490f97aa 0x21425eacc870f0e 0x2af60558abd065e) (w 0x238256ec10515b9 0x14cc29884290952 0x13ec1398230990f 0x358602689229aaf)))))) (q (q (q (q (q (w 0x14d4276841f1101 0x13b45e64d678a62 0x308c05a879e979b 0x12042684d6988fe) (w 0x2ba448e8b130df2 0x2b762778adc8903 0x234a6b5ca0f1185 0x20b260ac8e5182a)) (q (w 0x209c411883312ce 0x10cc5678b2a92cf 0x10745b784329adb 0x1e6c276878a96df) (w 0x346668c88009adf 0x35c63ed81051159 0x13d627c84f50d85 0xd1c4378a8b10e9))) (q (q (w 0x1206088848089f3 0x18626b9c26505dd 0x1cba6bac5530a9e 0x1cbe314862d07b2) (w 0x2f9c4f783d109a5 0x55a6bbc4eb167a 0x6403e4d79807e 0x35f654488509af7)) (q (w 0xb0a6bfc1111071 0x19540614d8183ea 0xb7413c82d48187 0xbbe13782ee85bb) (w 0x45631d86590229 0x106c49a46558126 0x24d61b485668cb3 0xc86191832119a1)))) (q (q (q (w 0xc8e44485ab1115 0x360e13784410bc1 0x205445e88771279 0x237427688aa927b) (w 0x361e20a80829b0b 0xb626c0cd8101f5 0x139c27149c5938a 0x9946b2892a89c7)) (q (w 0x305660a888e9b13 0x228a6c5c1850f91 0x219a3a2c7890e8a 0x363642f886313ee) (w 0x363e0c2818b0ef1 0x2002151c2a30bd1 0x146c4004cf399e6 0x1b7c16a4d9190d2))) (q (q (w 0x31dc3bd46df8192 0x28c5ff4c779b1e 0x2c3a6c7c6d7033a 0x62c3c74d93830a) (w 0x365e0c581389b2b 0x2eb26ccc4291261 0x62c0c4877704be 0x6240c2879c9b37)) (q (w 0x1e7c0c787c09b3b 0x22fc0e34d9d9b3a 0x1eac25d888e9b3f 0x22c408888669b43) (w 0x369645381c69b47 0x107c3cc84bb0eed 0x369e29885331b42 0x31043ce81930ef1))))) (q (q (q (q (w 0x1efc25d88e89883 0x33b667687a69b53 0x22426d5c4fb0fbd 0x351a6d6c7cd09f6) (w 0x36be29a853109da 0x36c647184fb0fb5 0x36ce6d384ed1b51 0x36ba6d5cdab11d1)) (q (w 0x107447f4daf9b66 0x36ce29885331b42 0x36d60c581930f3d 0x36d43bd81890eed) (w 0x36e619188909b6f 0x1f326ddc4ed1701 0x1f6a6dec7ab031e 0xa0a6dfc7b9031e))) (q (q (w 0x33c44434283852e 0x1eac44787871116 0x2244191862e852f 0x55c23d80a09b83) (w 0x2b6c3b54dc382a2 0x97c1a0476b89da 0xc9465a4adb834a 0x2c4c4d88b0c9b8b)) (q (w 0x2582586c0b11356 0x25864d589231362 0x240c5a485c30c31 0x10544b04dc79356) (w 0xc946d24dc99262 0x1dac4404dcb864e 0x139c586476b90aa 0x2c36255818915d2)))) (q (q (q (w 0x2c2a233c4670c09 0xc7410946058a86 0x2d7e19a8b5e9617 0x138427285e51669) (w 0x373e20e89309b9b 0x33b46d4813919d1 0x22cc6748d669ba3 0x359e6d38daf1ade)) (q (w 0x1daa6c8cd911165 0x2b6a3b5c8911b42 0x15ac24f4adb864e 0x4444594daf8586) (w 0x364c6734dd390d2 0x20943cc4dd599da 0x36a425d8ce911fe 0xe8c24e4dd781aa))) (q (q (w 0x2c441bd896b0bca 0xe9c5b34dd98aba 0xb6c5f743a7837a 0x2fbe1938bba96cf) (w 0x1f7a26ec12109b9 0x206446288e90112 0x237a6edc86710f6 0x36b26eec8e315ce)) (q (w 0x377e2988535083a 0x378658489170fad 0x13b46d58ba71161 0x2f5a5d3c8e909ce) (w 0xe8c2de8943120a 0x15741bd896b0b36 0x241613b818c8b7b 0x250e5e986f50b49)))))))) (q (q (q (q (q (q (w 0x169c571875b1b5d 0x86c4a1812b0062 0x1d6e16082c304ee 0x23824a1c5570ad9) (w 0x33bc48b4bd39bba 0x2f5e3cc89370f2a 0x36be18f81a50681 0x12726eeca1d0b45)) (q (w 0x249451b4de386f6 0x1e0a6f2c577146f 0x219c42f886319e2 0x2fcc6e78d9e9bcf) (w 0x33de67b88589bd3 0x346a5afc26116bd 0x249c5c089250c42 0x14b268dc41d0aee))) (q (q (w 0x371e48e89971b8e 0x1d34211842508cd 0x24944988ae9124e 0x151419644678aee) (w 0x124c56542138426 0x2eb41928d9c865b 0x68c5f783409597 0x22f404487da9bd7)) (q (w 0x238c4318877102a 0x37be0648d329bdb 0x126407b84711415 0xd02238c0c905aa) (w 0x6146ed4a0b849e 0x16ac66d4ddb8fbe 0x1e6c3c987951be3 0x22d404487d69be7)))) (q (q (q (w 0x217c46a881110e6 0x21c404487d49beb 0x32dc4e7854b101e 0x326a6fbc265038e) (w 0x37e646f88d70e2a 0x234446685f31925 0x2ba2649c8cf11aa 0x249437f8ddf1b62)) (q (w 0x37f62d58b489bf7 0x275a4d1c9a30605 0x37fe18f8341066a 0x63469e82110de9) (w 0x1f520c6c605074e 0x2ee46fe81c709f6 0x8464e7869b1b3e 0x21fa1d3cdf30f21))) (q (q (w 0x249437f890f0e8a 0x1d163ea81c68c0b 0x24c45eb84291b61 0x21fe492874d15d2) (w 0x22743e7883f1145 0x20fe43f84a90f12 0x243e18f81a30681 0x2382700c9371531)) (q (w 0x352232dc7990cb6 0x1f6a6a3cd4709f6 0x22b26a4c7790852 0x10445ea4e039522) (w 0x348444d4e05882a 0x1e6c6cc88e29a43 0x24c427d8d489b33 0x31f2703cd9915d2))))) (q (q (q (q (w 0x14c0af4c7d80a6 0x36fc5c08dbc82bf 0x379c3d34dbd95d2 0x30b661688669b7f) (w 0x114c0938a0f06ed 0x20c1d0801e941f 0x17cc291401f80fa 0x21a443288670f92)) (q (w 0x5c67280170f4e 0x4f6100813c99cb 0x26f2100c1ab0521 0xaa46b4425984b2) (w 0xbe600b82f88523 0xbda17dc01705f5 0x5c19842f7802e 0x19c600b86708663))) (q (q (w 0x271a37ec0170df9 0x147464e49bd916e 0xff628c83fc8a3b 0x364a234c50f08d1) (w 0x65c5014c9d8a2a 0x280e2898b30832f 0x102a412c50f1049 0x6b45fc4395872a)) (q (w 0x241e0d689068817 0x16e2291c18f0a45 0x6c435645b98aa2 0x147e28f89d88d5b) (w 0x26da2ddc5510b75 0x5c17e49b7865e 0x145628a899885fb 0x222297c5110a5d)))) (q (q (q (w 0x143c56e4089830a 0x116e00b845a9333 0x1baa288c511190d 0x6ec60d46eb8a1e) (w 0x148629086a493b3 0x8fa352c017179d 0x6744c5423f8a1e 0x2cc60cc8b2295bb)) (q (w 0x1c32318c6311b1d 0x144c32c470d802e 0x19661978b5c8a27 0x1ab228cc5191a29) (w 0x143c5e646ad8aa6 0x26660c289988a1f 0x29925aec41f0801 0x16ac52f4a65805a))) (q (q (w 0x367c4e7869b0e8a 0x37e44674bcd9772 0x10a45eb4bcf91c2 0x4a4532817a97af) (w 0x25bc015804494cb 0x1140b98d28808b 0x25be2bb8be8808b 0x2fa66f48017196d)) (q (w 0x2fe63c181930f4d 0x2cb260dc0cb0e31 0x176a596c9ef0e82 0x240c1b986190abe) (w 0x1d743b189b3145a 0x16b40dc455f8882 0x2d4e5a987f68ec7 0x145a643c0b1161d)))))) (q (q (q (q (w 0x1cec42b4517882a 0x216427887c88e77 0x28dc57386449a2b 0xc7418d83e69a53) (w 0xc7418d8cb49ad3 0x313e18f8c4e9b1f 0xbb26c9c3250681 0x11445ac4de7846e)) (q (w 0x17cc2d5853b0392 0x12a42af44518b3a 0x1a6c65a8da5179a 0x9dc12b89bd1396) (w 0x1444214890a8abf 0x23a447088db0f32 0x2c1445b459d9142 0x19ac46588c3117e))) (q (q (w 0x1bec45d82650df6 0x217c4b787829197 0x22b2485c01710c6 0x24c43a684ed17ae) (w 0x2c164928ae91b32 0x242c5e6c4a910ad 0x68c5c2490b802e 0x6045ea86051262)) (q (w 0x2e1610a83008c0b 0x18de2d5853b0c6d 0x34a651b8d2906cd 0x366646a83111925) (w 0x201c3c18d570f91 0x2194431885b10a6 0x1a2a6f4c01710d2 0x24046e34e098b56)))) (q (q (q (w 0x273c6cf84fb0952 0xc743a289cb0d36 0x382e184831f0636 0x218c3e484a91c11) (w 0x5c430885710d2 0x12a42f989009c13 0x215c43488650f92 0x215e18480171c16)) (q (w 0x240618e821705d9 0x2cfc4008c870f7d 0x24743a686491bc2 0x30544504c87924a) (w 0x18ac2788b08982b 0x2c263158cf90c5e 0x167267cc90b107d 0x33e663b8cf91b56))) (q (q (w 0x1fea5e9cd2917a5 0x15dc5384d29830e 0x6943eb4de19be6 0x382e4988b3f126e) (w 0x38364348b3f0f91 0x1fea707c50b0f05 0x1f6c4568199161a 0x22743dc8b3f1512)) (w 0x2352586c18111c6 0x219a705c1811c16 0x228a704c0171c12 0x8a38952)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979736741134342),(7,1753174),(11,516155),(15,53198934889711963091353740),(26,95),(34,968376736504094879),(52,1058449279075877039),(53,3167086949730206889318536343312767618132377617),(54,673463562802440916150167601159),(68,309515235402071392051897032733),(81,102816552321087),(83,1094505017351143598),(85,100066162352191),(86,11677712446),(97,118477903405421912725274630),(107,12618090910408166268950),(128,123615100178952994481725446),(131,936862535235526801),(138,163425615864568328805763137542),(139,222849156487367541195838472198),(154,36574286102333437243555865),(155,13208386729564038815782),(156,37782289530698984778358806),(157,17780290650635751476184418908645834769),(158,15637610633),(163,102816082567322),(172,1040418382992457758),(175,111611168940177),(177,113812742340767),(186,4612095889978104741919),(191,125357010673832),(195,86441553675596823252877329),(198,1094501715594895538),(203,10671595665),(220,14905419600110310195234),(231,95668182851665),(232,1324114368224616454),(238,9039940540592490430638),(241,103916399476766),(252,37783101309056862575353898),(256,1819518574713471015),(259,163831125213227),(260,163834346438699),(264,599233707816174086898689228862),(265,73450729890642175456633005),(277,129206173704365),(279,164713282643592123120496281013406914592793),(280,12987016785231180177425),(284,36574286111353832382849049),(287,1032536902406527517464153514015),(300,11745468561),(305,13355924648408021327914),(313,3936251688831021646868733900778557884997058589),(314,14352080331592878678034),(321,8929075414271926919334),(326,921139219441970303187357958226),(328,711652309847171095),(331,69520835371025860387258424),(333,1094498968963571893),(334,73146875104243433854066857),(337,1094498966950027442),(341,279807093823638639888784769041),(354,100615380688935),(362,968375087236792473),(366,1094492919233421465),(373,108207863961089854363459622),(374,129207784276138),(375,4243174508307478405146),(379,1414163272303001642),(380,1414163272303001626),(381,1414163272302936090),(382,423370803921633306),(383,3468402267056396288026),(400,6973711525362110013470),(401,1053955570891857998),(405,129207314825403),(406,119310837670039),(408,219906553856030),(410,8412557571359201697937),(422,12470512451469747757074),(423,14794739153262386675778),(432,95668182949981),(435,1089997561312190569),(439,8117553784115428565140),(440,12027664488512367419398),(441,12618090910408166268998),(442,6774896791232620848010111700557838),(443,8966144560948835467414),(457,100067437584438),(458,7416487430725586526350),(460,487304456093550977346198510397108112375842),(465,1040456873416532166),(467,111229809516679467396104208),(474,1486237360290627659),(475,1486246156383649867),(476,1486246157188956235),(478,11419330893280856308712226697502011262335289917469),(480,1053968764226060393),(490,13651113095330339184727),(493,27716730939),(495,33615931619901783123973475719641144025665392410658),(496,128452353245149422426865676),(499,98967590600824),(510,12322906976431257542726),(515,309521584070549423609587621913),(516,1040455772025569454),(517,3689610052110553276456),(524,13577366650333038239821),(534,127008761233447),(536,14027440272),(537,1585329197416046624),(538,995409330659524750),(540,8412701705241055862938),(543,1040455773099507878),(546,117572279118532840689778694),(547,12470404365078758055954),(548,282280555275775397087943393298),(549,12470512453668838203410),(552,3732416490909682300185993473220668),(555,725166411156275228),(557,423371354281426970),(563,168800160878696225129110026918248694923296),(564,1558295504352665629),(567,6826015962937036996744),(568,65289927187904618030137497),(571,981884784928833599),(574,34760565381074805980643366),(576,232760536037201896823593369631),(583,8412692696942356586638),(622,990912328639266973),(625,986403780672307293),(634,15052993575241854238749),(636,8634058061797673951294),(640,2515266406971510306941989988876316),(644,14832844956),(645,12987016786332369551377),(647,563013731203137596),(648,1585317652208025617),(649,1585333595462557769),(650,27808245609429035710103574),(651,1022601038604054682279067967569),(652,12765628834750780792858),(653,10551947470165694996494),(654,12322888959833724805134),(655,26296202859679909463449614),(656,2914864804417272758289),(657,37783396497475194570645529),(663,284754017687187878264692801561),(667,7933045822526021877904),(670,194620672491619),(671,194621209362531),(672,194621209395299),(674,15705358563),(675,16242229475),(676,16242262243),(687,22107821764914138091785518188824130038760970879097),(692,15637995687),(697,3468397757407911215133),(702,2454431560583041301546289728946210),(703,13208413748962376736809),(707,13282196222757367775272),(708,133605830893746),(709,15638003880),(711,3468402260457984098321),(712,63145347823023719496319548222385512474),(717,1044962122311327951),(718,70730056302503677621829664),(719,129207784399023),(722,1058470169796755610),(731,14020088496555383291949),(732,277331515939597768003812868140),(733,307042076882487431396084695084),(734,8929264587448589607080),(735,15906717868),(736,15906472108),(739,1504313883555913742),(744,6936696433977169445009),(746,1000293334364073782189368819741),(753,102816283861146),(758,1058472918575866025),(765,102816082641057),(769,13724918087124272185396),(770,64685132133099742146838590),(771,1540278906819895321),(772,124806986391724),(773,16443654356),(774,16443654324),(775,16443408564),(785,1657393389933232205),(792,100067236323391),(793,28991799358),(794,1751936541212688390),(795,113945870702673313840029738),(796,1769950939722170374),(797,1787965338231652358),(798,14315123789751604543522),(799,1823994135250616326),(800,1842008533760098310),(801,15089887040847405711394),(802,126452159619177),(803,36574175471424533738758161),(804,3514655),(805,3547451),(806,86441553801713007995387935),(809,3547409),(810,205517995937372218446829543430),(811,3547417),(812,11437373169657520209951),(813,1657403835763490864),(814,3547421),(815,3383583),(818,2744607),(819,100949254004974105169363023),(820,3547423),(821,16242221173),(822,14647165183078376472610),(823,118209916428351),(824,224854356181022),(825,14499591248083033849922),(826,129206509232294),(829,3350823),(830,3186987),(833,3350827),(837,37782916756028488824389661),(838,932333094467453073),(839,1040432681274695830),(840,18136064257745605194104854),(841,3449143),(842,15772434587),(844,3547447),(845,1089970077414260853),(847,3350841),(848,11585073225236054728730),(849,1040450275608510671),(850,777500098112323837167787278395),(851,10603716638),(853,819723859510845494),(854,37783396502000237560561704),(856,3187043),(857,3187015),(858,16443482301),(859,3219787),(860,87971601817742),(861,14647165200672710262850),(862,3318099),(863,14942313105852063088706),(864,10551929453568162258970),(865,15052993570294320398402),(866,4169378540207890579470),(869,133056746512539),(870,3187019),(871,396364600662482975),(874,111225787617547597250273360),(875,100067236364351),(877,3481935),(878,3514703),(879,534855084556336815274632355976),(881,23576488605835282576695302),(883,12765561280205473407007),(885,34760011924706101771370518),(887,3514711),(888,3394597274163891191830),(889,2842911),(890,124806650757288),(892,3514715),(893,8412557571359201657000),(894,11585118278274758623261),(899,133606502392039),(900,8929151952371149840465),(902,11437499272096421175318),(905,1612380482799722594),(906,133049028092016),(907,87971601801366),(908,10738720918),(909,851272699154243614),(911,297137346941367964621597106216),(912,981870489063325789),(913,37783212016548400826384464),(914,3416427),(915,309521584070553923360387235865),(916,3481963),(918,1058448728514674830),(919,517249969260297448407461202620828797698114),(920,37783101309054662612598832),(924,86441110967250403264249873),(925,963872585039945786),(927,1026942225236975816),(928,3416435),(929,12215115830),(930,810742502202245148),(933,15053106169082238533698),(936,827009236169668783868652159055),(937,133605831188693),(940,133605831123122),(941,4908925025725567396295265016414358),(943,13960339654),(944,2454458798891753094050231674617904),(945,1000289707918863523600560095266),(948,1925349),(949,4422075381112908574753671621107734),(950,13208413754460270772294),(951,517249969341432039186687935647780430217282),(952,4103505916690493054526937070523963172245274690),(953,36574286156393677350109216),(954,34156139324219942154534929),(982,2535548816574497813501294384840738),(1015,7896026205551489368087),(1029,24763940923),(1042,12987070839973459787793),(1055,4908912641185062899640219738816544),(1067,4908873019548462170780955182620704),(1078,37782916756028488824365081),(1087,599232498004784615255395778592),(1099,14351864157160289329175),(1100,20106601840632532152688240744504483863),(1105,117656066662489),(1125,40213893525849901751875847478066487344),(1141,1094495120471548102),(1142,1504246261309063238),(1143,1504264403250921542),(1144,196819561537603),(1145,196819561537571),(1146,125359158403281),(1147,113813011112078),(1148,3383655),(1149,126454038577241),(1150,8486186887577791701081),(1151,10201464921),(1152,1058470169931112623),(1153,3449209),(1154,12550856885),(1155,3689623566208507142184),(1156,119311240405144),(1157,4665484103397062159626245782241312),(1158,1026940026482163865),(1159,842274297200484505),(1160,129207784317098),(1161,299615645461918801333137440793),(1162,36574286111354382004453408),(1163,13872496542763753201752),(1164,8486484160886587252763),(1165,2892063),(1166,28723363902),(1167,23287545918),(1168,117570471193471488694116358),(1169,3468267126628559273998),(1170,27716730942),(1171,36574286196931022201487422),(1172,129204361674911),(1173,3468267139824309649430),(1174,1558314196654440474),(1175,118211393167510),(1176,423386748853665824),(1177,264157013802066686670622294039328351100254361189892121),(1178,13208332681419566997542),(1179,126453501706321),(1180,103916399673407),(1181,86871082934302),(1182,33853022344527157685223464),(1183,4464634535077439062072),(1184,3481959),(1185,127008962789574),(1186,3088695),(1187,1058466873409683663),(1188,2435231453448969011206),(1189,1094495670428688586),(1190,1026940026280878283),(1191,8412692695292820635790),(1192,2535581007247460636867287574519822),(1193,37783101309060161110409278),(1194,1026937277300465809),(1195,584376615431939793531317059724),(1196,1589837196700614712),(1197,1035945575932575886),(1198,549957784193497929607120731413282958934050),(1199,119857237327965),(1200,4219253733148815375362849581031446),(1201,1058439931279917086),(1202,12987016786332369494033),(1203,846824135369770964982606528599),(1204,14020088512500852293692),(1205,125908511481958),(1206,1630427866859126826),(1207,299615645461918805730647080977),(1208,14020088512500382261301),(1209,118211527385238),(1210,133051511119902),(1211,103916332564659),(1212,309521583996834513706021339174),(1213,1094498966547349654),(1214,129758144102575),(1215,102266998014131),(1216,986391685037899935),(1217,8523422700980246069390),(1218,127008761110703),(1219,125356742115481),(1220,1715923141249400864),(1221,968361891486441614),(1222,111613048217770),(1223,932341340871843994),(1224,123615100291544634567647238),(1225,10671480956),(1226,3121523),(1227,3514721),(1228,3357703772269288071190),(1229,968388282986971311),(1230,3383643),(1231,2892123),(1232,3416379),(1233,6936818042712181391418),(1234,3121499),(1235,232760535631337505000222089233),(1236,1040449725382910154),(1237,28186492990),(1238,104576031414278396255363103),(1239,2810167),(1240,3449175),(1241,3383639),(1242,8296213655892576266989453028089870),(1243,26296202859679909463449626),(1244,10588710351726105116694),(1245,12987052814028199165977),(1246,1035926882221416550),(1247,117659958714422),(1248,2892119),(1249,3416445),(1250,297135834677144667480610062360),(1251,125356406612143),(1252,12081045628),(1253,963869287847886934),(1254,14315123807345938333762),(1255,98967590600828),(1256,96218006151322),(1257,16309330098),(1258,11437499272096421175334),(1259,12617998514),(1260,1035927981665935533),(1261,96217939001494),(1262,102816082550934),(1263,1062978718233223343),(1264,932341340804694166),(1265,309519165923766793321067053073),(1266,3247018814125625311254),(1267,1585317652208418848),(1268,3383631),(1269,2892111),(1270,26599282932372098632523790),(1271,3416411),(1272,2842967),(1273,257522661258232982507863982102),(1274,102266259619903),(1275,13872496542763753201720),(1276,1044962120432017583),(1277,1040432130981970062),(1278,8929260079443331440723),(1279,13208413754460270542886),(1280,1099011914909573335),(1281,1585333594590093344),(1282,8633787858466026315806),(1283,7261701871814302299406950306463774),(1284,6899906535768877908119),(1285,103366442352689),(1286,102815008735374),(1287,1094495120403980438),(1288,113812004274351),(1289,34760417753075723381891134),(1290,309519770608105091763198713898),(1291,3481969),(1292,2028456387322359838346025126608914),(1293,14362722393),(1294,15906513068),(1295,14295900304),(1296,3383659),(1297,101717040799896),(1298,13872514559911175979064),(1299,3449203),(1300,792727553399988360),(1301,26599578125317124093378585),(1302,3383667),(1303,716158662750707862),(1304,968361341596418201),(1305,8412710711340798935190),(1306,36574286102342783025283097),(1307,4464580491881910616120),(1308,113812742193233),(1309,8929070911222122463386),(1310,309521584107542001946609549368),(1311,247613398103517356855681761286),(1312,936862535235256395),(1313,6862832853051513225232),(1314,1693419988129865753),(1315,86869271273502),(1316,36574286205938771480215602),(1317,119308287082633),(1318,13651153631026661179442),(1319,121510196510876),(1320,16443449524),(1321,11812593830),(1322,133048558034961),(1323,1058470171944542317),(1324,87421510336535),(1325,3121467),(1326,6715425585332479049791),(1327,1711436585663037469),(1328,15772434575),(1329,1589837195895308344),(1330,8929210537654111961247),(1331,13872496541113814548536),(1332,8412701700842472407194),(1333,8412701699742960402574),(1334,96216797241383),(1335,1058448728581857422),(1336,1657386792259026961),(1337,2028466290842674116885172300431366),(1338,13651108582383788974135),(1339,11476926623),(1340,3246987288378746650656),(1341,1094498968359354550),(1342,103367622207080622914215958),(1343,1035927981598662798),(1344,842269349196808334),(1345,96218677321870),(1346,34760565381074806249078826),(1347,537328847096122237376208683148),(1348,562999987106463776),(1349,3948017612972844769342),(1350,120410483581070),(1351,927808051544481870),(1352,14020088508102268911676),(1353,27808540869951695685419030),(1354,1035946125889749142),(1355,1094495120404332698),(1356,13577366650333239574576),(1357,3449191),(1358,1040449725315760270),(1359,13960339611),(1360,96768768606367),(1361,1026942225639637192),(1362,936862535503962271),(1363,14020088496554242416693),(1364,120410617782426),(1365,247615514129579597174357114886),(1366,13872496542762007986201),(1367,129204361674894),(1368,1914089222441615402),(1369,932356186829086879),(1370,381132868086438622484051445136945460723729),(1371,26599319789814406535397398),(1372,779210707002671252),(1373,87971601793169),(1374,12215107647),(1375,120410617757883),(1376,1094477526070542490),(1377,102815948423322),(1378,36573474310481806752948246),(1379,1040455773166624934),(1380,120410080493661),(1381,57128091413444193608278040),(1382,113812742299790),(1383,3023201),(1384,1094495120471548054),(1385,104576695564619044209549341),(1386,1094498968963555482),(1387,1058466322915647686),(1388,96218677125262),(1389,101166680875153),(1390,118208171548814),(1391,86441406115155582617075737),(1392,3394610785512663023642),(1393,133056142303399),(1394,100066296061983),(1395,37783396492988639521259576),(1396,423388948413792288),(1397,1526756559844163590),(1398,6775131975356348764950071230414920),(1399,562999986703908926),(1400,1026919682832416934),(1401,896335087443214807461178212459),(1402,127007620407462),(1403,8486475169637500305608),(1404,14765744338),(1405,127558852591655),(1406,14631010397),(1407,693273019548548698589418889223),(1408,13356005721448725102666),(1409,109412682498185),(1410,599232500292180880395380178976),(1411,916142128071780891859564265587),(1412,940907577912458740395236229180),(1413,1094503914618151085),(1414,64683471885583117642825790),(1415,86441664356061815668711446),(1416,1040449725517127830),(1417,3468267126628559306774),(1418,120406858768467),(1419,113810125045910),(1420,716156463458951310),(1421,227808473537925018619830550550),(1422,1099011914909311159),(1423,1657386792527913033),(1424,8633787863964255625246),(1425,986376289995956366),(1426,968387730009694353),(1427,6937128844260749150472459382349894),(1428,133604757151925),(1429,1657386792527921231),(1430,8458074324795659913752771180585042),(1431,1094503914618151066),(1432,120407194837134),(1433,13688047119174080364604),(1434,129207784677578),(1435,10201276503),(1436,1058470171944542412),(1437,28413114347620815381717014),(1438,27918057534),(1439,4612109405175033364509),(1440,37783396492988639789695036),(1441,14630715485),(1442,2535600817311215543840439949131810),(1443,4929066278123741773621262914387994),(1444,4612208495364099768382),(1445,118761685827607),(1446,114363102478481),(1447,1855551773738893372),(1448,127005338452137),(1449,8486430102296889712670),(1450,113813011087519),(1451,28454928446),(1452,37783212025555599678210098),(1453,133605831114962),(1454,12322848423038628798478),(1455,569521333742904006832557506705),(1456,990912328102273183),(1457,96218006151325),(1458,113812742193227),(1459,1094476426558980268),(1460,120960977617099),(1461,129206576603278),(1462,129206576603281),(1463,4169432585602442068000),(1464,2535581007851665260734022372622370),(1465,102266258841655),(1466,13577366650333239771216),(1467,252563344724350999822212415494),(1468,120960976511003),(1469,118761685434451),(1470,133605361377451),(1471,127558852821031),(1472,508957341333971006),(1473,972895731106177177),(1474,103366643826863),(1475,12322848430735546228806),(1476,118761685434439),(1477,14020088509751939129436),(1478,113652604392412726822567977),(1479,1058466873409667279),(1480,67963555842068352477073370509482319890),(1481,783714853969403932),(1482,118761684885575),(1483,8377170021389043361204896317169738),(1484,8929206035155875692742),(1485,1666456664482406450),(1486,12766097243746845032539),(1487,819743103312715800),(1488,13872496541112807530521),(1489,62871485144761566481203340),(1490,129207382007962),(1491,15771566173),(1492,4169450606598625550368),(1493,120410617364623),(1494,810742502202212376),(1495,940945655644502052921225642029),(1496,1630361895557636173),(1497,37783211930971210739318816),(1498,222108463186019),(1499,940924499442681312156334784555),(1500,1053941280395296874),(1501,1026924630433398941),(1502,3724368744495445259213762556098501381221564482),(1503,114852565094406983399596124),(1504,247614002861602096447494873094),(1505,1094495120404332701),(1506,16443408573),(1507,1089973926376063130),(1508,103366643802269),(1509,129205234262173),(1510,963872582959571002),(1511,13651680614313188261938),(1512,10551929453568162258958),(1513,73148498133946209327890488),(1514,13825605713),(1515,113647956303813904561799249),(1516,118761684885527),(1517,104575551798932480008347677),(1518,1094473677444317352),(1519,111838699131638170830815314),(1520,1094477526137757862),(1521,106391412666798571898257438),(1522,1026942225773822109),(1523,423388947876921376),(1524,510087517877791331551695011872),(1525,14362542169),(1526,6774859662702258768415708425093199),(1527,125357010518173),(1528,8929282601847367581903),(1529,927840490828922958),(1530,8929070911221921120426),(1531,391857152744218649),(1532,837753103238774817),(1533,4280162592940142247998),(1534,127006881423459),(1535,12483674206),(1536,87971601760283),(1537,37783101309060160976257103),(1538,1558330691610697802),(1539,981870484633411611),(1540,14020088509751536091181),(1541,13577366650333239771215),(1542,1022416083339305128),(1543,53199119357155448965939336),(1544,9003105606939157643476),(1545,111612242813070),(1546,4908922549543220562676113079779366),(1547,8486484121854260568154),(1548,932333094467485841),(1549,118209782218911),(1550,13208765036330985783399),(1551,96768767647783),(1552,32040223946947669793529928),(1553,963870386016215063),(1554,1040449725382910150),(1555,127008023118031),(1556,2435231450700189941766),(1557,118761685925911),(1558,6862873393145009618976),(1559,8412701696994047139994),(1560,6937391252185562137352696987500616),(1561,114363102478507),(1562,10671595662),(1563,114363102445583),(1564,1058470171206074446),(1565,122407096840658888262115334),(1566,1026942225639629000),(1567,1058448728716075162),(1568,85772108693537),(1569,819748601811025974),(1570,102816485294234),(1571,1094503917571096746),(1572,14020088505352482938909),(1573,2535600816102142132265419658395682),(1574,819754099772031030),(1575,120409073991837),(1576,3357703783264471457818),(1577,1058449279075868826),(1578,113813011087535),(1579,1035927981598785678),(1580,1058472368484507790),(1581,124807925784691),(1582,1044962122311000233),(1583,12214255646),(1584,711654509138894875),(1585,28413151371729298268962848),(1586,1094478076094881962),(1587,851280396406726710),(1588,7708187196958688130282974318657616),(1589,1040428282691272873),(1590,851283146125410358),(1591,12416573609),(1592,101716369547318),(1593,12987052815129657344025),(1594,8523422700980582056135),(1595,86871888756769),(1596,64987400652649227045126286),(1597,8523413693780991590574),(1598,120407261962385),(1599,111829918476942290041921591),(1600,1094498968963571890),(1601,8966135553749580988598),(1602,1089973926376104090),(1603,22107777065412116582668799870993266198661634154528),(1604,128658095792295),(1605,1035926881885814886),(1606,1878064824006098994),(1607,1044962121573064870),(1608,71335035919336430667890831),(1609,114856882141490211782967356),(1610,133053592060083),(1611,126458401571015),(1612,703177750965524787600633831443),(1613,13651113095330943262770),(1614,1288061931101593622),(1615,1324114368224616471),(1616,13577312602188029493265),(1617,12617969311018801094687),(1618,62871706577752443885592712),(1619,7600896314770914394139),(1620,837756402579406875),(1621,12987070829527897997341),(1622,1504264403250921486),(1623,27506014208585616442236954),(1624,28454928443),(1625,1089968428347703312),(1626,1089970077414260850),(1627,837768498281513018),(1628,981886985562701887),(1629,96768768688283),(1630,8670996655768945770638),(1631,837769597994262591),(1632,103366643802266),(1633,12416393279),(1634,103366643761311),(1635,102266796490815),(1636,846779546095444138),(1637,846779546095444141),(1638,465521978694990563564387024926),(1639,133055739748507),(1640,810742502202261534),(1641,12618523254323059023903),(1642,788217906391629969),(1643,94911671576630870917136428),(1644,102816753819818),(1645,13577348635934797389872),(1646,539805937133561809179447034001),(1647,121510666354899),(1648,10469744731),(1649,56826413437437686773571754),(1650,8929061886978221924408),(1651,85772108242972),(1652,119856968712281),(1653,927841589534507071),(1654,102264782659642),(1655,1089950282781990928),(1656,36574175471425633317494801),(1657,86871888592929),(1658,6863008549519725232191),(1659,981886983817895994),(1660,40213893525858062111744126277374427184),(1661,3122240455364105195389350213347628507411390471),(1662,103366643679391),(1663,7600878270131204579382),(1664,8486321992267675230262),(1665,2028466291749516073564784185065478),(1666,129204428857486),(1667,1094495120403939471),(1668,7969961829223346978968),(1669,65289410570967669760229521),(1670,102816149790865),(1671,3948013103325701980174),(1672,113811198918825),(1673,8043492043707663343646),(1674,8043618171438351753274),(1675,990912328639144093),(1676,119857371389982),(1677,309521583996816494360246476862),(1678,14942425704639981224002),(1679,1670892643272114214),(1680,1053959970750283865),(1681,1058472916629209118),(1682,86871619870750),(1683,129207784308911),(1684,708149459173592827609001148433),(1685,109415461452999943349174379),(1686,129207784661162),(1687,8634098642579275219111),(1688,115459191160925),(1689,534855083523247076908274466960),(1690,127005875372207),(1691,113261912137782),(1692,819754100107386934),(1693,65288783476248604570755208),(1694,133605830852786),(1695,34759975017706602023329818),(1696,100948516031621766676881415),(1697,1711436585662898236),(1698,101166882226237),(1699,927827294809727057),(1700,85771571306524),(1701,3383358),(1702,391856603189739542),(1703,96768767614991),(1704,224308023345251),(1705,113811266068650),(1706,1035941172315086919),(1707,170161290366662387679477983088646499311633),(1708,1914089222441812010),(1709,1035945575932321934),(1710,11812593819),(1711,127008760987814),(1712,28412671625748202878320657),(1713,247605237042488134778759692312),(1714,123617129618052973334986786),(1715,106393515834328600525127712),(1716,103916399558776),(1717,15369650290),(1718,4169450606598893985824),(1719,119856431865872),(1720,981870488190181403),(1721,806196014372839450),(1722,206716307021912),(1723,3468397755758845100058),(1724,66497856833787026402918545),(1725,53198971783200660266270860),(1726,6715024718779040317472),(1727,6863008500583537827867),(1728,65288783485260751829147798),(1729,111829881506892948957519927),(1730,128657491050589),(1731,6493974569610265067601),(1732,67960412135434593772032554043584036886),(1733,837755296490463263),(1734,13872987473606244515896),(1735,1089975026223218802),(1736,86446239720618523787264014),(1737,828761849050955933),(1738,125903745327135),(1739,37782289530698984711176209),(1740,940907578503087814926068572189),(1741,6641625096038660710431),(1742,86871888822305),(1743,98967590600816),(1744,113259898937422),(1745,981886981401468955),(1746,981883686357368922),(1747,106393072869272050215911456),(1748,10201563225),(1749,10469965917),(1750,113260167405646),(1751,842274297200484497),(1752,10469900381),(1753,12987435652983955357728),(1754,86871619411985),(1755,86871620321313),(1756,128656685768782),(1757,4612194975218966061118),(1758,62265435778903226459029566),(1759,69520097501262912005029944),(1760,14020579451587936239676),(1761,56826155070416369027842188),(1762,8929075406574271570034),(1763,309521584107541994799046000702),(1764,512535589267927181821313540118),(1765,981888633891168346),(1766,8966176086145354850458),(1767,4169387547407145222176),(1768,539798077787248942869794512918),(1769,981886981669904411),(1770,708157923277918347322682761238),(1771,106393515555073534099456025),(1772,8966158069548157657238),(1773,837755300651352095),(1774,1058460824954568874),(1775,106393072887269406295130144),(1776,111229809129357254522101808),(1777,1040450275608486038),(1778,36574175471425635465281592),(1779,1067482319471222954),(1780,73146874978121199850815551),(1781,8412544056711290527897),(1782,6862891418537829859359),(1783,534855083523314635301201322128),(1784,111225787635561995961163824),(1785,111229809129357253850562576),(1786,69520097519254217817325599),(1787,460568102880753210468709171231),(1788,111834567592393714858516530),(1789,7600761171593157656608),(1790,37783212016547850399481918),(1791,68915671629080377819373713),(1792,911193387461893028814661664816),(1793,114855996206814692429742140),(1794,108861315989585),(1795,5756032721026674049056),(1796,70730056491674651234631712),(1797,8486227409527802363966),(1798,56220806419618001649614880),(1799,871566008020691045454803583008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456489 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23e4389c713057d 0x241a708c73304ca 0x18ac30d81e7051e 0x270c48185630b2a) (w 0x1cd439b88f91442 0x14ec2f985cb0e66 0x20cc41785770b56 0x20a441a8837105a)) (q (w 0x445e047359062 0x241469e47378ac6 0x2c22482c27d0a8a 0x2b262d58a911592) (w 0x1c242f9853b16b1 0x1c262d585770b92 0x177c4548437157d 0x221c3eb85f315a6))) (q (q (w 0x28b450b870911a2 0x2b243ae8765133a 0x2ee46f88d9e8e13 0x2b2612d824f137a) (w 0x281e3fd8a070fed 0x322a564c2571591 0x367c34d861b0aee 0x2d2e1ae8b4a9613)) (q (w 0x32dc4e4880b1591 0x336a4e4c25704b6 0x15dc2d587611c22 0x218442f85f30a76) (w 0x5c434886510c6 0x2b2647d8e0a8ec3 0x2d6642f8d990fad 0x158c1c486c906e1)))) (q (q (q (w 0x11f46b080491322 0x233c3ca88630a76 0x2a6c46f887711ae 0x366658989231356) (w 0x173c19184151519 0x2a362bb8cdb1942 0x218c430845110bd 0x1f62228c01710ca)) (q (w 0x21845dc8b0f064e 0xe142fe8bc09943 0x254c31583d707f2 0x37c600585ab1522) (w 0x328458783250fb1 0x248c2a68df110c2 0x74c50385630aca 0xafc05280cb0392))) (q (q (w 0x11fc2bb8c950582 0x24943ae86330cd2 0xc2422889ab1536 0x117c0e48398940f) (w 0x9941358bfb057e 0x18ac2d785b10a76 0x235c5e788631682 0x237c40a88770e2a)) (q (w 0x1d0454d8c93140e 0x249459e89ab0eba 0x1c4a1ccc30908a2 0x5c4d58a9b192a) (w 0x235432288690a76 0x114647388e311ba 0x165466d81e50815 0x23e45108a170ac6))))) (q (q (q (q (w 0x29243a687550516 0x14ec51e821d1b1a 0x32dc2f985770b56 0x218c42d886110be) (w 0x87600b886910ca 0x2b4c2698b6510a9 0x21643e48d15020a 0x32c0c388008c8b)) (q (w 0xb0445987bf014a 0x9e414d82dd0f36 0x21a42a289c904ba 0x2940658d28830f) (w 0x1e5416088ad0f72 0x97413c829b05ba 0x1c4e43185451392 0x1d5625d84290eed))) (q (q (w 0x1cf414d89971bad 0x96c54c877507ce 0x23a42d5824f04ae 0x1cf647087990852) (w 0x15dc25d84290ee5 0x217c3d387830be6 0x6f414e4a3d90ca 0x2b1c0fb85bc853b)) (q (w 0x40c17c45bd8b36 0x96c69a4a498622 0x1dec2c787ec95a7 0x27a41ba458f8d4e) (w 0x2f543b586ff16de 0x44455b43759ace 0x23fc456801717aa 0xdd62c7837510c6)))) (q (q (q (w 0xa722c7c4a116f5 0x1a9c493429d85be 0x1dae3fd87ff0fee 0x242e00b890b10cd) (w 0x219c431896f10bd 0xc2410182f692df 0x2d967078862956f 0x1dec3bb80b112c1)) (q (w 0x142c20a8bd50f12 0x1e2648e89971262 0x25864e584a907cd 0x227647084a91139) (w 0x17825bdcbcd10cd 0x99421b81c91a3e 0xb8416a84990586 0x1e9c29d85770192))) (q (q (w 0x2f36432885f10c2 0x12743dd8c1d0f6d 0x15825fdc0cb033a 0x2c3c29d80a51712) (w 0x339c3cf87bb0f6e 0x7244ff4b898942 0xb8424e82c306ba 0x35845e04c1d8192)) (q (w 0x2f9c24e8bb1014a 0x1d543bb835d0022 0x14ec0d285610ac6 0x1eec3db87b11712) (w 0x15dc5fd8c1d0f3e 0x12ec0c084a108fe 0x247432484b70962 0x26ac54d8b3d0e4a)))))) (q (q (q (q (q (w 0xb142b34755802e 0x127421b835d0bc2 0x267c28c42c58932 0x1ec608584ef0866) (w 0x1c8c3b984fb1725 0x9cc4dd499f8302 0x1f143d184fb0976 0x10a43bf81a5034e)) (q (w 0x15dc2f985ab133e 0x20b44188833105e 0x2b441488031042 0x2e260c08837106a) (w 0x267c2d4821b0b41 0x107461c4b939062 0x15dc2f98b93082a 0x20d441688311066))) (q (q (w 0x2e2641b85471712 0x73c3e2827313cd 0x20a40c0819906c2 0x9ce41888211006) (w 0x15b43d1835d17ed 0x1dcc3e285750346 0x2b40c084291aae 0x17cc41088031052)) (q (w 0xef627d83bc93cf 0x177453e82651345 0x1bfc29c89b3145a 0x1e8c28589e70162) (w 0x1f140d281a30efe 0x17cc13987e5077a 0x200c41088311066 0x286c41a80ad1052)))) (q (q (q (w 0x6041748837001e 0x1f12139cb890672 0x270c3d18a5f0346 0x100c4f686d90976) (w 0x1342ba856d06ba 0x16f42d58823133e 0x2b40c08549105e 0x10a441a88330be6)) (q (w 0x75c3ad46d99062 0x2f2c0d441d78586 0x1dfc36c81d70192 0x75e3f2833d0672) (w 0x1f143d184bb0779 0x1140eb81a5034e 0x200c41088311066 0x9cc41a80ad1052))) (q (q (w 0x1160c088371712 0x1140ebc27d13ad 0x145c41340458672 0xd84532852d12ce) (w 0x142a139c9b31066 0x6141de45178316 0xa2c0f28906877b 0x18ac2ee85630b2a)) (q (w 0x1cd441785ab0a76 0x288447c85771052 0x1d3c4e1874d145a 0x20cc2f9882d122e) (w 0x209a145c831106a 0x139c2768823171e 0x1dcc2988415083a 0xb845af890e8db3))))) (q (q (q (q (w 0xa2c36c81890f46 0x145c3bf83bd0f8a 0x1d5c4cb82730fca 0x20b42bb89170e9a) (w 0x286c007804505d2 0x2084401882b1052 0x20cc2f980ad1062 0x2f7a139c837106a)) (q (w 0x1c042208a2d165a 0x14b441387110dfe 0xd840e78a650ce2 0x3c41b82a902ba) (w 0x157405688331062 0x1dd41638a0a839f 0xa2e0c58429122a 0xaec4d98a7d1345))) (q (q (w 0x1e8c6af874d0162 0xb1c17082df0c3a 0x16ac145877f1bfe 0x20ac1748549105e) (w 0xef43e2831f0be6 0x200c41088311066 0x2f2c41a80ad1052 0x1f941de87c5063e)) (q (w 0x20cc2f98273039e 0x20a440188211062 0x3c50d8835015a 0x34ca058c045106e) (w 0xb544878d81066a 0x1e8c06482e108e2 0x20ba0e7c4a10976 0x1dfc14585ab1796)))) (q (q (q (w 0x17cc418882b1bfe 0xc7c60d87e51066 0x13b4583882684e7 0x62409a8a2d09ce) (w 0xb8430e87a30e9a 0x1f1418f8273058e 0x20844018829077a 0x20dc41985f31062)) (q (w 0x73c0568c1b0fca 0x11405888351056 0x17041a880a6808b 0x86c59780310b46) (w 0x63402289051616 0xd02022c04504fa 0x1145ff40a784c2 0x291c254876a808b))) (q (q (w 0x17ea058c7ff0ffa 0x4944e84135842a 0x6360228135008a 0x73e37d88cb118d) (w 0x240410b89110681 0xa2e0958cc084e7 0x2bf45c2855f0b39 0xd04127825b0516)) (q (w 0x32ec504428b98ee 0xcdc19ac21514a6 0x4d4139818d0516 0x3432145c0450a8e) (w 0x114145836184ba 0x95c46583e68517 0xef2238c277049e 0x8442a5880f10e2))))))) (q (q (q (q (q (q (w 0x367c3a28961139e 0xc740bf8d69196a 0x74c13b84710682 0x2c414582c30582) (w 0x1142a3813504e6 0xc020c6c00f031a 0x73c145c2bf047a 0xd04127825704b6)) (q (w 0x151c139818d063e 0x2c220c6c045026a 0x2ee464589cf0c6e 0x82c65a83e71b3e) (w 0xccc0348ce30406 0xb1c16d833b05be 0x636022818d08e3 0x275c18d831d17b9))) (q (q (w 0x157e13e8be103a6 0x157c199821316cd 0x9cc0e7421384fa 0xcfc12b825b0516) (w 0xd041098547049e 0x273c1328708839f 0xb46b48d9f1772 0x92465d81d30582)) (q (w 0x8545088a53066a 0xc6c18e81e31a1a 0x73c1848337063e 0x151c09a82731836) (w 0x4d60228213031a 0x294a0c6c21308e1 0x63409a41cf83a6 0x9dc4e34135808a)))) (q (q (q (w 0x6360ec82bf1a6a 0xccc304820b19c5 0x26142aa818d0676 0x21fa09ac045026a) (w 0x3145f58c411216 0x1d84433418d99f2 0x145c1d34213802e 0x16ac32d42738952)) (q (w 0x2c213bc8e911b6 0x9dc139828b96c6 0x265c3a08a17179e 0x84c48e8b3d16ae) (w 0x97419f824f031a 0xcd60078135008a 0xe9e0c48db50eed 0xcd4238c2191221))) (q (q (w 0xcd61328547008a 0x285c5e7827304ed 0x2cf45ab89970e82 0xbb40588213123a) (w 0xb0c120823d02fa 0x97412b833f049e 0xcd42a38135008a 0x24c2058c00f04ca)) (q (w 0x1e541ae818b1c0a 0x1bbc25482730916 0x2d5c50b891d132e 0x9de13b88e084e7) (w 0x285c13b82730515 0xbb40c6821316ae 0xafc0528241047a 0x93c00780b10582))))) (q (q (q (q (w 0x11412e8257067e 0x1daa058c547026a 0x23320c6cd2512ea 0x9dc6f088d51c02) (w 0x1d0450b8bcf04e7 0xa2e1098b3d16ae 0x151c127826508e2 0x285c1398d98866b)) (q (w 0x84c1458b57035e 0xe9c0e4823d05da 0xb5415f80a5031a 0x11fc60d83350582) (w 0x93c09a85470162 0x11412e8257067e 0x95c4e483e68163 0x2a343c1421384b6))) (q (q (w 0x5c434886310be 0x1bb43778a17123a 0x9da139c4a90912 0x90413988671016) (w 0xafc052843708aa 0x9e44bd87590bde 0x93c09a800f0426 0x1514058804504ba)) (q (w 0x33b45fc896e84e7 0x378446642778f06 0x285c38981871532 0x93c48e8b570c92) (w 0x36d439e418784ba 0x61c46d87990f7a 0x9047028277002e 0xb042f782bf092a)))) (q (q (q (w 0x306c109827905ba 0x93c09a854504e6 0x2c4022825d067e 0x1e3c50b8a70830f) (w 0x367c0e385771962 0x9e465b89bd07ce 0x96c12e8257049e 0x62c06286a68427)) (q (w 0x5c485878304ee 0x31435c8c4084e7 0xa2e011815a818b 0x31463b833582aa) (w 0xa94498852d09ce 0x10dc1ae85eb1c0a 0x1bbc4cb84890916 0x9cc062c0a5123a))) (q (q (w 0xb0412e833f049e 0x8f417686f50482 0x4d40588213057e 0x11412d8257030e) (w 0x2dc2139c00f0952 0x129c32d85cf0af6 0x32c40628a170946 0x219c3cc80170852)) (q (w 0x21ec47488e111a6 0x1bd414382731032 0xafc120823d05da 0x4d400782130582) (w 0x97412b833f049e 0x61c058804504b6 0x10545b58bd4818b 0x23fc47e856284e7)))))) (q (q (q (q (q (w 0x26ac4988a9b11f6 0x5c5f38ba7054b 0x37745b5427784ee 0x36dc13b43a78796) (w 0x8f4176853904e6 0xb5415f81c90482 0x61c0628c1b0426 0xcfc12b825d0162)) (q (w 0x2c609a8045049e 0x2dec51e81a31bd1 0x5c433886910c6 0x2fc46fc40c58302) (w 0x24c45828e0b17ae 0x151c0c084a90c0a 0x26ac4818b3d0e82 0x2fac0d18daa830f))) (q (q (w 0x1e6428585110427 0x24744cb818711c2 0x61e00780c50302 0x1dcc2508d271799) (w 0x15dc21485f301aa 0x217c3c18865147a 0x151c433886910c6 0x240c5eb8930847b)) (q (w 0x68c3da42419356 0x90425d875516b2 0x1d040c38181179e 0x4d400b8b3d1386) (w 0x8f42a38d2704e7 0xd040c08265030e 0x9de09a80450162 0xaf446d853b0589)))) (q (q (q (w 0x9042508a531a4e 0x9dc47088d311ca 0x2cf44d587411536 0x604022823d002e) (w 0xd0413281870a8e 0x1f220c3c1350162 0x214c4038865077a 0x9de00b886910b6)) (q (w 0x2fac13b8c871c19 0x33b413b42c5801e 0x15c2084277802e 0x12842358dfb1212) (w 0x15941ae849d093e 0xaf413b89ab1536 0x15dc1628a530392 0x6346ed8df51bda))) (q (q (w 0x61c0d2819f034e 0xd040c0804504ca 0x1fea0c3c1350162 0x181412081991b92) (w 0x3142548181107e 0x84e1098be6858b 0x23843cc84290482 0x60400780c5058a)) (q (w 0x21a451e8862818b 0x1d5412042c590ce 0x60413981af1b32 0x5c09a80c508fe) (w 0x239450a88da84e7 0x80c13988e911c2 0x248c56480470492 0x63469382c5002e))))) (q (q (q (q (w 0x11406282d50196 0x4d405883410302 0x72416080a50a8e 0x218a062c187057e) (w 0x2bf2139c01704ee 0x37542988ddf14d6 0x32a43248997038a 0x846589891d0422)) (q (w 0x84400b827310cd 0x349c124802f0066 0x69c0c6825900aa 0x29406281a5033e) (w 0xa742a381870582 0xd040c08045026a 0x16a464840c58162 0x83450b82490b92))) (q (q (w 0x32dc2bb84290e0a 0x218c42f878316ca 0x1e24586418790ba 0x5c70381990346) (w 0x6362548181030e 0x5c21482131261 0x84647088670f32 0x6360c0800f031a)) (q (w 0xdfc227839b0dbd 0x127424c81a300c6 0x8342508ced0492 0xaf40c08cb7030e) (w 0x9e452981d3031a 0x4d40588341018a 0x304c2074187808a 0x84e20a8bd500c6)))) (q (q (q (w 0x361447f89791b51 0x2bf469381a31592 0x1264568835d0bca 0x24c45f384a1093a) (w 0x7240c380170302 0x294c0e9818d057a 0x84c09a834104f2 0x61e02280b1018a)) (q (w 0x22c4412891b0a35 0x11c02f83770ffe 0xf9c10682491976 0x23a447088670f32) (w 0xaf40c68187118e 0x4d413c8a5303a6 0x2c41a08181008a 0x285c1ef4187818a))) (q (q (w 0x10a438289f30ee6 0x1e0c5b282530aee 0x218c429880710be 0x12a400b890b10d2) (w 0x1dec28587fa831b 0x381c6e489970332 0x12a40c08605123a 0xd040c08135031a)) (q (w 0x72416080a50162 0x8440078187057e 0x2c41a08181026a 0x17c447c82ea831b) (w 0x15dc4b287730dfe 0x217c3c187a719da 0x3742108c01710c6 0xa9469285391902)))))))) (q (q (q (q (q (q (q (w 0x2a5a108c2111262 0x32040908545079a 0x219c3ff81391162 0x6a4109821111d2) (w 0x7240c682d50196 0x61c16082bf014a 0xd040c08045026a 0x3342065c0c50162)) (q (w 0x61e13c82591bee 0x61c16081a7019d 0x6940cf8a5303a6 0xd040c080c50196) (w 0x33e02281350162 0x1a9c434864510c1 0x1bfc4ce8925002e 0x17bc24a84131b66))) (q (q (w 0x2df4019854515fa 0x33c02a82490432 0x294c0e981870582 0x32c0d2819f034e) (w 0x2c41a08181018a 0x2fba058c135008a 0x31600b885710ba 0x16a42d5897d10c1)) (q (w 0x10a43828a170b92 0x217c3c18b650aee 0x32e00b886910c6 0x4d406582131261) (w 0x2c419b800f0952 0x73c0e340cf808a 0x2f9c6d58327064a 0x219c3cc80170852)))) (q (q (q (w 0x4d406788c711c2 0x33e02280b1066e 0x74c38d8d95038d 0xc9c1928a53030f) (w 0xce455080cf18ee 0x33e02280b1066e 0x33c11e80170481 0x11409a80b1066e)) (q (w 0x1ed46938a06831b 0x128425d8def0f7e 0x151c14e8339031a 0x4d40588337019e) (w 0x349c1cc418d808a 0x33c19b818d11c6 0x151c02281350162 0x2f9c5f78daa831b))) (q (q (w 0x231c47087990852 0xa7411e8017031a 0x2c419b8135008a 0x3604699418d819e) (w 0x32c2508ced0192 0xcdc09a8045002e 0x32e06780b10672 0x2df41248cbb1a0d)) (q (w 0x73e325823e8353 0x1ebc3cf81750f7d 0x24c425084bb1bde 0x84c19c8c1b0196) (w 0x6340d48a5303a6 0x1140588337019e 0x1c2c0e787008197 0x219c3cc87ff104a))))) (q (q (q (q (w 0x32c45888e911c2 0xc2409a818d0352 0x33c60d8045066e 0xb0a065c0b10672) (w 0xc9c19280c9030e 0x306c0658c771b6e 0x2c419c8045019e 0x24c40128d868197)) (q (w 0xe02067c0550492 0x1741248411072a 0xc9c1928be8830f 0x24c420a81871bf6) (w 0x3052062c4a9018a 0x15469382491ab6 0x31443380170a8e 0x4d414e82830392))) (q (q (w 0x32c02280b1066e 0x86470440c5801e 0x1540e38249064a 0x217419b830904b2) (w 0xcdc52981d3002e 0xcdc19c80ce830f 0x3412067c00f0952 0x61c067418d80aa)) (q (w 0x11409a80b10196 0x151413c82a2819f 0x231c12c818d038e 0x31452981d3019e) (w 0x32c02280b1066e 0x1141cc8450818b 0x32c062818d026a 0x33e02280b1066e)))) (q (q (q (w 0x92446d82031429 0x23944338055031a 0x33c47488e111a6 0x2c419b80cb026a) (w 0x5c0ba40cf808a 0x32dc4e78cd11b4a 0x7c04182dd082a 0x1540d48249004a)) (q (w 0x294c0e980cf04b2 0xce409a80c51836 0x32c02280b1066e 0x1f24603845a818b) (w 0x10bc1ab8deb14d2 0x9400d895b0106 0x80c514802f0066 0x96402a8acb0492))) (q (q (w 0x62419c83370612 0x256c3f640cf830a 0x20043fd80331a36 0x33c12486a70fee) (w 0x3c254833700aa 0x294c0e980cf0ffe 0xcdc19c81351542 0x31406580450162)) (q (w 0x7c64a82d4818b 0xce402a8249004a 0x33e19b8a5303a6 0x32dc6d2811108b5) (w 0x9400f82dd19a2 0x1540d482490406 0x294c0e980cf04b2 0xce406580c51836)))))) (q (q (q (q (q (w 0x1140588309066e 0x3241ba401f826a 0x13844fc8afd06fa 0x17041a883ef0b16) (w 0xb40a885a318ee 0x19d402380210052 0x4d455789290432 0xcfc1278ad3014a)) (q (w 0xa6419b825d04ae 0x15544e382790a92 0x261415f8d350d1e 0x7e00f804503b2) (w 0x862a38d270439 0x1d343dd85771449 0x12ec47d8da911fe 0x1140108bd3124a))) (q (q (w 0xcec16d82c7026a 0x8600f82df05c2 0x5c65b82591b7d 0xb6c1638135008a) (w 0x2c600f82df05c2 0x9641098db70549 0xaec2c48b670a72 0x1145298aa10392)) (q (w 0x7c170833d0676 0x370a010c0b10042 0x2f9c6d5803b0242 0x10a44b281931bae) (w 0x2384199833d0f32 0x1ef416f82db07ce 0x249437f801f05c2 0x96409a8867002e)))) (q (q (q (w 0xb7c16d83e7008a 0x1472010c021003e 0xcec69a40b1883a 0x7e00f80450042) (w 0x8604281450101 0x168c20782351439 0x8641e580630492 0x204c43a8b70818b)) (q (w 0x32e1478b708193 0x350a067c0591631 0x2d1209ac4ed1312 0x249c66d85cf084a) (w 0x1ccc2bb88f111e6 0x5164d58a9b124a 0x1baa0c3c41d07f9 0x6842e841cf89de))) (q (q (w 0x84610c8d2c83a7 0x3ca109c1a102a1 0x1fa10ec0f71496 0x128461542358036) (w 0x6bc0d885e0847b 0x9660198c328483 0x2984139c9110491 0xa44ad42778432)) (q (w 0x14ec13142838062 0xa8e3a98506853b 0x14b449683d10af9 0x1bfc4f785ff0bfa) (w 0x249459e893f146e 0x250c1d142a589da 0x1f3452488548577 0x10dc52642bd8fda))))) (q (q (q (q (w 0xa4614887ee857f 0x2cd2160c9450e19 0xb0e3a98b5b0e7e 0x1eaa064c5ab0191) (w 0x49c5d242c5895e 0xb6e63a88ea85ab 0x315a06dc09901b5 0x29840bd42dd842a)) (q (w 0x93c12480ac85bf 0x146445942e1806a 0x22aa175c8dd1122 0x27445ff43379c06) (w 0xd408884d0867b 0xdf6026879a86eb 0xcf601a81190679 0x165c28c82f31521))) (q (q (w 0x249439486f90eba 0x16ac00b8cb1123a 0x26b43fd437f806a 0x35cc5a34381915a) (w 0x29ea1cac035002e 0x2cf421b872512da 0xd441a985068733 0x5c1cc8aee8747)) (q (w 0x5e21ccc03505d2 0xef60ca80c70232 0x1c1c2a183ef0545 0x1a0c10482fc8547) (w 0xf7e22486c3012a 0xdd2228c91f06e9 0x2dc1c584b10892 0x5d45448d7713de)))) (q (q (q (w 0x44400b8b3d1676 0xecc1bf4471806a 0xc44085839486ff 0xba40cc833c895f) (w 0x9744bf8340867b 0x11c40c0818b0f0e 0x220c174847f107a 0x9e40ec8af088e3)) (q (w 0x7e45ff820308e2 0x179c2f585390a8a 0xcf43f68375086e 0x37045a483090be2) (w 0xc8c4458889111e 0x27bc17485d3110a 0xd400b8b3d1386 0x1ee40528ac483b3))) (q (q (w 0xe645c1849905ea 0x1464470884b086e 0x27bc1d9837f1516 0x9e601a8017167a) (w 0x1edc56e80c70ea1 0x235c46d841d18e6 0x265c36e801f04f2 0x9e601a8017123a)) (q (w 0xf7a19ec37f0701 0x8fc25883ad061e 0x144c08886e706ea 0x235c46d87f91702) (w 0x13e413c833d1172 0x192c4f7899703b2 0x11fc3198b3d123a 0x142401a80170ba6))))))) (q (q (q (q (q (q (w 0x18444a941d989ce 0xd420e8b811bfa 0x22b445888ab04f3 0x5c27381d91102) (w 0xdfe0e689fe83b3 0xeac0cc8a770b45 0x27bc57b8437099e 0xe0601a8017167a)) (q (w 0x12c4539836d06fd 0x1f8c3f38d1b0a26 0x1fec3f987f70fda 0x141c08983ef0702) (w 0x11b41ba84d1099e 0x139c00f8af7086e 0x2cf44f783a30a12 0x26ac54d891d132e))) (q (q (w 0xd400b81d90546 0x12e41b68a7286ff 0x11c3de84030966 0x44c5f6817b018e) (w 0x134426787ff01fe 0x206457b843706ea 0xd4469888f118a 0x10745c084330302)) (q (w 0x265c1bf888f11c2 0x2cf448e89ef0dba 0xa8c1d1801709ce 0x186a1bfc03503b2) (w 0x2d145b8862d051e 0x1ac42a0856303ca 0x144c2e784b1139a 0x106420e8d1b1656)))) (q (q (q (w 0x265c399874d1536 0x247449289ab1386 0x5c2e984e7167a 0x2034452886f0b1a) (w 0xa8c45485771102 0xdfc45888ad03b2 0xd745fe41d9806a 0x285c1fe85931816)) (q (w 0x1d743b289e91442 0xecc54885ab083a 0x2a444d2851883cb 0xe064d0823e86ff) (w 0x2e5a1cccb210ff5 0x64c3df43df806a 0x11c60cb879b077a 0x11c4400891f0dcd))) (q (q (w 0xecc1ef86ff0866 0x139c28482a311ba 0x224447188b3002e 0x5ea1efc03503b2) (w 0x27bc26880ff1326 0x5c2738199167a 0x11444004471806a 0xe8c57b843708e2)) (q (w 0x5c27383df0a12 0x76601a81d91166 0x1b0c2f588971b11 0x17f421b8425139a) (w 0x371c1ba852d0be2 0x222c4f78997061e 0x44459e891d072a 0x202444787ed107a))))) (q (q (q (q (w 0x141c1e7888310d6 0x11cc26283bd003e 0x76425085090746 0xf7e01a84e7002e) (w 0x2e044f7833d11ad 0xf7c01a8017167a 0xe8c23984c5077a 0x139c0ec84a10a12)) (q (w 0x22045c088ac867b 0x5c273833d07bf 0x5e219ec1d90942 0xd40638a95173a) (w 0x220420e88ac88a3 0x265c228852d08e3 0xd459e891d13de 0x93c0a2888a88a3))) (q (q (w 0xa9416382cf0682 0x5c1ca8309061e 0xd4088880910d6 0x223c3f68887107a) (w 0xa9444c816e828b 0x1b9c185830f07ee 0x233c4258111047e 0x238445e881510ee)) (q (w 0x26840a28b810ff6 0x14b43248b3d13de 0xd400b891d132e 0x7c0d1845107be) (w 0xd42508017098a 0x14241d1833d0546 0x51627381d908e6 0x238a11fc3b31601)))) (q (q (q (w 0x128400b84e71702 0x5160ec81451122 0x7663f6841d0ff5 0x77658e827d03b9) (w 0x2ffa09dc1050275 0x82c0e3427d806a 0x107c4d342a584f6 0x14640258654867b)) (q (w 0x27a44ce8401099e 0xecc20f85330dfe 0xd419e4395806a 0xc141528302867b) (w 0xf7e2588448854b 0x33f208dc11b1461 0x302a224c31f0332 0x265c399875d18d2))) (q (q (w 0x10742d5872b1442 0x107446b4451806a 0x222419185948967 0xecc25944b99122) (w 0x12ce01a84050806 0x81a262c0350159 0x14fc11087110d06 0x7942288b010b2e)) (q (w 0x218c43383b30b56 0x139c42a886110d2 0x2f22103c55d0ba6 0x81e10384f9863e) (w 0x1124056c6d70159 0xd418f81d70a23 0x14240a2820704fa 0x216427c882683af)))))) (q (q (q (q (q (w 0x75e284814503ae 0x302a103c18b0679 0x15dc26786f7142e 0x218c433885f0766) (w 0x139c42a886110d2 0xb94487433d806a 0x13e40ee80ac8abf 0x14240a2833d0892)) (q (w 0x15143a98b5b086e 0x11da056c03503ae 0x33a42f8811b163a 0x9e420e8c030e46) (w 0x22c445485ab0aee 0x22cc42c88ab115a 0x51427380ad1102 0x2b60eb85450a12))) (q (q (w 0x1e0c32383bd0f4d 0x95208dc863032e 0x15fc33985b50d0e 0x12dc20c85c90b9e) (w 0x62c3998a9b0962 0x5d449289ab1702 0x20e408d87e90156 0x1074434885310b6)) (q (w 0x7c01a88630aee 0xa8c161885f0a72 0x2b428484e70746 0x514433885510ba) (w 0xf944ef40ab806a 0x11cc57b411b87de 0x46c283817588da 0x2ac05683a30546)))) (q (q (q (w 0x2ac288850883af 0x75c022803503ae 0x46c41340ab806a 0xe8c15181750a0e) (w 0x2ac0a28859015a 0x2b601a82968157 0x1fe208dc03505fd 0x296c4b441459a26)) (q (w 0xd40b441d785f2 0x5b601a816c82d3 0x14d20eec0350909 0xd42984297806a) (w 0x5ae01a816a8547 0x134a0b7c03502dd 0xd426842c3806a 0xcf601a84ce85ff))) (q (q (w 0x14b220cc0350a65 0xd42454449806a 0x121601a848c88ef 0x1352244c0350911) (w 0xd4243448b806a 0x100601a8400890f 0xffa201c0350805 0xd420243ff806a)) (q (w 0x123601a8922880b 0x142a267c03515d1 0xd457344d1806a 0x135601a8b0e89a7) (w 0x24aa27cc0351225 0xd449f4509806a 0x144601a86328a17 0x2cf2296c0351355))))) (q (q (q (q (w 0xd448e4531806a 0x14d601a8b568a67 0x8e22b2c03515d9 0xd45c84239806a) (w 0xbf601a82fc8afb 0x2e1a2c4c0351625 0xd4593458b806a 0x174601a8bbc8b3b)) (q (w 0x1dd21edc03507b5 0xd461845e7806a 0x182601a89308c0b 0x254a319c03517b5) (w 0xd423e4637806a 0x191601a891488fb 0x2f9a32ac03519e1 0xd4493465b806a))) (q (q (w 0x19d601a8be28ce3 0x2d02341c0351691 0xd45a34687806a 0x1b6601a8cb08d1f) (w 0x16420fcc03503f1 0xd43984591806a 0x1b9e01a8c688dbf 0x2a122b9c0350ae5)) (q (w 0xd424046eb806a 0x1bb601a8d768903 0x369a22dc03508b5 0xd46d946f7806a) (w 0xbbe01a82ee8df7 0x3792233c03508cd 0xd46fe4709806a 0x1c8e01a8d1a8e27)))) (q (q (q (w 0x32aa395c03516b9 0xd46b34731806a 0x1cf601a8a368e6b 0x36f239fc035167d) (w 0xd400f474f806a 0x4d601a8134803f 0x373a3a8c0351765 0xd40224755806a)) (q (w 0x1d5e01a8b3a808b 0x318a28bc0350a2d 0x1be42994035806a 0x1d6e12484c48eb3) (w 0x1f9a3b0c6ef08ed 0x1212148cc230522 0x91c262476586d2 0x1dae026816c848f))) (q (q (w 0x100a3b9cb4b0805 0x13ac20c477586ba 0x10344464789882e 0x117c0498a3e8f1f) (w 0x1fbe4cb84488fcb 0x208e254880b8a66 0x60435c805f1065 0x215e12e8832907f)) (q (w 0xbc42b82491065 0x6443cb805302f6 0x20fe0c0883f0fba 0x32d242bcad90f2d) (w 0x27403e8adb04c2 0x20ca43fc0e101c6 0x215e014802f10ae 0x223244cc2e31969))))))))) (q (q (q (q (q (q (q (q (w 0xb9444c48cb9b76 0x23c601c87dc9133 0xc9465a82611af5 0x23c443f8151064e) (w 0x23d407e487f8fba 0x15441948f182a6 0x2406324853291f7 0x23ec43f490582de)) (q (w 0x6143dd879710ae 0x20fc3fe81890316 0x208c44f483f8302 0x10541f4835b12e6) (w 0x11ec07688e5010e 0x55c0a88cc309ce 0x97c01f832715b6 0x232c45748579186))) (q (q (w 0xd6c53488df0856 0x12841ce894d11ce 0x219407d8087002e 0x32d4130855f0032) (w 0x2264461809f013a 0x646e2442b90ae 0x226421580f302a2 0x29c65a442b90ae)) (q (w 0x226404e8149014f 0x1d46c98cb490ff 0x10ac43f80f30032 0x1e5c3ee88571132) (w 0x5e43fe818b030a 0x3ca215c83f0302 0x50c09f834100ea 0x22345728b80827f)))) (q (q (q (w 0x139c61e840f008a 0x56c12e807100f2 0x128465a83250682 0x3cc07b80190036) (w 0x11644c88df1186 0x1140a0809d014d 0x1f2022c899027e 0x21a053c0ed0052)) (q (w 0x208a09fc0f511ea 0x20ca42bc8e5082a 0x223442b808300ba 0x126444f84a91702) (w 0x139c667813f01e2 0x237c47280a702b6 0xfc1938adb1986 0x1f74461804504be))) (q (q (w 0x6040c581850f2e 0x1ff2022c42b107e 0x60421580450e2e 0x14c0be4045907e) (w 0x6240c987fd0f2e 0x60441f80450f76 0x29e03b815a808b 0x14c21f5c3eb0b45)) (q (w 0x85c541442b9386 0x5e60ce81788e2f 0xe5e1ce839715ad 0x1d3421b89b30911) (w 0x215e1848a90907f 0x8545418a81038d 0xc4c0f6890690ff 0x10644f5872a9133))))) (q (q (q (q (w 0x110408d48c3883e 0x1bce379848a9197 0x131247dccd917e9 0x18c2624909849a) (w 0x8a411182fa9217 0x100433287389223 0x444379851a8ccb 0x244e62b84c48de7)) (q (w 0x14b248ac4410909 0x246e2ee8917944e 0x14c2257c4f1095d 0x6c42cc491d991a) (w 0xfec242491f835a 0x1482491c48b02de 0xf1c27245218306 0x249e5588534924b))) (q (q (w 0x81a494c4ed0545 0xc7c18242078766 0xc7412b8cc89257 0x1ca429a420b8416) (w 0x16ac6a58b4e9263 0x11c3ba8570927f 0x754635824d03fa 0x250e0ef82448eeb)) (q (w 0xa5a4a2c4290831 0x13bc1614953883a 0x259e36e853292cb 0x402493c3b3124d) (w 0x4060b5816d017a 0x135e23684d708a9 0x196a4b6ca630e61 0xecc245496f89da)))) (q (q (q (w 0x210441e88490882 0x5c051883892eb 0x23c22e8a3e92f3 0x1c37c86ed0c66) (w 0x1624299864902d6 0x196c267838b0206 0xed61e883b48717 0xf4625184a70d85)) (q (w 0x199a319c04d0cc9 0x13ec32d466592ce 0x259608589648ccf 0xda43b0c7610a65) (w 0x261600b860892f7 0x772341c5f30d05 0xc5431e49899556 0xecc31949938626))) (q (q (w 0x1e5446b888b17aa 0x267e37785328c67 0x218a498c9310b31 0x13124d1c8ad0222) (w 0x7c49c49a5987e 0x269e2f985dc9273 0x1e624d5c26f05f9 0x1c324d6c77705a2)) (q (w 0x21d24d7c477135e 0x27261a283490b26 0x11dc242845d0895 0xf2c10c85a693cf) (w 0x27b619786a693d7 0x342a4f9c6810411 0xe9455149f98342 0x33121d2c0f301ee)))))) (q (q (q (q (q (w 0x107427c4a078436 0x1ee03d80a689f3 0x1392053c1a7010d 0x1b7a504c4e1149e) (w 0x6243da4a0b883a 0x302c4004a118fee 0x28563fc87ed0ff6 0x26c42678b150911)) (q (w 0xda448a4a1b8a5a 0xfae1f183ea922b 0x10ba1e2c3c50b45 0xf2c2a443eb87d6) (w 0x1682217cac7153a 0x2b3c20c4a25842e 0x120627684809453 0x2412516c4210805))) (q (q (w 0xb72482c15d13da 0x28aa518c06506f6 0x1ebc518800f0956 0x21640518181033a) (w 0x2acc1ae82a9002e 0x29aa515caa5082a 0x28c600b885d024e 0x2d8409483e91411)) (q (w 0x1945988aa51462 0x33dc5bd86f09413 0xbc62b8a9d001e 0x263c0be80a50d72) (w 0x2acc1ae80650552 0x5c5048aa5082a 0x12ac05a84768d73 0x1bc429b800e8de3)))) (q (q (q (w 0xbfc21b87a71366 0x105420c86ff133a 0x28ac07f8171002e 0x6645048cf7033e) (w 0x1ae40ce8181154a 0x14de00b8ab306ba 0x14ec2b382ad19c9 0x29ec00b886110ca)) (q (w 0xdec2a2885f11f2 0x1bfc4d986f1001e 0x6645048cf70832 0x1e9c0c08aa5082a) (w 0xaa41ae86b9033a 0x86400b86a71566 0x14dc62b89e1092a 0x26cc378800f06f6))) (q (q (w 0x33dc3d384190dfe 0x1ae40c08199033a 0xd7403282a9002e 0x282455284151566) (w 0x31e406842ad8d4e 0x28c0ce8065042a 0x2acc4ee86a70552 0x17ea156c2ad0d4e)) (q (w 0xc44c74537842e 0xab40328c13067e 0x28a454c42ad8d4e 0x28322b3c8911b5a) (w 0x314c0b8c17302e2 0x17b41058bf30636 0x24ca0b9c01710aa 0x93c1288cc90406))))) (q (q (q (q (w 0x159c2d58d570bfe 0x5c42a88831122 0xa5c3e6880910d6 0xb44322888b0caa) (w 0x33ac0c0888f0f56 0x159e4448da10552 0x159c4488dad10ad 0x1c044e181731112)) (q (w 0x36841688297015a 0x6044458bd5111e 0x1eac0cf87870332 0xab41548ceb033a) (w 0x24e450340ad8d4e 0x24ca0b9c017103e 0x278c2c18315120e 0x25b400b85ab0c8e))) (q (q (w 0x148c2ff85f30976 0x20c427d89bb05a2 0x18c43d188291006 0x1f140cf877f0302) (w 0x5c40f80a30332 0x20dc0b9882f0552 0x2b635380ad106a 0x7c05687430d4d)) (q (w 0x9746ae898e815b 0x27ec1414173833e 0x7c55e4283805e 0x2b6056815d0553) (w 0xab620983e30821 0xa8a1f1c2150989 0x20fc55645678952 0x191e2f485f10bde)))) (q (q (q (w 0x69c13082e50681 0x1e1e6a080ac8d73 0x2b240fc8c30159 0x254405642ab8556) (w 0x1d5e00b8756907f 0xa0a0bac35302e9 0xd1c3f242838052 0x215e092887e8fcb)) (q (w 0x33ea080c32f0201 0x5c1c540018002 0xe2e02f8856865f 0x792000c0030001) (w 0x81c1ca400389da 0x81e360800e83cb 0x1cc41cac4a911b5 0x1ad635a85ea90af))) (q (q (w 0x131243fc11d145d 0x3043b248c384b6 0x23e61878c088ecb 0x98a483c9f50989) (w 0x236a2ecc48b0bb2 0x1e6445887210276 0x200209dc8e90fbe 0x351c267437d86fa)) (q (w 0xa2c09647218c12 0x3dc0d3801c825b 0xb4428540f981f2 0x31740fe8c6a834f) (w 0x2204088885483fb 0x83c4a1428b8fda 0xea61d48956841f 0x24ce55e8d190cb5))))))) (q (q (q (q (q (q (w 0x186a4a1c00b0c69 0x14b4481850b11fa 0x1fdc4fb87fe91fb 0xcbe277832e92a3) (w 0x255e37d89970a65 0x22424b6c01f198d 0xb4427c49bb89da 0x4b6096815489f3)) (q (w 0x7724ddc9bb1101 0x10746dc49e186d2 0x17524f1c5cf0b96 0xb4c11745d5851e) (w 0x350a117c4b5097a 0x32e25884b70196 0x20c04081a11605 0x211c06087f68103))) (q (q (w 0x12d60e489088343 0x2f0a25ec4370911 0x10744314909879a 0x27ee1e6894a93eb) (w 0x7746518cff0341 0x336c42741a18912 0x2d4a504c84b108e 0x1d2a0d0c1dd0342)) (q (w 0x77615182970836 0x1312215c42b1521 0x1d6428c4a0d944a 0x28961d984008eb3) (w 0x28a61b4853b0ed9 0x28ae07d829f01e9 0x1312517c0290609 0x35fc4204a3180aa)))) (q (q (q (w 0x224c51488a8946f 0x1582449c8b11156 0x7c3e347378e6e 0x2a5c0554a2985a2) (w 0x28a6514879c947b 0x2a6400581091291 0x285c1fe85190b2e 0x1c144f4899d1442)) (q (w 0x2f542d584330dfe 0x13ec1fa87850f2a 0x27a451247858766 0x10cc3d886ff0f0a) (w 0x13ec1fa879517aa 0x1e123d8c1810f0b 0x2a443ca47858262 0x270c28c84f10f0a))) (q (q (w 0x13c429985310df2 0x1e1600f87b10146 0xc44085837f0f29 0xdfe27887850f06) (w 0x158a3c2c4370679 0x12623d8c1ef03ce 0x217a4a4c44f097e 0x2122524c8610a76)) (q (w 0x12a43044a4b9a02 0x1960328c56949f 0x121252dc6dd0809 0xc6c6324a61933e) (w 0x29962f98c7e94c7 0x2252534c4ed1045 0x153445288c107aa 0x291c4a843d58aa6))))) (q (q (q (q (w 0x8ec1f78156912b 0x315426240438086 0x2546056890a8477 0x18c16e4a7187ea) (w 0x29de31b87d885bb 0x8ae1d3822b0eb5 0x1b24372834d0ac9 0x24b419e80930c82)) (q (w 0x494622838a869b 0x25f43ec43a7842a 0x2cac5ba824f0b52 0x1b2620e87e10b9e) (w 0x138436f824f1ab9 0x15dc2b283ab0772 0x10743f087df0d92 0x1acc36684c50773))) (q (q (w 0x13dc27984a9139a 0x280c27384ed15fa 0x1f2c3e9865b0c12 0x285c20e87e10fbe) (w 0x14cc4cb85350db6 0x13cc2588b808d9b 0xa1c3ba8c0c8eb7 0x312c10c827712fa)) (q (w 0x9e437387d90b52 0x270c20e87cb0f86 0x14cc4cb86db0a62 0x15dc3eb87e10eb6) (w 0x14d450b87c50d92 0x359428547758fbe 0x1f024bec5b5168a 0x35745508d3119a6)))) (q (q (q (w 0xee44be85cd049e 0x19cc35d86c70da2 0x2bf427b874b0a4e 0x160c3ba84e709da) (w 0x1d6c3e286c90b02 0x1b6c4d886cd0302 0x1f4c29a852d142e 0x1f1c3ef87cb0f86)) (q (w 0xee620e87e1003e 0xaa43e483a70f89 0xe9e1dc87d5002e 0x1f321dcc2dd0989) (w 0x131235dc3a712a2 0x105436f824f1aa6 0x1f54535840f005e 0x1f841d387cd015a))) (q (q (w 0xe9c3e680ad1216 0x29ac017822a8d93 0x1f3405687d50d76 0x8ae36487d9074e) (w 0x10543ef8a690f9d 0x1f443f086bb081e 0xe9c05687cd0456 0x3142bb8a768457)) (q (w 0x1f14115837b0fae 0x1aec2078413082a 0x1f3405687df0fc2 0xb842e7422b874e) (w 0xd7425a89fe85c3 0x250417084150822 0x15dc6a585350e66 0x1f0225ac7df0fae)))))) (q (q (q (q (q (w 0x262405280bf162e 0x108c21284a908ee 0xc43ef87c30fa6 0xd7429689b10fa2) (w 0x105461387cf0822 0xcc01684b50792 0xe9c3e6822b015a 0x2bf42d586e6896b)) (q (w 0x12d417087df0fc2 0x352c37f87330eba 0xf240168033015a 0x1f3411583cb0fb2) (w 0x1cf2115c7db074e 0x2472170c5770952 0x2ebc6b243a7886e 0x2e043ad874b1896))) (q (q (w 0x1d7439982cb083a 0x352c3a686190b02 0x11242e18682896b 0x16822e1cd4b0dfe) (w 0x27c417f46bb9bce 0x200431b87fa8d93 0x1ad64bb86b48d9b 0x3fc0bcc0c702f1)) (q (w 0x25ac156835a8da3 0x1a8c22782ad86f6 0x1b0c30081b88eeb 0x25e22bcc5790af6) (w 0x20d2300c0a316e6 0x7c40e883109f2 0x60405686310f46 0x10223e7c01f0c02)))) (q (q (q (w 0xd741a685d30a92 0xecc51283fd0096 0x1bfc4ce89e9105e 0x107c20c88031042) (w 0x2bf4056819f0efe 0x18040c084c70332 0x7c3e7882d0552 0xd3419c8a06869b)) (q (w 0xaa400f860104fa 0x16bc383882e8673 0x2aac01b83e10b52 0xd7c419882d1a06) (w 0x1bc4303852f06d2 0x1e8c3e283390f0e 0x26cc40e88291006 0x106437f870513d2))) (q (q (w 0x67c57e877f083e 0x18c430081810332 0x7c05682a9098e 0xce62a18276806f) (w 0x2d4549434d806e 0x219a1f0c18f0956 0x1ba409889c312d2 0x110406b81cf1636)) (q (w 0x34fa098c01709da 0x33c3c181911802 0x67401b8131014a 0x20e422083e10f4e) (w 0xaa400b84ed003e 0x11fc00b886516f6 0x5fc0b883048263 0x28c10b85ed0ed2))))) (q (q (q (q (w 0x7c154834d0262 0x11c5374131806e 0x298c68189bd103e 0x35344f289fd06d6) (w 0x107c25580b507c2 0x67c0ce87910f6a 0x22d405182170302 0x131c098884710be)) (q (w 0x7c15480ad002e 0x28a098c4ed006e 0x5c601b801f0a6e 0x6040ce8a350f4d) (w 0x33920bfc01f1072 0x219c41c8b9f05a2 0x32fc56e41cf802e 0x10740bf81cf069b))) (q (q (w 0x2b443388630be6 0x2194154812f003e 0xce42768037002e 0x4c4007817110be) (w 0x201a098c037002e 0x4c600b813102e2 0x1f240e7c19916c5 0xaa400b813102e2)) (q (w 0x32fc62c4131806e 0x4c42ae8037003e 0x9cc531854682e3 0x9ce10b8a6f138e) (w 0x15740b8876900be 0x4c601b82a90262 0x5ea0b8c1811ad9 0x2674023833f180a)))) (q (q (q (w 0x172c3c18733107e 0xdc154824f04ba 0x21842d580ad0766 0xce62ba80170262) (w 0xaa427681711541 0x21842d580ad006e 0xce40b8c0170262 0x1ab40bf43398aea)) (q (w 0xc18482210682 0x107442f8b010b2e 0x15dc2c184ed08a2 0x2b41d982a902e2) (w 0x4c443085ab10ce 0x15b40ef4003802e 0x14e412d801f049a 0x28844768b0106ba))) (q (q (w 0x11c101873313d2 0x108441f82ab1532 0xc127825d0f06 0xecc01b85ab0672) (w 0x2b400b813110c2 0x8fa001c01710c6 0x191c29c84ed08a2 0xa54203886510c2)) (q (w 0x2b44318c6f05ce 0x1e9c05a873b058e 0xaa4337800f1072 0xdc098801710ce) (w 0xe001801f1986 0x37c054809b147d 0x400a858501ba 0x12ec46d40378a9e)))))))) (q (q (q (q (q (q (w 0x24c44c81148137 0x165c2e6862f0016 0x146419e891f1392 0x285c4e183fd144a) (w 0x1c044f4899d1442 0x57400b86ff0e0a 0x131c0cc8afd0262 0x28c1fa819f17aa)) (q (w 0x153c154801f0006 0x4562d580ad0766 0x2b404d81718866 0x66457e81810262) (w 0xaa400f80030146 0x16ac6b6417f898e 0x131c0cc8afd0302 0x7c00180a3015a))) (q (q (w 0x4c404d823f8552 0x45411f417f82fe 0x60409887b70832 0x131c0cc8afd033a) (w 0x2b41fa819f17aa 0xaa400f80030146 0x18d40598afe822b 0x6040b880ac8167)) (q (w 0xc051819915fa 0x5c626382a9003e 0x1b1401a80931285 0xd60568caf14f2) (w 0x12cc301804b0889 0x118436183890b02 0x2ca025c7490a9e 0x12c62881090266)))) (q (q (q (w 0x18f43218035075a 0x18a418a831303da 0x2f540c0868b0bce 0x4540bf80ad07ea) (w 0x21d440988490a9e 0x1bfc4f4870b0cae 0x1f6411887011386 0x4c40b8819f0f26)) (q (w 0xc051819915fa 0xd626382a9003e 0x161a009c01300d9 0x37c2bc85ff0722) (w 0x264c1648099026a 0x18fc320871d0c7a 0x12e2a786390c6a 0x36421e839116e1))) (q (q (w 0x25c05482ff0626 0x5fc0c081091932 0x21d44098849022a 0x2674385865d0cae) (w 0x1e4c3ec82310dfe 0x2bf40988171033e 0x7c00180a30332 0x12c01a84c70552)) (q (w 0x21d4409884902fe 0x4c2d985b50cae 0x1c2c32980350b8a 0x1e4c2638afd0462) (w 0x6640b887d9022a 0xfd40cf8bd50262 0x28c0c082a9015a 0xda009c01f0006))))) (q (q (q (q (w 0xd42d98013059a 0x1e4c118870b0cae 0x212440988750fb2 0x2bf40c0813102e2) (w 0x28c0cf84c70332 0x5fc154801f0006 0x2640354013822a 0x2a431a863d1326)) (q (w 0x236a000c001156a 0x195c32e800105a2 0x1c2c2da85b304a6 0x1e4c1188ba916de) (w 0x204c43a88b90fb2 0x5fc009823f1092 0x60409880ad022a 0x28c0cc8afd033e))) (q (q (w 0x131c154801f0006 0x296416480da8003 0x264c43685b10c7a 0x3fc0848635117a) (w 0x289428c80470016 0x4c405688d707fa 0x131c154819915fa 0x27a438586570002)) (q (w 0x60449486ff133a 0x4e00f80030146 0x4c4056837f0f25 0x7c00180a3033e) (w 0x4c42540358552 0x2b401a841f0002 0x2e5419e4013803e 0x3c04d83b307fa)))) (q (q (q (w 0x27a405684a10956 0x60420c86ff133a 0x4c01bc01f0146 0x2bf40568035083e) (w 0x131c00f80a30332 0x4e15481310006 0x6b40d882631025 0xd0c1fe88748097)) (q (w 0x2884025801300d7 0x107c20c86ff13d2 0x60409880ad006a 0xc051819915fa) (w 0x4e26382a9003e 0x1f2c3bc81e50fb1 0xb3406e404b8f86 0x424002833114b2))) (q (q (w 0x1464023800b01fe 0x57405683fd144a 0x12c00a88d70366 0x1c2c32b8017033e) (w 0x106437f899d13d2 0x66457e80ad083e 0x28c0c084c70552 0x1bfc4f4806b003e)) (q (w 0x4c20f8419006e 0x2b400b804b006a 0x2bf40cf81810262 0x7c00180a30332) (w 0x1ee400084c70552 0x7c00180a3033a 0x2482000c0010552 0x5c0b681690092)))))) (q (w 0x6b45db866c8027 0x1ac433e853f0b2a 0x15dc12a86850d12 0x270c11281ed0a9e) (w 0x14c436f86370e52 0xac5ab0a6a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8389353535),(1,102262970736703),(2,1805979736741134342),(7,1753174),(9,7890565457472423925014783756255249),(10,2535600816404521170126666591608848),(11,516155),(15,183),(16,62871116281940435107168392),(33,507612242114560930430376452250),(34,16241279009),(50,8486434619096563007647),(52,1058449279075877039),(61,66498631664601462463430801),(64,515043206896254627164032450700),(68,309515235402071392051897032733),(77,128649974718489),(81,102816552321087),(83,7674638252319962136712),(85,1094496220117393614),(86,639039),(88,12322934004626561294350),(97,118477903405421912725274630),(98,15772278959),(100,579393721486876025016562384936),(101,4237311749011205341691789795334883080027832354),(103,788217356233130129),(107,12618090910408166268950),(124,65289373785574159936569492),(128,8296213649545309759541139105619982),(131,936862535235526801),(139,222849156487367541195838472198),(141,414381199000584218),(150,544759510679549847462653173908),(155,13208386729564038815782),(156,37782289530698984778358806),(157,4746623636265039472742669138264095),(158,15637610633),(159,37887480728195765903539943364824760456),(162,8634058098081557733406),(163,102816082567322),(172,1040418382992457758),(175,111611168940177),(177,113812742340767),(181,10551816850933027127310),(182,10551816850933027094542),(183,10551816850382935736334),(185,113811198828689),(186,1035949424760234190),(188,118208171557017),(195,12322934006825852985414),(198,129204428857489),(203,10671595665),(208,846820507706706249576388157522),(211,4464634531777159290905),(212,1094495120404119727),(220,14905419600110310195234),(231,11745353885),(232,1324114368224616454),(233,6936682921528952782993),(235,309521584070553912365539541018),(236,113260301525022),(238,1010265462141132818458998226976),(241,103916399476766),(252,4612194984015730008106),(254,1040455770481967273),(256,1819518574713471015),(259,10552501410720838311962),(260,163834346438699),(261,12550791341),(263,71032878224385271357874344),(264,129207784661167),(265,56825306493165181198278796),(270,55616786528941771532173456),(277,1277980),(279,2454419176951112886146214660423705),(282,62871558931738411075223692),(284,4464634531228745654297),(285,113813011087422),(286,118211593576471),(288,203417369329699),(291,792727004046803006),(300,13960339627),(313,8671005667914660831374),(314,14352080331592878678034),(315,15772434607),(316,37783396483988587360673854),(318,1523886),(321,963884131993116827),(325,8043708259925788049435),(326,921139219441970303187357958226),(328,963870386419859479),(331,193519952724000),(333,1094498968963571893),(334,109412029908202684592807978),(337,193520221224992),(338,73450656103665879947215002),(340,1294399),(342,69823399137573463825432678),(349,127008761389254),(350,777488611213829415970521333810),(351,13651540942794041221170),(352,13909362977973501091862),(353,1558296054712582170),(354,7600743172038122463310),(362,129207382007967),(365,601708682971479263127449272524),(366,1035941726299537583),(367,1058470167984726170),(368,4464621029226292166712),(373,104580717454789896468922394),(374,129207784276138),(375,517946946456313882),(379,1414163272303001642),(380,1414163272303001626),(381,1414163272302936090),(382,32438948806682),(400,6973711525362110013470),(401,1053955570891857998),(405,129207314825403),(406,119310837670039),(407,247615513354708236595070492701),(410,990895282853224596),(411,114856586921469712085499964),(414,1558296054712647754),(422,64986625812833088214081599),(423,14794739153262386675778),(432,12550791313),(435,1089997561312190569),(439,8117553784115428565140),(440,12027664488512367419398),(441,12618090910408166268998),(442,12765561280206010277919),(443,8966144560948835467414),(446,711647914283884559),(448,126039482375444899532595231),(453,1026923531458699423),(457,100067437584438),(458,128649974718551),(459,1058466323519627465),(460,1053929182612791326),(465,14832845001),(466,564567458592767445992035500180),(467,950323300767612978),(468,321265106610177820609422879338280969666696),(474,1486237360491970635),(475,1486246156383649867),(476,1035941726299537470),(478,118208171581593),(480,1053968764226060393),(482,129758144340138),(488,15052993573043837698114),(490,1666464917665529957),(493,3383355),(495,2454453842597238586166346861051922),(497,12550758462),(499,98967590600824),(501,1058460825223233706),(510,12322906976431257542726),(511,12322785372643846045710),(512,1504246261309063182),(513,1504246261309030414),(514,1504245711217672206),(516,1040455772025569454),(517,3689610052110553276456),(524,193520221159456),(533,4612194984015327379516),(534,127008761233447),(535,8929264581400738447502),(536,14027440272),(537,1585329197416046624),(538,995409330659524750),(540,8412701705241055862938),(543,1040455773099507878),(547,12470404365078758055954),(548,193520221225040),(549,12470512453668838203410),(555,725166411156275228),(557,32989308600346),(563,20605488388512722794080810532782719008),(564,1558295504352665629),(567,6826015962937036996744),(568,119860592590929),(571,1540279456911376406),(574,4243233078742872473638),(576,37782289562225833249341471),(578,1540278906820018198),(579,12617969311018801217558),(580,1540279456911474710),(581,1558295504352788506),(582,279240771163570190),(583,8412692696942356586638),(599,1094443435035156509),(602,1393961290849851779343398601204040115268542498),(604,13356496664934795034666),(606,1540347076943732758),(610,1425470),(615,50583440965664),(616,1585329197147226129),(617,4612231017210124419128),(618,10551803340134145040406),(619,121510397894811),(622,990912328639266973),(625,986403780672307293),(634,15052993575241854238749),(636,36574175471417386913234969),(640,2515266406971510306941989988876316),(644,279253966913945622),(645,544999332492329016),(647,563013731203137596),(648,3539006),(649,1585333595462557769),(650,27808245609429035710103574),(651,1585329197147217937),(652,12765628834750780792858),(653,10551947470165694996494),(654,12322888959833724805134),(655,26296202859679909463449614),(656,2914864803867382726673),(657,37783396497475194570645529),(662,3440702),(664,3407934),(665,3506238),(666,3473470),(670,194620672491619),(671,194621209362531),(672,194621209395299),(674,15705358563),(675,16242229475),(676,16242262243),(687,842269898684211353),(690,827042477460455760500823244872),(691,1585333595462623264),(692,15637995687),(697,409871550515511325),(702,8296332496021207130562548075782162),(703,13208413748962376736809),(708,279240771163602966),(709,1504253408134668358),(711,118207567044691),(712,7708172341677700124820318760296474),(717,1044962122311327951),(718,846817485871673480282282582086),(719,129207784399023),(722,1058470169796755610),(731,14020088496555383291949),(732,277331515939597768003812868140),(733,307042076882487431396084695084),(734,1089998118585032911),(735,15906717868),(736,15906472108),(737,309521584070648512698940850238),(739,1504313883555913742),(744,454634856505781752285016908601761049657410),(746,1000293334364073784938147889181),(748,60154584807748857885839356254906302490),(753,102816283861146),(758,1058472918575866025),(765,102816082641057),(768,100067236380735),(769,13724918087124272185396),(770,846849518089030855946956030024),(772,48383880839200),(773,16443654356),(774,16443654324),(775,16443408564),(785,1657393389933232205),(792,100067236323391),(793,4746593922076138442537729568006170),(794,1751936541212688390),(795,4612194984016132833342),(796,1769950939722170374),(797,1787965338231652358),(798,14315123789751604543522),(799,1823994135250616326),(800,1842008533760098310),(801,15089887040847405711394),(802,4464634531778367258656),(804,3514655),(805,3547451),(806,86441553801713007995387935),(810,4464621029224211488785),(812,11437373169657520209951),(813,50582904094752),(815,3383583),(818,32342566113845914806902846),(819,562993938047434781),(820,3547423),(821,16242221173),(824,4464634545523806371902),(825,14499591248083033849922),(826,12987232991552560046110),(829,3350823),(833,4612231017211466842174),(835,4612231017210392854588),(838,932333094467453073),(839,601692660903768064224295092250),(840,18136064257745605194104854),(841,3449143),(842,15772434587),(844,3547447),(845,1089970077414260853),(847,3350841),(848,11585073225236054728730),(849,1040450275608510671),(850,777500098112323837167787278395),(851,10603716638),(853,819723859510845494),(854,37783396502000237560561704),(856,3187043),(857,3187015),(858,8966113030801896980662),(859,3219787),(860,103365435662481),(861,129207784415402),(862,3318099),(863,14942313105852063088706),(864,10551929453568162258970),(865,15052993570294320398402),(868,1544785255830536218),(869,133056746512539),(870,5829653069632320815134),(871,396364600662482975),(872,118208171548699),(874,111225787617547597250273360),(875,100067236364351),(876,3473467),(877,3481935),(878,3514703),(879,4612194984014522073136),(881,23576488605835282576695302),(883,940940819941246109653683372112),(885,4243233078743140909098),(886,409869901449396250),(887,3514711),(888,1540278906014588953),(889,27506087995559712257204238),(890,124806650757288),(891,12987435652987310800928),(892,3514715),(893,1585380328733376544),(894,11585118278274758623261),(900,4464621029226359275576),(902,11437499272096421175318),(905,4612208498113751253054),(906,133049028092016),(907,1058448728514699406),(908,10738720918),(909,851272699154243614),(911,297137346941367964621597106216),(912,7600761199080948351008),(913,37783396483986388068982846),(914,3416427),(915,309521584070553923360387235865),(916,3481963),(917,1504245711217238030),(918,1058448728514674830),(919,517249969260297448407461202620828797698114),(920,1585335794216992797),(922,12987489725870190493728),(923,59485062437019639940397353020015870024),(924,86441110967250403264249873),(926,544992735422562360),(927,562998336093945885),(928,3416435),(929,12215115830),(930,810742502202245148),(933,15053106169082238533698),(935,7600761203479263510590),(936,4612208486567603830816),(937,133605831188693),(938,508955141706596384),(939,409860003831472150),(940,3948017612972643303450),(941,4612231016110411604030),(943,13960339654),(944,396364600662540310),(945,1000289707918863523600560095266),(946,103366957998188231465033759),(949,86441110967250403264217105),(950,13208413754460270772294),(951,517249969341432039186687935647780430217282),(952,4103505916690493054526937070523963172245274690),(953,100953275899579284265820174),(954,601708682528739386011101020262),(962,1558361475721683018),(964,1585317101915709472),(967,73147686842055714153578574),(982,2535548816574497813501294384840738),(984,1612345298024603689),(1010,247616118444883924500303011846),(1015,235851418894416),(1029,50583441113150),(1039,3394534210571746811918),(1041,544986138285834302),(1042,12987070839973459787793),(1067,106394105765322096820617245),(1087,986375740105891990),(1097,7261682063566961941832633420562511),(1098,113647513257681019443019806),(1099,14351864157160289329175),(1102,14362214489),(1105,117656066662489),(1121,11879653438),(1125,4243165518152533000218),(1141,1094495120471548102),(1142,1504246261309063238),(1143,1504264403250921542),(1144,37887237359087562859652910133361606792),(1145,196819561537571),(1146,125359158403281),(1147,113813011112078),(1148,14020088509751536082989),(1149,8929070911222122463402),(1150,69518842983038919419347000),(1151,10201464921),(1152,2351166),(1153,3449209),(1154,247715023680618510),(1155,12483674270),(1156,1094503916765896861),(1157,13892706366),(1158,1026940026482163865),(1159,842274297200484505),(1160,1414190210337841178),(1161,1035927981263011902),(1162,103367400792108542871592982),(1163,3039294),(1164,8486484160886587252763),(1165,522480785270751282),(1166,522480784197009458),(1168,117570471193471488694116358),(1169,471007626116393116615566973361070117437462),(1170,1058466323049865370),(1171,3984978655114472964138),(1172,1585335794418778144),(1173,102815746990234),(1174,1558314196654440474),(1175,118211393167510),(1176,481939041164967978),(1177,8043600158136333500446),(1178,13208332681419566997542),(1179,126453501706321),(1180,12685107263),(1181,86871082934302),(1182,33853022344527157685223464),(1183,4612208498113751007292),(1184,3481959),(1186,1585329197415661585),(1187,1058466873409683663),(1188,1094492921246458006),(1189,1094495670428688586),(1190,1026940026280878283),(1191,8412692695292820635790),(1193,1585329197147611168),(1194,1026937277300465809),(1195,927825092296556576),(1196,1589837196700614712),(1197,1035945575932575886),(1198,549957784193497929607120731413282958934050),(1199,119857237327965),(1200,963869287847886937),(1201,1058439931279917086),(1202,1558295503815794717),(1203,2744382),(1204,14020088512500852293692),(1205,125908511481958),(1206,12483543103),(1207,562999986569592864),(1208,14020088512500382261301),(1209,118211527385238),(1210,7018293144695921571928420030791706),(1211,103916332564659),(1212,100066296062006),(1213,3800425643785434152982),(1215,102266998014131),(1216,986391685037899935),(1217,8523422700980246069390),(1218,48383880814624),(1219,125356742115481),(1221,968361891486441614),(1222,111613048217770),(1223,932341340871843994),(1224,123615100291544634567647238),(1226,3121523),(1227,3514721),(1228,3357703772269288071190),(1229,968388282986971311),(1231,2809918),(1232,3416379),(1233,981886980864598043),(1234,1058448728715903038),(1235,13651153631026661310514),(1236,1040449725382910154),(1237,517946396431958042),(1238,684626312023171088),(1239,284752808613717738307371589654),(1240,3449175),(1241,3383639),(1242,8296213655892576266989453028089870),(1243,26296202859679909463449626),(1244,10588710351726105116694),(1245,119860592615502),(1247,117659958714422),(1248,2892119),(1249,3416445),(1250,297135834677144667480610062360),(1251,125356406612143),(1253,963869287847886934),(1254,14315123807345938333762),(1255,98967590600828),(1256,96218006151322),(1257,16309330098),(1258,11437499272096421175334),(1259,12617998514),(1260,1035927981665935533),(1261,96217939001494),(1262,102816082550934),(1263,1062978718233223343),(1264,12618036865563303231567),(1265,13577857593820316500016),(1267,846853145309220564801958363154),(1269,129207784562863),(1270,10603716663),(1271,3416411),(1273,222108462710827),(1274,102260017848378),(1275,13872496542763753201720),(1276,65289410557456870878118033),(1277,1094503916833038551),(1279,13208413754460270542886),(1280,1099011914909573335),(1281,1585333594590093344),(1282,8633787858466026315806),(1283,129205234262175),(1284,13577839566227331530800),(1285,4612194984014454964272),(1286,1062978719843835966),(1287,1094495120403980438),(1288,1035914785915191329),(1289,34760417753075723381891134),(1290,13577857593823336398878),(1292,2028456387322359838346025126608914),(1293,66194370617440249982484502),(1294,15906513068),(1295,14295900304),(1296,3383659),(1297,101717040799896),(1298,12322906976431257542670),(1299,3449203),(1300,702645112874147868),(1301,7969808679346279465096),(1302,12322933991431280402446),(1303,103366643761295),(1304,9731956798),(1305,8412710711340798935190),(1307,8043618185727237677083),(1308,113812742193233),(1309,8929070911222122463386),(1310,8966113033551817031834),(1311,247613398103517356855681761286),(1312,936862535235256395),(1313,6862832853051513225232),(1314,1693419988129865753),(1315,86869271273502),(1316,8634112156672665083962),(1317,8634112154473641828406),(1318,13651153631026661179442),(1319,544983389036855328),(1320,16443449524),(1321,11812593830),(1322,133048558034961),(1323,1058470171944542317),(1325,1932087675817869326),(1326,6715425585332479049791),(1327,1711436585663037469),(1328,391858252256100374),(1329,133603213615274),(1330,916113412467674390415538610231),(1331,13872496541113814548536),(1332,4612231004015917924414),(1333,8412701699742960402574),(1334,96216797241383),(1336,1695887),(1337,2028466290842674116885172300431366),(1338,13651108582383788974135),(1341,1094498968359354550),(1343,1035927981598662798),(1345,96218677321870),(1347,537328847096122237376208683148),(1348,562999987106463776),(1349,3948017612972844769342),(1351,927808051544481870),(1352,14020088508102268911676),(1354,1035946125889749142),(1355,1094495120404332698),(1356,13577366650333239574576),(1357,3449191),(1358,1040449725315760270),(1359,13960339611),(1360,96768768606367),(1363,14020088496554242416693),(1364,120410617782426),(1365,247615514129579597174357114886),(1367,129204361674894),(1371,1414234198319259698),(1372,779210707002671252),(1373,87971601793169),(1374,12215107647),(1375,120410617757883),(1376,1094477526070542490),(1377,102815948423322),(1382,113812742299790),(1383,3023201),(1384,1094495120471548054),(1386,1094498968963555482),(1389,101166680875153),(1390,118208171548814),(1391,86441406115155582617075737),(1392,3394610785512663023642),(1393,133056142303399),(1397,1526756559844163590),(1399,562999986703908926),(1400,1026919682832416934),(1401,896335087443214807461178212459),(1402,127007620407462),(1404,14765744338),(1405,127558852591655),(1406,14631010397),(1408,13356005721448725102666),(1416,1040449725517127830),(1418,120406858768467),(1423,1657386792527913033),(1425,986376289995956366),(1426,968387730009694353),(1428,133604757151925),(1429,1657386792527921231),(1432,120407194837134),(1433,13688047119174080364604),(1434,129207784677578),(1435,10201276503),(1436,1058470171944542412),(1441,14630715485),(1442,2535600817311215543840439949131810),(1446,114363102478481),(1448,127005338452137),(1450,113813011087519),(1453,133605831114962),(1457,96218006151325),(1460,120960977617099),(1462,129206576603281),(1464,2535581007851665260734022372622370),(1467,252563344724350999822212415494),(1468,120960976511003),(1469,117660227149882),(1470,133605361377451),(1471,127558852821031),(1472,508957341333971006),(1477,14020088509751939129436),(1478,113652604392412726822567977),(1484,8929206035155875692742),(1485,1666456664482406450),(1487,819743103312715800),(1488,13872496541112807530521),(1489,62871485144761566481203340),(1493,120410617364623),(1494,810742502202212376),(1496,1630361895557636173),(1498,222108463186019),(1500,1053941280395296874),(1501,1026924630433398941),(1503,114852565094406983399596124),(1506,16443408573),(1507,1089973926376063130),(1508,103366643802269),(1511,13651680614313188261938),(1512,10551929453568162258958),(1514,13825605713),(1516,118761684885527),(1522,1026942225773822109),(1525,14362542169),(1527,125357010518173),(1528,8929282601847367581903),(1530,8929070911221921120426),(1532,837753103238774817),(1541,13577366650333239771215),(1543,53199119357155448965939336),(1544,9003105606939157643476),(1545,111612242813070),(1547,8486484121854260568154),(1548,932333094467485841),(1551,96768767647783),(1552,32040223946947669793529928),(1554,1040449725382910150),(1555,127008023118031),(1556,2435231450700189941766),(1558,6862873393145009618976),(1559,8412701696994047139994),(1562,10671595662),(1563,114363102445583),(1565,122407096840658888262115334),(1566,1026942225639629000),(1567,1058448728716075162),(1568,85772108693537),(1569,819748601811025974),(1570,102816485294234),(1571,1094503917571096746),(1572,14020088505352482938909),(1573,2535600816102142132265419658395682),(1574,819754099772031030),(1575,120409073991837),(1578,113813011087535),(1579,1035927981598785678),(1580,1058472368484507790),(1581,124807925784691),(1582,1044962122311000233),(1583,12214255646),(1584,711654509138894875),(1587,851280396406726710),(1590,851283146125410358),(1591,12416573609),(1592,101716369547318),(1595,86871888756769),(1597,8523413693780991590574),(1598,120407261962385),(1601,8966135553749580988598),(1602,1089973926376104090),(1604,128658095792295),(1607,1044962121573064870),(1611,126458401571015),(1613,13651113095330943262770),(1614,1288061931101593622),(1615,1324114368224616471),(1617,12617969311018801094687),(1618,62871706577752443885592712),(1619,7600896314770914394139),(1622,1504264403250921486),(1625,1089968428347703312),(1626,1089970077414260850),(1627,837768498281513018),(1628,981886985562701887),(1629,96768768688283),(1630,8670996655768945770638),(1635,102266796490815),(1636,846779546095444138),(1637,846779546095444141),(1638,465521978694990563564387024926),(1639,133055739748507),(1640,810742502202261534),(1642,788217906391629969),(1643,94911671576630870917136428),(1645,13577348635934797389872),(1646,539805937133561809179447034001),(1647,121510666354899),(1648,10469744731),(1650,8929061886978221924408),(1651,85772108242972),(1654,102264782659642),(1655,1089950282781990928),(1657,86871888592929),(1658,6863008549519725232191),(1662,103366643679391),(1665,2028466291749516073564784185065478),(1666,129204428857486),(1668,7969961829223346978968),(1670,102816149790865),(1671,3948013103325701980174),(1672,113811198918825),(1675,990912328639144093),(1676,119857371389982),(1678,14942425704639981224002),(1680,1053959970750283865),(1681,1058472916629209118),(1682,86871619870750),(1685,109415461452999943349174379),(1687,8634098642579275219111),(1689,534855083523247076908274466960),(1691,113261912137782),(1692,819754100107386934),(1693,65288783476248604570755208),(1694,133605830852786),(1698,101166882226237),(1700,85771571306524),(1701,3383358),(1703,96768767614991),(1704,224308023345251),(1705,113811266068650),(1706,1035941172315086919),(1708,1914089222441812010),(1710,11812593819),(1711,127008760987814),(1713,247605237042488134778759692312),(1714,123617129618052973334986786),(1716,103916399558776),(1717,15369650290),(1719,119856431865872),(1720,981870488190181403),(1722,206716307021912),(1724,66497856833787026402918545),(1726,6715024718779040317472),(1729,111829881506892948957519927),(1730,128657491050589),(1733,837755296490463263),(1734,13872987473606244515896),(1735,1089975026223218802),(1736,86446239720618523787264014),(1739,37782289530698984711176209),(1741,6641625096038660710431),(1742,86871888822305),(1745,981886981401468955),(1746,981883686357368922),(1748,10201563225),(1749,10469965917),(1750,113260167405646),(1751,842274297200484497),(1752,10469900381),(1755,86871620321313),(1756,128656685768782),(1765,981888633891168346),(1766,8966176086145354850458),(1769,981886981669904411),(1772,8966158069548157657238),(1776,111229809129357254522101808),(1777,1040450275608486038),(1781,8412544056711290527897),(1785,111229809129357253850562576),(1794,108861315989585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456489 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd60d681b10b29 0x133c30484250e95 0x2b8c290878e806f 0x2abc3fe82a9143a) (w 0x49401480310d96 0x32cc07f811f0fba 0x17b46c78069060a 0x167c2a382170416)) (q (w 0x7c64288328093 0x239a025c01710ca 0x27b409488af0002 0x2194025801f109a) (w 0x48c2f1404b802e 0xadc1ae8afa80d7 0x1b605a82d10de2 0x43c2c4808f0915))) (q (q (w 0x11da04bc5330df2 0x2d8a04cc3690952 0x199a054c833032a 0x2e449140b3883a) (w 0x295465940b58886 0xcc20940d99066 0x1ff40268a2c81b7 0x166c0548015111a)) (q (w 0x227c3dd893f06ba 0x12a425d86110ada 0x1f742ba88e506ce 0x236447386670c6e) (w 0x182429a86db0a92 0x219200ac0450096 0x89403481b90616 0x7b42e2862b0612)))) (q (q (q (w 0x2a641988c1102e 0x335c1338c4b11c9 0x7c024884d10ca 0x205c2e686270b6a) (w 0x352c399883310f2 0x163402585311342 0x184447240dd91ce 0x352c3ae80dd0152)) (q (w 0x1a0400a860908c6 0x12c32d88791a3a 0x2a647388c1008a 0x2134432826719ad) (w 0x1634419801f0092 0x12602585311342 0x1243218b8d11c9 0x173c31382270c42))) (q (q (w 0x1d2c34080a90b92 0x230443c88171a3a 0x352c399852d1206 0x54022804b0cb6) (w 0x12dc472401591ce 0x1140258609002a 0xa1c625401591be 0x237c65a85cf0b9a)) (q (w 0x21e440b825704b6 0x352c399824f1066 0x182400a865b08c6 0x239447380450096) (w 0x223420e88de802b 0x2940674045802a 0x1b3c3b087bb0ffa 0xdec44f84a900da))))) (q (q (q (q (w 0x15a446f89ff11a2 0x92c20881c906ba 0x26c4349883300ba 0x1054025852d1536) (w 0x239400f884d01b2 0x1e5a022c045002a 0x5600a804514aa 0x5ba022c6e513cd)) (q (w 0x114c35240498222 0x1a1a036c0150097 0x17cc49f40a98622 0x3664b383fc819f) (w 0x1daa06ec9d10f45 0x247206fc04d0ee6 0x9bc34382ef0992 0x307c17b41098be6))) (q (q (w 0x340c476411593aa 0x25ec24284a70a56 0x14cc37786dd06d2 0x13a427589cc8253) (w 0x4ce5b187a28263 0x4d627584170891 0x6046cd82e70681 0x9743d14169803e)) (q (w 0xa840bfc34102e3 0x114c23a8d08832b 0x654306860f0367 0x6560c08133003e) (w 0xc945e281b30c19 0x604099801f032a 0x6ce0668a32832b 0x79600f87b308a6)))) (q (q (q (w 0x12841cb8b810f55 0x8c61d38d08844f 0x89c00a87a704de 0x1e9427387b317ca) (w 0xc0c1328230847f 0x1edc113823f0246 0x79400a85f30e26 0x1ee43df8133173e)) (q (w 0x2f94273801f0f7a 0x1b9a0f2c5050f66 0x14ac29384b11896 0x1bfc2f984d30c36) (w 0x89e6a5875d0e9a 0x1e8411382c702fd 0x1ee43df8b9f0f52 0x8c600a801f0302))) (q (q (w 0x17ac68b897f02fd 0x1ef40f2823108a6 0xa1c0c08195003e 0x79668b897e82ff) (w 0x17ac0f285050365 0x15ba0d9c7b308a6 0x23f451382691736 0x542f9852d044e)) (q (w 0xb1c0f981ff0366 0x1ef40b482610682 0x1ea43d087b902fe 0x1efc00f8b9f0f4a) (w 0x6540c081330f3e 0x114c35a804a82d3 0x3fc58a404b8612 0x9bc17786870bbe)))))) (q (q (q (q (q (w 0x289c02580150be6 0x1ef4288852d0c96 0x5a4184831f0f4e 0x7c5cf87a5032a) (w 0x372025c1810f7e 0x6040258db7023a 0x37663e8c408097 0x12e0c0804b1b3a)) (q (w 0x4f609e817100f9 0x10541f580d90f6d 0x15c41ae83791746 0x5a63d5801f173e) (w 0x72434883110f7d 0x541378a9d02d2 0x1eda0b4c01f0f4a 0x13bc2d381718eb2))) (q (q (w 0x1eac0b987a282ff 0x2e7c0b4854702fe 0x29401780ff02be 0x4f409287a702fa) (w 0x14c0bd8023003e 0x7c62b87a2827b 0x1eaa0b4c17b005e 0x5a454e8c4702e2)) (q (w 0x13bc00f8b9f027a 0xbc07f815f0f5e 0x1e746ce805302f6 0x5209ec04b0302) (w 0x444177815f8702 0x5c663787a282d3 0x540b88b291759 0xd041638a23044e)))) (q (q (q (w 0x10dc0b483090616 0x1ee43df84ed0236 0x1ea43d087a304ba 0x14c4099879f0222) (w 0x4f43de804b0f5e 0x60400f8b9f0f4a 0x1e64026888e82d3 0x5fe353860882e3)) (q (w 0x6563ff818b0f31 0x520d9c19f0d19 0x49c4e841e58bde 0xdec0188c5483ff) (w 0x213c4f689008463 0x6143ef423f803e 0x213c11f86c084a7 0x47c14188a104a6))) (q (q (w 0x3fc09282310ffe 0x8c400f82dc8463 0x8fe6b483048463 0xc141f382331aa5) (w 0x1e62119cd11188a 0x8c4119425384ba 0x231c6228af08463 0x9564dc876a8467)) (q (w 0x2a5409d85e50b49 0x29406088a1152e 0xc7c3ef818304aa 0x924686802d0f32) (w 0x8cc0e481df03e2 0x231c1c587ff13da 0xc146228231111e 0xc1c1328ac1109e))))) (q (q (q (q (w 0x236c68788b08277 0x4ec00f8c848307 0x77e10b823e8277 0x85c0ef85ed0275) (w 0x7c42741df8052 0x1ce20f8c05f13da 0x1b6c324872b16f2 0x196c29a853309ce)) (q (w 0x1ffc0f88047083e 0x1540ca8799111e 0x1074470423380be 0x223c0f880470306) (w 0x60e03181df0466 0x77e3ff81950919 0x5c65c800310d1 0x34ec1d0801c8007))) (q (q (w 0xf0446b41f1837a 0x2d608780b48467 0x8fe1e48be509b9 0x5212ac4530029) (w 0x17a400a426384f6 0x9ee2f5801484cf 0x182a141c5430029 0x174c2a442ab8ba6)) (q (w 0xbfe2f28014859b 0x1162140c5d30501 0x113c00a43318ba6 0xa162e982848673) (w 0x151a1b3ca970029 0x2b5400a437f8ba6 0xe2e5ad80148703 0x521c8c5d31731)))) (q (q (q (w 0x23ac00a43978ea6 0xe9e60880148743 0x521d6c5d317e1 0xa6c00a43c19906) (w 0xf862e98bc68537 0x333a1f5c5d31909 0x174c51d43fd8ba6 0x10f62e98cee880f)) (q (w 0x52222cd3d0029 0x174c335444f9402 0x114e2e9871488a3 0x5222cc5d30d35) (w 0x2df400a447594f6 0x12ce34780148957 0x52290cad10029 0x311c00a437786ee))) (q (q (w 0x14be2e98ce48a57 0x5229bc5d30b79 0x373400a45439bb2 0x15262e98bce8a8f) (w 0x520d4c1a90029 0x252c00a40ab8156 0xa9615280148ad3 0x5216dc2db0029)) (q (w 0x174c47d44af895e 0x15c62e98bf48adf 0x10ba2bcca0f0029 0x274c00a442f8ba6) (w 0x161e4fd80148b0b 0x522d7ca3d0029 0x298c00a45b39212 0x171635a80148b7b))))))) (q (q (q (q (q (q (w 0x521eac5d307a9 0x252400a45d38eea 0x17661d985d8802b 0x1d620a3c14713a1) (w 0x51a2f2c00109e2 0x164417d4147824a 0x42e08584f10622 0x35622c8c05f18b1)) (q (w 0x22242f3c5350a76 0x16522f4c0ad110e 0x14d43948927182e 0x17be25488b08bd7) (w 0x20dc2628001104d 0x218423e885e8003 0x1fec49d85cc8c0f 0x18362bb81368c17))) (q (q (w 0x2152313c0471471 0x1fe2323c8630eaa 0x5ba329c7d9030a 0x63c39f416f809e) (w 0x19763a18abc8caf 0x13fc27e86bf0ba9 0x7bc5c580cf0b02 0x201442188491096)) (q (w 0xc0227ec8511076 0x17742f6826518da 0x85c2cf853906fe 0x1d74513861909fa) (w 0x134c6a5852d0e9a 0x1f1c25088510d56 0x1974262884f0cba 0x13fe3aa884a89fb)))) (q (q (q (w 0x2144054c4fb0151 0x1f1c27e8839109e 0x267c06b44fd8cba 0x170c2738d168bab) (w 0x29344258619086e 0x1ac42882650d56 0x1d3427e84a1109e 0x25e42968a271a96)) (q (w 0x19ae27688508bdb 0x214435585c30c31 0x25e4250884b0cd6 0x25e46a5874d109e) (w 0x358a2e1c5ed1082 0x18640f7830f0616 0x210c35584d30d0e 0x214442784a1100a))) (q (q (w 0x133c3a685ed8312 0x25e425084e71a96 0x19ae2e188390fce 0x1d3425085ed099d) (w 0x212a2f6c9791a96 0x190c187862b0b6a 0xb4c304838d0d86 0x20ec40288430312)) (q (w 0x1d3430c81ef0eba 0x2572169c4a11a96 0x6dc4b8826b0b56 0x1b0c35f869f05ae) (w 0xb4c42586710b02 0x13dc279861903de 0x17b442886ab09a6 0x128441d88051086))))) (q (q (q (q (w 0x352c3ae874d109e 0x1f9c4bc852d144e 0x317a0f7c5c31072 0x62c62f426b8312) (w 0x1d0c0c287e685a7 0x11ec1d245c38f8e 0x27469c447b86aa 0x6041c980848bdb)) (q (w 0x6040a48340810b 0x50c21c466d8b86 0x29a423588410682 0xe74007884f06b6) (w 0x211433680fd121a 0x1054428818112f2 0x1de03b85c307da 0x23d403d83251a71))) (q (q (w 0x170c0c0884501fa 0x21403b807d0bda 0x12ca03dc5c30302 0x210427681110d0e) (w 0x25dc427802d09c2 0xc240a681411072 0x14c3f383411b5e 0x1ec039885112f2)) (q (w 0x23c2039c1810b86 0x211403b80730052 0x1ce03d85c30302 0x34c0a9866b0b5d) (w 0xe402b802d0052 0x60407e80f300a6 0x21a03bc07b0b86 0x27403980391a72)))) (q (q (q (w 0x1ce0c085c300ee 0x34e4633813f02b5 0x60442282e305ca 0xfc07780eb0b86) (w 0x1de03985c318e2 0x1cc2e1803f18e1 0x1f4014815080f7 0xb8c1728d3918ce)) (q (w 0x1cc07185c30302 0x208c007408580f6 0x55c1ad84e712e6 0x105401580290086) (w 0x213c633808700fa 0x27c1728c711a72 0x1ec04280f51456 0x25e4422807300ee))) (q (q (w 0x10a039c5c30302 0x54404f835b0056 0x319c2e18181108a 0xc9410940778b86) (w 0x170c03b8c4d013a 0x1c400c801b0052 0x170a037c07300de 0x1de039801918ce)) (q (w 0x4640bb80e103a5 0x1bc03985c30302 0xe4c1a0407b80ee 0x1cc03b818101ce) (w 0x26fc4ac8448810b 0x97c0418499082a 0x1aac07b82c718e2 0x1bc428866b07fa)))))) (q (q (q (q (q (w 0x214273807b109e 0x60403b85c302a2 0x9ec08f897e80f7 0x20c1f4835b08f2) (w 0x6044228c7104be 0x11ec261413f8b86 0x211426b813f01f2 0x3e60c085c302a2)) (q (w 0xd6c4aa83e5081d 0x1ec07c80ab002a 0x2f9403b806f0032 0x1cc00d88450b86) (w 0x31c41d2401b810a 0x211400d8041007e 0x6e04285c30302 0x2740768d390681))) (q (q (w 0xd02037c5c30302 0x56c01f807518e2 0x1cc03b806f0036 0x1e0200dc5c30302) (w 0x9ea00dc01b05a6 0x9ac3d2406f84ca 0x10dc1c5401b8036 0x1d6310865a80e7)) (q (w 0xaca03bc0ff05dd 0x1e0a03dc2b5193e 0x35a042c7c90322 0xe2a06bc4410d92) (w 0x137a07cc39704aa 0x9541e080f90256 0x9545b4856881f3 0x1be2f8806e827f)))) (q (q (q (w 0x20e4188875105f2 0x3fc09588510036 0x2f9461e87c70b5e 0x1c2c32584e704aa) (w 0x20f4422813f12a6 0x14320bbc01b0942 0x5dc1a88473025e 0xcac42441d3827e)) (q (w 0x21441b383ab1602 0x14e40e987c70246 0x254c37f8a2101f2 0x95400d84a1107a) (w 0x5c00d895683a7 0x5dc26084e71072 0x5de42581d3027e 0x2a7c1b341d38792))) (q (q (w 0x4fc42288f503a6 0x14543f3417782ee 0x3fc54f8127082a 0x1a8c0568545124a) (w 0x3e412a801b07ea 0x1484052813f09ce 0x312442841d382ee 0x13542d486611386)) (q (w 0x20e43f387c70b46 0xcac09385b30956 0x4fc273801b09b2 0x9540bb8521014a) (w 0x9ac1e6836684d7 0x265c219884a84d7 0x139c00d862d0ece 0x1f1c18881d3107a))))) (q (q (q (q (w 0x15141bc885117ca 0x21140bb83a101f2 0x22462f41d3827e 0x74c2f8827b04ca) (w 0x20ec40288431072 0x21445f287c704aa 0xe8407c854506f2 0x9ac09f884502ee)) (q (w 0x12ac0168c428113 0x15142b58089157e 0xe8407c825504d6 0x162c2e8408982ee) (w 0x129c299865b0dba 0x20ec42189850946 0x22400784c70036 0x163420e8839002e))) (q (q (w 0x6c3aa40f99096 0x120c4258839002e 0x3e607c8089001e 0x5de1c683650ac1) (w 0x212a0e9c4410c09 0x7bc0d287810852 0x6c250860909fa 0x9ae0a382a883df)) (q (w 0x7be3a1865d03dd 0xc0c0aa82990501 0x8e62f9823885a7 0xc0e00d84ff1079) (w 0x2992195c4e70ded 0x9bc08a43519666 0x54c1d1801c822b 0x8340e3809d1a76)))) (q (q (q (w 0x6744e84365804a 0x277409280d10717 0x7c2b78340824b 0xe4e220891c871b) (w 0x11c5fc881f0f05 0x1f240cc8b3119aa 0x139427383ab0a46 0xb4411c843709be)) (q (w 0x5c43385f30f4e 0xe9650688ba8473 0x16121f2c5ab0bcd 0x61a13fc1c504fe) (w 0x25ac2b6888506ba 0x61e2ab8555116e 0x89435f86af062d 0x336c58f83b1020a))) (q (q (w 0x61c577811b19a2 0x35ac1d38437028e 0x10ac5df85ff0bfa 0x155445384ed0e26) (w 0x21c42a583590ab6 0x1d7439988c705d2 0x16ac29a86db1a96 0x7140e181bf139e)) (q (w 0x60467e87f4830f 0x272c4b085671946 0xc246b5844f086e 0x156c2aa842b177e) (w 0x6fc4e7801f108a 0x1bfc46381c50386 0x14b44d88d4b0eba 0x1f5418f8af2862f)))))))) (q (q (q (q (q (q (q (w 0x1c9418b84e709f6 0x6fc4e785ab0a62 0x131218bc1c50386 0x15541d28317030e) (w 0x20aa0c3c8bf0ab2 0x6fc00f8a5d028e 0x61e0c381c50386 0x25ac29d84590bb9)) (q (w 0x2174422827f04de 0x61c67a852d144e 0x6fc0e2801f0386 0x35942c0874a862f) (w 0x134c5df88f90c32 0x152c463896108a2 0x273c4228871101e 0x6fc0e281c319ea))) (q (q (w 0x21741ed875d0e9a 0x7c0c3827f117e 0x160447c87ac86b3 0x231c228827912e2) (w 0x1d74438880f0a96 0x2cac67a8a0b03da 0x1ccc1ac8317110a 0x61c13f885d07b6)) (q (w 0x6fc4e785ab003e 0xc5e45f81c50386 0x1d7430d82cf0195 0x15dc33886830e9a) (w 0x21c4407896b07b6 0x33d442e88bf108a 0x61c13f8451118e 0x2ce445384ed003e)))) (q (q (q (w 0x15541ab83171176 0x7140e181bf139e 0x32c1c989ca8197 0xd5c2aa8b39114e) (w 0x6fc0e281c319ea 0x22ec42e884504de 0x61c13f8451062e 0x12d426940cb803e)) (q (w 0x2114438880f0a96 0x7140e18cf5139e 0x9fc22888c7037e 0x32c442801f030e) (w 0x2dc45954317917e 0x21c440782cb0c2e 0x33d44e7875b108a 0x2e340df81c50386))) (q (q (w 0x21741ed87330e9a 0x7c0c3827f08a2 0x22fc0658885083a 0x32e4638317096e) (w 0x27dc4ea8b7f116d 0x14443a686990196 0x9fc463845107b6 0x22fc0c3885d19ea)) (q (w 0x70c0df8555038a 0x32e00f88450aae 0x10320c3c99f0911 0x174a0dfc05712aa) (w 0x70e2ae842f15ea 0x716013803102a5 0x29820dfc0cb037d 0x9fe1ae83f5015a))))) (q (q (q (q (w 0x1b3218bc8a311d1 0x1fe43bd87fb0852 0xd6600f80d286af 0x104a1d2c18b0f15) (w 0xd6424a8a710796 0x216400989cc874f 0x13dc437880d114a 0x35bc3248dd309da)) (q (w 0x14cc2c4860908c6 0x68c0a940138cb6 0x1fa40c487a682a7 0xfd4056823a8763) (w 0xfb61ac84950797 0xfb204dc09b0f6d 0x1c4c40043ed8792 0x1fe43fd83fd9a32))) (q (q (w 0x932217c3f5015a 0x724262843981b6 0x10ba228c2650572 0x99a217c3a707da) (w 0x2941fa80ad08a2 0x125421785f10fce 0x7c28886990a8a 0xd641fa80ad074e)) (q (w 0x9bc1dc87e8885f 0x29c42178a050bc2 0x1fdc2968a27086e 0x2b41d3801f0fce) (w 0xbd413a442f87ea 0xae404881310512 0x1a64245833d056e 0x14cc28889310df2)))) (q (q (q (w 0xe0c1cf859b0a72 0x2a7415681c90756 0x10dc1fa80ad0386 0x15743f887eb0fe6) (w 0xfd4056890b0672 0x7c3f383ed014a 0x124461283a70ff2 0x2461ac842f092a)) (q (w 0x10bc04882cd0a6d 0x315a048c3a706b2 0x31ec0f041c381b6 0x78412e8d5283c3) (w 0x287c02b84130066 0xe9c166801f0ebe 0xd6424884950722 0x18c21c41e187da))) (q (q (w 0x12541fa80ad098a 0xee20f0c35903c2 0xc1a13ac3f5015a 0xe7c2cd828985fe) (w 0x157420985d30066 0xa2463d42ff984a 0xae17f80630056 0x9d401580291599)) (q (w 0xd6424a81e10922 0x30dc246402b803e 0xa2605283f5015a 0x123402381c30989) (w 0x4a0e1c3f5015a 0x2b403182ad0706 0x25540e1855d07ea 0x13140658339082a)))))) (q (q (q (q (q (w 0xfd4056802b0512 0x78404883ed014a 0x4e00f8359092a 0x7146a9809d138d) (w 0x32c0318c5501b6 0x2554015cc77098a 0x78419c83f5015a 0x6040668359092a)) (q (w 0x246065801f0026 0xfd405681810055 0x9c11a835a8057 0xac02b81bf077e) (w 0x12540f083390122 0x4c0c080cd06b2 0x141a009c0cb003e 0xdd43c5402b877e))) (q (q (w 0xac11d40918f06 0xfb41fa80ad0026 0xd6424a81e10672 0xa5c4e084868027) (w 0xfd405689128057 0x2a645678824837f 0x2b45f581868387 0x3c21b80a507ea)) (q (w 0x105457e865a830f 0x5ec0cc81bf184e 0x2b403080310066 0x61c1e4801f07ea) (w 0x287c3af41878026 0xfd40568a6106ba 0x2940bd819b086e 0xc40308455001e)))) (q (q (q (w 0xf240098187018e 0x1254242800e830f 0x66e21b80a506ba 0x61e009818716a9) (w 0xd7424a8a61001d 0x2941fa80ad030e 0x12540b14187886e 0x61c0c0801f01a2)) (q (w 0x6040b141bf8026 0x3c21b80a504fe 0x61c00981bf018e 0x58e21481c28027) (w 0x101c14081f104b1 0x3340d189d7060a 0x30d20c3c31f023e 0x1d5c420406180c2))) (q (q (w 0x9bc3f3801b037f 0x294c0e4860705ee 0x55c1b2830904b6 0x36c21a898706ba) (w 0x80c0128033041a 0x33462b8a7f0346 0x13140e78063030e 0xfd405685110c96)) (q (w 0x32c00986a3014a 0x1f40fa8dea830f 0x940d1825d14a6 0x70e065820d130e) (w 0x15140e1818708e9 0x1a8c16e8c570432 0x61e0318013003e 0x32c24984bf129d))))) (q (q (q (q (w 0x23dc11f81868387 0x70c3518c570066 0x32c009801f00c6 0x54c2e28150830f) (w 0x21a20e2c1a3003e 0x18ac40088b30092 0x14cc6a586490eba 0x1e446cb88d48093)) (q (w 0x73e3fb88a910be 0xc94307809f0389 0x71600f897704f6 0x210441c813910a1) (w 0x131209cc7e70036 0x34c1fa80ad030e 0x9ea0c3c01f019a 0x2ac0968977178a))) (q (q (w 0x2eec09641e1803e 0x1fc03e83e904c2 0x484014803d15b6 0x16fa0f8c0cb023e) (w 0x8d609683f3064e 0x169c11a84e70891 0x25b41bf8533132e 0xaea11dcbd50862)) (q (w 0xbc1f783c5059a 0x13140ea8aae847f 0xc9419386bb0dea 0x8ec11f812d046a) (w 0xa401e84a103c2 0x25b401781210062 0x68c0f88431023e 0x786065890d097e)))) (q (q (q (w 0x139c2508bd51015 0x54418f896d02a6 0x32c486803d0346 0x54c13080a682a7) (w 0x23c41928327038e 0x243401e81e102a2 0x124407280eb01d2 0x3340d180d3065a)) (q (w 0xf60658187003e 0x243c4b68a530989 0x33407381f503f6 0x32c5f740a7803e) (w 0xa1415582a681cb 0xcc405540e98742 0x7c1f080e881d7 0xe6c01385af0746))) (q (q (w 0x5540a8801d06a6 0x940e380390346 0x29c07281510076 0x3340d180d301ce) (w 0x32c01e8187003e 0x3f455c8986804f 0x7c06681a3004e 0x1312013c0cb007a)) (q (w 0x7c12b80a78c02 0x54e0d180e98682 0x54c0e3825b014d 0x27407181a30682) (w 0x32c00f80cd004e 0x38e18f8906814f 0xea4137835d0c0d 0xcc2a285bf088a))))))) (q (q (q (q (q (q (w 0x1c8a019c0cb0432 0x219c434850f0c2a 0x54e42a885910c6 0x16a4024861303bd) (w 0x125429c83a90ac6 0x54c13781c5088a 0xcc1248047005a 0x4e40e782b70572)) (q (w 0x10c41938309014a 0x1a4c0fb81c917aa 0x294c0ea852d1536 0x27c0a480e304b6) (w 0x61c01e80e1013a 0x53406680e501a6 0x25b400f8977004e 0xce06580a7063e))) (q (q (w 0xcc270802d1825 0x53407280e304b6 0x1f2019c027014e 0x25b401982611462) (w 0x29c18f80e50292 0x3340d1802701c2 0x7ec1234027803e 0x5044c380fd03ea)) (q (w 0xa40d1832701ca 0x32c08f896d005e 0xb9446183408067 0x4b2024c96d0346) (w 0x34ec04e801d0746 0x92412b8987038e 0x12448380cb0346 0x48408f802f0066)))) (q (q (q (w 0x33401e80270052 0x11e415540a7803e 0x4b40558285054e 0x97c19d80e1038e) (w 0xa40d1808300fe 0x47c01980490046 0x61c01e80270242 0x32c00f80d3019a)) (q (w 0x1e469d81c680ff 0x32c0d1834115b6 0x1e4073846e80f3 0x8c01481a300fe) (w 0x9c08f80330092 0x29c00f80cd007a 0x9e065835a8047 0x2432019c0cb1299))) (q (q (w 0x32c0e3403d8196 0x1e606588f48093 0x260a03fc0cb17c9 0x32c53540a78196) (w 0x38e06589c681c3 0xdda072c0cb091d 0x32c61740e78196 0x53606582a48273)) (q (w 0x25520a9c0cb05b5 0x32c65e41878196 0x71e0658272838b 0x112a065c0cb130d) (w 0x298422e809315d6 0x1624027836912f6 0x99448d4093891a 0x16f41808539148e))))) (q (q (q (q (w 0x1b7c3fc89630b3e 0xc6c3fd86a71002 0x95c49d8cd10fd2 0x73e127825b04ba) (w 0x15dc29c8c5d0fed 0xe6450a85950aea 0x1ccc3fc88010ff6 0x1a9c29887251a96)) (q (w 0x332c6688cc90406 0x5320efc1e300d2 0xc840918225019e 0x346468e87c10372) (w 0x9e42c0858309f6 0x1a9c3f186370dbe 0x1fe440087eb0fe6 0x1fb40ef8287037a))) (q (q (w 0x378a067c1d90ff6 0x29d20a6c6a30026 0x27b20efc3470692 0x245c0ef41e1828e) (w 0x2a6c3b6887a83bf 0x7c61a483430a5a 0x77a0fbc87710e6 0x5c0f841df802e)) (q (w 0x7c6429887710e6 0x7dc0f0c1e11041 0x78442941f183e2 0x7de29981e1802e) (w 0x3fc245812b10dd 0x8d61a38345187e 0x14d43948b0110f9 0xd1411a823b90ea)))) (q (q (q (w 0x1be40f088770692 0x178211ac82103ee 0xd2411a8265122e 0x214a11ac1e1068e) (w 0x21aa0efc23503be 0x27ac410423591de 0x8d40f881df0506 0x1b7443b83450686)) (q (w 0xd241a2823b03ee 0x20ea0efc1e110ee 0x126a0efc1df003e 0x15842f0835d086e) (w 0x7c61e3836683c3 0x83a0fbc1970f31 0x1f9424441bb8376 0xdec367800e841f))) (q (q (w 0x624400423586ba 0x86410d827c8477 0xb0c20a8a40847f 0x43c0058b76848f) (w 0x12342c48a61094e 0x9660ef84410baa 0x102c05e87b10569 0x24c42c982231852)) (q (w 0x1c9429d85d7099a 0x14b454d86930a62 0x1e8a139c1df021e 0x1c9c41a427f8c62) (w 0x20743e2883709f6 0x2f540cc818104fe 0x18040cf80ad07ea 0x9ac140c01f0dae)))))) (q (q (q (q (q (w 0x7c1a68cc6850b 0x14bc0cb8bf88513 0x33b42f982d10c8a 0xa243d38867083a) (w 0x218c41c8cc710d2 0x2b400b8281050a 0x49c11c4285803e 0xaa4001886904fa)) (q (w 0x5c41c8285001e 0x49c1c54017803e 0x7c13e8003002e 0xaa400f81250552) (w 0x207200bc281050a 0x604416883509f2 0x28c056827f1062 0x20ba092c26b003e))) (q (q (w 0xc543568595140e 0x2d144c0862f0406 0x441b893909f6 0x2914168861f0b02) (w 0x2e8440e87c51006 0x1c0c51089c31206 0x12ec14b86ff0e02 0x2f54092855d106a)) (q (w 0x20c413f819f0332 0x28c0c0826b0dae 0x77c00f80ad07ea 0xcfc0d480d08003) (w 0xe2c00f89d113b6 0x331c00b827d024e 0x7c001801f0002 0x162c51f40018002)))) (q (q (q (w 0x12b42528a73067a 0x2042001c1df0882 0x5e0d581b1126a 0x1ffa051c0010989) (w 0x223a056c001149e 0x1822092c001149e 0x225c09841a98002 0x77c30484cf0836)) (q (w 0xe1c06c42398002 0x77c00085250262 0x9f60ef8a1884d7 0x2bba13fc0011349) (w 0xdec15d42818002 0x41f1892a850b 0xc42d24289823e 0x86e10d852b0506))) (q (q (w 0xa963ed81850ff5 0xae410081cd0c7d 0x40ef80c10cb2 0xaa60008530854f) (w 0x238444e84530c39 0xab629d88d68557 0xad61228ab70681 0x232a15dc001099d)) (q (w 0x428542db8002 0x5b6000816c85bb 0xada0b5c00102d5 0x415942b78002) (w 0xae600082b88567 0x2b7a17bc0010919 0x426942ff8002 0xc860008a88862b))))) (q (q (q (q (w 0x352a196c0010a11 0x45c0433d8002 0xd1600085108687 0x14ca1a3c0010a59) (w 0x429a43498002 0xd4e0008a8a869b 0x121acc1df0c75 0x77c31f400583be)) (q (w 0xd960ef864086b7 0xd9e00081df1369 0x14021bac1df0ee1 0x77c1a7437783be) (w 0xe0e0ef86be869f 0x1b0a1c5c1df1399 0x77c339439183be 0xe860ef8634873f))) (q (q (w 0x15f21d3c1df0c71 0x42c443a983be 0xefe0ef876e8773 0x284a1e2c1df16e1) (w 0x77c62543e18002 0xfb60ef8c3a87c7 0x26421f7c1df1689 0x77c61443f383be)) (q (w 0x102e000847c880f 0x19c2209c0010cb5 0x77c2dc442f8002 0x10d60ef8d1c8863) (w 0x1d2a21cc0010d0d 0x77c44b444b83be 0x11560ef892088a3 0x16ea22ec0010dd5)))) (q (q (q (w 0x4287446f83be 0x11e60ef84f488e7 0x266208bc1df022d 0x77c397447b8002) (w 0x121e00086ec88fb 0x119e0ef800108cd 0x1c4a246c0010e11 0x4391448f8002)) (q (w 0x1256000873c8927 0x1d3a24dc0010e7d 0x43aa44a58002 0x46e000811a8967) (w 0x1daa13cc00104f1 0x441144bf8002 0x133e0008632898b 0x1a0a080c1df0201))) (q (q (w 0x44bd44d38002 0x1366000893e89ab 0x24c21e8c1df07a1 0x77c19744f58002) (w 0x13e60008666865f 0x286a27ec0010cc9 0x43b044ff8002 0x120600084808a03)) (q (w 0x1c82283c1df0dc5 0x448e45098002 0x8be0ef822e8a17 0x7720d3c001034d) (w 0x461641dd83be 0x1446000875a8a1f 0x12d228ac00114d1 0xda25ac00103be))))))))) (q (q (q (q (q (q (q (q (w 0x25a01bc1df0002 0x405940978002 0x4a600081288167 0x422291c0011415) (w 0x77c09841098002 0x36600080d88263 0x37a292c001149d 0x405a40df8002)) (q (w 0x77c0008226816b 0xd5e0008356844f 0xb82054c0010151 0x41f242e18002) (w 0xff600083fc87cb 0x2982295c0010cad 0x4323452d8002 0x14c6000896e8a5f))) (q (q (w 0x10aa0b7c00102dd 0x42f3442b8002 0x14d600085ea8a67 0x1ea2a5c0010c0d) (w 0x4181407b8002 0x1d600080748607 0x24e0ef80010125 0x17520efc0011af9)) (q (w 0x41c945558002 0x96600082588727 0x28a000c00104e5 0x8540514147828e) (w 0x155e0a387fa84e7 0x28c10a80e30489 0xd1434c82b90392 0x294132801f1096)))) (q (q (q (w 0x856131812b01ce 0x28c3ca80e31a19 0x22b41d98405009a 0x98c1a486dd042a) (w 0x235c3fd888b06ba 0xf0c55f421586f6 0x86c0a38214880b 0x11ec20288ac842b)) (q (w 0x294250803d0922 0x12ac10a83068437 0x85612a84970256 0x10166b881850771) (w 0x3343ed821b042a 0x2943fd801f0046 0x8c20287da819b 0x143210ac0a502ba))) (q (q (w 0x137c55483c902ea 0x8c12a812b157e 0x51c3fd80cd042a 0x5d609580e6819b) (w 0x22b46b8895f0235 0x6142c782ba842b 0xa243ed895f042a 0x3362ab80cd02ea)) (q (w 0x28a0bac0ff0771 0x1bc19642158e5a 0x3ac66f406f85ba 0x86e0c2832e81d7) (w 0x18c1e48a9d14fd 0x18c1e480e1003e 0xa4459b802a8513 0xcfc07184c31456))))) (q (q (q (q (w 0x7426d8437001e 0x9c0c383e918ee 0x103c20a835d11ee 0x7c09380d30242) (w 0x31540178d5d1506 0xae1e480630512 0x103c015825d143d 0x3841e480631aba)) (q (w 0x1032015c3c900c6 0x104a031cc9700f2 0x13e440040e1882a 0xac05142898f82) (w 0xcbe1fc84768057 0x137a19fc0a502d9 0xe841c543c984aa 0x101612e80a287d3))) (q (q (w 0x28a111c223080d 0x162c1e84217842e 0x2ec24183a9081b 0xe141eb87e48177) (w 0xc3c488862e881f 0x223c16887aa8923 0x13b41a187b8892f 0x18f2255c7af0f7e)) (q (w 0x6346db44c38742 0x1fea02fcd0500be 0x11d226dc7950316 0x296c1a4450d8506) (w 0x1144098455786d2 0x206c46489971406 0x3fc08d455989da 0x10041e984128ab7)))) (q (q (q (w 0x15861a486dd082e 0x2c1c383a10261 0x43c26588ed0802 0xe2c25882ba8803) (w 0x8e4258838a8997 0x362c3f4423988a2 0x1ef40c487fe8ad3 0xb4418a823a8adb)) (q (w 0x1fa211dc01f0036 0x1b4051824f019e 0x189468c85cd1a46 0x17fc1f18a1109ce) (w 0x1444399864b0be2 0x69c24a84930686 0x1f8c3f6833d068a 0x6c2b682d11a4a))) (q (q (w 0x62440081d90ff6 0x6242b68d250476 0x12ec24a406d803e 0x1292067c799135a) (w 0x2f5211dcce715fa 0x12962248493832e 0x7da288c1971add 0x8ec28884a50976)) (q (w 0x1bfc036818f0326 0x2eac59841f7867a 0x37411dc255023a 0x37603681f70302) (w 0x1e6421e84bb034d 0x64c00f801b032e 0x28a036c0dd00da 0xc543f0405980b2)))))) (q (q (q (q (q (w 0x1b467387df05a2 0x7c00d818f01ba 0x3760b980a280db 0x5ce0368d9d1882) (w 0x1fdc0c7c48d0ff5 0x34946db8057014e 0x1842b682d10312 0x7c00d806d02e6)) (q (w 0xadc0e48c8e80af 0x63c34c85751422 0x15c0528345092a 0x15b416881891a4a) (w 0x6c036817300c2 0x288c56d4057803e 0x57c154406d803e 0xd043d383090f7e))) (q (q (w 0x57e3d782611b5e 0xc940b9c4050681 0x12c3cf815f175a 0x36746db806d0302) (w 0xa5413d415f80ae 0x10dc2ad41a78542 0x99c64480da83ef 0xb9c150829500be)) (q (w 0x174124824b03e6 0x36dc00f80a304ba 0x7dc0aa405f82be 0x33720d3c29f034e) (w 0xce4050811b01fe 0x12840d38d09086e 0x17c3d580ab0956 0x36dc6ce801f0302)))) (q (q (q (w 0x1ebc3df84ed02be 0x1e9a02fc0570096 0x15c02f831f02d2 0x75a02fcdb71b3a) (w 0x1efc088826f09da 0x286184831f0f4e 0x2ae02b81691b6d 0x17cc24782170f6d)) (q (w 0xe343dc87bf09da 0x2840c080ab0762 0x1ebc3cf87bd00be 0x98400f801b0096) (w 0x15c6ce806d175a 0x6040b9406d9b6e 0x36743cf80a11b6e 0x1efa050c01f0036))) (q (q (w 0x28416387a1044e 0x1ebc3de805f050e 0x15c3dc806d0096 0x17e09e8c408097) (w 0x15c02f81810265 0x2d8c051404b8096 0xe9c36340578302 0x1f402a80a280bf)) (q (w 0x3ec00c803d0082 0x98400c82e50046 0x32a02ac1810096 0xd0409680ed181e) (w 0xb8c01f89ce80db 0x273a050c34102ae 0x1b2055c325064e 0x2ac05080cb8052))))) (q (q (q (q (w 0x2860c0804b00aa 0x369401f80cb02ad 0x13b46e5834105c6 0x1540c0804b0142) (w 0x90c05140a189ce 0x4ce09080a08197 0x604099803902ad 0x1164285403989ce)) (q (w 0x137a099c43704de 0x32dc1e0813300ee 0xc2419283270dea 0x6c27380a10072) (w 0xf9a01cc055003e 0x2ac37a83c10872 0x7c1848325064e 0x12203bc03900aa))) (q (q (w 0x1dc1a082e300aa 0x21a050c04b0302 0x54403f80ed12e6 0xfc011812102ae) (w 0x1dc1a0804b0142 0xa404040778302 0x9c0c3804119ba 0x12744fc846d01d6)) (q (w 0x3292040c12d0932 0x20401e80f100f2 0x61c0434081825a 0x1bd2050c14b01d6) (w 0x1b422280291af2 0x3b424c83310142 0x25fc040809f01de 0x8c00f834105c6)))) (q (q (q (w 0x1dc02a81810096 0x9bc0eb83e680db 0x32dc37a84450222 0x1c6c6e589770156) (w 0x1b41848325064e 0x7c00d803900ee 0x332c051403980aa 0x243c1718049063e)) (q (w 0x101402a804b0072 0x1d140c28cd08073 0xc5411e870c80ab 0x1de0c2822a80db) (w 0x5640dd40818072 0xc44054842b0ff2 0x1f0427d8ccd0ad2 0x2ae18984388143))) (q (q (w 0x1fec67980a10145 0x20412f87ff003e 0xe402586b900aa 0x25a44ca85dc80ab) (w 0x1fe2050c7ff148e 0x28421585390b42 0x1112050c26f0ff6 0x25dc13d40eb92ee)) (q (w 0x1fc431682550be2 0xc2419e84af0eba 0x15a427d80a101e3 0xc74116823719e6) (w 0x154184801f0036 0xca2050c0390f82 0x15401c80a103c6 0x2a407840558102))))))) (q (q (q (q (q (q (w 0x1f043f487ff09f6 0xd04679801f00ee 0xb8c0c080a304ba 0xe601c804b00aa) (w 0xb8c01c831b02e5 0xe6025818100aa 0x15605381c30299 0xb8c0de80230439)) (q (w 0x31dc0258181013a 0x6041b740778072 0x7d4529408198ee 0x60410e80f304b6) (w 0xe40118c768143 0x3c419980a081e3 0x20601c804b0102 0x1e0c3c5811108b5))) (q (q (w 0x1fbc1a440a18316 0x80c050893b1a32 0x157c1a082450612 0x3dc12d81f50942) (w 0x12c0c0821d01e6 0x4b6078803918ee 0x60409683330669 0x28c040803918ee)) (q (w 0x3d41cd849c8103 0x60403f84c101e2 0x20401c8c770096 0xb9409680a280ff) (w 0xe402583a3003a 0x28a03fc07f0102 0xf41f881511aba 0xccc63b808101ea)))) (q (q (q (w 0x604078807f01e6 0x3cc19d804b0072 0x12c0c080f100fe 0x2061bc802680ff) (w 0x3d63cd818b1001 0x4e2048cd6f0121 0x62c048412d8786 0x1fdc21581588123)) (q (w 0x2a6c3b680911a32 0x136c1a483470df2 0x4b419880eb0a72 0x157c1a083090282) (w 0xe6c013801d03f6 0x126424e843706ba 0x7c0ca809f00ee 0x1fc0c080f101f6))) (q (q (w 0x7601c8c770096 0x604024832701d1 0x3a601c8c7700ee 0x112421b80911a31) (w 0x3462048cbd5152a 0x105410184490142 0x4b4048899b1aa6 0x96c0788c7703aa)) (q (w 0xd2437c833d0dfe 0x504529801f0072 0x96c1a0890f0612 0x130401e80e90146) (w 0x1fc0c0801d0942 0x7601c8c770096 0x7419d8a530145 0xde402180268123))))) (q (q (q (q (w 0x76c4ec8d5d041a 0x60419d849d0122 0xccc078809f003e 0x74172804901de) (w 0x1dc63b804b00fe 0x7601c80f50072 0x5e40c080291315 0x53200ec04b003a)) (q (w 0x79c4e240398942 0x12e38b80a28087 0x28a03bc3eb0145 0x39424f407f86c2) (w 0x8943174091893a 0x17242e581b90a52 0x17f431183ef0706 0x109436a84c48143))) (q (q (w 0xb3c16586190142 0x12544e187330e9a 0x28625482a9067a 0xd0a029c05301a5) (w 0x222446b84e11b0a 0x27c0a081870066 0x3ec07984a100f2 0x7c03e808700a6)) (q (w 0xb941308019003a 0x60419383251772 0x22ac6c283508067 0x9c23584df04f6) (w 0x25dc0298021073a 0x7c424801d001e 0x237418f88610612 0xc9c1928bb904c2)))) (q (q (q (w 0x3f407988db14a2 0x53c0a481430082 0x2ee417280190066 0x660c08325064e) (w 0xfc5dc82e302e5 0x8600c86b90302 0x1042019c053150d 0x1c43fc8063046a)) (q (w 0x212401980f30366 0x34a018c031003e 0xce00f80f70232 0x1e401883431111) (w 0x56c27380330942 0x2ee404e88d70426 0x740c08adb0682 0xc601080190d72))) (q (q (w 0x9ea019c0290105 0x21844bf80c10e1a 0x212408c811f0ff2 0x240c30e85f1058e) (w 0x112438587030d32 0x139c26b8033082a 0x7c0c0821302b6 0x236c25482c70042)) (q (w 0x2ee412f801d001e 0x6435c803105c6 0x139c01481568067 0x61c44488d70686) (w 0x27c0768c0f010e 0x2ee4254825f0066 0x60401882e311b6 0x6435c801d001e)))))) (q (q (q (q (q (w 0x3440d940198042 0x361446b83431112 0x1fe4690818118fa 0x7c00c87b70312) (w 0x12f426e4019803a 0x2cc443f80a5005a 0x10a422484e71b0a 0x265c377800f11ae)) (q (w 0x64c3db801d0692 0x643c9818b0ff2 0x6600e800f072a 0x235c1a180dd1111) (w 0x1e4c63e88ab09de 0x1f640c086530322 0x7400783950032 0x226c59288888033))) (q (q (w 0x235c46e84a90166 0x65c3ec801911b6 0x65c3ec84ef0576 0x67400c8c7d1156) (w 0x6a421488d68043 0x8601087930032 0x5e2018c3951135 0x12a444d898b0052)) (q (w 0x186a019c19d11b6 0x1d422585b51aca 0x8cc25b83750b92 0x6445c881311b6) (w 0xfe23188d7119a 0x46a010c0330041 0x1262019c3b917b2 0x293446e40418046)))) (q (q (q (w 0x1d04020843700a7 0x2124430826f0552 0xd6c4f94063803e 0x26ac177830d00e3) (w 0x327408180bd016e 0x1d403187d880eb 0x7c424881310c2 0xd1433480210ff2)) (q (w 0x1d04029406391b6 0x3082029c4370552 0xf6411484310866 0x18a414084b70962) (w 0x17cc190853108e6 0x1ac45588dd1b0a 0x10421b805304ca 0x236c01080191172))) (q (q (w 0x18c19e875d0dfe 0x14e167861a8083 0x12c423e80c907c6 0x13e452f84fb096e) (w 0x22e440985f30936 0xcf43ae874d0032 0x1f6446e84fb0156 0x236c00f88490082)) (q (w 0x18e25988888083 0xb3400c88d70a6e 0x2372035c0410942 0x233446b842f0be6) (w 0x10425088db00d6 0xf0409183c88083 0x126c2738d850fb2 0x1ae46e80190576))))) (q (q (q (q (w 0x1cdc20e803f0865 0x12c41c586b10a82 0x23740358623096e 0x11fc42480191172) (w 0x8cc46b854511b6 0xcf43a687330dfe 0x7c46683471536 0x1e2411c403f8082)) (q (w 0x1ae19e86ff0eae 0x139c035813f1155 0x12dc0a688890866 0x6445c88130942) (w 0x843fc801f1092 0x218401f804111b6 0x22aa035c33d0dfe 0xf402383bb0a36))) (q (q (w 0x22240a680551352 0x1ac0d484b3082a 0xfc01087f90032 0x235c1a4864910c2) (w 0x222405988dc80d7 0x64011802b0fb2 0x18a03ac8d70042 0x1d42908b110942)) (q (w 0x10446b801904aa 0x8e41dc4063807e 0x104c36e84eb0802 0x12cc20e8349096e) (w 0x6445c88131112 0x178c3ec407591ae 0x10dc57080ff020a 0x128400c8b110a86)))) (q (q (q (w 0x1c2c334833f029a 0x12840238d850546 0x22ac03a814d00aa 0x10401f806b00c6) (w 0x7c424801911b6 0xc1201fc0210ff2 0x11c07f835d01b6 0x26cc5e886c108ee)) (q (w 0x24a438586ff0cd2 0x1f6400c831f11ba 0x226c06088ab08f6 0x1fe400f8849007e) (w 0x361415140418042 0x2184326865f0dfe 0xfc44d80190082 0x843fc801f1092))) (q (q (w 0xfc44d83951156 0x15620e84128083 0x1044448d8511ae 0xc2c02140418032) (w 0x1a8424882b90ace 0x26844e186930dfe 0x26dc33086630cbe 0x10e13780c10d82)) (q (w 0x1a7418785b7069d 0x2a9a031c2d9138a 0x128c2538063051e 0xae42b382a303ce) (w 0x270c34986ff0e1a 0x9bc33086630cbe 0x1ae19e875c80c7 0x6e415c800906b5)))))))) (q (q (q (q (q (q (w 0x25a4385830f0d32 0x236c2b382cf0596 0x4340318bd100d6 0x9bc46e80d50086) (w 0xfc44d80c110c2 0x7c42480210ff2 0x10e40988b90032 0x1a5c4cb856711b5)) (q (w 0x9bc00c80430cb2 0x1fe400f884910c2 0x10e01f889b0042 0xa5c1c2800b0fc9) (w 0x3044d78ca300c7 0x265c37789b70a3e 0xe5413786590d2e 0x218400c88b91026))) (q (q (w 0x843fc801f1092 0x10c27b803f1136 0xfc018406b91ba 0x105420888888063) (w 0x11dc14b835d07f2 0x198c32f89b10dfe 0x11da03cc0470032 0x1bbc4cb8ca300c6)) (q (w 0xc403c86c10692 0xfc44d80c10032 0x22e440980210ff2 0x10c27b801f1092) (w 0xe1414b403191ba 0x13dc22583d108ee 0x441ca847680c7 0x212401f889b0182)))) (q (q (q (w 0x1e601087f9003e 0x1a84187830b0c85 0x79c031807907e6 0x1a4c4d886ff0572) (w 0x1984331865f1342 0x10c035803117a2 0x204c430826f11ba 0x226c06080191172)) (q (w 0x1fe400f8849007e 0x139c2b340318042 0xc7c09188db05a6 0x226c00f80190346) (w 0x10e0208031007e 0x1bfc02188570fb1 0x226c00c86c10cbe 0x843fc801f1092))) (q (q (w 0xaea021c03f11ba 0xfc44d80190952 0xc7c169406391b6 0x139c27d87d90346) (w 0x237402180ff00c6 0x55a018c01f0062 0xc7c0918305004a 0x96c1a040258346)) (q (w 0xec5dc404385ca 0x27405181a30086 0x1f640d1815502ae 0x3aa01dc4e709f6) (w 0x28c12d8a531a5e 0xec19383251772 0x13ec3ec8025003e 0x5d4020803109ce))))) (q (q (q (q (w 0xfc44d80c10032 0x843fc801f1092 0x3fc27f402591ba 0x1c2c33486c10063) (w 0x9400c82a30082 0x1fe400f88490182 0xe5401f889b0042 0xfca010c03f1136)) (q (w 0x8404d4025809e 0x6425988d68043 0xee01588890042 0x22ac00c832111b9) (w 0xee2010c0210076 0x2c205403b821e 0x9bc15c403f8012 0x2e424183a88083))) (q (q (w 0x18e10580a28087 0xd2417b86ef065d 0x35440bb406b8352 0xc5203ccd0306ca) (w 0xf5c107407d896a 0xaec37783850016 0xd2428083b905ee 0x155440688a50352)) (q (w 0x220c404840e8107 0x2c03582bb0352 0x1bbc24483b905ee 0x92405140878692) (w 0x1bbc04384768137 0x1acc09840878692 0x1bbc1b9838503a6 0x2761a482bb0352)))) (q (q (q (w 0x27e00f82570375 0xd6c33c40ab8146 0x34600480c983a2 0x1c3415c82cf0191) (w 0x34e1a2869904de 0x21a2020c0c10081 0x35642c8b7b0642 0xe8428381311289)) (q (w 0x2e405f836481bb 0x27412c848707a2 0x10c2068432813b 0x39621281a88173) (w 0x1d041208a370139 0x96204ec4410552 0xf54120809d0182 0x3c22082a90e82))) (q (q (w 0x3a64df8302813b 0x25d2075cb7b0a5d 0x120423340ed8d82 0x15dc05040ef8952) (w 0x236c20e84fc81e3 0x223c45888e111a6 0x3de06083b881e7 0x20f207dc1d90511)) (q (w 0x223a07cc0c101f2 0x223a07ec4330ace 0x12a440c88d30126 0x10dc0f24105810e) (w 0x46e29682650233 0x1c42021c04307a1 0x2312096c54106ca 0xfdc16141339aea)))))) (q (q (q (q (q (w 0x280c11c41398826 0x1e2442d88671072 0x214209ec349132e 0x4e45a184ed0ab2) (w 0xd24324816b0772 0x37e25080de8273 0xd4a09fc4b10721 0x21842b3851307be)) (q (w 0x13b4494885b10ce 0x4440878dd30f12 0x24b41fb8514821f 0xe601c800e8283) (w 0x2dea0a1cb7b1251 0x5320a4c4a1029a 0x13dc20c414b850a 0x1b7406f414f882e))) (q (q (w 0xd141a481a90cd2 0x106c1b183fe81bf 0x1c3c1ad8435009e 0x10dc1d585e10a7a) (w 0x163427384df09c2 0xfcc0a783d082a3 0xcf41dc804f0dfe 0x218a0aac2f700d6)) (q (w 0x55202ac85500aa 0x206442788e90182 0x3f44704157918a 0x107c06f40fd8ace) (w 0x153c2a88b2a81bf 0x10dc2548ca282b7 0xe4425881dc82bf 0x1ea0b4c14f1406)))) (q (q (q (w 0x359430d89d503d2 0x17cc47c81690cf6 0x10b4020417384de 0x139c07f83c882eb) (w 0x5b20bbc2bb0772 0x39c007416d817a 0x12a401883b8830b 0xee20c4c0c10063)) (q (w 0xd92012c2f7004a 0x64e01280bd016e 0x3a0c4c189001d 0x14d42f441a78792) (w 0x193c35b83b68377 0x6f62838051012e 0x1ccc25884b706e9 0xcf402a84b30387))) (q (q (w 0x218c42a841d10b6 0x1be4088813880ab 0x16c42ca41398692 0xafc26f41d1840a) (w 0x134c31584e705e2 0x10ca0e9c0ff0be6 0x6120eac41d0802 0x161a0c2c0a50182)) (q (w 0xca0ebc43309ce 0x76e27683210942 0xcf425981c30825 0x245405f80028387) (w 0x19241f08369016a 0xd2437c86ef0dba 0x13542568aaa8007 0x122c2ab8165009e))))) (w 0x162c05ac01d001e 0x3c1b485190766 0x1dd803a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1304750141783338864900972575304476807391338523),(1,2454456319384417372527687511588895),(2,220454363217926),(7,1753174),(9,14161666199),(10,968391028141899890),(11,1612415116274950179),(12,15704342561),(13,12214255649),(14,1761313),(15,183),(16,1917034),(17,10604486807),(18,123615579906890551083130902),(19,14228750536),(21,1794255),(24,8080218887670598983702),(25,65289926773522866186215450),(26,199018853261347),(27,15053106176229534007328),(28,127007485272150),(29,409845160357314579),(30,119311441690777),(31,517972787932028935),(32,93695994163116321102151711),(33,55497297285360226941985524556241297431),(34,1010262439420710375717817466898),(36,12081004712),(37,129205167005838),(41,13872496542763148828713),(42,510087515811526277630972608544),(43,10671595553),(44,10671497359),(47,179772432990214),(48,13892837533),(49,1532077),(50,8486434619096563007647),(52,1058449279075877039),(53,3247018813573319352342),(54,6288079354822128305727094372368439),(55,63473070155292609173970966),(56,3910907925651811090438),(57,124259041951827),(58,70729761051008010191036447),(59,102816552271987),(60,267897818497450872452845131512372643123698294908403718),(61,93702598165047054264844328),(62,20771641892938202267179996304565002274),(63,1532049),(64,1040449725651321031),(65,65890700316498841330507798),(66,837755302262030369),(67,7600454922966447415318),(68,986406528108871734),(72,968387732626915470),(73,2312449737668424247267662166745110),(75,409868250168680467),(76,12618117938602933084182),(77,11812552846),(78,36225803781362843976263949142540419103),(79,129208052736173),(80,2535600816101957642308332955123745),(81,174),(83,1040449725315334286),(84,563016481592795165),(85,15772467373),(86,711616575249317918),(88,12322934004626561294350),(89,563012081130143773),(90,3858193633127226449722118804272057370617831450),(92,32156760399552265818107080191831995882249927254039),(93,55497297295264351977437296352259489815),(97,118477903405421912725274630),(98,15772278959),(100,3763315956464601939974),(101,96768433111182),(102,118210050277488),(103,5608458773932340879376),(104,3763315956464601939983),(105,2454456319080673122451258565869574),(106,981902378993664032),(107,34760011924706101771321366),(108,481935193277063238),(109,113812742430862),(110,479136349998588107522163161915276677734406),(111,968317352741691409),(112,14026506272),(113,12081045679),(114,62128313147424),(115,986406526230118514),(116,117661570089014),(117,963883582437670944),(118,470998320466051795553780915749505871372314),(119,20106885910747251276208120742554107935),(120,2535600816101920748820185536020513),(121,8634112174270958207063),(122,86871083286561),(123,391843406298734618),(124,4766908536861892264854642502131735),(125,927828395126161438),(126,1585380324706803744),(128,1012721392360838498943123038222),(130,569514681957248100459239170070),(131,936862535235526801),(132,37783396492986988374745143),(133,940939013525403961419945697309),(135,58490778438181629283952114226503606299),(138,6369444191570174390306302847287351),(139,27202970916779489044348934),(140,124256760250451),(141,8338441779507691413526),(146,927789357363478560),(148,2089335804690251615226250368565254),(150,4206335084794386464774),(152,1747451637243011144),(153,25233760344),(154,1585317102519705677),(155,13208386729564038815782),(156,65893172193711121057972255),(157,8486344543255389225080),(158,3772978823959487820298184087035927),(159,15053088154683460649032),(160,856692290581868048629763358735),(161,106393368170289171337265184),(162,8634058098081557733406),(163,1532063),(164,1040445325859037242),(165,127008761372879),(166,127008090284239),(167,1585335793613381664),(168,2268343350421759632948175033730857098039758137924851589138),(169,69823546729544850863652978),(170,2535548814761367306961288754880534),(171,55010552402899919991734303),(172,1040418382992457758),(173,202317723639887),(175,12618523272465000882207),(177,37783101309053011197427729),(180,123323420671536547930693664),(181,1288047087694594062),(182,10551785325735635435527),(183,10551893411576601034759),(184,927820696128839695),(185,2329674610875849718434203522758523196179899132097599914016),(186,6288118973741781913952178510684191),(187,66196621237311380601954326),(188,118208171557017),(191,711617125005131806),(193,102816082419832),(194,8080367521303252688919),(195,116562259992721),(196,8080637741129185624095),(198,129204428857489),(199,5829716119477885009950),(201,123615579906902096089448479),(202,86871083253793),(203,10671595665),(205,188030649950359),(208,846820507706706249576388157522),(211,990912324880449622),(212,5906235424),(217,113810125013137),(220,14905419600110310195234),(221,579425459663894030720105799722),(222,17614116836565684591598752830993850374),(223,65893172049582187274821654),(225,2515318406498379772378627927826464),(226,1058466322848104590),(227,1058472368820052110),(231,797233351915683870),(232,13356005718149585920045),(233,7708231791210006797421539622346779),(234,479173070185665277520967287650713998712859),(235,871580820129452313877412438048),(236,113260301525022),(237,7932662951678455308314),(238,3858483556694748086393184231991066363693359130),(239,819705165866516512),(240,61484056442545548688442607980019204146),(241,103916399476766),(247,119309226369078),(248,8670956121173276180594),(252,4612194984015730008106),(254,1040455770481967273),(255,120408268603551),(256,1819518574713471015),(259,10552501410720838311962),(260,163834346438699),(264,129207784661167),(266,129205166981262),(267,15772115115),(269,3689758674745876013085),(270,55616786528941771532173456),(273,490924248106418182),(277,1277980),(279,299611715936415142285970522137),(280,932347938948333688),(282,8523328116583991533599),(285,986406526565720178),(287,1925291),(288,203417369329699),(291,856717076402198422209696505882),(297,97318524092432),(298,120410953375858),(305,102816485367922),(309,117269752556261899925921871),(313,1532075),(314,126457730261174),(315,15772434607),(316,4612231016111888105551),(318,247614305093061503704348508178),(319,129205167079578),(321,129208120270962),(325,8043708259925788049435),(326,921139219441970303187357958226),(328,963870386419859479),(331,193519952724000),(333,1017933926738862194),(334,109412029908202684592807978),(338,86871888494625),(339,51509958133631061579194132508990234642),(340,416),(341,1693471115353915448),(342,1053905542240329827),(345,1396146674501828646),(346,777481961752963220729441509426),(347,1396146674501730326),(348,1396146124410372118),(349,6174736416),(350,777488611213829415970521333810),(351,13651540942794041221170),(352,13909362977973501091862),(354,7600743172038122463310),(358,15705333875),(362,129207382007967),(365,517964540790104090),(366,66528238829624),(367,1058470167984726170),(368,544997684231725112),(373,104580717454789896468922394),(374,129207784276138),(375,517946946456313882),(379,17594266599438),(380,1414163272303001626),(381,1414163272302936090),(382,32438948806682),(383,10551929440923711389721),(385,113261912195126),(395,14362312793),(400,68725584363552),(401,1053955570891857998),(405,12987503236669072605216),(406,30790016974870),(408,119860996235379),(411,114856586921469712085499964),(414,413),(417,62128581705807),(418,432),(419,420),(420,428),(422,424),(427,1053929183887818782),(428,218255339962374),(429,222653386473478),(434,224852409729030),(435,123623216985037856403873806),(440,12027664488512367419398),(442,500916249596007452945182747866694723174472),(443,307039356319764441765379637276),(446,711647914283884559),(447,15436898419),(448,1017933926604423282),(453,1747451636638908488),(454,6936818041613542752371),(456,1837523629186318408),(457,522480784801194034),(459,124259646742642),(460,1053929182612791326),(463,1769969634775760968),(464,213857293451270),(466,981863889644036127),(467,216056316706822),(470,8670987648570161225843),(474,1486237360491970635),(476,17594266632214),(478,118208171581593),(479,63140865398124028221031242144504447048),(480,8338914727845095194738),(482,309519165997517732022256468002),(484,990912328974418034),(485,13893189830),(488,1837523629521952844),(493,3383355),(498,4612203994514123972650),(500,30226244885683268952932358),(502,14942272545964605792262),(505,15089702383366206349318),(510,8043492048657747632158),(513,1504246261309030414),(514,1450129),(515,261232970529128454),(516,1040455772025569454),(521,6174670880),(524,193520221159456),(533,563012083009683516),(537,1585329197416046624),(538,1824026575273435208),(543,1040455773099507878),(547,12470404365078758055954),(549,1837537374155546696),(551,1099002568590942322),(552,1751930493898842135),(553,66528306159728),(554,14351832620417824284678),(555,725166411156275228),(557,32989308600346),(558,517972787932512298),(563,307045703955184262902748741664),(564,1558295504352665629),(567,37480722275694266527842348),(568,119860592590929),(570,1017928976990388338),(572,1837523629790265373),(576,4612095893826194112543),(578,1540278906820018198),(579,50032946708506),(580,1540279456911474710),(582,544997684231733304),(583,563013732679901276),(585,113260369256529),(586,66527433523256),(587,927825091356991543),(589,68725382578205),(601,62128313196576),(604,13356496664934795034666),(607,10551893412126692392977),(609,30225064149929771279728646),(610,66526628208720),(613,117270269065095413030780960),(615,579418203378434868471830667290),(616,1585329197147226129),(617,563016481593196636),(618,463919145969901590),(620,563013732679901244),(621,86871083188257),(625,986403780672307293),(634,58830449360938),(636,68724845707293),(639,8080367507011749019670),(643,2877845207782699163654),(644,927827294809686048),(646,8671010161618616500338),(647,837753099749113888),(650,563016479982411856),(651,1585329197147217937),(654,12322888959833724805134),(656,986407080079573106),(657,563012083009577008),(658,66526292607008),(661,68725382553625),(662,47834259308566),(663,927843783725760544),(664,68725584298016),(665,517973337956999210),(666,69521277926230652866912298),(667,1040455773166624883),(670,194620672491619),(671,194621209362531),(672,194621209395299),(674,15705358563),(675,8670956114024571551858),(676,13651644583309428523058),(677,70730646787462470421659686),(682,517963990832963606),(684,8701453329566956643176049119846423),(687,842269898684211353),(688,43435876941838),(690,827042477460455760500823244872),(691,1585333595462623264),(695,6936818046562150465651),(696,6936818044912748806259),(697,409871550515511325),(700,986406526565662834),(703,13208413748962376736809),(712,1058472368484507807),(718,846817485871673480282282582086),(719,129207784399023),(734,102816485294194),(736,15906472108),(739,1504313883555913742),(748,7343088965789655503642497999257626),(754,4612167953620597448730),(759,119852807954519),(765,102816082641057),(769,13724918087124272185396),(773,13577515286163439878174),(774,108203325485551235583762470),(775,16443408564),(785,1657393389933232205),(787,113812741693455),(798,14315123789751604543522),(801,15089887040847405711394),(804,3514655),(805,3547451),(810,4464621029224211488785),(820,3547423),(826,12987232991552560046110),(841,3449143),(842,15772434587),(844,3547447),(847,3350841),(853,819723859510845494),(857,3187015),(862,3318099),(864,10551929453568162258970),(871,396364600662482975),(872,118208171548699),(876,3473467),(878,3514703),(887,3514711),(889,27506087995559712257204238),(890,124806650757288),(892,3514715),(893,1585380328733376544),(894,11585118278274758623261),(902,11437499272096421175318),(908,10738720918),(911,297137346941367964621597106216),(914,3416427),(916,3481963),(920,1585335794216992797),(922,12987489725870190493728),(923,59485062437019639940397353020015870024),(939,409860003831472150),(945,1000289707918863523600560095266),(946,103366957998188231465033759),(950,13208413754460270772294),(962,1558361475721683018),(964,1585317101915709472),(1010,247616118444883924500303011846),(1042,12987070839973459787793),(1097,7261682063566961941832633420562511),(1098,113647513257681019443019806),(1102,14362214489),(1145,196819561537571),(1148,14020088509751536082989),(1151,10201464921),(1154,247715023680618510),(1164,8486484160886587252763),(1172,1585335794418778144),(1173,102815746990234),(1174,1558314196654440474),(1175,118211393167510),(1177,8043600158136333500446),(1179,126453501706321),(1181,86871082934302),(1182,33853022344527157685223464),(1184,3481959),(1186,1585329197415661585),(1187,1058466873409683663),(1197,1035945575932575886),(1202,1558295503815794717),(1208,14020088512500382261301),(1221,968361891486441614),(1222,111613048217770),(1223,932341340871843994),(1227,3514721),(1232,3416379),(1233,981886980864598043),(1235,13651153631026661310514),(1236,1040449725382910154),(1237,517946396431958042),(1245,119860592615502),(1247,117659958714422),(1249,3416445),(1263,1062978718233223343),(1264,12618036865563303231567),(1265,13577857593820316500016),(1267,846853145309220564801958363154),(1271,3416411),(1274,102260017848378),(1275,13872496542763753201720),(1279,13208413754460270542886),(1281,1585333594590093344),(1282,8633787858466026315806),(1284,13577839566227331530800),(1288,1035914785915191329),(1290,13577857593823336398878),(1298,12322906976431257542670),(1299,3449203),(1300,702645112874147868),(1303,103366643761295),(1307,8043618185727237677083),(1313,6862832853051513225232),(1314,1693419988129865753),(1315,86869271273502),(1316,8634112156672665083962),(1317,8634112154473641828406),(1318,13651153631026661179442),(1323,1058470171944542317),(1327,1711436585663037469),(1331,13872496541113814548536),(1334,96216797241383),(1351,927808051544481870),(1352,14020088508102268911676),(1354,1035946125889749142),(1356,13577366650333239574576),(1357,3449191),(1359,13960339611),(1360,96768768606367),(1364,120410617782426),(1373,87971601793169),(1377,102815948423322),(1390,118208171548814),(1404,14765744338),(1406,14631010397),(1408,13356005721448725102666),(1416,1040449725517127830),(1423,1657386792527913033),(1425,986376289995956366),(1429,1657386792527921231),(1434,129207784677578),(1441,14630715485),(1446,114363102478481),(1448,127005338452137),(1462,129206576603281),(1469,117660227149882),(1493,120410617364623),(1496,1630361895557636173),(1498,222108463186019),(1503,114852565094406983399596124),(1508,103366643802269),(1514,13825605713),(1525,14362542169),(1541,13577366650333239771215),(1548,932333094467485841),(1552,32040223946947669793529928),(1570,102816485294234),(1572,14020088505352482938909),(1575,120409073991837),(1579,1035927981598785678),(1581,124807925784691),(1583,12214255646),(1584,711654509138894875),(1595,86871888756769),(1597,8523413693780991590574),(1598,120407261962385),(1613,13651113095330943262770),(1617,12617969311018801094687),(1619,7600896314770914394139),(1622,1504264403250921486),(1629,96768768688283),(1648,10469744731),(1651,85772108242972),(1654,102264782659642),(1670,102816149790865),(1676,119857371389982),(1681,1058472916629209118),(1682,86871619870750),(1685,109415461452999943349174379),(1689,534855083523247076908274466960),(1691,113261912137782),(1698,101166882226237),(1700,85771571306524),(1703,96768767614991),(1706,1035941172315086919),(1710,11812593819),(1711,127008760987814),(1714,123617129618052973334986786),(1719,119856431865872),(1729,111829881506892948957519927),(1734,13872987473606244515896),(1736,86446239720618523787264014),(1745,981886981401468955),(1748,10201563225),(1749,10469965917),(1750,113260167405646),(1752,10469900381),(1756,128656685768782),(1769,981886981669904411),(1776,111229809129357254522101808),(1785,111229809129357253850562576),(1794,108861315989585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456489 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7961a583d706e9 0x59405f80790a39 0x1b7400b81dd09aa 0xd1c54d83490df2) (w 0x1e600e800f0886 0x121404a83650089 0x116377864902de 0x4d44f080790169)) (q (w 0x7400784a90006 0x1be4377833d0dfe 0x91c26240038692 0x25626788ac80f3) (w 0x2d642c853110d1 0x5b205fc9f510a9 0x25c1d04135809e 0x104c1d9826b06da))) (q (q (w 0x2fc43081a901b2 0x216c403885f10aa 0x59659a84e0812f 0xda404980b90965) (w 0x216c42f8863017e 0xd2436e833d0dfe 0x5e1a38a9b002e 0x6c440981f91035)) (q (w 0x53c0214093835a 0x21441818d3702aa 0x20f44218839100a 0xd2436e833d0dfe) (w 0x79c0d580c88087 0x222408587cc8173 0xa5c49484708193 0x1bfc0b488b282db)))) (q (q (q (w 0x2294406833d004a 0x1d5c45888810eae 0xee437f810e83bb 0xfdc3c2410f867a) (w 0x14c427684750df2 0x2164434834905ee 0x216442a810f0506 0x5a2087c01f03ba)) (q (w 0x203445288b30326 0xcf437f81391162 0x22420eec01f0327 0x774440828b03b6) (w 0x4f442a41e782ba 0x79c0f4c80710b2 0x22ca087c01f021e 0x2034452888102aa))) (q (q (w 0x1ac42a41558eae 0x3c060815516f6 0x4e441c410f821e 0x43c09cc841107a) (w 0x24069410f803e 0xae46d1810d101a 0x1a4c17b83b90eae 0x1ea0aac26f068e)) (q (w 0x76c18c81b50596 0x77444788830436 0x11441d386a90cee 0x26ac17781ad0442) (w 0xd1c349855d0222 0x1ee05e80b704de 0x3c03d81931101 0x157400f81550182))))) (q (q (q (q (w 0x4c4265407b821e 0x4d409e803b0742 0x216442a8a030f12 0x1ec42d880710ce) (w 0xcf41a486ff0c92 0x7c09c407b803e 0x5ca03dc07b021f 0x8240b8837d0f1a)) (q (w 0xd64124867f04ba 0x6b41018221008e 0x5744d582ef02d6 0x1d3437f80bd016e) (w 0xd2432483db0eba 0x4e605183470d26 0xe2c2fa85f911d1 0x100c22a85530836))) (q (q (w 0x10dc1ae82410bbe 0xd2436e8499093a 0x23a209ec347144e 0x112c1c885df0bea) (w 0x106c40a83f30fca 0x12cc0d482bb0266 0x59c2b0813d0942 0x2f4052855d0272)) (q (w 0xf6c3a680df04de 0x5a209cc347144e 0x216c09ec86906ca 0x2dc19e86ff100e) (w 0x3c09c8867017a 0x113404041398182 0x94a040c499093a 0x7240d5824b01a6)))) (q (q (q (w 0x13c08680a30572 0xee43498047009a 0x1574137834705ee 0xae4138813c81a7) (w 0x1e0c12e824b0392 0x11c026804f0146 0xd1c17b86ff0d26 0x219c403885b067a)) (q (w 0x2aa2026c13901a6 0x10dc24c803d0242 0x223c44882bd149a 0xd1c513885504de) (w 0x3c3d583450c96 0x57405280c1015e 0x34201ec04d00f6 0xcb415c810d059e))) (q (q (w 0x1a4c01e82f70772 0x2154404826f068e 0xf62ae804d111e 0x128415d84e715f1) (w 0x1ec05282550a42 0x136060800f007a 0x55a027c02301cd 0x13c007806b0952)) (q (w 0xee407f81030456 0x13e03d815d003e 0x3fc27383c916f5 0x2fc1dc84130352) (w 0x13401e807b009e 0x12842818152809f 0x9540bb83c91552 0x3fc6538031001e)))))) (q (q (q (q (q (w 0x13c447815d0772 0xf603d803d009a 0x1c3408680b90571 0x1414270404d84de) (w 0x21446ae80a90f8e 0x28c1e1801f04ba 0x20f406f80810f02 0x29400f884f03de)) (q (w 0x7c41c807b01d2 0x5a4428404f807a 0xcf437f804f004a 0x20e4421883d109e) (w 0x9600f803d100a 0xf4012808901d1 0x14da012c01f00f6 0x10dc13785e10a72))) (q (q (w 0xd1c51380a51622 0x13a421383e8807b 0x17401e88590f06 0x289c12080bd016e) (w 0xf5c5888437068e 0x29405381a90576 0x304007814d0942 0x17cc6c8403d804a)) (q (w 0xf463d85390bb6 0x289c099816b1b46 0xd241a3874d0c92 0x12840ae801f067a) (w 0x11c0a68b11086e 0x294060800f014e 0xf6012802b004a 0x128420884150351)))) (q (q (q (w 0x20a027c14d06f6 0x368c027800f0952 0x9417b83b9008e 0x189c0d4403d807a) (w 0x92027c23505ee 0xf601e806b8056 0xac00f809d1081 0x7bc0a683f50aba)) (q (w 0xf601e801f004a 0x20e4420848110a1 0x3c012802b003e 0x1bcc1d583ca80f7) (w 0x2c444208047086e 0x1ec1bd8089014e 0x20e401e8025014a 0xc451b407b803e))) (q (q (w 0x206427800f0772 0x1ec0408089037d 0xf600f8839007a 0x30401284a9009d) (w 0x1d5c458803d00f7 0xf400780c100d6 0xf403d800e80d7 0x26a2035c06b10ce)) (q (w 0x29420a80a7005a 0x128401e804f0352 0x96012806b029a 0x22c2016c2c5111d) (w 0xf62ee88b30be6 0x17cc16882c11489 0x13e45887af1166 0x270c4f789a10191))))) (q (q (q (q (w 0x14b422085ee80d7 0x1ee060835d046a 0x20e42c81490aa9 0x3c1a3869302e9) (w 0x7c012801b003a 0xf66c1803c813b 0x20c137809d0a72 0x3041a3807b144e)) (q (w 0x74007801f0036 0x1f9203dc02b004a 0xd7c1b58ca307a6 0xd2437786cf0686) (w 0x3d429c89a68107 0x96c12e8d5f032a 0xb1c02081c9056a 0xcb43498a270c96))) (q (q (w 0x5741378347068a 0x7c00d80c10302 0x1f204ec01d001e 0x219c5bd88690be6) (w 0x216c403885510c6 0x9400d801d013a 0x1ee051807b003e 0x46a03ec1110749)) (q (w 0x36c15c835d0ad6 0x97412582490392 0x1761a3869300ba 0x12a402382351c09) (w 0x3d43c589050a2a 0x62c02e807d032a 0x7c00d80c102ba 0x28c012801d001e)))) (q (q (q (w 0x9da02ec02b00f6 0x149c215409d8506 0x328c178889d062e 0x11d40e484370572) (w 0x3c00d80c1087e 0x72415a40a7803a 0x1a4c19682b9058e 0x2a61a2864b068e)) (q (w 0x14b465184a304f9 0xebc2a884e5086e 0xbd42cc85950756 0xd2437780c1035e) (w 0x43407f82a90e4a 0x3d454c84da8173 0x326127825d17aa 0xbd429c80b90971))) (q (q (w 0xd243778019014e 0xaa439283470d26 0x29e00d801d001e 0xbec05cc2c71a89) (w 0x9240e48203056e 0x60448280470496 0x192c1a386930182 0x6c00e800f068a)) (q (w 0x29c05440d1803e 0x32406881810182 0x74007833d0e66 0x17403d801f0036) (w 0x94051801902ba 0x32b42f78082814f 0x29c4d1828b114a 0x6bc06881610222))))))) (q (q (q (q (q (q (w 0x1ccc36e80c90152 0x57400c833d0692 0x7c00d80c10302 0x174012801d001e) (w 0x1ec051809d0146 0x184c21b806e80bb 0x219c5bd80a11946 0x1bbc403885b0182)) (q (w 0x27600e800f0692 0x27426c80b905b9 0x7c00d818110c2 0x21a403d886304ba) (w 0x1e0c0518b7b10ce 0x9400e805d0316 0x1e0c051825d031a 0x96012805d0316))) (q (q (w 0x1784548843709c5 0x2c0417a82f30756 0x3fc4238a4b07ca 0x59c1b3803680bb) (w 0xf040078081137e 0x2014421802100ba 0x192419e875d1096 0x1c941a38a270692)) (q (w 0x214401285450552 0x80c62b405d803e 0x211c051802107ca 0x11c012801f1096) (w 0x7ac34f82d680f7 0x28241708971006e 0x3c17f884f137e 0x1740b5807b0782)))) (q (q (q (w 0x211c01088510b56 0x1d74399884b1086 0x15141a48649067a 0x130a02ec025003e) (w 0x78404782930af6 0x2a6c17c85e10bba 0xd143258347144e 0xcc007407b814a)) (q (w 0x77c24084ed0942 0x1744208a3710a2 0x74c4694033803e 0x1d7401288d50b56) (w 0x1761a38a27067a 0x17842ee8461088d 0x1b9402e853b0103 0x289c06080bd07e6))) (q (q (w 0x9bc0868111068e 0x814299405d8126 0x14ec2ee82010b5a 0xae4004835b009a) (w 0x24c02e82f70e1a 0x4341a38a270d26 0x289c137854904de 0x234a004c025068e)) (q (w 0x108c1df404d804a 0xeac27084e70826 0x1d740fc85970a9a 0x16ac1548725067a) (w 0x81415384d880bb 0x1a4c02e82f505e6 0x129c018810d068e 0xc5c07f80c109fe))))) (q (q (q (q (w 0x30427f80210126 0x13fc026889d01fe 0xf0400780c10062 0x842a2801f0012) (w 0x2607f80250066 0x10cc17983b50b2d 0x1b4c22583370826 0x1c9419e875d0dfe)) (q (w 0x1362d588a50552 0xbdc00589ff1b45 0x1341f980bd039a 0x374c40685ab163e) (w 0x44400489191346 0x2a6c19e87330042 0x260128033068e 0x234c2f9858300a5))) (q (q (w 0x22d446a830b0c7a 0x1b84040853b119e 0x8840d683a1000a 0xf04177826f1356) (w 0xcf43a6801f098e 0x1360078347144e 0x14e45481db11a9 0x12842bf8b430575)) (q (w 0x154c149807b0c7a 0x14ec11085dd08a2 0x2a6c177826f1356 0xee405e8347144e) (w 0x10cc4a2805080bb 0xd641b286510896 0x16ac0ed8b1f114a 0x5ac19e87330dfe)))) (q (q (q (w 0xe2a028c3490c92 0x12dc258807b88a2 0x232424388e908ce 0x24c02e80511166) (w 0xee405e80b70042 0x238c0ed88ac80bb 0x2f4026805300ba 0x1b041dc800f016e)) (q (w 0x192401085450012 0x2601280330692 0x74c13281191945 0x97446980a90952) (w 0x235446787910b56 0x60401085451152 0x3c06080a30316 0x1bbc19e875d0036))) (q (q (w 0x741a38a270692 0x444012801f0012 0x8141d5845c8067 0x6ac21b82a709ca) (w 0x14ec02085e10bba 0x6c00e800f04de 0x13608680ff003e 0x6544478187020d)) (q (w 0xda41c0847502be 0x6c007815d06ba 0x17607f801f003a 0x123c215830b0c05) (w 0x149c25184a90e8e 0x1744f386cf0d7a 0x1bbc00d800f0182 0x13408681110692)))))) (q (q (q (q (q (w 0x741a38693144e 0xe04039405d803e 0x7400783171946 0x61a039c01f0036) (w 0x10dc08384df0a06 0x1b3c651888b06ba 0x136c470889d0132 0x134039805d054a)) (q (w 0x28c010854502ba 0x1bbc00d800f0182 0xd1c51386930692 0x9400f8009003a) (w 0x368a026c03301fe 0x374c40688a501e2 0xcc026805d9346 0x2400e801b001e))) (q (q (w 0x342019c111003e 0x102026c79104ba 0xd1c34989ab14da 0x1060608905008e) (w 0x93c12e8df30f31 0x13419e873301a2 0x28c00480330316 0x5442194009804a)) (q (w 0x9bc0b283c7110e 0x22d408680ff06fe 0xcf437f88cf1022 0xd1c51383490dba) (w 0x75c443403391aa 0x1bfc469818903e2 0x9400f8847067a 0x211c46780ff0066)))) (q (q (q (w 0x240128919003e 0x27c10c82ec8067 0x136012837f0012 0x57407380230455) (w 0x30401581048047 0x8e0128023001e 0x150425b84b10e6d 0x64c1f98711006e)) (q (w 0x229440683471536 0x1ccc2bb86230222 0x2c4ff4073867a 0x2a6c05e81cd05ee) (w 0xf4401b400b868e 0x188c00583f300e6 0x20344528da30aee 0x163401189a31ba6))) (q (q (w 0xcc088810301fe 0x24026833d0e66 0xac0744023803e 0x1340118a370112) (w 0x7942094023803e 0x88403840338846 0xbbc4d580b7035a 0xe7c0614037800e)) (q (w 0x188c258822f096e 0x1aac2bb861913ee 0x7c4028843109e 0x11fc1d68042809b) (w 0x116c046830f009a 0xbb4428820305fa 0x1d34399837f013e 0x212c423800707b6))))) (q (q (q (q (w 0xd24324816b006e 0x163401180250772 0x2a52021c01f0012 0x128415d84e7128e) (w 0x3e2026c2550a42 0x294026800f0056 0x9400f80430772 0x2142021c0090046)) (q (w 0x944237404d83b6 0x173c2e484e9096e 0x10a441289450a2e 0x43c2bb83f5037a) (w 0xf6c39986ff109e 0x121c4028847000e 0x19240b580371082 0x163401283b90692))) (q (q (w 0x5ac01b884b003e 0x7c1a483b90c92 0x10c01180090b1a 0xde0628880800f) (w 0xdc0ed80c51121 0x10c060800f0326 0x8c00f80090772 0x7c026800e806f)) (q (w 0x212c420884f01de 0x7c01b88471086 0x1c0218023004a 0x8e0d8812c800f) (w 0x28a01bc4b701c9 0xdfc1084007800e 0x20c65640438146 0x233c46988870952)))) (q (q (q (w 0x2242026c8b51022 0x220c44785770142 0x7400780b11012 0xd2436e801f0036) (w 0x227426a888a80e3 0x3c060804d00e2 0x741a486dd0036 0x1360158161003e)) (q (w 0x117c13684f704f9 0x1b3c24480a911aa 0x1e44254834304ba 0x204446788d3110e) (w 0x3c0608181116a 0xd24377818b0036 0x2a2038c01f003a 0x223c12e8369008a))) (q (q (w 0x6040ae8819032a 0x6c00e800f0182 0x3552022c349003e 0x6c00785770142) (w 0x2024445801f003a 0x12a404c86cf0266 0x1d34038804500e7 0x3041a486ef067a)) (q (w 0x7c00d801d001e 0x1141e3895a808b 0x3040268905008e 0x7c00d801d001e) (w 0x940038043098e 0x1f2004c0a30012 0x28c02080a904ba 0x3c060818104de)))))))) (q (q (q (q (q (q (q (w 0x1c00e80090036 0x17448c4041803e 0x2400d800f0222 0x9400f8007003a) (w 0x223c0b781288087 0x740078819118a 0x1c403983490c92 0x1bbc19e874d008a)) (q (w 0x7400780c10692 0x1e2022c01f0036 0x235436784ed06ba 0x1be445488d30952) (w 0x30448280470692 0x7c00d801d001e 0x116c05c82b6809b 0x92412582030392))) (q (q (w 0x3a02ec3470d26 0x136c038c01d01e2 0x1e343be81950f36 0x114026805d04ba) (w 0x11c0c5818102ba 0x7400780c1120a 0x10c051801f0036 0x1c00480250082)) (q (w 0xbdc6a782b8800f 0x11e2004c3470d26 0x10cc08b8403070e 0x215404b80bf0a5e) (w 0x1b7419e86ff10b6 0xd940b388630692 0x201c41c80b7017a 0x4dc1c483708083)))) (q (q (q (w 0x10e430885f0a96 0x13340db840709e9 0x17742f080810002 0x1041fa80430562) (w 0x141d386e10d8e 0x216c06080bd016e 0x2a6c41c885f100e 0x21845248347144e)) (q (w 0x164c13882228003 0x10dc1d585e109ea 0x216427384df09c2 0x20e442a80970866) (w 0xd1c513833d0dfe 0x292443182a90e4a 0x218400f82f7007e 0x16012800710be))) (q (q (w 0x13a409884b70519 0x145c4a288250992 0xec3a385070742 0xfd4015885907da) (w 0x417b803f000a 0x217c403885b1492 0x289c19e86ff10c2 0x218c012801f068e)) (q (w 0x4fa000c0ff000e 0x16ac1908867163e 0x9442f885b10d2 0x9c1e7800710b2) (w 0x541b281e9125e 0x61405b800f0f4e 0x29406080bd015e 0x1ccc4308839100e))))) (q (q (q (q (w 0x1c431801f067a 0x69a002c00101fe 0x7542738859002e 0x216c42a84b30866) (w 0x1b7419e86ff100e 0x5607f88630692 0xf04007803110cd 0x940038545003e)) (q (w 0x108c00583be802f 0xc842768b1f0a0e 0x1bfc2d588250a62 0x21a419e875d0e66) (w 0xfd400b88590076 0x400282f7002a 0x20e442f880710b6 0x218c4308025003e))) (q (q (w 0x280c4334001800e 0x118c5d884510716 0x216c42a852f0866 0xcf437f8861100e) (w 0xee443182a90e4a 0x292400f88390002 0x242002c007004a 0x1d8a00bc54b06ba)) (q (w 0x80c143853306b6 0x72c125824d01c6 0x216c00280170392 0x218c430885f100e) (w 0xee405b80bd014a 0x11c41c86c1001e 0xd24324800102d6 0x16012801f000e)))) (q (q (q (w 0x141e0805110d1 0x1b0405e80b7001e 0x217c40380010772 0x192443085451072) (w 0x218c012801f0692 0x17c1b84001800e 0x1606080bd016e 0x21a2000c0010145)) (q (w 0x400bc86700e2 0x217c403885b10c6 0x94003801f1072 0x2a6c01185628003) (w 0x11941f44023868e 0x8c15789f7092a 0x21a401b85770c46 0x216c05e80b710ce))) (q (q (w 0x163441c885f100e 0x1d3439988630002 0x9400f8007067a 0x2c01b80dc8047) (w 0x71442c803b10ce 0x3fc00a804707ea 0x1bfc01183b905ee 0x201c42d8863067a)) (q (w 0x7c41c802510be 0x218a00ac001000e 0x217c403885b002e 0x5e00f8839004a) (w 0x27fa00ac007002a 0xd1c54d8037000a 0x217c40383f510ce 0x7c41c8863004a)))))) (q (q (q (q (q (w 0x5a402a4005800e 0x2154011c36510ce 0x217c403885b000a 0xcf437f80010b1a) (w 0x20e405b80bd004a 0xca002c007003e 0x17cc03d833d0e66 0x363401b848d08ca)) (q (w 0x217c403885b10ce 0x1d3443180150b1a 0xabc0008025067a 0x7c0038839000a) (w 0x141c0058866800b 0x217c4038869104a 0x71442c803b0dfe 0xfd4000804701fe))) (q (q (w 0x218c19e82f70772 0x7c0038839004a 0x9c4011400b800a 0x28c3c1825d0012) (w 0x2c42a84bf026a 0x217c403885b000a 0x54000858d1072 0xd24324833d0dfe)) (q (w 0x5c012801f000e 0xb45334001800e 0x222c443888f092e 0x22040358890800b) (w 0x1fa4521817a800f 0x10545b640098002 0x200401587f10a62 0xcb400683648017)))) (q (q (q (w 0x108c17883910566 0x14c454885fd0c2a 0x34641fe81131252 0x2c3fc802b0fe2) (w 0x1ffc3fd8801006e 0x2460c87f30fc6 0x265c1fa800101fe 0x1d741a286990692)) (q (w 0x104a004c067067a 0x10545a6400b89ce 0x200449685310756 0xd2437c80010fe2) (w 0x143a006c02b0012 0x21a4276814315ba 0x97402e401590b2 0x265c00a80178146))) (q (q (w 0x16c01580090692 0x2600681b3014a 0xe2006c1271831 0xd244cb82bb0ace) (w 0x263c0178064802b 0x2bf407040238146 0x28c4c78061153e 0x21a44128862804b)) (q (w 0x295a013c8590f06 0x1cdc1ab85c90a72 0x3c0a687f70aee 0xdc25084b109ee) (w 0x20040bf84130a4a 0x1fcc3ff893b0ff6 0x2a6c19e873307ea 0x1344471402d868e))))) (q (q (q (q (w 0x2002017c79b062e 0x1fc43bd87fb104a 0xd244cb8001004a 0x7c62f802b0012) (w 0xf1459540098002 0x280c2bb82cb059e 0x118c40087ff112a 0x1bfc399874d0826)) (q (w 0x1fec1ed81d90966 0x1f8c3f487ed0fee 0x2f5400540258002 0x94005cc7d05aa) (w 0x76449940258012 0xce0008031803e 0x14ba01cc69505bd 0x2fc05a403b99da))) (q (q (w 0x7c2c880a2807f 0x2401280330083 0xce00f8590804b 0x291c21a8bb50bb9) (w 0xdc2098a271002 0x1fec0ec826f068e 0x43f987e90ffe 0x942c6800b0aba)) (q (w 0x764056400b8012 0x1bec0cb8ce0804b 0x2940638735009e 0xd244cb80438e32) (w 0x40048031007e 0x12cc47140458016 0x26ec5a184a902da 0xf6c37f404d81fa)))) (q (q (q (w 0x11400780d5009a 0x1b2005c0090016 0x3c29e87111aca 0xe4c2ee830f086e) (w 0x15742f98109149a 0x289c1a2869904de 0x9bc01e4045868e 0x17dc2d68642807b)) (q (w 0x17742318b2b0722 0x15dc01b857f1762 0x9bc50284b30866 0x1fb43fb87fb0ffe) (w 0x265c3f987e30fd2 0x2a6c19e87330692 0xaa43928347144e 0x2894023898a809f))) (q (q (w 0x216442a80bf0076 0x223c5478c9a80ab 0x7fc051405b910e 0x4010804f00bb) (w 0xfc021800e80bf 0x4027805f009a 0x241a489970042 0x49c0bc403f8016)) (q (w 0x1fa401d80eb00aa 0x1acc2b2403b8002 0x1b743f8814504d6 0x2002027c7f30692) (w 0x139c0278af9057e 0x1ffc2598433006e 0x265c3f687fb03b2 0x15741a38a270692))))))) (q (q (q (q (q (q (w 0x2eaa027c47f04de 0x49c204817b0336 0x10c00f871903fe 0x1bbc1668001009e) (w 0x1b7401f803b132e 0x2400580210692 0x13e63e8bd48087 0x72421f4055824a)) (q (w 0x10740ad80bb0572 0xd2436e80930966 0xcf439983450d32 0x13cc47c893c80bf) (w 0xb2c2298a03029e 0xaac47088e3059e 0x3f4026805500be 0x9bc021800f004a))) (q (q (w 0xb3401080010076 0x1d341a489970dba 0x2c004833d0eba 0x75c3f8400b807e) (w 0x14944cb84ed001e 0x1fcc1a484130386 0x1fb42c681590fee 0x1ffc00081d90ff6)) (q (w 0x96000800b0012 0xe2019c0a30066 0x9400580330506 0x25c447c81b8804b) (w 0x16ac2c18611086a 0x28542598a030866 0x1fb43fd87ff1002 0x265c3f987e30fd2)))) (q (q (q (w 0xcf43ae87330692 0x36b462487cc8067 0x13c292403b9122 0xc8c01d823b001e) (w 0x2442a888f1122 0x31f4063832a8077 0x265c12a857915f2 0x1c7c2ce403f8692)) (q (w 0x148c0a7811d03da 0x128c18b8dab1816 0x1bbc0d48525113a 0xcf43998349132e) (w 0x3c07e804f09ce 0x1d74019803b007e 0x41a4833d132e 0x2c01280090042))) (q (q (w 0x1c24985308017 0xaa442a88911102 0x65c1de8734800f 0xd244cb843315fa) (w 0x23fc368892c8077 0x238c45683210766 0x13400780070076 0xd2401986f9132e)) (q (w 0x28a003c0210002 0x2c003403b84b6 0x7c62f80250012 0x10ec61040078002) (w 0x25942348487084a 0x1fcc3e08c610ae6 0x1342004c3490df2 0x68c0d2877b1a4a))))) (q (q (q (q (w 0x1c1a489970012 0x1fec3f4858d07ea 0x2601580010fe2 0x265c5f5849b005d) (w 0x1bf43c5400b8692 0x1bf445640258f36 0x9bc012842911c6 0x265c3258d49004e)) (q (w 0x2bf41a483450826 0x960cc819f0056 0x3122004c0070012 0xb2408a402789f6) (w 0x112c05186430616 0xe3c12781ed04a2 0xd5c305894509a2 0x9c3e081a50ef6))) (q (q (w 0x20041cc86750f3e 0x1a6432587330eba 0xd241a2833d132e 0x1fcc3f187e90ff6) (w 0x2600480070002 0x13e2013c5ab004d 0x21a43c187c90852 0x9c3cd402f90c6)) (q (w 0x94004403f8852 0x19d46924009800e 0xd244cb80071002 0x43f687fb0966) (w 0x2cc6d440258012 0x104c6d68db10456 0x2f540cc819d0a12 0x240038025033e)))) (q (q (q (w 0x1fdc168818e8013 0x348c3ff8d250f3e 0x1f7c5148654804b 0x10e3bc879d0fae) (w 0xd244cb86750049 0x2400387fb1002 0x13e46d440258002 0x15dc067404f8352)) (q (w 0x24dc21487990eee 0x14aa021c043009e 0x1f6c02ac8e311fe 0x67c0cc80430f72) (w 0x1c0128043833a 0x13c0a58bd4804b 0x67c0cc822b0016 0x946918283033a))) (q (q (w 0x260008009000e 0x20041ab802708ad 0x1fdc19e85770eba 0x1c3f487fb0ffe) (w 0x10c00480010042 0x694016400b800e 0x540138d190f82 0x1fec3ff88010066)) (q (w 0x1d7401080010fd2 0xfc0274015867a 0x6a2012c33d0eba 0x1ee2013cce71a92) (w 0xbc013802500aa 0x540ce819f0332 0x2c0048021000e 0x1de4085878a800f)))))) (q (q (q (q (q (w 0x108406c40098f36 0x1e6c4488d551166 0x277c051400b91c6 0x9607180a2802b) (w 0x28a013caa10145 0x32ec051402d9a56 0xce2fd80a2805f 0x28a01fcd0d0145)) (q (w 0x1a405140439792 0x1560fe80a2809f 0x28a02fc59f0145 0x4ec0514065838e) (w 0x1a60c180a280cf 0x28a035c2310145 0x2d44051406d839e 0x1e600e800e80e7))) (q (q (w 0x1f8c03dc0711001 0x1ffc3fb87fb0fe6 0x10403ec0070002 0xd0c27382d48083) (w 0x5f405280168103 0x5e55d805901fe 0x1c0c0805d00f9 0x22a403888ac80b3)) (q (w 0x2c5ea8515101a 0x2c20280268017 0x1d3407984a90266 0x7c0118059067a) (w 0x1f400380790302 0x212005c0410042 0x9bc4d3402380c2 0x9e2ae81590a7a)))) (q (q (q (w 0x74447c8a470a7d 0x9c2d589710372 0x1d7451384350e1e 0xd1c39485810b06) (w 0xd0c36c80a1067a 0x1fcc3f1855d0fda 0x1ffc25488010ff6 0x1140ac402780f2)) (q (w 0x1063f987e30fd2 0x1ca420a802d1275 0x1042d586d90a2a 0x2004013802b0fe2) (w 0x43f487fb0ffe 0x9e005800700f2 0x218c015808110a9 0x6040068022805b))) (q (q (w 0x1382006c027000e 0x2c8c08e80470b8e 0x9e427384fb0456 0xd2436e800d10aa) (w 0x9c0c0802d0042 0x219c003801d16f6 0x1ba006c86910c6 0x8424780a10c26)) (q (w 0x29400980d70a1a 0x8c60c81b301fe 0x2164276834310aa 0x219c4318869001a) (w 0x7c403885b16f6 0x1c03c801d0302 0x172006c0270016 0x4e00380270302))))) (q (q (q (q (w 0xe429c803d0505 0x1e40c08347144e 0x34013800b000e 0x9a005c0210026) (w 0x22011c00700ae 0x8c1158191002e 0x1d7400680270302 0x27bc1a2864b067a)) (q (w 0x1c009800b0552 0x7c0008c5e800f 0x15342ee4001800e 0xab446740078aa6) (w 0x2e2d8893c8013 0x17a006c2e90001 0x151a009c00106fe 0xec017827f079a))) (q (q (w 0x85c03185bd0dea 0x4e009800100be 0x10cc1fd810108f1 0x8e1398000802f) (w 0x9e46983e511d1 0x5a016c07f18ed 0x154442888011036 0xf9425c84f50eda)) (q (w 0xcf437f853b0a66 0x1ca44a083450cd2 0x221a00bc037069a 0x5c017c8d50166) (w 0x13d41fb8100802f 0x238c004816909f2 0x205445e888b0ff6 0xcf437f80171096)))) (q (q (q (w 0x238200bc3450cd2 0x313c0004027804e 0xbdc04584068073 0x87c065804702d6) (w 0x278c0e48011049e 0x15dc306876d142a 0x19a419e87330a76 0x341a68941068a)) (q (w 0x2008c017005e 0x12c4005402d805a 0x1cc42bf826914be 0x1524229814f1406) (w 0x222c46788e30012 0x1d7437f80111096 0x289c1a68941067a 0x36ac2194009868e))) (q (q (w 0xb4004888f11c2 0x8401580390456 0x4c011833d0dfe 0x4613180008017) (w 0x2017c31b0001 0x48c00040398256 0x10608f8000807b 0x2022c31f0001)) (q (w 0xc1400040578602 0x176183800080b3 0x200ac0150001 0x2b0c000405f80ee) (w 0x1be10a800080c3 0x203bc98d0001 0xcc000407d83c6 0xfe01f80008067))))))))) (q (q (q (q (q (q (w 0x2021c0430001 0x15bc000407f8abe 0x20e2b880008103 0x2042c92b0001) (w 0x12c000404f809e 0x18e03180008097 0x2044ca2f0001 0x9d4000408b8b7a)) (q (w 0x1960328000811b 0x2033c0670001 0x1a4000408f988a 0x1ae035800080d3) (w 0x2048c38d0001 0x340364093828e 0x60668000801b 0x2be2021c0450085))) (q (q (w 0x113c12a860f072e 0x2c00985450536 0x12a406080868017 0x4e033805900fa) (w 0x3fc01e86c101f5 0xd1407486690026 0x8c015800b001e 0x2c021802c8017)) (q (w 0x4e097802c8017 0x223a005c01f0015 0x12a43ff88d30eca 0xae00781a1137e) (w 0xf66b78bbf0f35 0xf4454816311a9 0xa7446a403d9bc2 0x12c41ee85ab06ee)))) (q (q (q (w 0x12cc21980370a6a 0x1bfc2a4800700b6 0x289c1a68729067a 0x1cd2003c027068e) (w 0x8aa01bc1a3034a 0x14c44284043810a 0x8aa02ccd371082 0x1201dc03b00fe)) (q (w 0x7450882910132 0x2f52002c01b00f2 0x9457e8413007e 0x23c046800b010a) (w 0x4c021403f8046 0x81a01fc023007e 0x63fd884b0002 0xac42ec860d1159))) (q (q (w 0x3c6dc800700a6 0x1340dd83b9002e 0x84018802700b2 0xcf437f803f01fe) (w 0x1ca44a083490df2 0x80c046800b069a 0xf404a4007847e 0xdc048824f080a)) (q (w 0x1bfc004822b008a 0x2619e875d0e66 0x23844478b430865 0x3fc01080310012) (w 0x1a54003833d0dfe 0x2c01f808d06fe 0x5ac0238064800f 0x2c1a286690062))))) (q (q (q (q (w 0x26046803f01fe 0x22cc448855905d5 0x1be42bb88f300a2 0x2dc1a689410692) (w 0x23a200bc3b9017a 0x2dc00b881900a2 0x22aa00bc3b9017a 0x14c00b88db00ea)) (q (w 0xc402c804d001e 0xcf433486ff0002 0x2c0038009068a 0x6046803f01fe) (w 0x1a5444088931159 0x12003c37f0882 0x22c03486f50076 0x8fc34a80ab00ca))) (q (q (w 0x1c19e874d0026 0x25041a486ef0056 0x1600e8079069a 0x1c44548141110d) (w 0x24146aa85ab006a 0xd2437c80c10d9e 0x1e4254834d0e52 0x1f8c03d87f6800f)) (q (w 0xc4454007800e 0x205446787fb115a 0x3cc2548133000e 0xcf43a680050032) (w 0x400d807901fe 0x7c01f800b011a 0x8c02e40018126 0x106401b8afc8007)))) (q (q (q (w 0x8c030400597aa 0x1c0398048800f 0x8c02f80030022 0x13c416d40038002) (w 0xa003c7f11002 0xa402540098072 0x18c01786f48017 0x46001800b0d2a)) (q (w 0x29424f821d0521 0x1014019800d0772 0x316c2e083550662 0x70414c806f002a) (w 0x15c040808900ee 0x2c008804f0106 0x2434a802301fe 0x13c4269400b8006))) (q (q (w 0x212442888410b56 0x8ac00380f71096 0x1ac29b800f0082 0x8c00180ff0002) (w 0x1e004800b059a 0x6a417184a11a65 0x940028bd50e6a 0x2941a48997080a)) (q (w 0x3c023809b00aa 0x41dc80ed02d6 0xb34011800301fe 0xd2437c86490012) (w 0x1f02002c00b000e 0x1fb440085e50082 0x1c00287f90fe2 0xc07f800b0012)))))) (q (w 0x14020802c800b 0x18c02440038006 0xc00080730116 0x49801f0046) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h23 h48 h55 h59 h61 h67 h69 h95 h96 h97 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u112 := (R u48 Z2435 48)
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
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456489 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3980 u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z1012 82),(R Z1982 u55 55),Z2984⟩,⟨⟨Z402,Z4104,Z402,Z402⟩,(R (R Z1285 u73 73) u81 81),Z2174,Z3524⟩,⟨Z619,(R (R Z1495 u95 95) u125 125),Z2354,Z3759⟩,⟨Z777,(R (R Z1796 u67 67) u97 97),Z2664,Z3901⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R Z4020 u23 23),(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R u18 Z1081 18),Z2021,Z3194⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z4122 u124 124),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u82 Z1329 82),Z2223,Z3589⟩,⟨(R u69 Z653 69),Z1532,(R u63 Z2402 63),Z3800⟩,⟨Z814,(R u98 Z1838 98),(R (R Z2748 u119 119) u125 125),Z3920⟩⟩,⟨⟨⟨Z288,Z4040,Z288,Z288⟩,Z1161,Z2076,Z3327⟩,⟨⟨Z531,Z4147,Z531,Z531⟩,(R (R Z1390 u95 95) u123 123),Z2258,Z3639⟩,⟨Z703,(R u96 (R Z1653 u95 95) 96),Z2513,Z3835⟩,⟨(R u82 Z910 82),Z1886,(R (R Z2805 u120 120) u126 126),Z3940⟩⟩,⟨⟨⟨(R u69 Z341 69),Z4060,(R u69 Z341 69),(R u69 Z341 69)⟩,(R u96 Z1225 96),(R u34 Z2125 34),Z3462⟩,⟨⟨Z593,(R (R Z4163 u120 120) u124 124),Z593,Z593⟩,(R u96 Z1426 96),(R (R Z2326 u111 111) u125 125),Z3703⟩,⟨Z726,Z1752,(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨(R (R Z969 u67 67) u81 81),Z1929,(R (R Z2938 u59 59) u61 61),(R Z3960 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3993,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1046 u5 5) u23 23),Z1991,Z3001⟩,⟨⟨(R u1 Z408 1),Z4109,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1290 18),(R Z2193 u59 59),Z3547⟩,⟨Z625,Z1500,(R (R Z2378 u112 112) u126 126),Z3763⟩,⟨(R u48 Z784 48),(R u34 Z1802 34),(R Z2697 u124 124),Z3907⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R Z4026 u23 23),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u18 Z1094 18),(R u48 Z2031 48),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z515,Z4127,Z515,Z515⟩,Z1341,(R u48 Z2229 48),Z3598⟩,⟨Z660,(R Z1551 u126 126),(R u48 Z2450 48),Z3806⟩,⟨(R Z825 u112 112),Z1850,Z2753,Z3926⟩⟩,⟨⟨⟨Z305,Z4045,Z305,Z305⟩,(R (R Z1179 u95 95) u119 119),Z2088,Z3337⟩,⟨⟨Z548,(R Z4151 u126 126),Z548,Z548⟩,Z1397,Z2283,Z3651⟩,⟨Z714,(R u34 (R u1 Z1669 1) 34),(R (R Z2539 u81 81) u97 97),Z3849⟩,⟨Z917,(R u69 Z1893 69),(R (R Z2880 u55 55) u64 64),Z3945⟩⟩,⟨⟨⟨Z356,(R Z4064 u126 126),Z356,Z356⟩,Z1239,(R u34 Z2137 34),Z3467⟩,⟨⟨Z600,(R (R Z4167 u124 124) u126 126),Z600,Z600⟩,Z1447,(R u48 Z2330 48),Z3718⟩,⟨Z747,Z1763,Z2630,Z3880⟩,⟨(R u18 Z974 18),(R u98 Z1942 98),(R (R Z2960 u123 123) u125 125),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4005,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u69 Z1057 69),(R (R Z2009 u111 111) u119 119),Z3085⟩,⟨⟨(R u1 Z423 1),(R Z4113 u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1303 18),Z2200,Z3574⟩,⟨Z634,Z1510,(R u63 (R u48 Z2388 48) 63),Z3774⟩,⟨(R u48 Z792 48),(R u34 Z1815 34),Z2710,Z3912⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z4030 u23 23) u120 120),(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u82 Z1109 82),(R (R Z2061 u112 112) u120 120),(R u63 Z3246 63)⟩,⟨⟨Z519,(R Z4131 u124 124),Z519,Z519⟩,Z1355,(R u48 Z2235 48),Z3610⟩,⟨Z674,(R (R Z1574 u23 23) u32 32),(R (R u48 Z2458 48) u64 64),Z3823⟩,⟨(R u18 (R u1 Z840 1) 18),Z1860,Z2762,Z3932⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u23 23),(R Z4049 u126 126),(R (R Z323 u5 5) u23 23),(R (R Z323 u5 5) u23 23)⟩,Z1198,Z2096,Z3385⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4155,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1404,(R Z2299 u61 61),Z3665⟩,⟨Z718,(R u98 Z1735 98),(R u34 (R u18 Z2560 18) 34),Z3860⟩,⟨(R Z940 u23 23),(R u34 Z1906 34),(R Z2885 u64 64),Z3951⟩⟩,⟨⟨⟨Z385,Z4088,Z385,Z385⟩,Z1251,(R u98 Z2152 98),Z3493⟩,⟨Z611,Z1453,Z2339,Z3733⟩,⟨Z751,Z1768,(R (R Z2645 u119 119) u123 123),Z3884⟩,⟨(R u82 Z997 82),(R u98 Z1949 98),Z2965,Z3971⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4013 u124 124),Z184,Z184⟩,(R u69 Z1065 69),Z2014,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z471,Z4118,Z471,Z471⟩,(R u82 Z1322 82),(R (R Z2219 u111 111) u123 123),Z3579⟩,⟨(R u69 Z646 69),(R Z1526 u32 32),(R u63 Z2396 63),Z3789⟩,⟨(R u96 Z806 96),(R u98 Z1828 98),(R (R Z2726 u55 55) u61 61),(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4034,(R u69 Z275 69),(R u69 Z275 69)⟩,(R u82 Z1121 82),Z2065,Z3319⟩,⟨⟨Z525,Z4143,Z525,Z525⟩,(R Z1367 u59 59),(R u48 Z2241 48),Z3632⟩,⟨Z694,(R u128 (R u96 Z1648 96) 128),Z2488,Z3829⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1877 u5 5),Z2776,(R Z3936 u120 120)⟩⟩,⟨⟨⟨Z334,Z4055,Z334,Z334⟩,Z1211,(R (R Z2115 u73 73) u97 97),Z3445⟩,⟨⟨Z587,Z4159,Z587,Z587⟩,(R Z1420 u32 32),Z2311,Z3682⟩,⟨Z722,(R u98 Z1742 98),(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨Z961,(R u34 Z1917 34),Z2932,Z3956⟩⟩,⟨⟨⟨Z398,Z4097,Z398,Z398⟩,Z1265,(R u98 Z2160 98),Z3505⟩,⟨Z615,(R Z1470 u61 61),(R u48 Z2344 48),Z3739⟩,⟨(R (R Z773 u95 95) u111 111),Z1780,Z2653,Z3896⟩,⟨(R u82 Z1007 82),Z1965,Z2971,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3981 u23 23),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1023,(R Z1983 u55 55),Z2989⟩,⟨⟨Z403,Z4106,Z403,Z403⟩,(R (R Z1286 u73 73) u81 81),Z2179,Z3525⟩,⟨Z621,(R (R Z1496 u95 95) u125 125),Z2362,Z3760⟩,⟨Z779,Z1799,Z2665,Z3902⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R Z4022 u23 23),(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u18 Z1083 18),(R u48 Z2025 48),Z3195⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z4123 u126 126),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u82 Z1332 82),(R u48 Z2224 48),Z3591⟩,⟨Z654,Z1534,(R u48 Z2436 48),Z3801⟩,⟨(R u96 Z815 96),(R u98 Z1839 98),(R (R Z2750 u119 119) u125 125),(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z293,Z4042,Z293,Z293⟩,(R Z1176 u95 95),Z2077,Z3328⟩,⟨⟨Z536,Z4148,Z536,Z536⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2270 u112 112) u124 124),Z3641⟩,⟨Z705,(R u34 (R u1 Z1663 1) 34),Z2525,Z3837⟩,⟨(R u82 Z912 82),(R u69 Z1887 69),Z2871,Z3941⟩⟩,⟨⟨⟨(R u69 Z342 69),(R Z4061 u120 120),(R u69 Z342 69),(R u69 Z342 69)⟩,(R Z1231 u120 120),(R u34 Z2128 34),Z3463⟩,⟨⟨Z594,(R (R Z4164 u120 120) u126 126),Z594,Z594⟩,(R u96 Z1432 96),(R Z2327 u125 125),Z3704⟩,⟨Z727,Z1753,(R (R Z2616 u55 55) u59 59),Z3876⟩,⟨Z970,(R u98 Z1932 98),Z2947,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3995,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1051,(R (R Z2005 u111 111) u119 119),(R (R Z3012 u124 124) u126 126)⟩,⟨⟨(R u1 Z417 1),(R Z4110 u120 120),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1293 18),(R Z2195 u59 59),Z3551⟩,⟨Z628,Z1507,(R (R Z2379 u112 112) u126 126),Z3764⟩,⟨(R u48 Z786 48),(R u34 Z1810 34),(R (R Z2699 u120 120) u124 124),Z3908⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R Z4027 u23 23),(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R u82 Z1103 82),Z2041,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z516,Z4128,Z516,Z516⟩,Z1342,(R u48 Z2230 48),Z3601⟩,⟨(R u69 Z664 69),(R u63 Z1566 63),(R u48 Z2453 48),Z3808⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,Z2755,Z3928⟩⟩,⟨⟨⟨Z307,(R Z4046 u120 120),Z307,Z307⟩,(R (R Z1180 u95 95) u119 119),Z2089,Z3339⟩,⟨⟨Z557,(R Z4152 u126 126),Z557,Z557⟩,Z1398,Z2285,Z3654⟩,⟨Z715,(R u34 Z1719 34),Z2541,Z3854⟩,⟨Z926,(R u69 Z1894 69),(R (R Z2881 u55 55) u64 64),Z3947⟩⟩,⟨⟨⟨Z365,Z4079,Z365,Z365⟩,Z1242,(R u98 Z2145 98),Z3488⟩,⟨Z601,Z1448,(R u48 Z2331 48),Z3719⟩,⟨Z748,Z1764,Z2636,Z3881⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125),Z3967⟩⟩⟩,⟨⟨⟨⟨Z146,Z4007,Z146,Z146⟩,Z1058,(R (R Z2010 u111 111) u119 119),Z3086⟩,⟨⟨(R u1 Z424 1),Z4114,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1306 18),Z2205,Z3575⟩,⟨Z637,Z1519,(R u63 (R u48 Z2390 48) 63),Z3784⟩,⟨(R u48 Z795 48),Z1824,(R (R Z2721 u55 55) u61 61),Z3913⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R Z4031 u23 23),(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u82 Z1113 82),(R (R Z2062 u112 112) u120 120),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z520,(R Z4132 u126 126),Z520,Z520⟩,(R Z1363 u59 59),(R u48 Z2236 48),Z3612⟩,⟨Z677,(R u128 (R u96 Z1645 96) 128),(R (R u48 Z2459 48) u64 64),Z3826⟩,⟨(R u18 Z885 18),Z1866,Z2767,Z3933⟩⟩,⟨⟨⟨(R u69 Z328 69),Z4051,(R u69 Z328 69),(R u69 Z328 69)⟩,Z1201,Z2102,Z3399⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z4156 u124 124),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1410,(R Z2300 u61 61),Z3670⟩,⟨Z719,(R u98 Z1736 98),(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨Z948,(R u34 Z1910 34),Z2912,Z3953⟩⟩,⟨⟨⟨Z389,Z4091,Z389,Z389⟩,Z1256,(R u98 Z2154 98),Z3495⟩,⟨Z612,Z1455,(R u48 Z2341 48),Z3735⟩,⟨Z752,Z1769,(R (R Z2646 u119 119) u123 123),Z3885⟩,⟨(R u82 Z998 82),Z1955,Z2966,Z3973⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z4015 u126 126),Z185,Z185⟩,(R u69 Z1069 69),(R u48 Z2016 48),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z472,Z4119,Z472,Z472⟩,(R u82 Z1323 82),(R Z2220 u123 123),Z3582⟩,⟨Z647,(R u96 Z1527 96),(R u63 Z2398 63),Z3791⟩,⟨Z808,(R u98 Z1829 98),Z2732,(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4036,(R u69 Z281 69),(R u69 Z281 69)⟩,Z1126,Z2070,Z3321⟩,⟨⟨Z528,Z4144,Z528,Z528⟩,Z1369,(R u48 Z2242 48),Z3633⟩,⟨Z695,(R u128 (R u96 Z1650 96) 128),Z2499,Z3830⟩,⟨(R u82 Z906 82),Z1880,Z2778,Z3937⟩⟩,⟨⟨⟨Z335,Z4057,Z335,Z335⟩,(R u96 Z1213 96),Z2117,Z3456⟩,⟨⟨Z588,(R Z4160 u124 124),Z588,Z588⟩,(R u96 Z1421 96),(R (R Z2323 u111 111) u125 125),Z3684⟩,⟨Z723,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1918 34),(R (R Z2933 u59 59) u61 61),(R Z3957 u120 120)⟩⟩,⟨⟨⟨Z399,(R Z4099 u124 124),Z399,Z399⟩,Z1268,(R u98 Z2161 98),Z3506⟩,⟨Z616,(R Z1471 u61 61),(R u48 Z2345 48),Z3745⟩,⟨(R (R Z774 u95 95) u111 111),Z1789,Z2654,Z3897⟩,⟨(R u82 Z1008 82),Z1971,Z2972,(R Z3977 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3983,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1032,(R Z1984 u55 55),Z2990⟩,⟨⟨Z404,Z4107,Z404,Z404⟩,(R (R Z1287 u73 73) u81 81),(R Z2191 u59 59),Z3545⟩,⟨Z622,(R (R Z1497 u95 95) u125 125),Z2364,Z3761⟩,⟨(R u48 Z781 48),(R u34 Z1800 34),Z2666,Z3904⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R Z4023 u23 23),(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R u18 Z1087 18),(R u48 Z2028 48),Z3196⟩,⟨⟨Z512,Z4125,Z512,Z512⟩,(R u82 Z1334 82),Z2226,Z3595⟩,⟨(R u69 Z658 69),(R u96 Z1538 96),(R u48 Z2446 48),Z3803⟩,⟨(R u96 Z817 96),(R u98 Z1840 98),(R Z2751 u125 125),Z3923⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4043,(R Z299 u66 66),(R Z299 u66 66)⟩,(R (R Z1177 u95 95) u119 119),Z2083,Z3333⟩,⟨⟨Z544,(R Z4149 u124 124),Z544,Z544⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2275 u112 112) u124 124),Z3642⟩,⟨Z711,(R u34 (R u1 Z1666 1) 34),(R (R Z2537 u81 81) u97 97),Z3839⟩,⟨(R u82 Z914 82),(R u69 Z1888 69),Z2872,(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z346,Z4062,Z346,Z346⟩,Z1235,(R u34 Z2131 34),Z3464⟩,⟨⟨Z595,(R Z4165 u124 124),Z595,Z595⟩,(R u96 Z1437 96),(R (R Z2328 u111 111) u125 125),Z3706⟩,⟨Z729,Z1754,(R (R Z2619 u55 55) u59 59),Z3877⟩,⟨(R u18 Z971 18),(R u98 Z1936 98),Z2958,(R Z3963 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3997,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u69 Z1052 69),(R Z2006 u111 111),(R (R Z3013 u124 124) u126 126)⟩,⟨⟨(R u1 Z420 1),Z4111,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1297 18),(R Z2196 u59 59),Z3553⟩,⟨Z630,Z1508,(R (R Z2381 u112 112) u126 126),Z3765⟩,⟨Z788,(R u34 Z1811 34),Z2700,Z3910⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R Z4028 u23 23),(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u82 Z1107 82),Z2044,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z517,(R Z4129 u120 120),Z517,Z517⟩,Z1346,Z2231,Z3602⟩,⟨(R Z667 u73 73),(R u63 Z1569 63),(R (R u48 Z2456 48) u64 64),Z3813⟩,⟨(R u18 (R u1 Z836 1) 18),Z1854,Z2757,Z3929⟩⟩,⟨⟨⟨Z309,Z4047,Z309,Z309⟩,(R (R Z1181 u95 95) u119 119),Z2091,Z3341⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4153,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1402,Z2294,Z3661⟩,⟨Z716,(R u34 Z1720 34),(R u34 (R u18 Z2551 18) 34),Z3858⟩,⟨Z937,(R u69 Z1898 69),(R (R Z2883 u55 55) u64 64),Z3949⟩⟩,⟨⟨⟨Z378,Z4081,Z378,Z378⟩,Z1247,(R u98 Z2148 98),Z3489⟩,⟨Z605,Z1449,(R u48 Z2332 48),Z3721⟩,⟨Z749,Z1765,(R (R Z2641 u119 119) u123 123),Z3882⟩,⟨(R u18 Z983 18),(R u98 Z1944 98),(R Z2962 u123 123),Z3969⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4009 u120 120),Z158,Z158⟩,(R u69 Z1063 69),Z2011,Z3087⟩,⟨⟨(R u1 Z426 1),Z4116,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1316 82),Z2211,Z3577⟩,⟨(R Z639 u5 5),Z1520,(R u63 (R u48 Z2392 48) 63),Z3786⟩,⟨Z804,(R u98 Z1826 98),(R (R Z2722 u55 55) u61 61),(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u69 Z244 69),(R (R Z4032 u23 23) u124 124),(R u69 Z244 69),(R u69 Z244 69)⟩,(R u82 Z1115 82),(R (R Z2063 u112 112) u120 120),Z3317⟩,⟨⟨Z522,Z4141,Z522,Z522⟩,(R Z1364 u59 59),Z2239,Z3613⟩,⟨Z692,(R u96 Z1646 96),(R (R u48 Z2460 48) u64 64),Z3827⟩,⟨(R u18 Z891 18),(R Z1874 u5 5),Z2768,Z3934⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4053,(R u69 Z329 69),(R u69 Z329 69)⟩,(R (R Z1203 u23 23) u32 32),(R (R Z2112 u73 73) u97 97),Z3424⟩,⟨⟨Z565,(R Z4157 u126 126),Z565,Z565⟩,Z1414,(R Z2302 u61 61),Z3675⟩,⟨Z720,(R u98 Z1739 98),(R u98 (R u82 Z2577 82) 98),Z3862⟩,⟨Z950,(R u34 Z1911 34),Z2920,Z3954⟩⟩,⟨⟨⟨Z391,Z4093,Z391,Z391⟩,Z1260,(R u98 Z2157 98),Z3496⟩,⟨Z613,Z1464,(R u48 Z2342 48),Z3737⟩,⟨(R Z771 u95 95),Z1770,Z2647,Z3886⟩,⟨(R u82 Z999 82),Z1958,Z2968,Z3974⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4017 u23 23),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1076,(R u48 Z2019 48),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z497,(R Z4120 u120 120),Z497,Z497⟩,(R u82 Z1325 82),(R (R Z2221 u111 111) u123 123),Z3585⟩,⟨Z648,(R u96 Z1528 96),(R u63 Z2399 63),Z3794⟩,⟨(R u96 Z809 96),(R u98 Z1836 98),Z2733,Z3918⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4038,(R u69 Z282 69),(R u69 Z282 69)⟩,Z1156,Z2071,Z3323⟩,⟨⟨Z529,(R Z4145 u120 120),Z529,Z529⟩,Z1381,Z2243,Z3635⟩,⟨Z697,(R u128 (R u96 Z1651 96) 128),Z2511,Z3831⟩,⟨(R u82 Z907 82),Z1881,Z2789,(R Z3938 u124 124)⟩⟩,⟨⟨⟨Z336,Z4058,Z336,Z336⟩,(R u96 Z1216 96),(R u34 Z2119 34),Z3458⟩,⟨⟨Z590,(R Z4161 u126 126),Z590,Z590⟩,Z1423,(R Z2324 u111 111),Z3686⟩,⟨Z724,Z1746,Z2594,Z3873⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61),Z3958⟩⟩,⟨⟨⟨Z400,(R Z4101 u126 126),Z400,Z400⟩,Z1274,(R u98 Z2163 98),Z3517⟩,⟨Z617,(R Z1473 u61 61),Z2348,Z3756⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1794 u67 67) u97 97),Z2655,Z3898⟩,⟨(R u82 Z1009 82),(R Z1979 u55 55),Z2977,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z3985,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1044 u5 5) u23 23),Z1985,Z2991⟩,⟨⟨Z405,Z4108,Z405,Z405⟩,Z1288,Z2192,Z3546⟩,⟨Z624,(R (R Z1499 u95 95) u125 125),(R (R Z2376 u112 112) u126 126),Z3762⟩,⟨Z782,(R u34 Z1801 34),Z2671,Z3906⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z4024 u23 23),(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u18 Z1089 18),(R u48 Z2029 48),Z3197⟩,⟨⟨Z513,Z4126,Z513,Z513⟩,Z1337,(R u48 Z2228 48),Z3596⟩,⟨(R u69 Z659 69),(R u96 Z1540 96),(R u48 Z2448 48),Z3805⟩,⟨(R u96 Z820 96),(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨Z300,Z4044,Z300,Z300⟩,(R Z1178 u119 119),Z2086,Z3335⟩,⟨⟨Z545,(R Z4150 u124 124),Z545,Z545⟩,Z1394,Z2276,Z3644⟩,⟨Z712,(R u34 (R u1 Z1668 1) 34),(R (R Z2538 u81 81) u97 97),Z3848⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1892,Z2878,Z3944⟩⟩,⟨⟨⟨Z353,(R Z4063 u124 124),Z353,Z353⟩,Z1236,(R u34 Z2134 34),Z3465⟩,⟨⟨Z599,(R Z4166 u126 126),Z599,Z599⟩,(R Z1444 u124 124),Z2329,Z3716⟩,⟨Z735,Z1756,(R (R Z2620 u55 55) u59 59),Z3878⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4002,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1053,(R (R Z2008 u111 111) u119 119),(R (R Z3017 u124 124) u126 126)⟩,⟨⟨(R u1 Z421 1),(R Z4112 u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1299 18),Z2198,Z3572⟩,⟨Z631,Z1509,(R u63 (R u48 Z2385 48) 63),Z3773⟩,⟨(R u48 Z790 48),(R u34 Z1813 34),Z2706,Z3911⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R Z4029 u23 23),(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R u82 Z1108 82),(R (R Z2058 u112 112) u120 120),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z518,Z4130,Z518,Z518⟩,Z1349,Z2233,Z3603⟩,⟨Z671,(R u63 Z1572 63),(R u48 Z2457 48),Z3816⟩,⟨(R u18 (R u1 Z838 1) 18),Z1855,Z2761,Z3930⟩⟩,⟨⟨⟨Z318,(R Z4048 u124 124),Z318,Z318⟩,Z1182,Z2093,Z3384⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R Z4154 u120 120),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1403,(R Z2297 u61 61),Z3663⟩,⟨Z717,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2557 18) 34),Z3859⟩,⟨(R Z938 u23 23),Z1905,(R (R Z2884 u55 55) u64 64),Z3950⟩⟩,⟨⟨⟨Z380,Z4083,Z380,Z380⟩,Z1248,(R u98 Z2151 98),Z3491⟩,⟨Z607,Z1450,(R u48 Z2333 48),Z3722⟩,⟨Z750,Z1766,(R (R Z2642 u119 119) u123 123),Z3883⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),Z3970⟩⟩⟩,⟨⟨⟨⟨Z159,Z4011,Z159,Z159⟩,Z1064,(R u48 Z2013 48),Z3091⟩,⟨⟨Z460,Z4117,Z460,Z460⟩,(R u82 Z1319 82),(R (R Z2217 u111 111) u123 123),Z3578⟩,⟨(R Z643 u5 5),(R Z1521 u32 32),(R u63 Z2394 63),Z3787⟩,⟨Z805,(R u98 Z1827 98),(R (R Z2724 u55 55) u61 61),Z3915⟩⟩,⟨⟨⟨Z262,(R (R Z4033 u23 23) u126 126),Z262,Z262⟩,(R u82 Z1120 82),Z2064,Z3318⟩,⟨⟨Z524,Z4142,Z524,Z524⟩,(R Z1366 u59 59),(R u48 Z2240 48),Z3620⟩,⟨Z693,(R u128 (R u96 Z1647 96) 128),(R (R u48 Z2461 48) u64 64),Z3828⟩,⟨(R u18 Z894 18),(R Z1875 u5 5),Z2773,Z3935⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4054,(R u69 Z330 69),(R u69 Z330 69)⟩,(R u96 Z1210 96),(R (R Z2114 u73 73) u97 97),Z3439⟩,⟨⟨Z571,(R Z4158 u120 120),Z571,Z571⟩,(R Z1415 u32 32),Z2309,Z3680⟩,⟨Z721,(R u98 Z1740 98),(R u98 (R u82 Z2583 82) 98),Z3863⟩,⟨Z952,(R u34 Z1916 34),Z2922,Z3955⟩⟩,⟨⟨⟨Z395,(R Z4095 u120 120),Z395,Z395⟩,Z1262,(R u98 Z2158 98),Z3500⟩,⟨Z614,(R Z1469 u61 61),(R u48 Z2343 48),Z3738⟩,⟨(R Z772 u111 111),Z1777,Z2652,Z3895⟩,⟨(R u82 Z1000 82),Z1962,Z2969,Z3975⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4018 u23 23),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u18 Z1077 18),(R u48 Z2020 48),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z498,Z4121,Z498,Z498⟩,(R u82 Z1328 82),(R (R Z2222 u111 111) u123 123),Z3587⟩,⟨(R u69 Z652 69),(R u96 Z1529 96),(R u63 Z2401 63),Z3799⟩,⟨(R u96 Z811 96),(R u98 Z1837 98),(R (R Z2747 u119 119) u125 125),Z3919⟩⟩,⟨⟨⟨Z287,Z4039,Z287,Z287⟩,Z1158,Z2074,Z3325⟩,⟨⟨Z530,(R Z4146 u120 120),Z530,Z530⟩,(R (R Z1389 u95 95) u123 123),Z2253,Z3637⟩,⟨Z702,(R u128 (R u96 Z1652 96) 128),Z2512,Z3833⟩,⟨(R u82 Z909 82),(R u69 Z1882 69),(R (R Z2801 u120 120) u126 126),(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R u69 Z340 69),Z4059,(R u69 Z340 69),(R u69 Z340 69)⟩,(R u96 Z1222 96),(R u34 Z2122 34),Z3460⟩,⟨⟨Z591,(R Z4162 u120 120),Z591,Z591⟩,(R u96 Z1425 96),(R (R Z2325 u111 111) u125 125),Z3697⟩,⟨Z725,Z1751,Z2597,Z3874⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1924 34),(R (R Z2935 u59 59) u61 61),(R Z3959 u124 124)⟩⟩,⟨⟨⟨Z401,Z4103,Z401,Z401⟩,(R (R Z1282 u73 73) u81 81),Z2170,Z3521⟩,⟨Z618,Z1490,Z2349,Z3758⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1795 u67 67) u97 97),Z2656,(R Z3900 u23 23)⟩,⟨(R u82 Z1011 82),Z1980,Z2978,(R Z3979 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
