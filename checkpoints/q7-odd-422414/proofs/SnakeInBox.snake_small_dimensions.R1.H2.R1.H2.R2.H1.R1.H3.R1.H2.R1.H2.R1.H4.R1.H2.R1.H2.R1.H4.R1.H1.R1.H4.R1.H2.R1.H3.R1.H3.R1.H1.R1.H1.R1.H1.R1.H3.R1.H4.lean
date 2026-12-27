import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2523580 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 117657945423896) (lf 141838208024582) (lf 141838208024582)) (lf 26941189316623) (lf 63228026200147) (lf 1666395641519816786)) (node (node (lf 13892706439) (lf 136353267253326) (lf 13892706439) (lf 13892706439)) (lf 16443220149) (lf 136904298930391) (lf 14020102025498824900668)) (node (lf 10404368996933625331722) (lf 4228309039) (lf 6510338127) (lf 3424567)) (node (lf 10846928735012546469894) (lf 1679437) (lf 136905372803241) (lf 3457387))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 62125695688745) (lf 1089990970954121427) (lf 68727597867093)) (node (node (lf 6493974569610265067656) (lf 138553095848026) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 31339772715033) (lf 52233044189267) (lf 8658067569)) (node (lf 1286173) (lf 127007486189767) (lf 123709622460577) (lf 3293509)) (node (lf 7046832169) (lf 8707854109071898132620) (lf 15906726059) (lf 3424627))) (node (node (node (lf 11476885643) (lf 131953610063926) (lf 11476885643) (lf 11476885643)) (lf 63225610018867) (lf 16443449557) (lf 66528306077753)) (node (node (lf 810733705035423890) (lf 133057014022256) (lf 810733705035423890) (lf 810733705035423890)) (lf 32439015923739) (lf 53332555817045) (lf 3514795)) (node (lf 1319055) (lf 14027399367) (lf 57731273482279) (lf 3490135)) (node (lf 58827831894059) (lf 53331750412365) (lf 132507057873101) (lf 3375485))) (node (node (node (lf 25839664226311) (lf 1753174) (lf 25839664226311) (lf 25839664226311)) (lf 837769598330101906) (lf 118761685926086) (lf 2072811)) (node (lf 14429905031) (lf 68723570810909) (lf 121510733455517) (lf 3326245)) (node (lf 123705863938193) (lf 50033081278475) (lf 66528037642343) (lf 3162467)) (node (lf 4094009387) (lf 132506252353743) (lf 13577380161132188794928) (lf 102264245534736)))) (node (node (node (node (lf 9799024774) (lf 128653061865496) (lf 9799024774) (lf 9799024774)) (lf 11142112669538808283150) (lf 63227757748243) (lf 16443662563)) (node (node (lf 44531361898509) (lf 126458199326806) (lf 44531361898509) (lf 44531361898509)) (lf 11437260579666835947558) (lf 136904298930389) (lf 16980549853)) (node (lf 14698127515) (lf 1745101) (lf 1843297) (lf 3211577)) (node (lf 100616656707719) (lf 6241787981) (lf 1117024664621220008) (lf 3244397))) (node (node (node (lf 1138699) (lf 138548935098396) (lf 1138699) (lf 1138699)) (lf 132503030849709) (lf 1089990970954113170) (lf 13724936103172250435636)) (node (node (lf 7674638256168252850312) (lf 133055940280416) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101717107974297) (lf 12765570287955625001034) (lf 8657969249)) (node (lf 51131384569883) (lf 127007486173319) (lf 123709823778976) (lf 3359055)) (node (lf 11342766217) (lf 12322848423588720623630) (lf 1062978719843958954) (lf 3178869))) (node (node (node (lf 1155085) (lf 1523770) (lf 1155085) (lf 1155085)) (lf 63225878470707) (lf 16443416725) (lf 13872528070710125068344)) (node (lf 12282175635) (lf 11584834533905444192282) (lf 51133398294557) (lf 3162395)) (node (lf 53328528777241) (lf 14564335817) (lf 1612345848116297766) (lf 3440987)) (node (lf 102816082665643) (lf 53331750412305) (lf 132507057627309) (lf 3473789))) (node (node (node (lf 43433863536647) (lf 1917034) (lf 43433863536647) (lf 43433863536647)) (lf 4094074931) (lf 66526963769431) (lf 1990875)) (node (lf 14563877013) (lf 103916399599773) (lf 123709890928797) (lf 3309867)) (node (lf 1417385) (lf 120410416455883) (lf 66527500754985) (lf 3359079)) (node (lf 7315365933) (lf 123709085556881) (lf 132507057660081) (lf 123154966773776)))) (node (node (node (node (lf 9597689991) (lf 138548666662936) (lf 9597689991) (lf 9597689991)) (lf 96218744414351) (lf 120410953392339) (lf 16309313715)) (node (node (lf 44533509529617) (lf 136353804124246) (lf 44533509529617) (lf 44533509529617)) (lf 1396149973036711974) (lf 123709622395033) (lf 139104664527069)) (node (lf 12550627475) (lf 56630151028807) (lf 53332555735073) (lf 3473723)) (node (lf 127005338427527) (lf 14832738507) (lf 59930564976683) (lf 3375473))) (node (node (node (lf 5033385995) (lf 102266795671606) (lf 5033385995) (lf 5033385995)) (lf 132503030833297) (lf 6241853525) (lf 134706483601589)) (node (node (lf 10403094675) (lf 131956831289446) (lf 10403094675) (lf 10403094675)) (lf 136901614280857) (lf 14832853203) (lf 3260675)) (node (lf 121506572230805) (lf 1035945575462789254) (lf 194620672491619) (lf 3490127)) (node (lf 15637815465) (lf 114912858300559) (lf 62129722712109) (lf 3342709))) (node (node (node (lf 112710479093899) (lf 123157785346106) (lf 112710479093899) (lf 112710479093899)) (lf 11289920813158069854226) (lf 12617996333166656897094) (lf 136905641238713)) (node (lf 14429659271) (lf 12550758555) (lf 68725987057693) (lf 3211553)) (node (lf 10805813401) (lf 14564270217) (lf 128108608413863) (lf 3244381)) (node (lf 102816082649227) (lf 62128917192777) (lf 1135039063399170220) (lf 3408255))) (node (node (node (lf 9731956871) (lf 2064508) (lf 9731956871) (lf 9731956871)) (lf 7852236853) (lf 66526963769429) (lf 1794235)) (node (lf 1269787) (lf 139100905906333) (lf 139103053717661) (lf 3440943)) (node (lf 1368103) (lf 129207314800843) (lf 13282196222757367775272) (lf 3506535)) (node (lf 15906218155) (lf 132505178546321) (lf 132506990543024) (lf 133050571571216)))) (node (node (node (node (lf 11208351879) (lf 113260167282716) (lf 11208351879) (lf 11208351879)) (lf 96768768655502) (lf 120410819158163) (lf 66528306159701)) (node (node (lf 97317584773263) (lf 128657491050586) (lf 97317584773263) (lf 97317584773263)) (lf 101167352135846) (lf 8265118743802991411352) (lf 1056831)) (node (lf 14698373275) (lf 56630151012359) (lf 106390194929471084095471648) (lf 3350935)) (node (lf 1035927981531652230) (lf 15906513101) (lf 1630361895557480490) (lf 3482023))) (node (node (node (lf 13624254603) (lf 119858981978166) (lf 13624254603) (lf 13624254603)) (lf 1080961229026295952) (lf 14832804051) (lf 1135043461982863572)) (node (node (lf 1728659) (lf 131957099724906) (lf 1728659) (lf 1728659)) (lf 1116994424628641944) (lf 14698569883) (lf 3350935)) (node (lf 8117414157133615939724) (lf 5973286983) (lf 15705358563) (lf 3359063)) (node (lf 32438747504683) (lf 114363102478478) (lf 68727060930605) (lf 3449251))) (node (node (node (lf 918828891648401546) (lf 133053390143546) (lf 918828891648401546) (lf 918828891648401546)) (lf 133602810945683) (lf 1540282755446358086) (lf 136905573990584)) (node (lf 14429905043) (lf 68723570860085) (lf 123709890978005) (lf 3195173)) (node (lf 15100813465) (lf 50033081294923) (lf 1044962122311188646) (lf 3440993)) (node (lf 1053937981860438154) (lf 114912858316945) (lf 62129722695729) (lf 3539327))) (node (node (node (lf 11745222795) (lf 126457662455886) (lf 11745222795) (lf 11745222795)) (lf 12685090997) (lf 66526963769369) (lf 68727329366077)) (node (lf 50031738724379) (lf 1135011022429847708) (lf 9298167940976811278492) (lf 3162419)) (node (lf 30239724199943) (lf 1053962173398221003) (lf 132506789404841) (lf 3342697)) (node (lf 12684992653) (lf 8855446076609772716176) (lf 64329148555347) (lf 100065759117336))))) (node (node (node (node (node (lf 1138823) (lf 119856968712216) (lf 1138823) (lf 1138823)) (lf 11142112670088899674150) (lf 63227623530515) (lf 1666395641519816754)) (node (node (lf 113811198697607) (lf 138552290541646) (lf 113811198697607) (lf 113811198697607)) (lf 9002857885867424759956) (lf 123709622509721) (lf 14020102025498824769596)) (node (lf 10537361555) (lf 178126521466952) (lf 6376087639) (lf 3473719)) (node (lf 10847144912192706764806) (lf 5436448843) (lf 136904835670185) (lf 3506539))) (node (node (node (lf 22541666230281) (lf 128653330300956) (lf 22541666230281) (lf 22541666230281)) (lf 62125695688721) (lf 981902380739747986) (lf 68727597867061)) (node (node (lf 7674566190327676371080) (lf 126458870415456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 66524279136297) (lf 51133398278171) (lf 8658067553)) (node (lf 33537319477275) (lf 127008023060679) (lf 123709823844560) (lf 3342661)) (node (lf 7046897705) (lf 1695823) (lf 130307900137643) (lf 3473779))) (node (node (node (lf 13624369291) (lf 133053121708086) (lf 13624369291) (lf 13624369291)) (lf 63225878454323) (lf 14564368533) (lf 66528305946681)) (node (node (lf 954848893111279762) (lf 136355548954736) (lf 954848893111279762) (lf 954848893111279762)) (lf 11584834534455804051498) (lf 53332555817037) (lf 3547567)) (node (lf 10738679950) (lf 14564270279) (lf 57731273252903) (lf 3539287)) (node (lf 58827026554891) (lf 53331750412361) (lf 132507057873069) (lf 3391869))) (node (node (node (lf 43431850270727) (lf 1785946) (lf 43431850270727) (lf 43431850270727)) (lf 1089971177462849682) (lf 1777753) (lf 2072795)) (node (lf 963870386017157254) (lf 68723570745373) (lf 121510733389981) (lf 3162407)) (node (lf 1008894837687255184) (lf 58829174300683) (lf 62129454243913) (lf 3260771)) (node (lf 7315234859) (lf 123709085573265) (lf 13577380161131920359472) (lf 1179664)))) (node (node (node (node (lf 2617368583) (lf 131951596797976) (lf 2617368583) (lf 2617368583)) (lf 97318524510375) (lf 63228026183699) (lf 16443662547)) (node (node (lf 26940249612303) (lf 128657222615126) (lf 26940249612303) (lf 26940249612303)) (lf 1396149973103861810) (lf 123709622493337) (lf 16980484317)) (node (lf 120407060603027) (lf 14228750536) (lf 53332555800657) (lf 3359035)) (node (lf 127005875314855) (lf 7315529805) (lf 1925227) (lf 3309933))) (node (node (node (lf 1812062219) (lf 100067235512366) (lf 1812062219) (lf 1812062219)) (lf 97318524493969) (lf 1744981) (lf 139104933028083)) (node (node (lf 3422773267) (lf 136354475212896) (lf 3422773267) (lf 3422773267)) (lf 136901614297269) (lf 12765570287955625000986) (lf 3162371)) (node (lf 51131384602653) (lf 127008023044231) (lf 123709555343520) (lf 3408207)) (node (lf 15637749927) (lf 12322848423588720590862) (lf 1941613) (lf 3228021))) (node (node (node (lf 95117487743115) (lf 113262180548666) (lf 95117487743115) (lf 95117487743115)) (lf 63225610002451) (lf 9003002018649834406036) (lf 13872496542763149099064)) (node (lf 1253511) (lf 103916399583387) (lf 68725718605853) (lf 3244315)) (node (lf 53328528777233) (lf 15638077641) (lf 1612345848116068390) (lf 3473755)) (node (lf 96218878664843) (lf 62127843434513) (lf 1135039063399415980) (lf 3506557))) (node (node (node (lf 9731956875) (lf 1966192) (lf 9731956875) (lf 9731956875)) (lf 7852171315) (lf 53332287348761) (lf 1990843)) (node (lf 12416458905) (lf 139100906021037) (lf 139103322218701) (lf 3457325)) (node (lf 1482921) (lf 129206509478091) (lf 66528037642313) (lf 3408231)) (node (lf 90673421238059478307651596) (lf 132505178579089) (lf 132506789224625) (lf 126453501706256)))) (node (node (node (node (lf 11208302727) (lf 100066027552796) (lf 11208302727) (lf 11208302727)) (lf 792729753094504590) (lf 133605092925651) (lf 1099011914909499570)) (node (node (lf 97316511015053) (lf 138552827412566) (lf 97316511015053) (lf 97316511015053)) (lf 12416639155) (lf 136904298930329) (lf 139104664395965)) (node (lf 14698111123) (lf 56630687899719) (lf 106390194929471084095537232) (lf 3506491)) (node (lf 819750800968704134) (lf 15906480331) (lf 1630362445917470794) (lf 3408241))) (node (node (node (lf 9597722763) (lf 1490998) (lf 9597722763) (lf 9597722763)) (lf 132503030800529) (lf 7852466261) (lf 139104933028053)) (node (node (lf 12013707411) (lf 133056342933606) (lf 12013707411) (lf 12013707411)) (lf 136901614182553) (lf 14832853195) (lf 3285391)) (node (lf 6936696433977169445004) (lf 1035945575865442438) (lf 194621209362531) (lf 3539279)) (node (lf 15637881001) (lf 114912858267791) (lf 68726792478797) (lf 3252619))) (node (node (node (lf 95118293082253) (lf 126456320278586) (lf 95118293082253) (lf 95118293082253)) (lf 102816619602099) (lf 1540282755513507922) (lf 136904835801273)) (node (lf 14429905049) (lf 846779546229620890) (lf 68725718556701) (lf 3244321)) (node (lf 10805813393) (lf 15638012041) (lf 127008828350631) (lf 3318163)) (node (lf 129205167055019) (lf 62128917192721) (lf 1974385) (lf 3441023))) (node (node (node (lf 11745239183) (lf 117661569302606) (lf 11745239183) (lf 11745239183)) (lf 12416622771) (lf 53332287332377) (lf 1135040162709586106)) (node (lf 32437539397651) (lf 851282596235411612) (lf 139103053652125) (lf 3457327)) (node (lf 30239724216359) (lf 120410416439435) (lf 13282196226605859799080) (lf 3539303)) (node (lf 12685025453) (lf 132506252353681) (lf 132506722107568) (lf 136349106503696)))) (node (node (node (node (lf 13355835527) (lf 117658213859356) (lf 13355835527) (lf 13355835527)) (lf 96218677297294) (lf 133605361377491) (lf 66528306159669)) (node (node (lf 97317584773261) (lf 131956025983066) (lf 97317584773261) (lf 97317584773261)) (lf 1515577) (lf 9150562459341049888920) (lf 778303)) (node (lf 120409073868947) (lf 56630687883271) (lf 106390194929471083827036192) (lf 3547567)) (node (lf 3825541159) (lf 14027432077) (lf 15906726115) (lf 3506545))) (node (node (node (lf 10403045515) (lf 123157516910646) (lf 10403045515) (lf 10403045515)) (lf 1080961228892078224) (lf 16443416787) (lf 1117027414004367540)) (node (node (lf 14161240211) (lf 133056611369066) (lf 14161240211) (lf 14161240211)) (lf 1116994424494424216) (lf 14698504347) (lf 3416479)) (node (lf 8117414155484147122316) (lf 7047028807) (lf 16242229475) (lf 3408215)) (node (lf 58827026571307) (lf 114363102445710) (lf 13429734148749316948012) (lf 3506553))) (node (node (node (lf 918828892453732493) (lf 136351925076026) (lf 918828892453732493) (lf 918828892453732493)) (lf 102816619585683) (lf 14564384979) (lf 136904768684216)) (node (lf 1499271) (lf 33539064438813) (lf 123709890977997) (lf 3227941)) (node (lf 15100813457) (lf 58829174317131) (lf 127558852591782) (lf 3490145)) (node (lf 1053944578930204810) (lf 123709085573321) (lf 62129454063665) (lf 83572547584016))) (node (node (node (lf 13892706443) (lf 128656685744206) (lf 13892706443) (lf 13892706443)) (lf 12416622741) (lf 123709622509781) (lf 68727329235005)) (node (lf 50031738707987) (lf 1135011022027194524) (lf 9298154428528259072156) (lf 3326259)) (node (lf 56628540203047) (lf 981897982156300426) (lf 136904835915977) (lf 3359083)) (node (lf 15906349229) (lf 1728595) (lf 64329148555315) (lf 102264782405656))))) (node (node (node (node (node (lf 1204359) (lf 123155503644696) (lf 1204359) (lf 1204359)) (lf 11142112670088899674126) (lf 63228026216531) (lf 1666395641519685682)) (node (node (lf 13892968591) (lf 119861129461846) (lf 13892968591) (lf 13892968591)) (lf 1499191) (lf 136903762043081) (lf 14020102025498287898684)) (node (lf 10537361547) (lf 1679561) (lf 6376087631) (lf 3506487)) (node (lf 100617059377319) (lf 6241755211) (lf 1080992019110232232) (lf 3539307))) (node (node (node (lf 756688309946753158) (lf 131951865233436) (lf 756688309946753158) (lf 756688309946753158)) (lf 62125695639569) (lf 1089988771796639890) (lf 13724918087124272185396)) (node (node (lf 7674638247921714299016) (lf 128657893703776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 66524279136281) (lf 51133398212635) (lf 8658034801)) (node (lf 51129505521691) (lf 127008023109831) (lf 1013430876934635680) (lf 3162439)) (node (lf 11879653543) (lf 12322848423588720623686) (lf 15772442795) (lf 3506547))) (node (node (node (lf 13624500363) (lf 136351656640566) (lf 13624500363) (lf 13624500363)) (lf 63225475784723) (lf 16443482325) (lf 13872528070710125199448)) (node (node (lf 954862087250813074) (lf 138554572243056) (lf 954862087250813074) (lf 954862087250813074)) (lf 11584834534455804051482) (lf 68725987057755) (lf 3383707)) (node (lf 1318945) (lf 15638012103) (lf 56631493189671) (lf 3359067)) (node (lf 58827831861259) (lf 44535523123217) (lf 139104396091597) (lf 3416479))) (node (node (node (lf 43433863553039) (lf 1835104) (lf 43433863553039) (lf 43433863553039)) (lf 1089973376486105234) (lf 53332287348821) (lf 2072763)) (node (lf 10330428900450345582600) (lf 11658900734476825231388) (lf 139103053766813) (lf 3211559)) (node (lf 368681) (lf 12175256455500821782538) (lf 62129454243881) (lf 3309923)) (node (lf 4094042157) (lf 132505178595473) (lf 132507057856721) (lf 113259361976336)))) (node (node (node (node (lf 4764852231) (lf 133051108442136) (lf 4764852231) (lf 4764852231)) (lf 97318524510351) (lf 12470404365078758055954) (lf 134706483716307)) (node (node (lf 44532435656719) (lf 131955757547606) (lf 44532435656719) (lf 44532435656719)) (lf 1396146674501828646) (lf 136903762026649) (lf 16980484285)) (node (lf 102814874558603) (lf 1630279) (lf 53332555800609) (lf 3391803)) (node (lf 100617059360903) (lf 7315628109) (lf 59930565173323) (lf 3342701))) (node (node (node (lf 5033287691) (lf 1425454) (lf 5033287691) (lf 5033287691)) (lf 132503030849705) (lf 6241820755) (lf 136905641320661)) (node (node (lf 5570256915) (lf 138553498501216) (lf 5570256915) (lf 5570256915)) (lf 136901614297257) (lf 12765570287955624935450) (lf 3187075)) (node (lf 85837127663781805736280076) (lf 963883583378350214) (lf 1859683) (lf 3440975)) (node (lf 12416589993) (lf 12322848423038629232654) (lf 68727060930667) (lf 3277173))) (node (node (node (lf 112709673787531) (lf 117660227125306) (lf 112709673787531) (lf 112709673787531)) (lf 63225878437907) (lf 1761367) (lf 13872528070709319761976)) (node (lf 1499289) (lf 12685107371) (lf 68725987057749) (lf 3522845)) (node (lf 53328528744465) (lf 14027399305) (lf 1612345298024710182) (lf 3490139)) (node (lf 129204361732267) (lf 62128917192781) (lf 1080994218401956012) (lf 3359103))) (node (node (node (lf 96216999387275) (lf 1982578) (lf 96216999387275) (lf 96216999387275)) (lf 4094107701) (lf 48934106505241) (lf 1925339)) (node (lf 14563942553) (lf 139100906021021) (lf 123709890863261) (lf 3359023)) (node (lf 1482925) (lf 113813212455051) (lf 66528037642281) (lf 3424615)) (node (lf 11879686315) (lf 132506252353737) (lf 132506990739664) (lf 128652524994576)))) (node (node (node (node (lf 13355786375) (lf 102265050841116) (lf 13355786375) (lf 13355786375)) (lf 96768768688294) (lf 118211795902611) (lf 2007157)) (node (node (lf 114908697059469) (lf 123159932829786) (lf 114908697059469) (lf 114908697059469)) (lf 12416639143) (lf 136903761928345) (lf 1139544861982818492)) (node (lf 12550627467) (lf 56630687948871) (lf 106389051217826615441096736) (lf 3522875)) (node (lf 1035923583082487942) (lf 13758980237) (lf 1630362445917470762) (lf 3441009))) (node (node (node (lf 10403029131) (lf 113261912113206) (lf 10403029131) (lf 10403029131)) (lf 797232803100295312) (lf 7852499029) (lf 139104933028021)) (node (node (lf 1269907) (lf 136354877866086) (lf 1269907) (lf 1269907)) (lf 833265998702641304) (lf 14698569931) (lf 3293443)) (node (lf 8117288054694580748428) (lf 1646665) (lf 194621209395299) (lf 3162451)) (node (lf 15637749897) (lf 114363102478534) (lf 68726792478765) (lf 3375481))) (node (node (node (lf 774704907479523466) (lf 128655343566906) (lf 774704907479523466) (lf 774704907479523466)) (lf 133602945179827) (lf 1540279456911474758) (lf 136905574121688)) (node (lf 1499283) (lf 1548349) (lf 68725718491165) (lf 3293473)) (node (lf 15100813469) (lf 8560262142083443769480) (lf 127558852821190) (lf 3375457)) (node (lf 129204361715851) (lf 123709085573325) (lf 70926084186217) (lf 3473791))) (node (node (node (lf 13892722831) (lf 119860592590926) (lf 13892722831) (lf 13892722831)) (lf 12685058227) (lf 66526963769417) (lf 2072701)) (node (lf 50029725442067) (lf 1135011022429913260) (lf 9298167940976811344076) (lf 3506479)) (node (lf 56628003282983) (lf 129206509461643) (lf 136905372803303) (lf 3211625)) (node (lf 11879686285) (lf 8265082710607389065360) (lf 1085497268139327664) (lf 138548129792016)))) (node (node (node (node (lf 1368199) (lf 119857237147676) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 120410953375891) (lf 68727329415253)) (node (node (lf 114909770817677) (lf 133055537627226) (lf 114909770817677) (lf 114909770817677)) (lf 31339772813337) (lf 9150593986187708924056) (lf 210015311609918)) (node (lf 120409073868939) (lf 12027736550504451858438) (lf 123709890961617) (lf 3178821)) (node (lf 7046766631) (lf 15906611405) (lf 130307900334283) (lf 3359091))) (node (node (node (lf 11476787339) (lf 126456051843126) (lf 11476787339) (lf 11476787339)) (lf 1466419) (lf 14295916693) (lf 1135041812513849524)) (node (node (lf 99516339658901) (lf 136355146301546) (lf 99516339658901) (lf 99516339658901)) (lf 1531963) (lf 990912328639266970) (lf 3449251)) (node (lf 8117414157133615890572) (lf 7047094345) (lf 16242262243) (lf 3424599)) (node (lf 58827831877675) (lf 113813011087502) (lf 13429788193594314162220) (lf 3187075))) (node (node (node (lf 1171471) (lf 138550948364346) (lf 1171471) (lf 1171471)) (lf 133603213631667) (lf 14564384967) (lf 1121530463204868280)) (node (lf 1761415) (lf 68723570860077) (lf 139103322218715) (lf 3260709)) (node (lf 88521223381137) (lf 58829979623499) (lf 127008761233574) (lf 3514795)) (node (lf 1053944579064422538) (lf 132505178595529) (lf 13577380161132188991568) (lf 85771570872336))) (node (node (node (lf 113811198697611) (lf 131955220676686) (lf 113811198697611) (lf 113811198697611)) (lf 16443187381) (lf 136903762043093) (lf 68726792364093)) (node (lf 50031738707979) (lf 4228341815) (lf 6510338139) (lf 3359031)) (node (lf 56628003266567) (lf 1053955576194228362) (lf 136904835915945) (lf 3391851)) (node (lf 8707709976289488486540) (lf 50033618231379) (lf 64329148424243) (lf 1245208))))) (node (node (node (node (node (lf 1204363) (lf 126454038577176) (lf 1204363) (lf 1204363)) (lf 11142112670088899641358) (lf 50033618214931) (lf 1666395090623021106)) (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 34638441930803) (lf 136903762043033) (lf 16980549869)) (node (lf 12550643867) (lf 1745097) (lf 6376054863) (lf 3522871)) (node (lf 127005338443943) (lf 7315497035) (lf 1117020816129196200) (lf 3178861))) (node (node (node (lf 900812294652502150) (lf 136349911810076) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524526737) (lf 1089990970819895442) (lf 13724936101522781667380)) (node (node (lf 7674638256168252850316) (lf 131956428636256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11511308765289616048152) (lf 50033349713947) (lf 8658034785)) (node (lf 33537051025429) (lf 118211393151111) (lf 123709823844512) (lf 3162443)) (node (lf 12416524455) (lf 12322785372643846045710) (lf 15772246187) (lf 3539315))) (node (node (node (lf 7453250302387237781643) (lf 138550679928886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 32439284424723) (lf 14832803989) (lf 13872528070710125199416)) (node (node (lf 1253523) (lf 138555109113976) (lf 1253523) (lf 1253523)) (lf 11584834534455803985946) (lf 53332555816989) (lf 3490073)) (node (lf 18143888220177) (lf 13490512009) (lf 1612345848116297798) (lf 3391835)) (node (lf 10994520702001000833034) (lf 62128917192783) (lf 139104396091565) (lf 3441021))) (node (node (node (lf 43433863536651) (lf 1884262) (lf 43433863536651) (lf 43433863536651)) (lf 1482805) (lf 53332287348809) (lf 1990891)) (node (lf 12416393365) (lf 103916399665309) (lf 139103322218709) (lf 3162411)) (node (lf 160532187676712) (lf 12175328519691929477130) (lf 66527500755017) (lf 3342691)) (node (lf 7315267629) (lf 132506252353741) (lf 132507057856689) (lf 119856431841296)))) (node (node (node (node (lf 4765048839) (lf 136349643374616) (lf 4765048839) (lf 4765048839)) (lf 97318524477583) (lf 12470512451469814947858) (lf 16309313747)) (node (node (lf 44533509398543) (lf 133055269191766) (lf 44533509398543) (lf 44533509398543)) (lf 1396149973103861798) (lf 136904298930377) (lf 16980353213)) (node (lf 120407060603019) (lf 47834058006599) (lf 70925010313297) (lf 3440955)) (node (lf 127005875364007) (lf 14027432139) (lf 59930565173291) (lf 3285391))) (node (node (node (lf 2885902347) (lf 136351119769646) (lf 2885902347) (lf 2885902347)) (lf 132503030849681) (lf 7852433491) (lf 136905641320629)) (node (node (lf 1220755) (lf 128658296356966) (lf 1220755) (lf 1220755)) (lf 136901614297241) (lf 12765570287405265141786) (lf 3227907)) (node (lf 88521223397517) (lf 1035941177416278150) (lf 63229100089443) (lf 3457359)) (node (lf 11879653513) (lf 114912858300615) (lf 62129722712141) (lf 3309941))) (node (node (node (lf 95118293049483) (lf 119859250413626) (lf 95118293049483) (lf 95118293049483)) (lf 11289668611578937106450) (lf 52232775721043) (lf 136905641238745)) (node (lf 1761433) (lf 12550824107) (lf 68725987057741) (lf 3178785)) (node (lf 1297054836503805968) (lf 15638143177) (lf 128108608643271) (lf 3539291)) (node (lf 102815948431499) (lf 62127843418129) (lf 1135037413930401964) (lf 3383707))) (node (node (node (lf 113809185431691) (lf 2031736) (lf 113809185431691) (lf 113809185431691)) (lf 7852204085) (lf 66526426882073) (lf 1925307)) (node (lf 101715631349897) (lf 139100905971869) (lf 139103322218653) (lf 3408175)) (node (lf 12081004712) (lf 120410282221707) (lf 13282160193960348811304) (lf 3457383)) (node (lf 12684992683) (lf 123709085524113) (lf 132506990739632) (lf 131951059927056)))) (node (node (node (node (lf 1171591) (lf 1277980) (lf 1171591) (lf 1171591)) (lf 96768768688270) (lf 133605361361107) (lf 68727597867123)) (node (node (lf 88520417992841) (lf 126458467762266) (lf 88520417992841) (lf 88520417992841)) (lf 12282388647) (lf 9150593986187843240136) (lf 1056863)) (node (lf 14698111115) (lf 47834057990151) (lf 106390194929471084095537184) (lf 3309885)) (node (lf 1035927981128999046) (lf 14832771277) (lf 1630362445917274154) (lf 3457393))) (node (node (node (lf 11476770955) (lf 117659958689846) (lf 11476770955) (lf 11476770955)) (lf 1080961229026328720) (lf 14564368595) (lf 136905641074869)) (node (node (lf 1466515) (lf 138553901154406) (lf 1466515) (lf 1466515)) (lf 1116994424628740248) (lf 120410684874907) (lf 3326211)) (node (lf 8117414157133615939732) (lf 5436416071) (lf 133606435250403) (lf 3277139)) (node (lf 1400875) (lf 936862535504150670) (lf 68727060930637) (lf 3424633))) (node (node (node (lf 918820095555379338) (lf 131953878499386) (lf 918820095555379338) (lf 918820095555379338)) (lf 102816485367955) (lf 1540282755513507910) (lf 136905574121656)) (node (lf 1761427) (lf 33539064504349) (lf 105181121517887267174711324) (lf 3178789)) (node (lf 10805780625) (lf 1663051) (lf 127558852821158) (lf 3408225)) (node (lf 1053944579064430763) (lf 132505178595533) (lf 62129722695761) (lf 3506559))) (node (node (node (lf 113811198713999) (lf 123159127523406) (lf 113811198713999) (lf 113811198713999)) (lf 16443154611) (lf 53332287234073) (lf 68727329366109)) (node (lf 32437539397643) (lf 1135011022429913244) (lf 9298167940976811344028) (lf 3522863)) (node (lf 56628540153895) (lf 129207314768011) (lf 132506789404873) (lf 3309929)) (node (lf 15906250925) (lf 8855378520966094717072) (lf 1990771) (lf 85772107743256)))) (node (node (node (node (lf 1630343) (lf 123155772080156) (lf 1630343) (lf 1630343)) (lf 62125695688749) (lf 133605092909203) (lf 68727329415221)) (node (node (lf 114910844690577) (lf 136354072559706) (lf 114910844690577) (lf 114910844690577)) (lf 66524279136309) (lf 1794139) (lf 8658067577)) (node (lf 8043618171440365453450) (lf 118211393167559) (lf 123709890896033) (lf 3227973)) (node (lf 3825606697) (lf 15906480269) (lf 15906726091) (lf 3391859))) (node (node (node (lf 13624270987) (lf 128655075131446) (lf 13624270987) (lf 13624270987)) (lf 32439284441139) (lf 14832836821) (lf 2039929)) (node (node (lf 117110136348821) (lf 138554169589866) (lf 117110136348821) (lf 117110136348821)) (lf 33539064422427) (lf 1810525) (lf 3482023)) (node (lf 1319067) (lf 7047159881) (lf 1892455) (lf 3473751)) (node (lf 32438747488267) (lf 1712209) (lf 139104396091627) (lf 3219847))) (node (node (node (lf 25839664226315) (lf 1687630) (lf 25839664226315) (lf 25839664226315)) (lf 133602945163411) (lf 14430134471) (lf 2072819)) (node (lf 1761463) (lf 68723570860061) (lf 123709890977949) (lf 3309861)) (node (lf 123705863938201) (lf 58829979639883) (lf 1908841) (lf 3539297)) (node (lf 1417261) (lf 114912858284177) (lf 13577380161132188991536) (lf 100065222246416))) (node (node (node (lf 11745222791) (lf 133054732320846) (lf 11745222791) (lf 11745222791)) (lf 12685058197) (lf 123709622509769) (lf 14020102025498824900700)) (node (lf 10404224881745549475850) (lf 4228341807) (lf 6510338135) (lf 3408183)) (node (lf 56628540137479) (lf 1053962173263995018) (lf 136905372803273) (lf 3441003)) (node (lf 1433647) (lf 63227757764691) (lf 63228563054643) (lf 113259898847256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20b2464c41b08c1 0xc2a465c7e30446 0xd041dc48cd8692 0x1f3c3b448cf877a) (w 0x234e3dc86f091a3 0x235645185611155 0x235e03b83d90771 0x1e5246cc7b90f6d)) (q (w 0x178c46dc7b70f72 0x237e29b855491bb 0x1d62376c7cf0dd9 0x238e3db88e18f72) (w 0x1a72472c5610c89 0x23a636088e78fae 0x23ae36287cd0d39 0x1f3c3da48ed8f6a))) (q (q (w 0x23c63e7875491df 0x1a743aa87cf0f99 0x1c2a47ac51b11e7 0xf4c3f5470b8f9e) (w 0x1d4c36f48f79162 0x23e618181670e42 0x1dba47dc8ed0c91 0x23fe2a688fd8d7e)) (q (w 0x1bf2480c8ed11c9 0x6ac2c448ef91de 0x241600b83ba9207 0x241e1dd838f1199) (w 0xc9c185836d0011 0x1f3c3c84909863e 0xc2a486c7cd1217 0x1eea1ecc3d907be)))) (q (q (q (w 0x74c10d47bb8d82 0x24460bd8202921f 0x1e4246ec8dd11c9 0x1b0c3ec46ed8dda) (w 0xbfc41649138d3a 0x241e48383bc922b 0x1be248bc1c10409 0x15442c346f98f7a)) (q (w 0xb643404919868a 0x17ba48dc69f0c46 0x177a48ec5f30732 0x9a48fc2210ada) (w 0x242c3b440138026 0x248e13982609243 0x218c43284dd10e1 0x249e2df85ec924b))) (q (q (w 0x15d4494c18f0aad 0x21ac416883310ce 0x1244295492b90de 0x21c41768848925b) (w 0x24be1f0852a85db 0x20d2498c0850285 0x22499c82b010a 0x1f0249ac82b00f2)) (q (w 0x1d743ad49378d8a 0x1cbe3cc872e9273 0x1cc249dc3ed0a55 0x1bd637a87318eba) (w 0x1d1249ec6bd0e01 0x24fe3aa87458f9e 0x1c32389c6c10e25 0x1c4c3a649418f8a))))) (q (q (q (q (w 0x250e3a287c08e27 0x40c4a2c1050011 0x25261ed830a928f 0x149c29584eb09ce) (w 0x253619283b49297 0x1a724a4c4db1291 0xf5429447d38fa6 0x1244245830b09d6)) (q (w 0x244c383494f9296 0x13ac273830a9227 0x254e1b9885e92a3 0x21824aac6bf0de5) (w 0xc2a4abc86509fe 0x256e42f895987aa 0x44c4aec1170011 0x1414283888512bf))) (q (q (w 0x258e3e786fc92c3 0x19224b2c8ef051d 0x1b0438247bb8f76 0x259e3dc873c8d83) (w 0x1ed44b4c7cf0e71 0x1bcc3cc87d492d7 0x25b610386f38d3a 0x81c37bc6c30ded)) (q (w 0x1eee3dd874092df 0x115c4b8c9670e59 0x1d524bac3ab12e7 0x1f143e1497792d2) (w 0x2408b886292f3 0x2ee1fd80bb0956 0x59c38487bf0db1 0x25ee26c830a8e13)))) (q (q (q (w 0x4544bec07b0285 0x2606042821692ff 0x1b824c1c71d0605 0x115a35cc1670d72) (w 0x1e40a146e18e72 0x4544c3c82d130b 0x212441980090602 0x18ac32c4989818e)) (q (w 0x26362f1886a9317 0x224c7c45f0779 0x444004499180f6 0x217a4cac1151327) (w 0xc0441649979322 0x217c41980851333 0x26764a086fe9337 0x1ca24cfc291058a))) (q (q (w 0x268e3aa89a18f9e 0x1d1a4d2c3ed12a1 0x269e39d87478f8a 0x1a7c43749a98956) (w 0xc2c1f385229357 0x26b6319857f12a2 0x19524d7c6590cb6 0x1a9443749b18c56)) (q (w 0x25441f385289367 0x26d6438886b0616 0x26de44685751111 0x26e6351869f1155) (w 0x26ee43286a710dd 0x152c4dec8fd0e7d 0x1c024e0c457137f 0x1ee439648d391a6)))))) (q (q (q (q (q (w 0x27160c7855a9387 0x1144e3c18f0435 0x1f41dd83b90662 0x272e20288969393) (w 0x74410d49cd9166 0x218c202886c939f 0x274e338866b13a3 0x2756336866713a1)) (q (w 0x2184089850310c5 0x217a4b0c961132e 0x22924bac86112ea 0x74410b49d78a5e) (w 0x17b24edc07d13b3 0xd2c2c349dd8b92 0x1f5a4efc5f10bde 0xd3c2f947d78eba))) (q (q (w 0xe3c1fc49e18692 0x278e1dd83bd0692 0x22523cbc6bf0f2d 0x207e40f88ad0996) (w 0xfe24f2c3990ba1 0x1dea4f3c3070612 0x236c32649e98f9e 0x27ae19483ba91b7)) (q (w 0x27b616f81c1058d 0xade15c816b056d 0x1e8215cc70d0585 0x27c638789ef8f72) (w 0xef44f9c38f06fd 0x1f3c3ce49f58776 0x27e636187a693ef 0x1e424fdc1ad0469)))) (q (q (q (w 0x1f1437f49fd93ee 0x24dc3ce49ff8f3e 0xb7c30186830f3b 0x193249bc6970492) (w 0x1af43e34a018f6a 0x223e3c7b70d06 0x281606e8a0381ae 0x281e16f8249133d)) (q (w 0x1aaa469c8d30411 0x436b8a098f7a 0x6ec0e18a0b82ce 0x28363e2879e8387) (w 0x1e7c35d86ff0515 0x23bc3244a0f8d36 0x283c302844f0516 0x822227c69b0d2e))) (q (q (w 0x1f143b54a0f8382 0x1aac0004a118f3e 0xd0419846ab8d5a 0x285606a80089427) (w 0x25e43c94a1781b6 0x286e00f83ba9433 0x113e30b82a5089d 0x193250ec6170c09)) (q (w 0xee250fc28f11de 0x76a509c3bd1426 0x1f143774a2183da 0x86c51082188ddf) (w 0x28961ee830a9447 0x1c52513c0b50011 0x185c34146c38d86 0x28a60bd854c8e2b))))) (q (q (q (q (w 0x1c0a385c70b0f81 0xdc41de4a2b8d7e 0x28062b08a00945b 0x28be1e982230bc5) (w 0x178a394c90b0e51 0x267414448db91b6 0x2676220863a9217 0x85a518c7990f01)) (q (w 0x85a519c1ef03e6 0x28de0cb8a35834a 0xb12515ca2b0edd 0x7042cb4a398492) (w 0x28f63e2877c9477 0x17a42e64a3f8dfe 0x1e843dc877e9483 0x291630085931487))) (q (q (w 0xb0a521ca430b31 0x15dc2f64a478d86 0x1bb637682049493 0x1cd2377c6ef0ef9) (w 0x151a39ac71d0f7a 0x1ef43934a4b8abe 0x252626c8948949b 0x20b2527c3e10a45)) (q (w 0x16b43424a51810a 0x2956336886294a7 0x195252bc8610a06 0x106425e4a598abe) (w 0xf6c1ea830b09b2 0xed40408961132e 0x141c42f8957077a 0x2586430850310c6)))) (q (q (q (w 0x178422a89690f21 0x63c43788cb08de 0x10ec3fe80e30caa 0x56429083fb0832) (w 0xc3434b8143097a 0x8418383310aa2 0x25841d983e3077e 0x217c1f0886b0b5a)) (q (w 0x295c43489570a0e 0x140c431866310e2 0x10dc29143b390c2 0x257c25e89570766) (w 0x140c43189610042 0x17b443543b390c2 0x297605c842494b7 0x844af84bd0766))) (q (q (w 0x140c431866912c2 0x50429543b390c2 0xc2c1ed83430772 0x255c1d984d909b6) (w 0x140c431850710be 0x21ba1d9c96110c2 0x113c4374961854a 0xc2c24584890ffa)) (q (w 0xda41d783210a46 0x141c42f850310c6 0x113c0d58554889f 0x12cc4ab81990326) (w 0x198c4388a570a7a 0x20cc12483b3003a 0x19c4424866910da 0x297e430850310c6))))))) (q (q (q (q (q (q (w 0x17ac530c3bf1319 0x113c2aa83bb0abe 0x85c10e81a5032e 0x1e4438682c3036e) (w 0x1bfc16f86c50d76 0x55414888170dfa 0x92452f80850286 0x5c434d86971066)) (q (w 0x19c442484b312ae 0x295c334853d10da 0x12ec00e866310e2 0x217c1d9850310c6) (w 0x2406a88610a0e 0x218c1d98373003a 0x2184283850310be 0x178252bc0df0767))) (q (q (w 0x19c44244a5f8b5a 0x1ee63dc876c94c7 0x256a532c3250779 0xee24adc85f07b6) (w 0x136c1854a678076 0x29ae16f881694d3 0xa942b089650c8d 0x196c225886f0c2a)) (q (w 0x5ac0d381ab0182 0xc943fe8867032e 0x11840ac815501ae 0x5c434d86970a4e) (w 0xecc23d8a571066 0x29b6020814292cb 0x6640cb80411469 0x118428f83250286)))) (q (q (q (w 0x35c502899712ca 0x11ec1f0886b14ae 0x741d1895b0766 0x29be21f830a92cb) (w 0x1dbc433852f0a99 0xef435f830d064a 0x35c14889970e06 0x19c443488490492)) (q (w 0x74334886d0cda 0x259443284fd10c6 0x20cc1d981710d36 0x6624b2c3a314ae) (w 0xee41da8085064a 0x295c1d98a71803a 0x2141dc496592ca 0x29d629788fe94e7))) (q (q (w 0xc8c14888670e06 0x1a6c23f8461061a 0x295c41983b302e2 0x21a4424824912f6) (w 0x21b4336867109b6 0x744af8669097a 0x1404282886510c6 0x295c419896510be)) (q (w 0x1c1c4fc860692cb 0x155443382910a5e 0x5c434d83410696 0x109a4bdca571066) (w 0x9244bd49f98172 0x19c425888490a46 0x20cc436853d13f2 0xecc23f83fb14ae))))) (q (q (q (q (w 0xc7c1da497b90d2 0x25ea53bc85f12b6 0x1414431841b0cda 0x25ee4b283b314ee) (w 0xeca53bc0791059 0x196c4374a7988b6 0x6dc35d82b894f7 0x50414880470dfe)) (q (w 0x55440b82df140a 0x29e429185270736 0x25ec18581710d36 0x198c43884b10972) (w 0x20cc33888490492 0x259420d886d14ae 0x256c53842b98766 0xae4431850510be))) (q (q (w 0x265a15cca570766 0x263c20dc85f0102 0x218c282885f12f7 0xecc15c8411082a) (w 0x10744bd42b992ca 0x13f4280886310be 0xecc4b282b910ca 0x85c0228a048573)) (q (w 0x65c0d282b90766 0x295c1d983250332 0x28dc0cc441d8042 0x185c32a886e92cb) (w 0x1034302897b8c2a 0x435886b30e6e 0x1e7c39683a700c6 0x267c35d86bd01e6)))) (q (q (q (w 0xa4416f86ff0e02 0xefc12488170fc6 0x21c4424815502b6 0x19c4293852310da) (w 0x10ac26c86690cc6 0x259419185510616 0x1174014804506de 0x14144328863140a)) (q (w 0x1a6c20e885f0a02 0x20cc1d9844d02e2 0xc3415c835714ae 0xfc502440d8042) (w 0x103615c83b3081a 0xeca20ec0d70765 0x107400446b1940a 0x118220ec2b9007e))) (q (q (w 0x2194431847f096a 0xae420685010a0a 0x13f443246b38766 0xeec1b983db10c6) (w 0x103415c86b310be 0x218a359c6b1083a 0x1cde27e850112a6 0xad44a9c16d0475)) (q (w 0x16240c98659042e 0x10ec29e85550356 0x259423080cf0826 0x256c1f083e308f6) (w 0xecc1d183bb06ea 0x11420e840d14ae 0x1ac439b88650d66 0x11ec230441d8572)))))) (q (q (q (q (q (w 0x218c1b7830b0822 0x1acc20683b30a0a 0xae4358873710ca 0xae420e885e8573) (w 0x163c2ef42b9803a 0x20b21d9c2030a92 0x6c42c3440d8436 0xc2a20ec5ed0be2)) (q (w 0x11fc185458f8882 0x70420646b188f6 0x55429446b3836e 0x21ac1f085f092cb) (w 0x80c2d5821d0446 0x1af43be86f10b2e 0x1a6c37f87010d76 0x28de247830a932f))) (q (q (w 0x296a52bc1690575 0x7044244a5b8b56 0x257c04083bc94e3 0x106420d4a79897a) (w 0x217c1da83bd12b6 0x29f621c830a8833 0x19fc2af856114b5 0x1a5c3da87c10c8e)) (q (w 0x196c13e863c94b7 0x13645344a7f8caa 0x2a062d6886a94d3 0x2a0e30b846f0c91) (w 0x8de11c8169046d 0x21a411cc66110e1 0x1ec4c784bc950b 0x75a4c7ca05022e)))) (q (q (q (w 0x864023858502d2 0x27c04e83e512f6 0x14bc40b8163126e 0xc94185886709c2) (w 0x21241a0839708ba 0xef40a1887110d2 0x198c33686710772 0x19a4436898f097e)) (q (w 0x20cc03d8737022e 0x217c06f8a05019e 0x27615c88650a02 0x1cde433852f10d1) (w 0x24da4c7c65910dd 0x19c443488490a5e 0x12fc436897b0cda 0x205c284849f124a))) (q (q (w 0xc8c433866909be 0x20cc2588461068a 0x136c18586b101be 0x1caa49bc09d09b2) (w 0xb0c1d3870d0f8a 0x1f8c12482df00ca 0x5540ad8833102e 0xefc18681c101be)) (q (w 0x21242918461105a 0x86c434852710e2 0x198c338885f0d62 0xdbc022803f06ee) (w 0x1a6c25e835706e6 0x21b449b809d0572 0x281408b8a050cd2 0x5ec0db840c86ef))))) (q (q (q (q (w 0x1c3c1d3c2910586 0x1e8435d86bd0dfe 0x92416f86070f3e 0x5540a08833102e) (w 0x1574433852f01be 0x21c4434853d1092 0x198c33686710a4e 0x24dc04e82b90d36)) (q (w 0x117c1fd866910da 0x178204ec37708b6 0x25ec2d6860113fa 0x6b415a43778d2e) (w 0x13f429188648e1f 0x1e86335886c8f3f 0x70452d88490c2e 0xa3c37e89970d8a))) (q (q (w 0x24de0bd869b054a 0x265e2a58a2b051d 0x195432c855f0536 0x20b40bd893710de) (w 0x242410d8869088a 0xee41ab804506ea 0x37c41982b90d36 0x1f8c25f80cf0ffa)) (q (w 0x35c20d852b02b6 0xc94433830d140a 0x217c18f895110e2 0x1e7c27e88650a0a) (w 0x19523cfc09d10c6 0x24de2af89098c2a 0x1e443e085df0cfe 0x157c32d49fd8d2e)))) (q (q (q (w 0x1da4147854b0536 0x1a6c4fe86c50dfa 0x1bc43b783b28ed3 0x1b1435e86bf0f22) (w 0xa3c37e87010e06 0x1a6c34b82a50ac2 0x1e7c1dd43b382f6 0x35c282841b10be)) (q (w 0xeda378c09d10c6 0x1bc422e86b106da 0x281427e886510be 0x218c06b85050836) (w 0x6cc2c246f1813a 0x21bc37ec6550cb2 0x232c2ae88670766 0x86c434853d105a))) (q (q (w 0xf6c15c804506ea 0xef41f0886b07c6 0x281423084130876 0x37c41980d70836) (w 0x256c23d80cf0ffa 0x2194282885f0de2 0x1c0604e886309fa 0x1a5c2f189210a95)) (q (w 0x1da425083768edf 0x21b4438852f0b5a 0x157c32a862d0c66 0x6c432d43778ede) (w 0x86c0e5823b035a 0x5ec1bb44a18432 0xae4250882d1196 0x88c1d9437790d6)))))))) (q (q (q (q (q (q (q (w 0x1edc30a86468767 0x55406086bd0896 0x50c0b587950a3e 0x874020823b0bc6) (w 0x20b410c821b0396 0x21bc15285610766 0x106c15c869706ee 0x1f8c4ad83bf0ffa)) (q (w 0x217c1f0886b07c6 0xdde27e88650a0a 0x281a1d9c1d50435 0x19bc40b884901f2) (w 0x149c436887102aa 0x1954222862d0c66 0x1dbc2af856110de 0xecc41688cb02f6))) (q (q (w 0xc94433837710d2 0x21ac380830d08be 0x256c1f183e108f6 0x106c41986f1077e) (w 0x37c50280d7019e 0x141427e885f10ca 0xae434d809d10c6 0xdde5188596813b)) (q (w 0x1af629483b10285 0x255c15c844f0ab9 0x21c41b8853d0966 0x19a443682490cc6) (w 0x285c41986711092 0x218c283885f06e6 0x113e04e88610a06 0x1afc37f8711074d)))) (q (q (q (w 0x1a6c3be87810d76 0x1acc2cc43a78572 0x113c433852f074e 0x5540a0881705be) (w 0x21c442482490d7a 0x198c33884bb10da 0x255c15c86690966 0x20cc1b8886906ae)) (q (w 0x141c42f8373142e 0x274430850310c6 0x1c9c1b28596874f 0x1c7441686ad0382) (w 0x135443783030942 0x1154342846f08da 0x1aec39c877b0f86 0x17743c887930d8a))) (q (q (w 0x21ac16f855f0b5a 0x205c3fe85570052 0xcc400483bf07c2 0xee40aa815b02b2) (w 0x10dc0a1830d003e 0x106420d83070856 0xfec05c84250972 0x217c4ab82b90d2e)) (q (w 0x19a429e83a70a0e 0x19b4434866310e2 0x140c43186711092 0x257a15cc09d10c2) (w 0xd9625e8a79003e 0xed40a083430a55 0x136c4ad830b0772 0xe9c15c836509b2))))) (q (q (q (q (w 0x141c281885f10c6 0x27604e886112ae 0xef215cc3db12b1 0xf841da4365810a) (w 0x4504871c874f 0x91c50544198606 0xfb4185444f847e 0x11b6035814288ab)) (q (w 0x12e629583970a4d 0x12ee29483490a4d 0x1356035815b0285 0xcb234bc6a310e1) (w 0xc2427c46ad8686 0xf4c28d44f789ee 0x1ace3ae879a89f3 0x1aee32a81b30cb1))) (q (q (w 0x23ea35ec5530a75 0x23cc28b46bf8c2e 0x1bc63a387d08d8b 0x1314380c69d0952) (w 0x1062388c4fd0d46 0x156a1acc35906c2 0x173a1b0c34b0682 0xb04303471d873a)) (q (w 0x117422547278b32 0x16b42c9473988be 0x541a380268ed3 0x1dbe2ba85f2868f) (w 0x1dee22b89770a35 0xff620383fd0831 0x101e248848b0615 0x1152248c489146d)))) (q (q (q (w 0x7dc38e445587ce 0x1d2a3bec5f30bda 0x166425487810f32 0x72c0b7478186be) (w 0x61c3cac0090f27 0x1724185479b8322 0x12b23cfc9e10bde 0x28d410d47b7898a)) (q (w 0x255e0218a669243 0x145a3e8c7d10d39 0x1e924acc4ab127e 0x27f63a686010eba) (w 0x1d6a474c8e90e99 0xf442ee46b38d66 0x4240a14a078ac6 0x244e489828a9413))) (q (q (w 0xa2c360c6c10e81 0x1f563ea869c946b 0x1cf639e88e10a2d 0x155a470c3c70bb9) (w 0x146a51bc18b0af2 0x12fc3624a5b8786 0x29e60d2819494cf 0x1f5e34e87d70e81)) (q (w 0x1b82543c4d10d89 0x1f143e846e18f9e 0x19fc3e1c7c30f8b 0x2a2626286c48f9f) (w 0x1952391c7230605 0x23c42894a8b8bca 0x1d743a047cd8f9a 0xb2436187d88e83)))))) (q (q (q (q (q (w 0x1c6c38348f18d3a 0x2a3615289128e0f 0xed2547c01f08c1 0x1a12548c3b90036) (w 0x1d6e3ad875d0f96 0xb7c16247cb8a2e 0x2a5638382909527 0x2a5e547832f08c1)) (q (w 0x2a66186846308c1 0x2a6e1da8a910661 0x148a54ec4810df9 0x740ca4a9f8902) (w 0x24fc28c4aa18532 0xe741cc85229547 0x2436486869c954b 0x196a553c5610a8d))) (q (q (w 0x2aa62be8557034e 0x15f4555c18b0aad 0x1c7e38f8302955b 0x2abe2ee8a190cfd) (w 0x2ac62ab80210659 0xca42ae4ab38aaa 0x1554481855c956b 0x2ade2af85dc9207)) (q (w 0xb1c386c7c50e19 0x2ae62ba86548f8b 0x2a6a55dc7550a31 0xc2c15c8abd86d6) (w 0x2b060d58584957f 0x15ca390c7210605 0x2b0e2a3854d033a 0x1a72562c481152d)))) (q (q (q (w 0x268c28c47cd8f9a 0x1cd418149a38752 0x1cd63ae874c8607 0x1db2386c70d0589) (w 0x23cc28c474d9386 0x1a7437884aa8edb 0x14a421f852a8de3 0x2b1e18a83a49387)) (q (w 0x17b2564c32508c1 0x1d1c2544acb8aea 0x4e0d48012959b 0xeca0d4c6a511c9) (w 0x13f43db43b380f2 0x2396352891e8f6f 0x267a27cc6a909f1 0x13fc3bd491f85fa))) (q (q (w 0x267e27e8a888ef7 0x2ea4acc4fd12b1 0x2744ba40bb813a 0x128603c84a092eb) (w 0x235ac6b50001 0x1abc00046b78d6e 0x1abe36b81668003 0x59a36bc6d902cd)) (q (w 0x1b740b346d98db6 0x59e36f81668db7 0x1a720f5c6eb03d5 0x1e640f5469d8fb2) (w 0x1b1e3ae86c683d7 0x1d82366c71b0d99 0x1ef439246dd8f7a 0x1b263de86c88dbf))))) (q (q (q (q (w 0x1b9a371c7bd0dc5 0x1efc36b46e78f7a 0x1bae3d987aa8daf 0x1b62000c7b30001) (w 0x1ecc38f46d98f66 0x1c7e3c787628e37 0x1b5236dc78f0db5 0x1d4c35a46d58ea6)) (q (w 0x1c863a987208d6b 0x1ada37dc7190df5 0x6ac48c46b78e32 0x1c961cc8a408e33) (w 0x27223a9c2ff13d9 0x1a8c4cf475d8006 0x2ee07880ba8ec3 0x1caa3b1c35f158d))) (q (q (w 0x161c2f9478f8e8e 0x1e662e781f702d2 0x3e454947ab883a 0x1ef614989228f67) (w 0x23e23dfc39d0be1 0x17822b3c5670ad2 0x25ac22947d9921a 0xda454d49198c92)) (q (w 0x267e2e2841c92d7 0x272602e80f10285 0xed44f6c03f06fd 0x7dc2e74a418776) (w 0x12b2544c5ed0be6 0x132c07c86851286 0x18b455c4a9385be 0x2b3e48685dc958f)))) (q (q (q (w 0x312568c0b90845 0x4d409c80af04fe 0xfa40b0852884ff 0x5c42ad4ad389da) (w 0x2b5e186855f15ab 0x1df256cc8e90959 0x28f42c94adb8aea 0x1f662d687d895bb)) (q (w 0x2b1a56fc1a50531 0x27bc3964ae18912 0xc641d54ae38c02 0x250c2554ae580c6) (w 0x2b9e3e186829287 0x151c25487350ee1 0x1a0a574c35f062a 0x250e16f80f91286))) (q (q (w 0x12a4300858d0cfd 0xcc41dd4aeb92f2 0xdfc576c03f0006 0x12aa578ca9b15df) (w 0x2bce34187b30bfa 0x246257ac0190011 0x1f1c3244919854a 0xc5c18783588f8f)) (q (w 0x2bde390877686b3 0x7a42dd87210f15 0x164c518873e8b77 0xd7c18a852f08a2) (w 0xfc004478b880a 0x250e265894295f3 0x2bee2dc85b711f1 0x2aca57ec5ad0bb9))))))) (q (q (q (q (q (q (w 0x185432c4aff8aea 0x2bca581c29b1603 0x1d22579c4cb01f2 0x27f42544b0593de) (w 0x2c1e2af85ec93fb 0x103a380c35f0e01 0x3418e43038606 0x103e1e387cc863b)) (q (w 0xc2a2b7c1a30add 0x1e32584c4f109e6 0x16b433f478d8d72 0xc341fd84609617) (w 0x27e42304b0d8952 0x2c3e2bb855493f3 0xc8c2aa4b118646 0xd141a085ec9627))) (q (q (w 0x17c41a585ee962b 0xea418e83a4962f 0x19341378626863b 0xe141d246278c8a) (w 0xe4c1be4b198712 0x19142b786489637 0x1c6c3a884d68adf 0x1d463b2853089af)) (q (w 0xeac1d2802d06cd 0x2c7635c877886cf 0x155a585c6171615 0x151a58fc55d068a) (w 0xd3c4934b21960e 0x11542944b238692 0x2c9e18a8450964b 0x149a2dbc5b70bb9)))) (q (q (q (w 0x27e2594cb2508f6 0x27e2595c3070682 0x2a22596c3070646 0x1812597c3050aee) (w 0x13841854b3187f6 0x29344c144e189c6 0x2bdc2b8436786ce 0xb7c3ad851889c7)) (q (w 0x1740a1475b89a2 0x15540108192949b 0x118c32c4b338aae 0x15fc1854b358536) (w 0x121423e830a966f 0x2cee2bd85549673 0x144a589c57b1625 0x2aca59ec4cd08ca))) (q (q (w 0xc2a59fc5550686 0x29fa24ac495091a 0x15d455c8b41888a 0x10fc1cb88cc9687) (w 0xc1c2bf8a7e919b 0x2d1e2e085ec968b 0x2d2631a82ab0cad 0x2d2e183834b14fd)) (q (w 0x1b9e35786e7038d 0x2d363e989ef0c01 0x19625a7c55f0aa9 0xa0431e4b518556) (w 0x2d56156865a96a7 0x16042f781ad0cb5 0xe4454f4b578b7e 0xefc2914b59871e))))) (q (q (q (q (w 0x145c49f84ac96b7 0x2c9e2028b2696bb 0x2c9a5a3c455168d 0x132420c47d78fae) (w 0x2d463178b508993 0x17d25afcaa91665 0xd245974b618462 0x2bf61e38afc96c7)) (q (w 0x2bca5b2c5371625 0x54c0a14af385be 0x17041854b6780ea 0x2dae192855496d3) (w 0x2a6a5b6c0750285 0x151a5b7c3b50686 0x19625b8c30d0a5e 0xc9c4824b738c6e))) (q (q (w 0xc1c31986fc864f 0x2dd621d830a920b 0x2dde2c085750329 0x1804303826b0c51) (w 0x2dee319830a96f3 0x1ada5bec46b08a5 0x2be41dd4b7f8496 0x2e06192894d064e)) (q (w 0x2e0e30f82410c05 0x2e0656480b91701 0x2e16183831f13f1 0x145a5c3c03d0771) (w 0x5dc2a448e391c6 0x640c941778ad2 0x1c843d786248ad3 0x29be1c88a6e9713)))) (q (q (q (w 0xee25c5c55f0ab5 0xe4c2f64b8d86ea 0xf5c2ba894d171f 0x2e4e1b583b49723) (w 0x2af2512c3d71449 0x6b42f94abd860a 0x25344f683ba972b 0xc2424b49ed864a)) (q (w 0x10c0a14497860a 0x1e625ccc3bd172f 0x2e3c54447998726 0x1e663cc841c9737) (w 0x199c52083451511 0x2e761ee83050cd2 0x115a53ec39114f9 0x23b43264b9f861a))) (q (q (w 0x2e862bd865491db 0x146a5d1c7210f5d 0xca41de4ba588d2 0x2ea60d28234974f) (w 0x109a5d5c1c50b31 0x2e45644bad886e 0x2ec6330837e975f 0x2ece2aa834f1205)) (q (w 0x196a5dac7410f49 0x2cea159c57d0566 0x6940c94b3b8642 0x2ee61cc830a976f) (w 0x2eee2be82ad0cad 0x13e45dec6b30bc5 0x10142294bbf87a6 0x2f0e20284509783)))))) (q (q (q (q (q (w 0x24625e2c5610bc5 0x280248cc617080a 0x269c22c4a0191d6 0x1c4c1634bc78952) (w 0xd0c5918a409793 0x1a4432a4b23860a 0x2f36222830a9797 0x14ac294848f12a1)) (q (w 0x2f463988782979f 0x2f4e185839d0bd9 0x247a515ca2b0a8d 0x15d42aa4bd58492) (w 0x2f661ea849097af 0x1f2a5edc64f0bd9 0x110431e47cb89a2 0x23725efc65717bb))) (q (q (w 0xa1c12748dd8ac2 0x14c430086030806 0x1ae435787670df2 0x185c3e3424f95f6) (w 0x188457d42878d32 0xe5402c46238c46 0x15b42b5824e872b 0x6a417182e105be)) (q (w 0x2c2c33f86490c8a 0x27dc34c86170d06 0x23643ab89790eaa 0x3e4255424f8eb2) (w 0x15b605c80088ad7 0x23cc27c46f9803a 0x2bee020800893ef 0x1a125f0c4790ec1)))) (q (q (q (w 0x10dc4834be385be 0x2f9e23c86c497cb 0x2fa627684e90615 0xdac46b4beb8a46) (w 0x641078bb691af 0x2fb62968b4e976f 0x85a5f7c5eb0431 0x1f41de4bf18452)) (q (w 0x2fd621b842297e7 0x2fde49081970435 0x26a65e184051351 0x2fe62448b470921) (w 0x50a5fdc5a10be1 0x2ffe0838bfd82aa 0x2b42600c0850775 0x24fc2544ad1886e))) (q (q (w 0x269c228493f8a2e 0x2e8c31349a7895e 0x2e8e1f185288c4f 0x2c609c80b10279) (w 0x165a601c1ab032d 0x61c10a4c0586b6 0x30260f985f0980f 0x4d409b81f900b1)) (q (w 0x7e607c875280b3 0x10fc5b18adb0935 0x21041e587de96c7 0x14ac2948b6300e6) (w 0x20dc18a83bf107a 0x35c06383ad0752 0x24cc49a835f0a0a 0x20fc415805d002e))))) (q (q (q (q (w 0x20ae190830a8fbf 0xb7c3a9870b14a5 0x24d647e8b209267 0x2c863bf87b90a91) (w 0x18025a0cb410ca9 0x9dc1314a119422 0x302e2d585e096c7 0xa6c30089ff051d)) (q (w 0x27fe32a865b0c2a 0x277a606c6f908c1 0x85a607c1690452 0x5c410d4c118bd6) (w 0x2c860b88b209827 0x1bb652f81c10dd9 0x2260ac0dd0011 0x27cc1dd4c17816e))) (q (q (w 0x10451149f386ca 0x16d43404c198436 0xdf61be84bc9837 0x2fda60ec1f10bdd) (w 0xeec1dc8325008a 0x2e6603d8b98983f 0x15542ae81ab0325 0x308e29685989843)) (q (w 0xb124f5c08113d5 0x1bbc2cb490b9216 0x3096192855c8ddf 0x50a613c30d0a99) (w 0xc946104c29822e 0x5f40ba8a0a9857 0x30b6124860482eb 0x1812617c39707f1)))) (q (q (q (w 0x1bdc1014c31941a 0x30d612482889867 0xad261bc3570b31 0x30e632c86bb04f2) (w 0x1572349c69316a5 0x38a61dc0190036 0x305a61ec003000e 0x157261fc29901b6)) (q (w 0xd141dd4c418a7a 0x155a621c3dd1512 0xf741984c458aea 0x185c23c87c6988f) (w 0x312622086568f8f 0xbf411f82d90585 0x14ac27482b8847f 0x32c0044c4b8a4e))) (q (q (w 0x313e330853c989b 0x31460e0852f0b29 0x314e4a58bd9179d 0x2da262ac32112a1) (w 0xe441bf4b6993c2 0x31661a2833098af 0xcc262dc1fd02dd 0x4140a14c5d8686)) (q (w 0x3186290865a98bf 0x17b2631c52f0c05 0xc541d54c658afe 0x31a61e585e298cf) (w 0x20ca379c6f30411 0x1d8443149999332 0x31b61e3885e98d7 0x1aa44704c6f8bba))))))))) (q (q (q (q (q (q (q (q (w 0x291e523869c91c3 0x1a642638aa30959 0x1ad43744aa38d36 0x1e3c1d441c7838e) (w 0x85401d8af48dd3 0x19ac1314af5842e 0x1ca41d44c7185a6 0x1ca61e5835f14be)) (q (w 0x2bd2639c1c902dd 0x19944244c758452 0x1a6c34c872898ef 0x31e603f80088e53) (w 0x173a63dc2151059 0x17bc2f98c7d8732 0x3206338886298ff 0x218a641c0c70011))) (q (q (w 0xf245514c8586be 0xb4410d4aa386be 0x86c0e88c4c85a3 0x266441982fd1092) (w 0x322603c8c78990f 0x321e0638999190e 0x85410c81cb18f1 0x3346434c798452)) (q (w 0x322e3358848990f 0x321c0d380cb032d 0x238e4718648991b 0x3232647c18d1059) (w 0xbf44c44c8d819a 0x3ac4cc88330322 0xd7c4d14989991a 0x268e34d86990792)))) (q (q (q (w 0x21224c4c0cd1311 0x2c7c1964c8d922a 0x324e64489989923 0x26246434c95818e) (w 0x321e33788489313 0x21b264bc5370ab9 0xc544304c998cce 0x69c10a4c9b90ce)) (q (w 0xc342ae4c9d835a 0x1cac2028acc993f 0x328621c8422959b 0x328e10d81cd1445) (w 0x303a652c4c71345 0x69c1094ca78b8e 0xf4c43e4213835a 0x131c4144ca98792))) (q (q (w 0x2a8c4274cab898a 0x215442587e1102a 0x3c408a81171547 0x4440898aa2995b) (w 0x2a8e656800901e2 0x200a549c35f1525 0x17ca656c89f08f2 0x19844344caf88aa)) (q (w 0x32ce17e88329963 0x131c40a4cb59092 0x16fc2f74cb790a2 0x1fc0d381969973) (w 0x14ca65dc217042a 0xe9265ec6b90ece 0x37c65a4cbf86be 0x330e06e89949983))))) (q (q (q (q (w 0x35c6448cc10286 0x9cc13c82d2998b 0x240e88213056a 0x262406e80df027e) (w 0x84e6448cc51982 0x84a660c2e902dd 0x1aec15a421381ae 0x21c426289a2998b)) (q (w 0x37c4cc4cc790c6 0x13444504cc98426 0x1fc2655ccab103a 0x238a665c7f50c2e) (w 0x11e430b869b0d32 0x149c25c84fa91c7 0x1a6c34c8918999b 0x2dc638491988de))) (q (q (w 0x1cf45e04ccf85a6 0x20f6297883c8e7b 0x50a668c0cb0ff9 0x4540a14cd3932a) (w 0x325664a80c70012 0x32924d1c14b1345 0x32543fe4ca58296 0x32240a14c9599a2)) (q (w 0x741684cd19332 0x26646448999132a 0x4440a142d199a2 0x5346634cd185a2) (w 0x33564cd805d198f 0x210c1af8acd0fbd 0x2faa3efc8371072 0x2f042bd83bf08c6)))) (q (q (q (w 0x1cbc4b385550752 0xc543a5874910ce 0x2f1c254886f061a 0x21b44e9835f1232) (w 0x21943ef886110c6 0x32540ff869b19aa 0x1f8c4cd805d01ae 0x19d44cc8cd100e6)) (q (w 0x19ac29e88690ce2 0x2192566c2d10cde 0x1641cd8529198e 0x2bc56684bf026a) (w 0x19d4337867110d2 0xb440888007192a 0x1cc3f1899b00ba 0x21c2566c99919a2))) (q (q (w 0x2b365668cc78cca 0x3356182830709f5 0xea42ba83cb10d5 0x1d2c433872f0aaa) (w 0x12a4437830d062a 0x21b44e98919178e 0x268c43287df10c2 0x218c29e835f0996)) (q (w 0x19bc338866b10d2 0x2b3440b866510e2 0x35c64a81ff0d36 0x1f8c4cd805d05a2) (w 0xb464cc8cd100e6 0x12ea3efccab103d 0x64410c481f99aa 0x14f42ab499b9876)))))) (q (q (q (q (q (w 0x2b36337866b1347 0x32561f483ef0615 0x5c668c01d0431 0x3366114816e99af) (w 0x199c29d4cdb845a 0xd3c5604cdd8b52 0xfd266fc6570cb2 0xf1c28c4ce18612)) (q (w 0x86401e81da99c7 0x6b40d38169193a 0x33962b085de993b 0x339e118823302dd) (w 0x33a622889710749 0x2cbe1838455165d 0x2e52675c5750bdd 0x11542914ced8b02))) (q (q (w 0x1a5413c865699df 0x1bdc3a14cf18c6a 0x33d61af84ac99e7 0x333267bc3f10615) (w 0x151a67cc527088a 0x28442a34cfb8e9a 0x27e4002832e9423 0x16b4567432f884e)) (q (w 0x7042ca4acf8d42 0x33fe2be855699fb 0x61c2ab81b10431 0x340e2bd830a9a03) (w 0xbde17b816d05f1 0x2a6c19883911481 0x22b435388c685f3 0x1a5c43248ad9372)))) (q (q (q (w 0x2c2417886949373 0x14bc47f87d49a0b 0x341e2028bc691ff 0x2b6617f80f915b1) (w 0x1fe6422846f0ff1 0x1622684c46f10dd 0x11bc4024d0b8696 0x11ac455480588d2)) (q (w 0x2002402c805101e 0xc2a400c88708f2 0x2d5431685830972 0x11ac43788650cb2) (w 0x37c132886108de 0x5ac231829901aa 0xab468488608b07 0x160e0c285830426))) (q (q (w 0x36c00481cb0435 0x5bc14a80d51912 0x2184237886f0556 0xd2c5e642138426) (w 0x196c29584b90a4e 0x21bc4328d098cb2 0x37c430846f08d6 0x118c3fe85830426)) (q (w 0x86a109ccb3057a 0x35400481cb052e 0xd2c560458381b6 0x217a560c52319de) (w 0x23442a583150776 0x12fc28f86830f82 0x18b443882df1582 0x55440b86990c56))))) (q (q (q (q (w 0x219c0b8855f0c2a 0x1114344863c8c57 0x30442c24d0d8cb2 0x34342914c118696) (w 0x63c62c862b1822 0x5bc0e585830532 0x36c06a80090282 0x160e43086590cb6)) (q (w 0xc544348b8d10bd 0x23442a4854b0a5e 0x12fc28f86830f82 0x5c40c788671582) (w 0x21b4438829905be 0x2d4431a82770c6e 0x36c0a080090b06 0x205c430869901aa))) (q (q (w 0x157c32c861502aa 0x128461f45838cb6 0x196c2c181850b02 0x31e4250458382b6) (w 0x5bc06a80db0012 0x160c0ad82ad0556 0xc1c18483f68c57 0x18ae31588649583)) (q (w 0xd7c686c36510bd 0x1dc439a84af06ae 0x14bc07c84050a92 0x197c434886310da) (w 0x343e34d86610cc6 0x21942c182950c55 0x2184237846b10de 0x1ff41098cb308c6)))) (q (q (q (w 0x2242109ccb301be 0xa62315c8051002 0x364004480184ee 0x1e763ce86809123) (w 0xdbe26d836f0979 0x34462308345152d 0x344e452846b1011 0x3456406846b1151)) (q (w 0x99268bc03d0429 0x1a5268cc299016e 0x346e18484e70b9a 0x84e15e82131919) (w 0x84c15e80cd1969 0x307e03e8c1e8427 0x24ea68bcd170431 0x2da268ec305080e))) (q (q (w 0x196c63f86570882 0x2f045da860696d3 0x6ac10c4bb5880a 0x30441dd4d1f8362) (w 0xc146214d2198b2 0xc141bf88ce9887 0x34962c08c7e9a47 0x1dea4ecc07913b1)) (q (w 0x196c3154d27862a 0x26f422c4d2988c6 0x1a6c29784050a9a 0xc3e18784e2937b) (w 0x1262271c6b10a55 0x1c92695c3050612 0x116c568472583ee 0x1a4e222869295a3))))))) (q (q (q (q (q (q (w 0x297a1cac0390729 0xf746324a5f8d42 0x1c5634f87149a5b 0x2f02529c6a114a5) (w 0x7345f84bc18a06 0x1d8e28287629a5f 0x2caa59ec4ff1679 0x14145934b2b8692)) (q (w 0x2c8e1a48b22964f 0x2bf2671c6a919c5 0x14143eb4afd8d52 0x307e0018c1e8faf) (w 0x3492499c6a11265 0xc541874d2582d2 0x24063528900861f 0x1e0235fc69f0d7d))) (q (q (w 0x1a8455747818a0a 0x25ae182896a955f 0x269a207c6a9081d 0x140c5e349a78a06) (w 0x31be3548c6e978f 0x2ba2674c50719d1 0x1aa45034ae98a0e 0x2cf63518b3c940f)) (q (w 0x2f0a5bec4ff16f9 0x12145c24bc38a06 0x338e2808ce29a63 0x103a585c6a51615) (w 0x1414380440f8a02 0x1d6e351875a8e03 0x27ca4d4c5031351 0x1a7c3e349f3810a)))) (q (q (q (w 0x341e2818d068f8f 0x1bb23c5c5070f15 0x248469046ed8d42 0x17360f885cc9a43) (w 0x1eee5e186170f75 0x1a6c03183170755 0x237c29b8ab0862f 0x2ac6297854891bf)) (q (w 0x34ce01085511805 0x1f2e34d86990f95 0x34d644183c90fe9 0x34de3ee83c91031) (w 0x11469cc1f103b5 0x29cc10b8d3b8b46 0x345c69c4d3d810a 0x1e2c4304d39842a))) (q (q (w 0x198c4314d3f90da 0xccc68788609a83 0x219c0c6817101be 0xaf46468cb3031e) (w 0x14ac4f085868667 0x205a687c5f3179e 0x34f468781550666 0x6140c785f30abe)) (q (w 0x32cc1df85f11a72 0x4a199c2bd191a 0x29c1a9801382ae 0x85c0ed8037014a) (w 0x21941e487e300e6 0x34e42e3885f0666 0xefc2f885f31a7a 0x4a199c2bd191a))))) (q (q (q (q (w 0x173c05280a7060a 0x85c0f881db006e 0xa0a009cd3900e6 0x161c061864f05ee) (w 0x5640aa8295052e 0x50c1828309154a 0x7c402085cf02de 0x63c0038079042e)) (q (w 0x219450a8d39030a 0x63400987e30792 0x17c469e8d3910be 0x32341df8cb30be6) (w 0x152a009c333057a 0x7540044333862a 0x322410c8217031a 0x323400980d51a1f))) (q (q (w 0x862009ccb3057a 0x32ca69ec05d02e2 0x1dec4324d4381aa 0x157c3318c7e9a8b) (w 0x23f43b1854b10c6 0xc5422b873f0e5e 0x21a400982130d36 0x63c43381711a1e)) (q (w 0x2406f88610396 0x32cc10b8219031a 0xaf46468d431912 0x29cc62383648027) (w 0x311c009885e988f 0x634004804501be 0x322410c8217031e 0x32cc15e8c8d1a86)))) (q (q (q (w 0x350e2af8c7e8027 0x351e13280050329 0x35260c7818513bd 0x1e4a66fc18f19bd) (w 0x63466f80090c5e 0x322410c8217030a 0x354644479381aa 0x1e4a6a5c21919bf)) (q (w 0x32346a58013052a 0x1e523c9ccb3057a 0x32ca3cac25504be 0x353615e8c8d19be) (w 0x1dec004814514d9 0x32cc109869901aa 0x29d44344d4f90c2 0x35422b8d0f0e7e))) (q (q (w 0x21b4109869b062a 0x63c43381710f26 0x32346598d4d0432 0x37c4304793857a) (w 0x1e4e659879314eb 0x27cc687cd230661 0x354e0228a129aa3 0x217c06a80df0012)) (q (w 0x6340c782170f26 0x32346598d4d0432 0x52440b4793857a 0x270634d89c09a9b) (w 0x270418683151a19 0x63c02288670ac2 0x2410c821702e2 0x37c06a88611912)))))) (q (q (q (q (q (w 0x3234659821301b6 0x4c435886f057a 0x169429e40138f26 0x155c58f85888f27) (w 0x157c18689c48b13 0x343634c8d26963f 0xef446780df0661 0xc4c1fe4d27808a)) (q (w 0x355606d80088627 0x226abc1430086 0x2d726accc3f031a 0xdcc43180f9098e) (w 0x5140a988171ab2 0x1a6c34c80d51aae 0x217c0398cb30426 0x86a5aec357122a))) (q (q (w 0x29cc0228d5b852a 0x357e06d8cb29abb 0x35746b0ccb3142a 0x2d7448a80731966) (w 0x24543f1885f14e6 0x2d761df83d3078e 0x14aa6b1c0d51ab1 0x28c013835186a2)) (q (w 0x217c1e587e30456 0x10c01a80cd14e6 0x1e400183bf0286 0x27042b08a7a9acb) (w 0x219c69081710686 0x271c10d88610eba 0x3574186804501be 0xf2c42f8c0114e6)))) (q (q (q (w 0x21946b2815b0fc6 0xefc0098cb30426 0x245403c800316ba 0x2d76140865694f7) (w 0x269a53dca7b1ac1 0x20c50d4d5d880a 0x359e05e813c9acb 0x23726b4c2df0e29)) (q (w 0x4c10e82130d32 0x1a6446d48dd94f6 0x29ec009821d0426 0x24546448d5a91b7) (w 0x32cc155816f03da 0x15726adc013035a 0x3546ad4c919922 0x284a6adccb310de))) (q (q (w 0x5ba6b5c00306ea 0x27946088d6d9692 0xdd466e8a7303ee 0x2140018d271242) (w 0x174c4f1865a9adf 0x4c04f8915010a 0x196a4f1c3af18c2 0x278c5208aed0686)) (q (w 0x284c6908d5706da 0x1c6938d6f01be 0x217c0428a170006 0x174c48a80131966) (w 0xc544b9876293c7 0x25ce53d82130d36 0x30fa630c0df1965 0x302a6abc20b03aa))))) (q (q (q (q (w 0xd5c39f85a90f2e 0x275429d8ce908a2 0x25cc4348d570cce 0x278c6308861062a) (w 0x84c34d86990a7e 0x2454009821d1966 0x27124b9c86314f6 0x1dfc0d88967173e)) (q (w 0x14b429e85990f2a 0x1a6c1d1835f1922 0x32cc0c780130426 0x6dc4348861122a) (w 0x2194290858293ab 0xef40a1830d1a9e 0x1044ea885f14e6 0x1e41d989c7008a))) (q (q (w 0xa6461f80db01be 0x218c4b98867031e 0x160e53d89151966 0x72c4b9caad0475) (w 0x19b44e3809f0a7a 0x50c5098a730cd2 0xc08b837301be 0x275642f8085142e)) (q (w 0x34624f1c6110a79 0x1354334823b02d6 0x32444338d0d10ca 0x50c430814513c6) (w 0x10414c800301be 0x83410581ed1442 0xe8c53d8213057a 0x24542e9858313aa)))) (q (q (q (w 0x15324f1ccb30026 0x23f42f083a50b1a 0x115c39f87970e5e 0x1a6403c821b02e2) (w 0x4c10e82130d36 0x219c18a8a7b122a 0x174c4ea89e3138e 0x358c03c80df10c2)) (q (w 0x245465980130b06 0x21bc2c1866d10d2 0x2f0444345839ab6 0x22a645489d5912a) (w 0x205a4f1c35f095d 0x1dec0a281490266 0x13544e28865061a 0x8ec020803710ce))) (q (q (w 0x9ec10d855f0ac2 0xa5446d816d04f2 0x1a6414d81ad0576 0x29ec2e980130426) (w 0x3343fe85830c7e 0x36c00489151912 0x32cc06f886101aa 0x1e5429e858891b7)) (q (w 0x99430885568f2b 0xaf43ca816b0362 0x236c14c85d30026 0x32242c1863f0436) (w 0x35406d80090766 0x1e423cac9151966 0x217c2f183150dc2 0x1e544338d270ac2)))))))) (q (q (q (q (q (q (q (w 0x84c34d86990436 0x160c53d8013043a 0x36c00489151912 0x32cc06f886101aa) (w 0x1e56309886c8dc3 0x15241fd85f90a5a 0x1e444b488d108a6 0x23742b086150bc6)) (q (w 0x5c40c7829710ce 0x1a6c34c88610dc2 0x2454009821d0426 0x32cc06f858314f6) (w 0x32442f58a728b07 0x353c43245f98aae 0xef41df83e1061a 0x114001886b14e6))) (q (q (w 0x358403c821b01be 0x2454659818f0b06 0xd8419689c48dc3 0x292246dc18f0bd6) (w 0x1cfc51885950b56 0x1a6c186832d08ae 0x21842c1886b0426 0x166246eccb301be)) (q (w 0x218c4f48a7b86be 0x157c32686690f6a 0x84c34c88dd138a 0x14b40db83b310d2) (w 0x21bc14d80450bf2 0x1b8446d885f0556 0x37c116822902de 0x358400180790436)))) (q (q (q (w 0x24542c1886b031e 0x95414c8cb30026 0x11406f85f90a7a 0xc03c83b30436) (w 0x8a4116816f1ac2 0x4c659818f10d6 0x2a22326c583122a 0x34321cfc5ed073e)) (q (w 0xefc3b146e18792 0x218c3338869073e 0x1cfc397865f0cd2 0x270402384570abe) (w 0x2414c81710416 0x84c34d80d504aa 0x4c116822902de 0x2454623885f062a))) (q (q (w 0x1934433858310d6 0xe7e65980df10c2 0x5140aa86e110c9 0x33742e0805b0286) (w 0x8a432688670426 0x160c435822f0fc6 0x37c4308013122a 0x75450b46e19966)) (q (w 0x285c370804691b7 0x37c623885f11b6 0x160c43589151966 0x198c43846e18c9a) (w 0x60437286d70b6a 0x17b443183bf062e 0x16542cc85ab06be 0x6742af821b036e))))) (q (q (q (q (w 0x28c42a6854702e2 0x115c39f872f11fa 0xbf410982ff0d36 0x5bc133822f0fc6) (w 0x160c435822d0452 0x218418a8013122a 0x219c2978cb301be 0x1b8443481818c9a)) (q (w 0x311c42f839f10da 0x19342c1886b122a 0x1eaa17eccb301be 0xc1c1848763077e) (w 0x197c334842310c6 0x1cfc436872f0c26 0x14e406a84570302 0xc54109869b10d2))) (q (q (w 0x19344338c4710be 0x9f413980df10c2 0x5bc65982fd0556 0x160c435822d0452) (w 0xeca17fc013122a 0xbf417f8a17052a 0x17b217eccb3122a 0x1cbc1d283bf0b3e)) (q (w 0x115c4e0873f0abe 0xdd40b8885f062a 0x21ac109869b0766 0x37c43089150b06) (w 0x193443383571966 0xde41c78b8e85ff 0x2704436855f0cd2 0x84c1d183150302)))) (q (q (q (w 0x37c430858310d6 0x86c0b882ff10d2 0xbf448a8a17008a 0x606659864d10ce) (w 0x1a641df83e11a89 0xc5e2c1886b0426 0x197c18b8b9d0eb9 0x21ac65989bd10da)) (q (w 0x218c43089150b06 0xe7e3188612862f 0x114c5e083fb10da 0x219428d875512d2) (w 0x30041df83e1144a 0x218c0a28317061a 0x60442f83730286 0x14e410d8171052e))) (q (q (w 0x285c17f804510d2 0x1a6406f886105fa 0x219c65982130d36 0x8b4114816f0c9a) (w 0x4c48a858310d6 0xd940218a168027 0x60600989151966 0x32cc1d780df188d)) (q (w 0x24542c1886b0c9a 0x255c50b41818302 0x4c659885f0302 0xd7c2658a848303) (w 0xbf61098d5d1352 0x1a0c05d86150c25 0x197c43882df0996 0x1d1c4bc854d0a5a)))))) (q (q (q (q (q (w 0x5c414b886d11fa 0x205c17e873f0e76 0xc5422b821b10c6 0x21840208117020a) (w 0x3c40c080df142e 0x84c34d86990026 0x245432688671966 0x4e48a8cb319be)) (q (w 0x4a05dc4c510e1 0xd4c01340139abe 0x84e27686b08303 0x18f202bc05703f9) (w 0xf2c43f42fd8876 0xf2c55742ff8fe2 0x209c265889e862f 0x7860f086e686a7))) (q (q (w 0x21122c1c0c30505 0x1fe441b46318c2e 0x1a6e2908b6e8c9b 0x297a370c083174d) (w 0x85a372ca531432 0x1e5c52f46e7845e 0xb9c12982d28ebb 0x93e12785168f57)) (q (w 0x297a3fcc66f0a79 0x11bc5e048378796 0x2456070889091bb 0x26a6319843f0cb1) (w 0x26f612e82530c79 0x2ba23d5c10d0f55 0x63c14c49c1880a 0x28660c58c90938b)))) (q (q (q (w 0x1f0e34f87c30e29 0x287a542cbdd0cb5 0x17e250fc2a508de 0x271c10c8a23008a) (w 0x36c0c78c91010a 0x92414545f98a7a 0x1e763ce86028517 0x2e3e15582ad02dd)) (q (w 0x27025cfcbaf0011 0x1bbc48b49c18a5e 0x2cca377c0130382 0xd7c44a4ba78aea) (w 0xc044184baf90ee 0x28fc1444c0b8026 0xc04297817b19fa 0x10bc57b4a3f8492))) (q (q (w 0xcec0d08573070e 0x15342cc86070c06 0x70451f82030a92 0x28c447e89550a5e) (w 0xa2437f8a0d0e06 0x28fe180817b0492 0x2bde00481971a2d 0x21fa02bc1dd00ad)) (q (w 0x5ec4cb41dd80ca 0x3186353876c932f 0x21443fd86a717cd 0x5243ed4be7813a) (w 0x1a9c47a4cb38296 0x30d60098c349a1b 0x349e10286f50751 0x1a726a7c3570b2d))))) (q (q (q (q (w 0xf942f94c339866 0xd041a488c89aaf 0x4c35087d49193 0x1c36009870c9ab7) (w 0x26ea6aec2470521 0x30b26afc9b90c6a 0x1bec3d84c2d880a 0x94613582510c4a)) (q (w 0x316a249c4931a11 0x22ba37dc03d0066 0xeac1d4831506be 0x3426465886a98b7) (w 0x245c41f817b115d 0x1a2467c4d61840e 0x16b467e4cf98a4e 0x35be03986e69ac7))) (q (q (w 0x295a496c1591259 0xf2c3ec4a5782da 0x2f242564d718d42 0x35ce26687209793) (w 0x1c8a2dbc3cd0b6d 0x296a266c4cf099a 0x133c6b94a5b88ea 0x2ad60c88ab49ae7)) (q (w 0x80c102800b0305 0xa8c14f86b88017 0x2d9a2dcc5b90307 0x1b8c0054d75820e) (w 0x1cc0a1400b8d5e 0x35de51885948dc7 0x85a6bcc4c50a31 0x30ec6484d7b80fa)))) (q (q (q (w 0x35fe082846c9afb 0xee26c0c3730df1 0x5243e54d8386e6 0x361600988ea8f97) (w 0x33fa6c3c5750cad 0x157c2ab4cff830e 0x33ac0f88c7e9b13 0x16b46bb8d5a9b17)) (q (w 0x363e3838c349b1b 0x32526c8c3e30a55 0x364e295852709d2 0x36561f081590a55) (w 0x164634285910959 0x25aa6cbcae108a9 0xf4c6bc496b87aa 0x646014d798d42))) (q (q (w 0x366e263856a9b33 0x2cc26cec42f0c51 0x15fc6574b318c2a 0x2c9424485269b3f) (w 0x368e221813c9b43 0x1c3251cc0131471 0x4c3624da58492 0x36a616d86ae9b4f)) (q (w 0x30be4678c2f0771 0x32e60d98cb91939 0x36ae00984c70ed9 0x36b630a84631571) (w 0x15242a6833b0ae5 0x36c61ce830a9b5f 0xa226d9c5f113c2 0x177a6dac2a302e6))))))) (q (q (q (q (q (q (w 0x5cc2274db78b5a 0x36e60dc81bf02f2 0x291e00981c1148d 0x242a6ddc5ab19d5) (w 0x124449d490b8026 0x36fe248852a9b7b 0x14a429584ed0921 0x370e2e2830a9b83)) (q (w 0x181a6e2c6331449 0x29226cec6031b3a 0xcf42b84dc786c2 0x7940f485e10bbe) (w 0x15c62df85f083d3 0x17860ad83f30a51 0x149a6d9c43f1b65 0x172459b4dc992a2))) (q (q (w 0x33da59bc5f10be6 0x372e59b8cf787d6 0x305a6e6c1c10585 0x63c14c8d1719ae) (w 0x32e61168cb89b9f 0x8526e8c52f0c0d 0x1a526e9cd1703b6 0x14f26eac4bf05aa)) (q (w 0xd3c32c4dd78cbe 0x37665a486350b0a 0x16f2555c1b31555 0xfc42f9478d8f1a) (w 0xd5c1db45778aee 0x1f4451e85989bb7 0x9e414c4ddd8a5e 0xd7c51d4ddf84ea)))) (q (q (q (w 0x37860c28d189477 0x37026f1c4910a4d 0x17ba6f2c4e908aa 0x31ac4384b6996d2) (w 0x231c262889e9bcf 0x33061738cc09bd3 0x22026f5c30d0ab5 0x145c28c84690792)) (q (w 0x37be10c882c9bdb 0x87402e81710402 0x37c618683b68403 0x33aa6f9c07d1241) (w 0x86a6fac1fb03e6 0x11a43f94df78106 0x2e926f6cded0a2e 0x2e9269bc8271a6e))) (q (q (w 0x34dc26888c71a6a 0xf1c3f74ba59bda 0x156a3f2cca90fca 0x2f7c32d4ca98afa) (w 0x34de22289bc97bf 0x21d26f6c46b0ff9 0x145c28d84c50792 0x10fc1a784989bf3)) (q (w 0x2b9a6fdc6590cae 0x8cc2f94ae7898a 0x85a6fec3e50b02 0x38060e48dff844e) (w 0x37aa4b0c9610ff9 0x5ec4b64deb82e2 0x380e0d28b3292db 0x23fa702c30d1785))))) (q (q (q (q (w 0x23d2703c17b062a 0x168c58d4e09878e 0x1943f145a3808a 0x382e1038b1b90be) (w 0x218c434876310cd 0x2ef46714e0d90be 0x13143f34bbd878e 0xe5c1fa4e0f8fea)) (q (w 0x384e35587869c23 0x385643a80f91031 0x196a70bc18b1a31 0xe2c2dd4e198aea) (w 0x211a2ddc67f0d06 0x18cc32c4e1b8ec2 0x234e46982909c3b 0x2b400086cb01fd))) (q (q (w 0x3fe0bd83328003 0x196a199c2b102dd 0x16b443e46cb9496 0x233409a487d90f6) (w 0x92420286069497 0x3ec07e86b49c3f 0xc345a788e09c43 0xa9e38482a691c3)) (q (w 0x30da384c23d1215 0xffc20c4b4f8382 0x114c189845687ff 0x181c4f882c88627) (w 0x16b455749f18d32 0x30de2638816955f 0x2b2a702c4631c09 0x7b40b74e238b8a)))) (q (q (q (w 0x389e0bd8ab09c4b 0x22e270ace151095 0x220242bc8570382 0x1f6a714c7ff08f2) (w 0x38a41e487f308f2 0x1f72714c5170a32 0x1f7665987f7029a 0x32ce4088479118d)) (q (w 0x146c28b84c51a69 0x38a42628cb29a6b 0x204423588929967 0x32ce6598d349127) (w 0x38ae3ff81491031 0x53440184c51021 0x18ac3f287cd1c1e 0x52441247cd8a12))) (q (q (w 0x111c06248259016 0x1262716c1330272 0x175c3224e2f8c6e 0x175e3e988d90f9e) (w 0x37e2313c4350c4d 0x32cc70788a1195a 0x117c2ae4cad9c52 0xe5c27a4cb3852a)) (q (w 0x38a6027813a9bf3 0x22fa718c3470149 0x2532719c85d0382 0x342c5648b2d1b02) (w 0xc945b58bb31206 0x5ac70b4d818b12 0x1fbc66581a89c2f 0x27e20d4c7f311ee)))))) (q (q (q (q (q (w 0x1fbe1928ac90876 0x213a47bc325120d 0x15e463f4cb7996e 0x24e42eb85129997) (w 0xf4431345d791ce 0x1b1448087b5079a 0x189e2b088eb1a1a 0x1ab600f845d0d59)) (q (w 0x200c30b84c50bad 0x2044407880b101a 0x88c4868c688baf 0x203e2b08a2e901b) (w 0x24365508d471a31 0x1f3a517c223177d 0x6c42ab47cf8b5a 0xdcc004418b8316))) (q (q (w 0x202c235888c977f 0xefc1dd87e49a8f 0x38de689888a9c6b 0x1f363f287cd11e9) (w 0x21324bec10512f9 0x231271cc7fb08d6 0x206a4fbc7f513ee 0x30a240dc7f708d6)) (q (w 0x1ac5cb4c2980d6 0x240630b8900972f 0x1b14412840f1c55 0x29c1a68026904b) (w 0x7743f840a18142 0x6060da818083bb 0x34220dac65f1739 0x4c162434d83fe)))) (q (q (q (w 0xb1e00982c6858b 0xb0a164c0130591 0x4c3d942c38026 0x1fc600989168f67) (w 0x32fa48bc50718cd 0x13f46cd4b9d8a0a 0x32fe0a98d7e98cf 0x296a2dbc6a10b6d)) (q (w 0x1a9467245018a02 0x339627e8d7894b7 0x1bb2407c6a5101d 0x4c5e446ed8026) (w 0x34261838d9e9793 0x23c24b6c30112d9 0x4c6b048f18026 0x265e18089969ac3))) (q (q (w 0x7a262dc50318b5 0x1a8c573416582ca 0x1f1600987c483d3 0x381a39ec4fd0e79) (w 0xc0446945078a0e 0x2b9e0098af291a7 0x2bda551c0131545 0x13fc5d24af382d2)) (q (w 0xc4e281831289ff 0x1402145c0130515 0xc046da45018d4e 0x14162828cf495ef) (w 0x2d2a5d2c0131b99 0x1aa45de4b4b8692 0x1eee34f87ba977b 0x1f62281c5031769))))) (q (q (q (q (w 0x8c46e547d98d42 0x7a627e81e8976b 0x338227ec3010a0d 0xf4c0d44507860e) (w 0x33860f8816e8353 0x1fc267ac5c70be1 0x15845174d79949a 0x366e07c88229aff)) (q (w 0x2baa6cfca470e1a 0x2d6a575c747141a 0x32fc0044db5897e 0x373629785029b97) (w 0x381e29589c30935 0x2052715ca5f10a9 0x12f240ac84f0996 0x368c2934e3b886e))) (q (q (w 0x122c5924da389d2 0x225a71fc5271c7b 0x390622b8bc1062a 0x358c472891b1979) (w 0xf2c48b48e58b5a 0x1bb61e586ec9237 0x32f65238d9f1131 0x367e41080f9112d)) (q (w 0x22721c4dd0a51 0x63c2c44e4584b6 0x13140d4889a9c8f 0x1b144fb88f50f6a) (w 0x11a442841a991d6 0x11bc403484d909a 0x1f46b548899112 0x392631388b693ef)))) (q (q (q (w 0x392e66e820d0771 0x3782726c3570b51 0x6ac6c04de182d6 0x1bb20d5cb6b184a) (w 0x1bdc3f846ed8446 0x35a62658d689b03 0x227a56fcadf1541 0x1943f84e4f898e)) (q (w 0x394e1af8d269ca3 0x317a127c4d1049d 0x257c0a14e559912 0x396602282169caf) (w 0x2272dc1851a2d 0x35fc3f14e5d80d6 0x35fe416886710d6 0x21c4436824f102d))) (q (q (w 0x35fc65f824f90d6 0x50c03587e29aff 0x35fc0a2814d1cbf 0x35fe00487fd022a) (w 0x142431586710351 0x1b143388caa8353 0x24044364e61997e 0x3984004490190e2)) (q (w 0x14243158d7f0352 0x5360a687e28353 0x19c466985d71cba 0x18ac6bf81a9028a) (w 0x21aa0d4c0d50a12 0x32342ebc8671202 0x6a6284862b0352 0xa5c480c2e905a5)))))))))) (q (q (q (q (w 0x2764490821b0476 0x58c08a807903a2 0x2403c81150286 0x93a6bfc1a90a12) (w 0x1424315814302a6 0x6a46bf8073132a 0x3224669424f81aa 0x175a6bfc0d5028a)) (q (w 0x35fc12785090c56 0x4c42441a98352 0x18ac2eb81a9049f 0x175e33581a98a12) (w 0x21ac3348c6b1c91 0x6a42eb824f0bee 0x1f322ebc5090c56 0x1424315806b00f6))) (q (q (w 0x115c1df8df08f9b 0x32ac02188250a26 0x1d043e68c5f0286 0x18ac47588e70eaa) (w 0x285443086690a12 0x19ac4248013028a 0x6a606f85d70352 0x6a22ebc4790ff9)) (q (w 0x32fc61b41a9819a 0x35443080090e7a 0x19940d447cd81be 0x31ae263873c904b) (w 0x11e443080d30ff9 0x209442440d388d2 0x1f3431348258026 0x219c2b08a2f0fc6)))) (q (q (q (w 0x18ac33a8d41105a 0x20940d4850901be 0x1bc5c647cd819a 0x1e444078e5e945f) (w 0x514416886711d6 0x37c60a687fc9aff 0x39260a280cd08da 0x28544128d7f0f99)) (q (w 0xedc5b888688f9b 0x38241df885f145e 0x1ee42b08d0d0c4e 0x203c3f180d30fa6) (w 0x20b433a88eb0f22 0x289c021803b10ce 0x3340a487fc945f 0x28bc0a4c105102e))) (q (w 0x6a441287cd144e 0x300443c47cd90d6 0x115c5e0830d0c4e 0x34347048741077e) (w 0x218433a8d4111ce 0x142406f80cd0c56 0x6a63e688250352 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3062420740409147867142),(5,50180425800181033961131493015947657256),(9,516155),(43,321265438430319699119964784956359499186314),(44,544755278406032920444406988938),(78,95),(80,435805674616520401644369838214),(88,8117414157133615882380),(93,138544975421531),(105,100613434908761),(127,108202698242195238399959087),(164,824243953288880161),(166,79171347030041),(178,911232676960712175905661231149),(179,222104838832168),(186,31131758528153741401669642),(187,13208413748962376736809),(192,128103306305670),(193,1842038771873669164),(197,1040455771018895529),(212,337599989490851838629855240043234178351136),(213,74962330121229603585056975),(218,133606837706953),(225,32340684347767820887670790),(227,17531121683048928624328710),(238,8929151952371149299727),(240,18438258805648117498970122),(244,4612208489316584243260),(245,128452353101016640017219596),(252,94905289007702009469853725),(256,3288653839),(265,1013431426757615773),(283,131953275027600),(284,1925244),(287,11585118260682304167978),(295,1523775),(296,36272091640008663909163026),(319,66498742218954119836795020),(323,309521584070553927758970847288),(325,1396179110363332663),(339,4427475311459307946008),(345,1121523315305160857),(347,136351858475160),(348,123709286916303),(353,1414163272303001642),(354,1414163272303001626),(355,1414163272302936090),(356,1414162721943142426),(360,102816552321087),(374,103914385932346),(379,138551150198940),(380,4746653366473757432139193024839814),(382,1135041812513841332),(383,8929151952371149840465),(385,34457559077345613054541842),(391,297137346941367964621597106216),(393,846782120068758970748452814854),(395,309520072839564499569741520913),(398,6775131975356348764950071230414920),(403,118211460325511),(407,4908912642396202648349303235002568),(409,1121498023584923801),(419,109412682498185),(422,131951059410991),(424,1013424278857842825),(425,9150566931049000927325),(428,27506272508047443628711954),(432,127007620407462),(434,113813011087535),(435,55497418992198156086805039802011418694),(439,8302021236950171861131),(443,1914089222441615402),(446,579422437386256546727319519370),(458,111611974123661),(463,8966135550450710519986),(467,1085491219147604166),(473,129204361674891),(492,116562259992721),(510,27506272503542194532073478),(511,284752506234715910802440798214),(515,123709622419609),(518,93469629595694),(519,4169401060405654708286),(524,3099395317538511470598),(525,9799065678),(526,9150670557827942711496),(551,17833685210871661313736710),(554,132506252378321),(566,87971266175115),(584,136904298930380),(585,1121520014622720153),(586,136903761952921),(587,1117015867454570701),(592,75264487681039784630943883),(604,123709555318944),(605,123709823721632),(612,230284353173706338266110836742),(614,1837537373954220104),(618,123705394077835),(619,37480131907821365445066780),(624,121510733349021),(625,1013428127618662560),(635,1135030266232520860),(636,106389641527148872540094481),(638,316947410622438421332469669935),(639,58491143595836943550005854831098126368),(640,12987052816778052313120),(641,4243192539750364536882),(642,12765628834750780792858),(643,1008923428546789520),(691,36573880323514957748928556),(692,819750800968704143),(693,104575551798932480008347677),(694,14161100934),(695,7627077366491404415415201427030088),(696,1139543212648169648),(699,1085494517279621265),(705,4949432886693967323635782427803794),(708,9150666051479267508390),(711,134704738697416),(712,517286689427102108695301729244003095109658),(721,130305953980587),(731,13577366650333038387277),(732,123617277286611945135743031),(733,63140926257732844179407098236942032968),(742,1080994218401956011),(747,83571004678233),(752,132506252443793),(764,599235825428872510129172832431),(785,37783396502006285545832488),(789,1117015867252736089),(792,9150404784419448447030),(806,9150548930945954291766),(841,134706416558269),(843,16912490593),(845,69521536640073127620591777),(846,237503102304318),(853,213856219643910),(854,14564311239),(855,213308745809960),(856,123709622509772),(857,3023201),(858,222652312666118),(859,224851335921670),(860,224853617901608),(861,136905573990569),(862,133056142303399),(863,37783396492988639521259576),(864,2810167),(865,3547451),(866,38689205319407381657403424),(867,3514649),(868,3186971),(869,108208048306936699987705926),(870,3547421),(874,3318049),(875,216057524879400),(876,218256548134952),(877,220455571390504),(878,3187043),(879,3187015),(880,1040445326933483655),(881,96218006110353),(882,37783101309053563100954672),(883,1085463728873414798),(884,12802463769505168965646),(885,3252597),(886,309519165923708230582120095758),(887,32644945066125572801159182),(888,38689094629935189986885658),(889,38689094494803009225408526),(890,2744623),(891,3547439),(892,14161338506),(893,71333560143779537324466315),(894,9187577558973267247304),(896,38689574245281106435366974),(899,3547447),(900,54101644302786668746031130),(901,3121467),(902,4722789854223926706202),(903,833265998702715032),(904,4612122917624525439038),(905,2842939),(906,14020088512500852293692),(908,136355079839911),(909,218258695880776),(910,1135037413930541228),(911,3285347),(912,222656742391880),(913,224306009833544),(914,130307833077937),(915,7505387856700126030729720984199195),(916,2535581007247460636867287574519822),(919,3481935),(920,3514703),(922,3514715),(923,128658296430691),(924,9003002018100078502036),(926,316947410253454002462005059616),(928,3514711),(930,3383643),(931,3416411),(934,2941263),(936,222108463186019),(937,94905289007684416478355482),(941,309517654397566396361548759069),(942,15680295474736128458800),(944,4612122917624927993888),(945,100949254004974105169363023),(948,13356005721448725102666),(950,38689205319407381120532512),(951,1121528813870252208),(957,38689205292383034577305632),(958,9298244509318241820880),(960,32342381650910976496230442),(965,284758853980834210783664201807),(966,37480832969660159670714408),(967,2842959),(969,16242204843),(970,1099002567986659442),(971,3481969),(972,623996742093032377856596467912),(973,8523206506205483950226),(974,316950433269082905973854011442),(975,8892375597952793968813),(976,1532018),(981,6899906541816393212043),(985,11585118278274758623261),(987,12765709902292852490266),(988,3449191),(989,309521584070549424160954171448),(990,102266997989522),(991,1085489020191482032),(993,37783396492988639789695036),(994,4722789854223926640666),(995,309521584070576447955929595929),(997,309517654397539365418002784281),(998,41210936217145001308512552325196030046),(999,316950433269073898224575283262),(1000,228707009282110),(1001,230906032537662),(1002,233105055793214),(1003,316947410474810426097557692478),(1004,37783101309054662612598832),(1006,702645114417979425),(1007,1135030266030686301),(1010,1080977169931051089),(1015,74055635715979087561023695),(1016,11142315338119512449038),(1020,16242204859),(1024,1103483076057931942),(1026,1117015863091470423),(1030,316946806048807612779791245329),(1031,111225640025575111036100625),(1034,8043618171438351753274),(1037,7895909108658951888924),(1039,9298172442926029996188),(1045,1040448076048335047),(1051,111225787599529898527817745),(1054,8486321992267675230262),(1062,8265105217604838694970),(1067,8855491099955487432747),(1086,8855491110951476633678),(1092,8486466127797655748697),(1096,118209782038662),(1097,9298122867041077305433),(1108,103372086810108647520862296),(1110,138555109933185),(1124,1094495120404390089),(1125,95667176218673),(1126,14832836817),(1127,113813011112078),(1128,3383655),(1129,2029367053930761338894),(1130,9150621011627119288416),(1131,1058459725644292241),(1132,3449209),(1133,129204898619563),(1134,12618117945200271351833),(1135,73450914556265487358607560),(1136,911193692718559914615343013959),(1137,2535600816706162261656624517349401),(1138,4237642543515028428393852329292736487647207468),(1139,235304079048766),(1140,190773858123838),(1141,227057741840446),(1142,38690090808160015501213752),(1143,3088695),(1144,4722789853673566847002),(1145,194072393007166),(1146,38689205319405182097276960),(1147,8523373161384681005198),(1148,3099395317540793450536),(1149,38690090862203211029659704),(1150,3481959),(1151,316947410622438425180156444710),(1152,6899884019420209848474),(1153,9150666051479267770566),(1154,9335174029561080512725),(1155,977397681265098894),(1156,136904768684149),(1157,18136064262251954405949466),(1158,599232499111769452597506064552),(1159,1058448728514674830),(1160,91277699689437103546294314),(1161,4722789855323237048370),(1162,14429905034),(1163,12322888959833724805134),(1164,309521584070549423609587621913),(1165,100949475365900790123339790),(1166,132506722082992),(1167,2213875031463086571546),(1168,96218677321870),(1169,837771247731761298),(1170,121504357154906),(1171,1139543212648366288),(1172,1044962122311065775),(1173,8338468814851498491950),(1174,123709018415257),(1175,1085491219751624864),(1176,113811198836890),(1177,309519165923766777377276010522),(1178,128457260727661745998151750),(1179,136903694131305),(1180,3514721),(1181,1085491219751575712),(1182,3449143),(1183,2596388618048186549767876863672352),(1184,3416379),(1185,316950433268988321034756644893),(1186,86322065850502),(1187,10537361542),(1188,1013431426891784399),(1189,1139534415280070816),(1190,1040449725382910154),(1191,1139534414675706009),(1192,139103322218696),(1193,1080963428250878096),(1194,3481903),(1195,114363102093451),(1196,316941969902793790644325449754),(1197,123709286916174),(1198,120406926311558),(1199,14698111110),(1200,136349642858551),(1201,3383607),(1202,123709823778973),(1203,3449175),(1204,3383639),(1205,8486515704233438339277),(1206,38689426680315922522431502),(1207,15975159617400802164750),(1208,2810191),(1209,616566683636709930837038432400),(1210,7896134253454807318542),(1211,2892119),(1212,3416445),(1213,1044953869195321459),(1214,113810192179339),(1215,113812004143243),(1216,113811266068650),(1217,213310893555784),(1218,96218006110347),(1219,87971266125870),(1220,12416393279),(1221,1139547611231617208),(1222,13577884572536523063344),(1223,134154915610744),(1224,113809252540550),(1225,102814740201606),(1226,12550627462),(1227,3837386676579871416367),(1228,12215238719),(1229,1040455770549117063),(1230,1117027414004408500),(1231,76473708761179823231574216),(1232,3383631),(1233,1089999768255258790),(1234,1139543211977187537),(1235,27506309415048039130251290),(1236,1139547609755197624),(1237,16644055165),(1238,76473745672688418151997656),(1239,9335174030110500782264),(1240,1139547611231748312),(1241,16644055153),(1242,8301989706252201984112),(1243,9187528005075795230806),(1244,16913268865),(1245,16644833409),(1246,9298262511619103187123),(1247,1544791853705510950),(1248,284758551638698843234070356047),(1249,123709354016928),(1250,1040432681274720431),(1251,1040432130981970062),(1252,10737639439),(1253,8486484121853924925523),(1254,8929260079443331440723),(1255,842269348726947979),(1256,133055537406035),(1257,12550070355),(1258,103371422700298190545748056),(1259,8634085096041432768608),(1260,102816149790859),(1261,932347939015483531),(1262,1085495067505434797),(1263,9150670557827942449320),(1264,132505715417264),(1265,104576031423285595711594522),(1266,1135039063399211180),(1267,1080987070167130256),(1268,3383659),(1269,127007553347719),(1270,70730683825120790760251596),(1271,3449203),(1272,319423290368873197568212156442),(1273,8634058125027579388042),(1274,8634058125027579117706),(1275,8671005660219421614219),(1276,8929206035155875692742),(1277,833263249520951440),(1278,287236849347507371761057022026),(1279,5050894460773731803735195015110694),(1280,316949224232528776009641082936),(1281,14429536390),(1282,1761418),(1283,13577312604388663763017),(1284,120407261945998),(1285,1918659564040838266886),(1286,3416435),(1287,91277847263391892178780174),(1288,35063091988392191936053318),(1289,8486466158039661658246),(1290,12282052742),(1291,1499274),(1292,69823804974949733793865862),(1293,114363101986951),(1294,13651153631026661179442),(1295,316949223900415307494430392345),(1296,1053944579265749130),(1297,8633913992245169733770),(1298,132505379938511),(1299,10403004550),(1300,13208332681418425950255),(1301,1400676665629884486),(1302,1058466322848465038),(1304,3481963),(1305,103915594293390),(1306,1544768760807088178),(1307,1085494518957400233),(1308,11585073225236054728730),(1309,109411771653779054783848495),(1310,3416427),(1311,2434173912501107104681488659439663),(1312,8634058125577939419334),(1313,1670894292203814954),(1314,35063092006408789468790858),(1315,38689574254271261716135983),(1316,1085497268072218825),(1317,65591937173778705698422924),(1318,10738679823),(1319,1085491220020134095),(1320,13892706350),(1321,14020088508102268911676),(1322,1925210),(1323,136351858401432),(1324,136905573990505),(1325,13577348635934797389872),(1326,133055269994707),(1327,13577366650333239574576),(1328,13577884617068354797616),(1329,1794106),(1330,1040449725315760270),(1331,66797874337091978355261472),(1332,123709890977992),(1333,85770296074299),(1334,94018982756491),(1335,121510599155912),(1336,102261762416683),(1337,114363102478511),(1338,1499222),(1339,9597706286),(1340,1035925232752582790),(1341,13355924648408021327914),(1342,121510196502728),(1343,9298280542513307254996),(1344,131949784834155),(1345,930969599781064652067789275161),(1346,76171514217785310546690228),(1347,316950432568012044583183843357),(1348,9298244509318241714380),(1349,9187577559523492823249),(1350,38690090763106424826773529),(1351,118761685926023),(1352,114363102478471),(1353,2596457946922180315549132560752669),(1354,1950092727203282982),(1355,8486475169637500305608),(1356,118211593576519),(1357,8486466158589753508040),(1358,75264635363109005894017224),(1359,1121520017039089872),(1360,8486331036855090659496),(1361,4746593925704502560102323145138208),(1362,130307229155533),(1363,13208413754460270772294),(1364,1121523315976634537),(1365,1040455771153162409),(1366,1121523315976364201),(1367,37783212016547851070570576),(1368,13208386729564038815782),(1369,8560329705974331457736),(1370,1040455772629491847),(1371,13577853047339735679056),(1372,1121530463808970968),(1373,124524082223690521716064288),(1374,8671005660219488985293),(1375,71032878418060948539039944),(1376,1080981022584717456),(1377,891425031574052344718489616454),(1378,75264118786712700272099528),(1379,9187573055923462799573),(1380,1040450275608510671),(1381,1121528814205984976),(1382,127558852501670),(1383,37783101309060161110409278),(1384,14631510227),(1385,123708816728209),(1386,127558852591655),(1387,127000640020519),(1388,316941063208429071974319644701),(1389,76171514199766513923891408),(1390,1878060425422848074),(1391,8486331036855090684078),(1392,9187573055923462873301),(1393,1508769654561849426),(1394,100949106390483070995275783),(1395,63145348290971402350547985950191345693),(1396,2170475350252355925755882562535503),(1397,69288605738238080202272175032671887442),(1398,69521130771167260804972683),(1399,4746653365566915466453483746058440),(1400,579425459663930110651060027592),(1401,69519950035413761118060678),(1402,792729753094414482),(1403,11437526291494759424041),(1404,111610229284998),(1405,94018647244934),(1406,111225787599529900205940815),(1407,75264524642109967228846280),(1408,136903694680181),(1409,136903694131257),(1410,3039579),(1411,132506990542953),(1412,139103053611165),(1413,114852565094406983399596124),(1414,856719797112265680849350508615),(1415,1085494518957547718),(1416,1085494518957662409),(1417,1121523315976626377),(1418,132506990485703),(1419,132506990485680),(1420,12322848430735546228806),(1421,113259361722383),(1422,198465338834984),(1423,1040432130981437511),(1424,1634898480936575074),(1425,9335137988668561154249),(1426,1085491220020101280),(1427,103367400792108542938767439),(1428,1085491220020125856),(1429,1089990971021205705),(1430,8929264583050610270409),(1431,9298244509318174744777),(1432,1666466566462398514),(1433,8560329705972183711912),(1434,136905572950073),(1435,9187564032779745624237),(1436,136903762043084),(1437,1121523315976560841),(1438,12987070831177098764368),(1439,8560329705974532849870),(1440,9298280542513307295960),(1441,76171514204273961841959128),(1442,9298280542513911234761),(1443,8892389116998885998797),(1444,1139547610493149365),(1445,1135044011537080521),(1446,38689906390261073732845630),(1447,13356356998920520818735),(1448,1121529912375042229),(1449,1135041812513849533),(1450,1121523865061089449),(1451,9335174030111171870889),(1452,1121520016703463627),(1453,123709823844433),(1454,1121523863249158325),(1455,75264192600716640590938286),(1456,8892393620597372199057),(1457,1103514961828012178),(1458,9187573052624927908041),(1459,113809990828177),(1460,76171514199765411257778348),(1461,1044962122311327951),(1462,113810192154769),(1463,8486479672687237652682),(1465,1121515068766748853),(1466,134704336044232),(1467,9187564044322335940742),(1468,921139219441970303187357958226),(1469,1139547611365736648),(1470,1540284404713799705),(1471,15089954596491553226758),(1472,1040450275608494287),(1473,13651153627726985224245),(1474,8929206035155875651785),(1475,936862535503929483),(1476,36272091640008665385730100),(1477,127006881923177),(1478,1058460275534053515),(1479,136901614297260),(1480,9187564043225576104141),(1481,1058460275534569670),(1482,1085495067505270953),(1483,111611168825483),(1484,113812742340747),(1485,9298244509318241714379),(1486,12322906976431257542726),(1487,8523368657784717525126),(1488,1121530463137759433),(1489,1013430876330262673),(1490,11585037196439035723823),(1491,75264524642109965081100456),(1492,797232803100287120),(1493,13355924648406880313355),(1494,1089990971155439762),(1495,8265123242997524987979),(1496,1139530566184034442),(1497,9150666051479267909830),(1498,1121528812594897041),(1499,100067437764751),(1500,130306356682952),(1501,1121530463137489065),(1502,34155991763780352463994912),(1503,986402131471908998),(1504,1540294300586934359),(1505,12618090910408166268998),(1506,111225898316026437949849648),(1507,3394610784962907553862),(1508,232760536037143348928926007322),(1509,9335174027911947329752),(1510,134705007132872),(1511,1139547610023592096),(1512,2974031),(1513,8892375600151817486536),(1514,4243021385370123419674),(1515,1121528813870399686),(1516,1121520016837714127),(1517,9187582063123053093072),(1518,1135041812513890484),(1519,9298280542513306992820),(1520,37783396411922195216072729),(1521,114852675792881974466011165),(1522,977397131509285006),(1523,554653358258817627955743113248),(1524,123709890822301),(1525,1013428677374443677),(1526,127006881423459),(1527,8892380097151891718286),(1528,1085463729074946190),(1529,932356186829086859),(1530,981904030141407378),(1531,8486322025257252274310),(1532,9187564045425740357849),(1533,1085496716772638891),(1534,123705595478158),(1535,123707608768654),(1536,114363102445743),(1537,1049465169229701254),(1538,13355929156954645700650),(1539,1040428282691272873),(1540,1085497266528559277),(1541,102266795712559),(1542,972895730300936330),(1543,9150670557827942441133),(1544,70428415436174596618125454),(1545,96218677100583),(1546,14429601930),(1547,12013617286),(1548,8633913992245169840270),(1549,114852675792886373519163437),(1550,1085495065357689003),(1551,7933036814229268979851),(1552,8523413684433464967302),(1553,1630427866859126826),(1554,1040455773166624934),(1555,1612398074918617126),(1556,120407261847691),(1557,69823804979453883109982342),(1558,111829918476942290041921591),(1559,72543814313632103021019278),(1560,1878064824006098994),(1561,38689094494803559316799526),(1562,11437499272096421175334),(1563,85768417288283),(1564,9187577545776375971992),(1565,127008760782983),(1566,117659959230603),(1567,101167352037514),(1568,1089999768187879590),(1569,9298244509316563935374),(1570,1121528813870399654),(1571,72846267097939447437975686),(1572,1121523865128444088),(1573,1013428677307007133),(1574,10268852362),(1575,16980525283),(1576,109412029912708484048576559),(1577,1139547610023583904),(1578,9335092956520846581959),(1579,1053963823470960778),(1580,1049465171377447046),(1581,827014676888993628745944915982),(1582,1035947225669755014),(1583,87971467477131),(1584,36573585135081780064796704),(1585,13651113095330943262770),(1586,1121528814205796553),(1587,12765583798204147130397),(1588,111225898279992691517685777),(1589,316947410253449497213042688029),(1590,113257281757265),(1591,13577731441903123890273),(1592,56826413423925238221193362),(1593,842272098110234792),(1594,8892118868581959295122),(1595,2072634),(1596,1085463729074913426),(1597,96768433111086),(1598,1135037413930442924),(1599,9298244509318241452204),(1600,1531994),(1601,10268786822),(1602,119853948723275),(1603,1925178),(1604,11745247375),(1605,1990714),(1606,12483674175),(1607,100616522227758),(1608,8523413693231168536710),(1609,100065357193279),(1610,123709286916241),(1611,1094503917571063974),(1612,1925234),(1613,126458199138375),(1614,1053944579802652841),(1615,127008760971335),(1616,995415378779332754),(1617,6862977020473640075402),(1618,264948488215860274008162443278),(1619,9335169526511208620205),(1620,1121523314097201318),(1621,1135026963334570077),(1622,479159448337125967234458777065634606596128),(1623,1085495068646342832),(1624,2072682),(1625,8523413693781260050615),(1626,12483739711),(1627,8265123232005697019962),(1628,9335137971074227364009),(1629,8486335539904828006570),(1630,4746623636264449059828274559336495),(1631,10537279627),(1632,103916399558813),(1633,14429937819),(1634,75264635254997872939532440),(1635,1532028),(1636,14429921343),(1637,76171219020334484220641449),(1638,76170628652458287555674268),(1639,6936818044912748806298),(1640,96768768458887),(1641,102815075778694),(1642,1135028616763613340),(1643,11812593799),(1644,1085466478122492072),(1645,132503232192687),(1646,1062978720112394410),(1647,12282355855),(1648,130304208887976),(1649,12987016787981905813536),(1650,106390084321065885076029457),(1651,132503232192657),(1652,26599578134329822517215302),(1653,1121528814205984944),(1654,1121528812326559913),(1655,1085491220020134100),(1656,9335174027362191507637),(1657,2810159),(1658,1139543210835968173),(1659,132505379938449),(1660,9039918025895102906524),(1661,1508763056686776390),(1662,13355929156955920621615),(1663,1121523315976298665),(1664,1040455770481959054),(1665,1121524415823773900),(1666,9335151509361906786461),(1667,4243165518152533098566),(1668,1121528813467541680),(1669,1117024664621293736),(1670,36573585135079581041541152),(1671,4746653365566915461945481910894726),(1672,8597218685024632193230),(1673,8634085116382599127127),(1674,8929233021562488823895),(1675,96768768655499),(1676,8929061902373466046630),(1677,626471413208890032881357258924),(1678,1085491218744606873),(1679,128104850071694),(1680,576949579437753854169768378502),(1681,8634058125027780444298),(1682,9298280541963685331113),(1683,1906744597028558015456429025345550),(1684,8560298174177856389209),(1685,1008925627905581208),(1686,1121528814205788361),(1687,1085496714558021774),(1688,9187568539678377894089),(1689,128106460790951),(1690,58491143491831240866600528985042124832),(1691,9298262516566905512115),(1692,8744810635517526139046),(1693,130305752514731),(1694,96768767614991),(1695,599227660530452097424371155023),(1696,2072666),(1697,9298244509314483322985),(1698,67704568661266704762454048),(1699,8855401009271242760281),(1700,74962293209700666021634215),(1701,100617126535334),(1702,85768416796697),(1703,1630414672786972714),(1704,4746653365566915461932287771361414),(1705,69521130766643865874161798),(1706,12282118282),(1707,1085495067438088337),(1708,828762948495360138),(1709,1909594969065898043),(1710,11437260581316103290899),(1711,134705208270977),(1712,747786514375139103323181146126),(1713,109412398870107956040917039),(1714,114363102257287),(1715,66497856869815823421874316),(1716,114852565094406981922807837),(1717,8671005660219421343883),(1718,9335174025159879524520),(1719,132502896590993),(1720,309519165923775795572653817873),(1721,1824026575072108616),(1722,113812004118673),(1723,1914089222441812010),(1724,91279803032621260193792047),(1725,932341891634380939),(1726,8523413693231168536719),(1728,15975362285431414972430),(1729,986402681496125579),(1730,227057741840443),(1731,1121530463808970936),(1732,127008760971369),(1733,623997044324487282614945054891),(1734,37783101309056862575353898),(1735,15975398314228970872870),(1736,1013428677307007121),(1737,1013428674152865937),(1738,1085491219751624857),(1739,9187573055923462873297),(1740,1049465169229701263),(1741,8633778846318163615771),(1742,921139219441970303187357696050),(1743,8486484144393913065499),(1744,1121528813467697312),(1745,8301994203254759858316),(1746,38689869402176441069002778),(1747,38689205319407381657378848),(1748,14314948153214964662301),(1749,316941969976580762539573641245),(1750,1121528813869506649),(1751,891425031574052344718489354278),(1752,130306960687304),(1753,1085489020795486384),(1754,123709554401361),(1755,111225898334040836727963696),(1756,2176963526717933445159),(1757,1121528813869989997),(1758,9187564039926302974112),(1759,1121520016233693344),(1760,1121520016233332893),(1761,1139543212782420168),(1762,9335174032310597722319),(1763,1085497268072161446),(1764,1139534415280013472),(1765,86321461862534),(1766,34760565381073157921366066),(1767,1040432681274704047),(1768,13651108587333000773682),(1769,8633913992795529773222),(1770,1139544861981777981),(1771,16980459747),(1772,626472924366146514227314466984),(1773,936862535235256395),(1774,316947410622438425180424880170),(1775,103916131229862),(1776,8929061902373466005673),(1777,1121520017038999712),(1778,9187564039927443488925),(1779,9298140851200600817696),(1780,9298276025712023183453),(1781,127558851551271),(1782,83569393999959),(1783,96768164479022),(1784,83572548182049),(1785,932341341543014539),(1786,1121528813870096557),(1787,932341341542989959),(1788,9298167940976811344081),(1789,75264635291046463315312792),(1790,1121528812259319953),(1791,788225053955334286),(1792,842269349196734606),(1793,70126220951324129169359015),(1794,12618550336945597931607),(1795,74961702814824861019668632),(1796,316946805790553200696800821280),(1797,91281500088015305449005094),(1798,100953940049995807045902416),(1799,9298140877039728304144),(1800,8265136755452319170704),(1801,200662080110598),(1802,8043708259925653831707),(1803,8929264565456276480169),(1804,1121528813870317752),(1805,623976789503702350425024282656),(1806,1139547609419653304),(1807,111829881506892948957519927),(1808,1824007880823758854),(1809,9335174030110903369933),(1810,98967926169768),(1811,108203104088588605979025455),(1812,66497856833785376934101131),(1813,911194597937239145633626406960),(1814,465519862336850895076083253388),(1815,616568194535689516738900566168),(1816,515043206896254624415253381260),(1817,9298212957725321977899),(1818,8855328947281171587153),(1819,8634085150470546735193),(1820,7896044216647773003834),(1821,8117553800061904306330),(1822,8892344074405005230233),(1823,1085491220019675289),(1824,846820508149126330986011484239),(1825,1139534415481405600),(1826,842273747645841542),(1827,74962256293718160435437736),(1828,824243403533066273),(1829,584378731421040985658298343599),(1830,1062978719843696715),(1831,9150566911255912357917),(1832,91277847339953085911261201),(1833,17780331215455261638304586302444879886),(1834,788217906257346699),(1835,120407261823110),(1836,914327493124669579),(1837,824255500577480843)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2523580,get4 s2523580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2523580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b14313cc3710c5 0x240a28984904b 0x1f360d487cd01aa 0x21a443189e310bd) (w 0x1f340a48a2693c7 0x12f20d4c86b0352 0x1e3c5ce47cd88be 0x6a60d4886e8f1f)) (q (w 0x289e4318c6b10d9 0x8f426282ed05a5 0x284c02285030e7a 0x33a215ec2bd00f6) (w 0x217c64d83c906be 0x1014433852f057a 0x21a465f87e310c2 0x11a451388170cde))) (q (q (w 0xaf6436886310c2 0x21fa176c4490275 0x19ac15e4503862a 0xf5c02d42bd81be) (w 0x289e0228b8680b7 0x3742373c06d0dcd 0xaf450a4a2f880a 0x21b447f8868857b)) (q (w 0x140c4594b7190ce 0x21c2281cbc108ae 0xcdc1fe4b878ec2 0x22cc22b84530636) (w 0x34343a084c31782 0x11a401488e70d8a 0xaf412780df10c2 0x30de154816e87fb)))) (q (q (q (w 0xc2a479c8f31a69 0x4c3b04d35933e 0x212453a846910e2 0xaf61fe82bd0cbe) (w 0x28521fec22d1cb5 0x11a45c342bd857a 0xc141c9841c970f 0x34d26bfca41076a)) (q (w 0x8526e8c30907ae 0x218a72dc22d030a 0x397633882bd857a 0xfec2af8b9b0979) (w 0x12fc1df8b4d0c8a 0x1b1447a852f0f6a 0x219c336886911d6 0x21c430b88490026))) (q (q (w 0xaf472e886d01a6 0x198c15e4b4d8352 0x326c42f4b4d969a 0xaf43348b4c9cbb) (w 0xaf408a8993057b 0x32340698de6969b 0xd742b34e5f969a 0x99c32282e30802)) (q (w 0x185c38a8959095a 0x21c4434816f102e 0x1d14433886d10c6 0x23643ab89790eaa) (w 0x31d465585170eb2 0x1c020810d07fa 0x6a472f82bd01e2 0x19cc06982bd1326))))) (q (q (q (q (w 0x46c08e80088eaf 0x21c426888168237 0x93c3acc6c5023b 0x42c3ac410f821e) (w 0x46c087824f0012 0x42e15e875701a6 0x2e1c431410f8cde 0x37c087824f10c2)) (q (w 0x1994085c10b0cda 0x2fcc4688c26821f 0x145c55181710eaa 0x32dc373821b0a5e) (w 0x3234429885910aa 0xec02185090026 0xaf408f88250082 0xaf44a2810f0352))) (q (q (w 0x198415e80b501a6 0xec50940d38216 0x3144436410f8086 0x46e43488671092) (w 0x34e085866301a5 0x197c00481051955 0x21842348c8d0d8a 0x43c479410b816a)) (q (w 0x93c00480410dce 0x11a4085865f016a 0xaf40d4886310c2 0x19a406f8b4d01a6) (w 0x392450a40d381a6 0x52450b410b81a6 0x29ea069c10b01a6 0x1f8a085c85f0a5e)))) (q (q (q (w 0x21ba0a4c8170296 0x10241ff424f81a6 0xffe1b48490857b 0x1d5e0c680831445) (w 0x2a721cfc255073d 0x254429147598c5a 0x2346062813a904b 0x20b2479c47f1709)) (q (w 0x9e40b74945842e 0x264e5a583f692b3 0x2f8a551c6890ca9 0x21d440c884b0996) (w 0x2d3603d8b8c9033 0x196240cc87d1031 0x21f656481ab1966 0xdf25c2caab1c2d))) (q (q (w 0x1ac21bec007016a 0x17043584b8786d6 0x11fc5c3894d083a 0x23bc1454b87949e) (w 0x2e3618f895091df 0x230c376c0650dd9 0x22f43f9882f10b6 0x152417c881118e)) (q (w 0x11bc3ff4c27806a 0x32ae001837e98a3 0x17cc1aa81af0049 0x196449186129967) (w 0x2a8a491c62d0826 0x2cfa70bc9f9068a 0x6946924e498aea 0x2e9c2ba85571a4b)))))) (q (q (q (q (q (w 0x39860b88c349cbf 0x2b12731c1590a4d 0x39962408ac70826 0x15d431b82b50cb5) (w 0x1a52733cab91552 0x11143094e699516 0x7445fb4e6b8872 0x39be09f852a9cdb)) (q (w 0x305208fc0d7023d 0x1c22081c11f0206 0x20cc17b828305be 0x212440b8871056e) (w 0x248410d816f02e2 0x41400380f118ea 0x1f1201dc03b0082 0x21bc16f81c10d3e))) (q (q (w 0x27440b886910e2 0x1c2604e88ea85ef 0x32f449e8db9051d 0x31d604e87d30f8a) (w 0x228471980651ca5 0x27445f87f51106 0x21543c78504997b 0x20b23c7c84f1096)) (q (w 0x414078803b05ee 0xbde4b088328077 0xb7c372403b8076 0x205c434887110d6) (w 0x209a6dccaf5043a 0x22f446388c31266 0x204c49988409c67 0x2312729c847107e)))) (q (q (q (w 0x113a738c6a50d3e 0x14144504e7385ba 0x39ca73ac8bf1106 0x31d4489828f02e6) (w 0x27400987d3127a 0x202c49987f698eb 0x1a463a82a51012 0x1cbc73a88190756)) (q (w 0x1f443ea87c10e8e 0x38cc7298e710e12 0x4c01d8db9105a 0x37c230830d0f1e) (w 0x33e40678439088e 0xa40828041199a 0x197c25f8103000e 0xefc078866b0cce))) (q (q (w 0xee04e8e6f0a3e 0xd0432a860b08c1 0x37c49141038696 0x195400384610a9e) (w 0x47c21c8e650eb2 0x40c5f4830b19f2 0x39bc28f83970076 0xe441bc403b8cd6)) (q (w 0x3e44748504823f 0x21a442f88710d3e 0x21bc4248863102e 0x37c223c09d196a) (w 0x11c024812c8a9f 0x2f243a781b70d9a 0x3e416f835f0a0a 0x205c434885f10e2))))) (q (q (q (q (w 0x197c25f884910c6 0xec333811f0cd6 0x50404e8145140a 0x37c73284468093) (w 0x14ac25c8ccd07ee 0x197c25f8cd50092 0x281426a866b0cce 0x38ac42b40498076)) (q (w 0xd3465e82051ac2 0x39c43ea879712aa 0x2744168c0b105e 0x118430785550206) (w 0x11541fb834b0682 0x261402e83bf01be 0x13a462f84ed0a56 0x281426a804902aa))) (q (q (w 0x19ac333865f0076 0x1266998c0c8077 0x21c42d686a11525 0x205c431886910be) (w 0x2192081c09d10d6 0x4c43787fd17c2 0x4c380412d90c6 0x2a5c1fd886310d2)) (q (w 0x1df40968adb0afe 0x217c4dc8667097e 0x197c01d84f702a2 0x141c6fc412d828a) (w 0xec27b8153025a 0x11e4476412d8cbe 0xbdc43787fd10ca 0x37c223c0cf013a)))) (q (q (q (w 0x199c3be855f0026 0x13a601d865f1372 0x322472a86f91445 0xad2366c16d046a) (w 0x1d6606f86f9819e 0x19641ce85f10d9a 0x107c21c860b09ea 0x13a456d85811a22)) (q (w 0x4b401d84f70cd6 0x4b6333865f0efa 0x197c4568013088d 0x22223c55f01be) (w 0x111c56d8d11083e 0x199c3be812d197e 0x37432f803b09ee 0x107e65f8a02825b))) (q (q (w 0x4b41cb84f50a0e 0x197c01d84f701ba 0x1d145868b9c825b 0x111e04e835f1342) (w 0x4b632f812d10e1 0x21943f284471575 0x13a64318869013a 0x13a4305ccbf1829)) (q (w 0x232a274c9b910be 0x2452f8105130a 0x111c0a2879110d6 0x1f94431886901ba) (w 0x3746e5885f10ca 0x199c25f80d709d2 0xec32f812d09ee 0x19ac424865f10e2))))))) (q (q (q (q (q (q (w 0xea44e485048077 0x2741af89a10e8a 0x11fc5f4854e825b 0x199c32f84bf0902) (w 0x13a6432803b0cd6 0x2f2227bc09d11d1 0x153e04e80f905be 0xafc52946cd86be)) (q (w 0x1cd43e085970a0a 0x356c47388eb1462 0x2742d686a10026 0x4c2318a66857f) (w 0x20b23c7c09d0d2e 0x35c02e8c891ac2 0x21a23f2c1450286 0x1f9407888630a0a))) (q (q (w 0x239c34e87350dee 0x33c24e8adb01be 0xc1400984bf0f1e 0x142427a83970d2e) (w 0x87442f809d087e 0x13d41cb86671b66 0x13a401d843f0a12 0x118c6d3449d8cbe)) (q (w 0x4b43aa478f813a 0x51443583c70a26 0x1e3c4318869013a 0x12fc24e885f08c6) (w 0x13a434b803b0cce 0x37460b403b8cbe 0x19ac01d8848825b 0x12763178ab88077)))) (q (q (q (w 0x13a604e817b0de5 0x2d5234bc3970f7d 0xd7c15f46f38b02 0x1e3e67287e2857f) (w 0x164c57e830d17d9 0x26844f48797173a 0x16b41e387c10f92 0x1ef23dfc35f14a6)) (q (w 0x1a8443547bd816e 0x1f962d68a3a8f93 0x1fde43a83c71135 0x21aa404c35f0ed1) (w 0x2746c2480b9366 0xbdc48988329033 0x8bc2bb482f813a 0x215e354886a8aef))) (q (q (w 0x254244dcdf110c9 0x26ac43848ad88fe 0xd7c03283ac91d3 0x27442f88690fc6) (w 0x24ce0b48cca91d7 0x141401580630001 0x26843a283a90952 0xd7c1e485190eaa)) (q (w 0x120c2954001813a 0x26ce0c38ca89357 0x223e4c7c910e1 0x10fc54b49c983a2) (w 0x5ec42049e98872 0x111437e4a679162 0x1f4e04e87d29527 0x2aee1f7815b0a55))))) (q (q (q (q (w 0x12a2378c09d0de1 0x1ba604e835f0dd2 0xec54b89e9065d 0x35a438587b2961b) (w 0x114604e84508e17 0x145a28dc09d0a35 0x2742564517813a 0x12ae04e84aa895b)) (q (w 0x1462254c09d0951 0x27428a4519813a 0x144e04e85128a2b 0x116222bc09d08ad) (w 0x2742294459813a 0x12be04e84ae88a7 0xeaa1d4c09d0751 0x2741d243ab813a))) (q (q (w 0xeb604e83ac874b 0x13e2362c09d0d89 0x27435f44f9813a 0x244e04e89128d7f) (w 0x250a546c09d1519 0x27447d4943813a 0x1a7604e869c91f7 0x239a3e8c09d0fa1)) (q (w 0x2743ea48e7813a 0x27f604e89fc8fab 0x23c218ec09d0639 0x27457348f1813a) (w 0x2b9604e8ae495cf 0x1d6a58cc09d1631 0x2741b3475b813a 0x23d604e88f486cf)))) (q (q (q (w 0x15aa56cc09d15b1 0x274567456b813a 0x23fe04e88fe959f 0x349a3b6c09d0ed9) (w 0x2743e14b55813a 0x1c3604e870c8f87 0x34325e4c09d1ae1 0x2746304be1813a)) (q (w 0x302e04e8d5a97db 0x1642606c09d1b19 0x2745234591813a 0x1f6604e87d8948f) (w 0x377260ac09d1b55 0x2746194c17813a 0x25b604e896c9867 0x36923e2c09d0f89))) (q (q (w 0x2745004c61813a 0x1f3e04e87ce9403 0x3902406c09d1019 0x2746564c75813a) (w 0x23b604e88ec9953 0x2baa543c09d150d 0x2740694aeb813a 0x2dc604e8b7081a7)) (q (w 0x140a4f1c09d13c5 0x2740d44503813a 0x32b604e8e088353 0x93a49fc09d127d) (w 0x171c542409d813a 0x93e6758d870aea 0x17c454d839315dd 0x29a45864a8587c2)))))) (q (q (q (q (q (w 0x1740328944961b 0x332e3a08456997b 0x397443385470ee2 0xf841ff8b6e9a1b) (w 0x4bc6134d278902 0x17c41d0809b03ea 0x1a6451a8452825f 0x309e4308833146b)) (q (w 0x205a4dfc9bf08a1 0x2b443094d5b82aa 0x247e16f891e9ae3 0x309c39f82c106ed) (w 0x184c1fd8451134e 0x16ac0b782730556 0x32bc2f681f7035a 0x2184231829b0ca6))) (q (q (w 0x153a139c4550902 0x6dc40b854f8996 0x20b40b8821b02aa 0xeb407f854b00ba) (w 0x115c39f872f11fa 0x1946c08732984f 0x874114882d11d6 0x5bc5da8b370fc6)) (q (w 0x309c4198d7104aa 0x9cc32b855f0b02 0x118c42f8e5d06be 0x1154431848110c2) (w 0x9ce433853910d2 0x24475c0171435 0x244212fcd7104be 0x1d0c41686f70382)))) (q (q (q (w 0xcc401084571bee 0x8d250dc699061a 0x14041826102da 0x7040bd88d28107) (w 0x9640b78229105a 0x212411e80830012 0x2942041c05d1066 0x114c3a186f71ac2)) (q (w 0x264041861307f6 0x20cc50d83bb00ba 0x874510858104be 0x2dbc5428aed1736) (w 0x118c29c886704e6 0x11542408861091e 0x8d2041c84910d2 0x9661dc809914e6))) (q (q (w 0x259c1478deb08ad 0x164c3c2877f0e0e 0x217c724835f0a5a 0x5bc155883304b2) (w 0xa6c0d685ab0b92 0x361c5658caf1736 0x1a6443480830aea 0x2184335866708c6)) (q (w 0x115433488630902 0x197c59288710922 0xd7c03286ee8107 0x1f8c5b785ab10be) (w 0x8cc5cd85ed105a 0x21240b78455045a 0x31fc10e886310d2 0x11544ee84908467))))) (q (q (q (q (w 0x155c0d2816e84bf 0x182412f8c7f0466 0x120433486670cd6 0x20c327862f0cbe) (w 0xc5467d83ac8107 0x20e0418cee8467 0x97e04184890a45 0x112c30980b30181)) (q (w 0x1cbc3b188688167 0x98439f845884c3 0x14e405983fb04c3 0xc543168b510cce) (w 0x149c0ac815510ce 0x199c13040b38912 0xad413d844b07f6 0x196435d81590166))) (q (q (w 0x2b844338315077e 0x18b412f886110be 0x149c1838a4f1cca 0x20e43680830912) (w 0x21b4041866910c5 0x17b43168db08107 0x1c3c2fa40b38caa 0x212416f8ba484bf)) (q (w 0x9864388869102e 0x1b341ab8a9b10bd 0xc62b42738a9e 0x304a2a7c2f91536) (w 0x23f41d6854b00ba 0xd7c282874b0e5e 0x6dc0e0882d1cba 0x205c42480f904e6)))) (q (q (q (w 0x217c433887110d2 0x2b6c2af854f04e7 0x2fa4333866b0166 0x218c04184bf10da) (w 0x15fc333877c8c27 0x184e041886d0c26 0x218c333866b04e5 0x2fa45b785ed0abe)) (q (w 0x123c537886d097e 0x20c248839d1596 0xc7c65942738c26 0x2fa40b0815f0afe) (w 0x29f4230439d8902 0x14e44914613874e 0xee406b841a8ddf 0x199c377470f8746))) (q (q (w 0x13ec06b80df0cd6 0x2cc2ba870f16b2 0x14ac193839d19aa 0x21b413984810076) (w 0x19ac3de40b38106 0x196433385391cd6 0x147422a862d15c2 0x2ce041886d0166)) (q (w 0x31940d681f702dd 0x196c31783ed1a12 0x29a4247857f0caa 0x20e041886d0166) (w 0x65a059c86d0cbe 0x29a429142738032 0x1476389856a873b 0x1bbe10a8d99042d)))))))) (q (q (q (q (q (q (q (w 0x225c44280ff1071 0x33bc34b84fa8e1f 0xa8401180e489f7 0x386413e82fc8047) (w 0x137459540e59572 0x11cc23b87228d2f 0x11de13e82b488e7 0x1c4e1af81c116a9)) (q (w 0x15d43378d251599 0x14f42cd8cea8f7b 0x221615a8e67035a 0x25ca469c3e71c45) (w 0x1962491c1ed0f26 0x271a4b9c2ab1002 0x248e0c78d171246 0x2dd24eec06f0775))) (q (q (w 0x286e32d86590afe 0x130e1e084c30a31 0x2ae2510c5c71811 0x7dc3b74b378c66) (w 0x170c6754b559596 0x144c384875496eb 0x2fc2609c6a708d2 0x25e43e84c2780f2)) (q (w 0x32be2d5869498af 0xc2a659c1c111e1 0x155c59d81a71892 0x131c432457d8afa) (w 0x50c0ad8153102e 0x1cbc1d6805d178e 0x278c078835f0e7e 0xc5422c873b0e8e)))) (q (q (q (w 0x31262c583a3093e 0x2ffc40b80f50991 0xf241e2806310ca 0x1740158c490fc6) (w 0x2e741d68b1913c6 0x1cfc39d872f0e8e 0x4c4248459178e 0x127c2c5835f0746)) (q (w 0x37b44324063862a 0x13265ad83a481eb 0x298a5adc66f10d1 0x2f044314a638026) (w 0x1cac3a384ae978f 0x33561e587e29893 0x21aa67dca6310c5 0x24040b747298e52))) (q (q (w 0x4c42487ab021a 0x1eae58284ae821b 0x101403149018c0e 0xee402d8046960b) (w 0x218c031886880b7 0x2124338866f13a6 0x18c5ad4d098026 0x217c0098849080a)) (q (w 0x2d6e684885e80c7 0x2fda692c61710e1 0x219c0318d5103a6 0x266422680131092) (w 0x36dc4354d8190c6 0x155c10e855f0aea 0x21926c2c6990432 0x2bac5ec8d8d898a))))) (q (q (q (q (w 0x16541ab85fb0772 0x31fc43585ad0b2e 0x1544105828d0caa 0x1e5c5188d8502e2) (w 0x1d0c39f873b0e0e 0x1a644fa830d08b2 0x6dc4388863080a 0x132c6ad4d9990d2)) (q (w 0x2df42548da590ca 0x1dfc3c189670e6a 0x16b4675886a9b4f 0x82c6d385970b56) (w 0x366442f8c9106be 0xb4c33781b710d2 0x5b413c827d10e2 0x360467f82b50cca))) (q (q (w 0xb444cc8833089a 0xa6c3fe80131092 0x1fe44318405056e 0x19c4009884910da) (w 0x44400380050cd6 0xb440a080c7016e 0x3666009884901aa 0x11ac3e5822f1501)) (q (w 0x205c3fe886502c6 0x1f2c0ad823a8f97 0x21bc14082e71b0e 0x85c6c0891902de) (w 0x28cc43688711242 0xb543358665059a 0xb444198007000a 0x19bc43488630ffa)))) (q (q (q (w 0x1f2e00988491332 0xc5a540c4c51b49 0x21ac42f87e30b5a 0x38644f9815b0abe) (w 0x118c18688650cb6 0x1cec229845916fa 0xa0c30a8a8115d6 0x24644378cff02de)) (q (w 0x274c4368d8110e2 0x19ac0e487930cca 0x19bc43487cb05a6 0x5046cc8a6310c6) (w 0x20cc4cc82d10ffa 0x35405b80af018e 0x1a6400280070222 0x361218bc0131092))) (q (q (w 0x219c437874b0f2e 0x2c1448c853d0952 0x21a41af85f7080a 0x24660098c8a8f97) (w 0x20cc54087cb10da 0x4c42482d11926 0x32c3fe801d10c6 0x2400f89f310be)) (q (w 0x21246638999062e 0x38d455747cb8026 0x157c699861510d6 0x65c32d86591c32) (w 0x86c490887110de 0x21b4635866508d2 0x205c43284c71232 0x55c0a8815901da)))))) (q (q (q (q (q (w 0xc0e88c3d1312 0x113434c88630f96 0x51418b8c931332 0x21a4009884905a2) (w 0x19bc00988490ce2 0x1d723e5c0131092 0x21ac491873f1196 0xc341df83e108b2)) (q (w 0x36c00483bd0772 0x5043378869062e 0x21c44e9815b1232 0x2194237886f0cca) (w 0x1f2c06687fd08d6 0x1ca23aec0131092 0x20b470c8b1b069a 0x217c648818f052a))) (q (q (w 0x21a406d844d0eba 0x118c33789190a7a 0x19c4431815b0fc6 0x11bc437866510e2) (w 0x3343fe846b10ca 0x1ca600988490f96 0x1ca44338a1316b5 0x5043e580db089a)) (q (w 0x1cec3a384a88e53 0x2f04540840506be 0x4c424866f10d2 0x21b442f8cc70ebb) (w 0x246433888630e52 0x25ea491c0131092 0x2a0457585ad156e 0xf84435866510e2)))) (q (q (q (w 0xefc3bd88650a42 0x248c1de83b9061a 0x101439f873b0f2e 0x1ca433888631782) (w 0x212433788690d32 0x21b40a081450026 0x2a0466345219232 0x1cec3a384a90e53)) (q (w 0xd5c00988491782 0x246443684050a42 0x88c0d081e08ef7 0x297c2cb85dd05c2) (w 0xf8443585ad14a6 0x28c43e083bb077e 0x1d2c3a2830d0f2e 0x21c454084a91a0e))) (q (q (w 0x5543f188170cca 0x1dec235886502b6 0x21a406687fd0d32 0xa400988490cde) (w 0xc5c3e580db0012 0x101429083570282 0x263a0f0c91910da 0x1d745a9846308de)) (q (w 0xa5414b887105a6 0xc244338c910cca 0x78442f8379160a 0x1ff44ca844d093e) (w 0x14f44368869019a 0x4c424866f1232 0x36c0048521008a 0x212464083170f96))))) (q (q (q (q (w 0x132c40b41e18026 0xa5c3a3810d0952 0x21c450c8c910e76 0x274c4338bc106be) (w 0x14f468488630cca 0x1ec20d803d10da 0x11340a1866b0ce2 0xc5c06d8009132a)) (q (w 0x21243e5866f10d2 0x1962170c1e10026 0x21bc432810d19f2 0x11bc2358295052e) (w 0xb8450c8c9108c6 0x14f43388d0910ce 0x19ac03d841b007a 0x19bc22681e10286))) (q (q (w 0x240098849132a 0x3343fe831701b6 0x25c4593410d8f96 0x63c2ae41e1922e) (w 0x33ec031886685c3 0xc5e1f08b5480c7 0x2182290c09f07f1 0x4c424810d1986)) (q (w 0xb4606f82d08ebb 0x21823bdc10d14e9 0x246608687cb940a 0x10e42aa85eb0a45) (w 0x14f4213823b032e 0x85c519821b1242 0x117c0e882d30cd6 0x35c0a0891908b6)))) (q (q (q (w 0x19bc531815b01ba 0x43443082d10eba 0x4c424877b1332 0x13241df877c9247) (w 0xc342a8835f088e 0x2684564846110be 0x1c5414387c108c6 0xa046c3886f05ee)) (q (w 0xbec11d81971502 0x86c490886d10e2 0x199416a82171466 0x24640e882d30cd6) (w 0x55466480dd0282 0x298c431815b02b2 0xb443ae866f10d2 0x1dec4cc810d10c2))) (q (q (w 0xa1e49180131092 0x1c8c09380230d71 0x16342d9833f095a 0x1004323864905c6) (w 0x1ed430187150cfe 0x1cd4506897915d6 0x1c1437f89630d8e 0x21bc17b8617051a)) (q (w 0x99c540823b1b0e 0x21a40b8819702da 0x21b45b1826310e2 0x19bc10b821b1242) (w 0x332434c866b0cca 0x1f8c0aa8817028a 0x20cc0ac87fd02b6 0x37411e8a6310c6))))))) (q (q (q (q (q (q (w 0x744168814101ae 0x4344308287025a 0x1dec4cc80131092 0x21bc17b88e28047) (w 0x43443082d1028a 0x8c43280131092 0x277442f41278ffa 0x157c699809f177a)) (q (w 0x361c32b886b0476 0x65c0b684c5024e 0x98c4388863043a 0x86c490886d16c6) (w 0x19ac3328671042e 0x504096899903a2 0x37c06e80d7019e 0x218416881451992))) (q (q (w 0x21940098849021a 0xb9c0b141278046 0xb4c0f9809f02de 0x7446f989db183e) (w 0x217c3ae80cf1232 0x8c009884905a2 0x218409380df1332 0x1ca4000412d821a)) (q (w 0x8c43281450d32 0x4843378869025a 0x218416881530fc6 0x60098849021a) (w 0x1740398ca50fc5 0x21a4096802310ca 0x218c00088170cde 0x218406f89990ce2)))) (q (q (q (w 0x98e0098849021a 0x86c43887bf032d 0x21ac33282d51242 0x58c0e886e705a6) (w 0x98c06e80cf1232 0x218c0008817098e 0xb4433788690ce2 0x8c43280131092)) (q (w 0x218409380df1332 0xb4409f812d021a 0x4c424810d10c2 0x8e20286f08003) (w 0x2ba2086c405095d 0x2fe455c41278a5e 0x14f459f412d8aea 0x218c20289be84c7))) (q (q (w 0x109410d84bd02e2 0x8d40038079006e 0x16040fa809b00aa 0x4bc2f883a10abe) (w 0x118c04185f70bda 0x14a424088610912 0x1f24474849107ce 0x384c2de40559372)) (q (w 0x4be6ad85288137 0x3702143c4bf0996 0xa1c2b5881702aa 0x1cec3a3866f1092) (w 0x219c55f885f164e 0x2fe44318575080a 0x123c23180830cda 0xf9c24088610912))))) (q (q (q (q (w 0x26e43e488e90922 0x2ea42ab428d90e2 0x29cc2ba83170ede 0xd5c1af885f0d36) (w 0x30fa168c15b0902 0xdb4040865316ee 0x30041d383bb1736 0x118c5e042e387ce)) (q (w 0x20c1d3c48110c2 0x111e4dc88e90f92 0x217c5928adb1535 0x12a41ab835f05a2) (w 0xa1c223873b0e8e 0x12441f38489091e 0xa3429e887110d2 0x120443084050bee))) (q (q (w 0x26e447487c90106 0x6345ea8832850f 0x44c511800902e2 0xb7c25e80f1022e) (w 0x34320c6c6711092 0x6345cd82d18abe 0x17458d882d14ba 0x218424484630bee)) (q (w 0x55440b85e10902 0xa1c4318a690a52 0x14bc24883e7091e 0x21c4146886910ce) (w 0x26e447487c90106 0xe4c5838232831b 0x8746a1423386ae 0x1bdc3dc87f10a8e)))) (q (q (q (w 0x17dc08d87850efe 0xa3443488670a5e 0x26e447487c90106 0x67436b44479092) (w 0x153419e8ac30eea 0x28c42ca81bd0a8e 0x115c4ba873f11fa 0x2474116816f04ce)) (q (w 0x20b4424863f0ba6 0x1542d585c9088e 0x21a429782330ce2 0x55442f88670106) (w 0x21841f3828d0a52 0x29a43e484630922 0x634247828710c6 0x26e447484811cba))) (q (q (w 0x20c433852f05a2 0x21a4240886108c6 0x26e43e488e9051a 0xa3429e84811c92) (w 0x23a43e480830bee 0x69412c40559372 0x15d418b876f0aae 0x14a402a83691a4e)) (q (w 0x14f4143886314d2 0x124424783e7051a 0x23a43e480830bee 0x2d0452740559372) (w 0x1f2404185f700aa 0x341a0c6c9b911d2 0xd5c43184bf061a 0x293c5a18a9b14d2)))))) (q (q (q (q (q (w 0xf8402a80830bee 0x21840c6857f1372 0x24ba0c6c7c911d2 0x26e43e480550282) (w 0x26e41f0818d0776 0x3e440b418d8f92 0x9664b384588467 0x101440b856b0e92)) (q (w 0x26e447487c90106 0xc5425f8c8710c6 0x217c2fb8b4310ce 0x218402a8523031a) (w 0x26e447487c90106 0xa1c5a28a68850f 0x26e404185f70a46 0xa1e47487c900aa))) (q (q (w 0x148c1438b4517d1 0x1544dc80830bee 0x21a2143c8e90f92 0x29a44318405024e) (w 0x21843be855f0afe 0x219c25f818d10be 0x20c2fb85231686 0x23a43e480551372)) (q (w 0x17dc5a04287850e 0x1544748083051b 0x1cb2168c7c91372 0x111e48b825984b2) (w 0x217c4308867062a 0x12b602e83bf031a 0x8a4264c2071059 0x5bc2e185ef043a)))) (q (q (q (w 0xc342ad8171034e 0x1e8c37b872f0756 0x2acc29686010f4e 0x2ae430a86370cb6) (w 0x23a40418699095a 0xefc0c6885f00aa 0x1f24143845507da 0x2952256c05d1372)) (q (w 0x1f2404184ad080a 0x12b643089b911d2 0x218c2c6c40508b1 0x245c39689670cda) (w 0x12b42ba8867062a 0x2184474808300ba 0xa1c1df818d10be 0x1812256c9b90f92))) (q (q (w 0x1c1c506828b1606 0x92422c87430e76 0x26e447487c90106 0x34bc0b745c980aa) (w 0x196431b890d0c93 0x19fe379866f1c32 0x20b458d82590755 0x1bcc33f82ab0c92)) (q (w 0x217c2fb85c91066 0xfcc22a83bf031a 0x212402a84ad050e 0x19b443184050cde) (w 0x23a43e4808310c2 0x2c6c4b742599372 0x17bc41687a7043a 0x5c40d386490c02))))) (q (q (q (q (w 0x185431b852d0b36 0x2ae45598e190ab6 0xc3418a88670aea 0x19b4431840504b2) (w 0x23a40418699095a 0x63442f886100aa 0xa1c22a83ed07e6 0x219a12cc9b90f92)) (q (w 0x12b6186831517ae 0x217c43088e90f92 0x2d3c25e45c9831a 0x218c338813f1092) (w 0x185421d8601080a 0x157c16886550a4e 0x218402a852f0a8e 0x283451e886908aa))) (q (q (w 0xeac39687b90e56 0x17dc12c853d0b92 0x2c6c42f88e90106 0x6344dc87c907e6) (w 0x5ba168c287077e 0x15340b8837d18f2 0x17241f3872d0f72 0x18dc5a088690a5e)) (q (w 0x115402a86550876 0xb444168671193a 0x96429e8aff10ce 0xa1c1f680830bee) (w 0x1f24474818d1372 0x8a460e8bf086fb 0xdf41d5805d02de 0xefc42f8671193a)))) (q (q (q (w 0x219c168882d0b92 0x17dc12c853d15fe 0x18dc0c683ed0106 0x115447480550caa) (w 0xdf64dc87c9050e 0x218c2028ae31739 0x15432a861506fa 0x17241df885f10c2)) (q (w 0x14f457f88670a5e 0x63414383ed0bee 0x1f24041825910d2 0x20ca1bec9b911d2) (w 0x21240b88c35052a 0x218c02e86710432 0x1c1c3988b9d0756 0x17ac2a387730ee2))) (q (q (w 0xb44416837d0abe 0x17241df885f0536 0x14f457f88670a5e 0x63414383ed0bee) (w 0x1f24041825910d2 0x20ca168c9b911d2 0x9240e581131ab2 0x2124416816f097a)) (q (w 0x19c458d8cbd06ae 0x218c1d583a50c06 0x1dac2028731141a 0x18dc2a38a110ee2) (w 0x16042f58615088a 0x196c50d86590abe 0x2bfc433852f05a2 0x217c43080550b92))))))))) (q (q (q (q (q (q (q (q (w 0xfb41f383bf031a 0xa1c1f987e308aa 0x1f2404185f70a7a 0x96443489b911d2) (w 0x744e486728227 0x2c6c4168219197a 0x1f8c04185f700ba 0x10441f0885f07e6)) (q (w 0x10ec32a85eb082a 0x23a408989b908aa 0x71a0c6c7c900aa 0x2ac135831902ea) (w 0x1524393802f03c6 0x164c30086070a8e 0x28343dc84af14f6 0x1cac3968747147a))) (q (q (w 0xea2055c35f0a5e 0x162c1af80ab031a 0xfec433885f077e 0x19542af841110c6) (w 0x17dc5a28ac50876 0x1f2422a83e10106 0x15447481131372 0x86450b804882eb)) (q (w 0x2c6c65e882d03aa 0x217c1f987e300ba 0x2b1421d86550bd6 0x17dc5a283e108aa) (w 0x23a402a81130106 0x5d443489b90f92 0x7540248218831b 0x3932024ccbb1912)))) (q (q (q (w 0x1cbc10483a9036e 0x5ec61a870312aa 0x37c4198049105a 0x219c42f83bf0d32) (w 0x17ac50d829b082a 0x2a2c33788490caa 0xf9c22a8ac50876 0x17dc5a283e10a76)) (q (w 0x23a402a81130106 0x5d443489b90f92 0x37c4424049831a 0x2ae470c863701d6) (w 0x44c04185f70092 0x1f2422a88e900aa 0x2d0c4f440499372 0xf8422a80491652))) (q (q (w 0x20c2fb8113168a 0x1f2447480551372 0x5d660f882c8093 0x35c41989970012) (w 0x2d042af886701be 0x2c34309830d064e 0x20c2fb8b451686 0x111432c829b0f92)) (q (w 0x44c4dc80490a46 0x27ea0c6c05511d2 0x71e04c816d010a 0x71e0e38d950569) (w 0x18f40b680850469 0x71a0f1c0990cb2 0x2d641dc81e301be 0x29a40c684fb0616))))) (q (q (q (q (w 0x2d0c586852b17d6 0x1242918b410b02 0x20c2fb8113168a 0x1f2447480551372) (w 0x11a02ac6890093 0x2420d895706da 0x7b40fa80d70746 0x357c193830b02de)) (q (w 0x1964512857f0b02 0x20e02489af0cb6 0x23cc18f86671481 0x293c26e84eb12a2) (w 0x1244dd811387c2 0x19546af816e831b 0x34b42bf81c78b8e 0x21451141e38092))) (q (q (w 0x19840cb8259983e 0x27ec0b786650556 0x78c1858b91064e 0x28940248113035a) (w 0x1d62089c18d0106 0x20c0d6811302da 0x15fc6e14083831a 0x289404185f30be2)) (q (w 0xed2041c049031a 0x2e419383bb15f2 0x215c432411388c2 0x9ac15c811284d7) (w 0x9ac15c8523171a 0x346a041c0490106 0x44e15a8c3902da 0x104c35d853d10fa)))) (q (q (q (w 0x18cc32c80eb1592 0x124482826b1296 0xa1e02486611016 0x122168c6610091) (w 0x2bc060437d8d1e 0x39e22580e7088b 0x21a44368a3f1065 0x153641684fb90ce)) (q (w 0xa6c15a80d115e6 0x105406f884902de 0xbac0f9837d01ce 0x9e40b785c71a0a) (w 0x1aec31f85d3060e 0xb4432f86330cb2 0x20c143818d166e 0x345c2a640d18092))) (q (q (w 0x21241558009032e 0x1794332816f064e 0x10e434a85c70bce 0x195431f85d3082a) (w 0x18cc32c829b0d76 0x63459b82d10cbe 0xa2a073c049050e 0x21b4419852f1456)) (q (w 0x12463b886710d2 0x196414d86550abe 0x39c230830d01be 0x2cdc168865f01a2) (w 0x20c143818d0c66 0x288411a40838092 0x63622e8c0081a3 0x1a541c8845d0769)))))) (q (q (q (q (q (w 0x16040c682351442 0x17142f885ed0c9e 0x11f40248b39144a 0x636041848104d6) (w 0x3102143c6650091 0x1a521bec20f0cbe 0x197c0b68a21133a 0x15e41be8391846a)) (q (w 0x2e1c2e285f10bda 0x2544185832511ee 0xf8423d847f1a6a 0x20c0c689bb1016) (w 0x19846bf40838092 0xf844a88b151492 0x26ec4058a4f09ba 0x124527868b0092))) (q (q (w 0x19520c6c80b1376 0x17ac51285c98c66 0x289c33281da8c27 0x1a3e0f680490cff) (w 0x256a309c6130091 0x347c0d6865d0c66 0x9ac11b823b041a 0x1240f6868f0c26)) (q (w 0x9aa106c18d0746 0x7bc0b7461392b6 0x1a5432c82790d76 0x184c31984e70b9a) (w 0xe8c024826b07aa 0x14541578dec8cbb 0x1d1412487551066 0x52c202856b13e2)))) (q (q (q (w 0x205c436852f01f2 0x21943f1886910ce 0xa1c32f88491352 0x1a3e25f8049036e) (w 0x76c001807d1aa5 0x2c24347469b83ae 0x20c43083dd077e 0xf845128b3710c6)) (q (w 0x1a3e0c6865d0092 0x1b1e2e381ef0d29 0x1a3c36386650d35 0x19745128633166e) (w 0x19760c680830092 0x17142bf837f1535 0x1dbc2f885f3144e 0x1b9e32a818c8d1f))) (q (q (w 0x19d443084051249 0x1162378c8570092 0x18043d287158e82 0x223445c88b10a5e) (w 0x1e8c2ea8d768e53 0x219c29786011422 0x1854378872910d2 0x31644d8886d0dce)) (q (w 0x29041bf830d1522 0x148c27581b7144e 0x83432e868f04d6 0x17560248083031a) (w 0x1754373cc551481 0x1a3c135852309d6 0x20c024820d0cba 0x2af2106c2d1031a))))) (q (q (q (q (w 0x34b4512830b1596 0x19762f586548bab 0x15240e0817118f5 0x1d2c36188fd058e) (w 0x14bc07c8c670e9e 0x21944368817080a 0x9e40b78d050d1f 0x1604424865f0cb2)) (q (w 0x8342f782870abe 0x219c431808310c2 0xc2c319865d166e 0x6341ee804907ae) (w 0x2a2c16a83e110d2 0xf741eb830b0c66 0x1452378c049031a 0x1ff43a2846b0eaa))) (q (q (w 0xabc202814b0ad6 0x1f8c432886d102e 0x2c244c0882d09f6 0x197c34a8849097e) (w 0x196414d8a8b050e 0x83431f865d0de2 0x20c43083bf0ba6 0xc2c59b863310c6)) (q (w 0x6341f083dd07ae 0x83602486610092 0x17cc2e2857f15e1 0x14562b885f10ede) (w 0x15ae0248a2112b1 0x194434a86610a9d 0x14542bf85750bce 0x153c0e385ec8a9f)))) (q (q (q (w 0x33b402480830ad6 0x2f2a0e3c18d041a 0x293c4a88d2d0afe 0x71e024818d038e) (w 0x387a2b8c5e70cb5 0x21b4419852f1486 0x8a4416890d0382 0x1964424863502de)) (q (w 0x218c43488670cca 0x16041ab866110c2 0x34b456585ed1536 0x14540e3898b0ae2) (w 0x6340418049041a 0x19541a28a40838f 0x9ac29184eb041b 0x254434480490cc2))) (q (q (w 0x1240e3826b0a46 0x197c4364571831a 0x1aec08986588cbb 0x124319826b0cc2) (w 0x1240aa894a8227 0x44a378c1c704d6 0x10a2089c26b02b2 0x112a394c0830172)) (q (w 0xaac1578729088a 0x252c273865f0226 0x12431986590de2 0x15c41d18613031a) (w 0x122089c1c704d6 0x32742a6418d8cc6 0x44a0e3c29b1092 0x123c1354113831a))))))) (q (q (q (q (q (q (w 0x33b42b544459016 0x634591454d9376 0x15c60898049088a 0x254429481410771) (w 0x1244dd83e10ae2 0x2a6c469830a8de3 0x268a394c3e10912 0x361c4fd865f041e)) (q (w 0x2d542e2830b0882 0x14542ba86611596 0x1bc40c68a9b0772 0x12404181130ae2) (w 0x15d46eb8554841f 0x1d1632f80488e5b 0x2e9c61a81ff1255 0x12433282ab1092))) (q (q (w 0xa6c29f863f0ba6 0x171c6fa86948e93 0x1d0c383874902de 0x15f42ab8bc302e2) (w 0xc343a2853d10da 0x118c2ba8d870e5a 0x634431808310c2 0x1241eb8661119a)) (q (w 0x15f60898a250882 0x21242f7855f0d1d 0x341414382d503e6 0x1242e386c70d2a) (w 0x218c04188610ae2 0x21a40898441031a 0x1a6c347472d90ce 0xa1c16a82ef1092)))) (q (q (q (w 0x17942f5816f0d2a 0x12432b855f0b02 0x1a3e433886910c2 0x6b43a4c68d0bdd) (w 0x1d66024827902de 0x5bc00c82ab032d 0x12465c8d39042e 0x20b45c784fa8ebb)) (q (w 0x1994424869b0eba 0x194c3ac86950bd2 0x174c396868f0536 0x23340c688630c7e) (w 0x15f451284410cc2 0x44c2b88729041e 0x197c37880490106 0xe8c309420f8092))) (q (q (w 0x1fc46798bc28bd3 0x199432f884910da 0x20b4465866110d2 0xee4186805d14e6) (w 0x20c4308863076a 0x1242f4818d08c6 0x9ac40581130912 0x83e107886b041e)) (q (w 0xed63d287411781 0x1b0c40b80f9058d 0x7042cc878502aa 0x1a5433282d51092) (w 0x14bc1da86010c2a 0xe4c32f886d080a 0x9ac5ec84910a52 0x21841ab84630092))))) (q (q (q (q (w 0x29bc0c688630106 0xed62b88113041e 0x193c2c080d10d29 0xf5c2e285150bda) (w 0x63408980830092 0x27ec32f868e81a3 0x2bb424888630092 0x1104041818d06fe)) (q (w 0x15c453780d10616 0x16043a48113041e 0x4ec17782f102de 0x20c08780390092) (w 0x110c0c6837f0006 0x29bc0ff80d10616 0x17a6089820f0ae2 0x17a4347c1630285))) (q (q (w 0x1244001803f021e 0xed4068849506fe 0x29bc433818d0106 0x7fc2b88113041e) (w 0xf8457740d18b16 0xed64dd880b1ba2 0x20c024858b01a2 0x346107818d0ae2)) (q (w 0x17a6600801f18b9 0x44c041826b17b2 0xb4443480d1105a 0x44c04185e88de3) (w 0xb4443480d1105a 0x309c6b68bf68bd3 0xc02289211822 0x17a41eb83b106fe)))) (q (q (q (w 0x83c0c680490de2 0xb4443480d1105a 0x20c02482d1076a 0x346107818d0ae2) (w 0x1a3a1d8c3e10c25 0x110c6c3854d0276 0x125401f80430882 0x17141ca837f0616)) (q (w 0x19845658b5514de 0x1244dd826b0afa 0x83c0c685710226 0x3e46ad40d181a2) (w 0x212420289a7072b 0xc3432e828710c2 0xfc1f083bb1386 0xb441bf880b10c6))) (q (q (w 0x20c02483090912 0xd5c0c6811308c6 0x17c21dac0d1041e 0x17b42bc80490722) (w 0x2e946cd43919016 0x3e44d3457d9132 0xc34431812f080a 0x21b44248141120e)) (q (w 0xd5c0c6811308c6 0x218432f83b5041e 0x14a404180490cca 0xe8c1d8408381a2) (w 0x20a068c3b501a2 0x15c410780d114de 0x56c29440838226 0xf8c13540d18106)))))) (q (q (q (q (q (w 0xeea089c08307ca 0x2662f88b150132 0x122418584eb01a1 0x202c0898049088a) (w 0x8344a840d184d6 0x344291868909d6 0x198c330880b04d6 0x2542068c1130092)) (q (w 0x13ea04ccd910132 0x2b2c32c82ab0536 0x26ec424816f0c7e 0x8c4117882d0132) (w 0x1a242f885ed0362 0x198433280830d16 0x174c08980490cbe 0x153434a409981a2))) (q (q (w 0x8c40b78d5f0cb2 0x26ec6fe80490be2 0x20c08980990a46 0x39c225412f81a2) (w 0x195432c854f04f6 0x1a34343816f0616 0x78c09785c70b8a 0x26429189bb1bfa)) (q (w 0x44c02486630106 0x28c408d409981a2 0x1cfc4168b491666 0x14545e1822f0bce) (w 0x290459c830d10c2 0x16ac2e385c502de 0x198429e81130cca 0x198c431809908c6)))) (q (q (q (w 0x37f4024865f10da 0x39e06880831376 0x2ce462e8cab16dd 0xc34483411b9482) (w 0x1ee46b0854700ba 0x4be3c2877f0dee 0xd5c1d080930771 0x46c184812f0b32)) (q (w 0x14bc0e082751542 0x219c0b7882d0d2a 0x8bc2af864f0ca6 0x17b4565821d0462) (w 0x21b46fe80e70be2 0x20c4dd884910d2 0x197c33186610cca 0x26406881130092))) (q (q (w 0x24e06880830bc2 0x29bc073c0750771 0x34404c8b230126 0x12404181130cc6) (w 0x1cfa049c85f0107 0x1e2c59385ab126a 0x1fa204cc52f062a 0x10b4287871b078a)) (q (w 0x36741608505095e 0x8a4375816f04ce 0x16f44168789045e 0x2e7453d81bd0382) (w 0x1cc439a8a3d141a 0x19d42a387710ed6 0x174c4dd863f0092 0x14bc049835f04d6))))) (q (q (q (q (w 0x102c126890081a3 0x7140de809a8227 0xb1c6ea85048137 0x1e0c3618735025f) (w 0x44c04d8a7b0f0a 0x18020f1c35f0cea 0x1dfc3c089ef086a 0x26c4c18a7b0802)) (q (w 0x78c07e80fb0d56 0x19d406883110632 0x24c13585d30092 0x10d4522409b8a5e) (w 0x1dfc4f784a316f2 0x71409741e38b26 0x3ec089412f81fa 0x12bc0f184a88227))) (q (q (w 0x1adc3d887230802 0x3c188812f0226 0x1ee439a85490a8e 0x1e143bf87830d86) (w 0x193c2c0809b0b26 0x17142f885ed0abe 0x2644308b390702 0x118c02486750a5e)) (q (w 0xd7c4dd863f04d6 0x124431865d0126 0x12443388690cc6 0x12463b80490cc2) (w 0x2ce46eb8b3e801f 0x15d456589270b8a 0x26ec0418049001e 0x20c58d400f84d6)))) (q (q (q (w 0x21a438988628137 0x12434c86610cc6 0xa1c42481138126 0x4be007821d077e) (w 0x219c43681e110c5 0x124675865f0cc6 0xefc049826b1376 0x28f451d8c76838b)) (q (w 0x218c1af83a90e56 0x198443483bf0126 0x21840e285ab0092 0x4bc4dd8cf708fa) (w 0x198c007826b08c6 0x193c48e41c58092 0x2f442cc41e18d2a 0x14bc1af81c10752))) (q (q (w 0x124424866110d2 0x63443186650126 0xe644368ceb10ce 0x4bc0e283f50cbe) (w 0x9ac4dd80830092 0x4be0078349077e 0x21b420284ad19d1 0x21841df84630cbe)) (q (w 0x218c1af89bb08fa 0x19844348cf70cc6 0x24c1358049001e 0x7143a2853c838b) (w 0x4bc04d81c58cc2 0x714024412f8092 0x33fc6788cd8838b 0x26ec024857519d6)))))))) (q (q (q (q (w 0x33c40b741e384d6 0x1242f58229045a 0x1522106c26b1376 0x1740b883a90e9a) (w 0x1b1c519820f842a 0x83e1078216849b 0x76c53d8b211a2d 0xd7c126820f036e)) (q (w 0x21a4331852f10c6 0x157c3278661050e 0x219c10681e10bde 0xe644368c4f03c6) (w 0x20b40e283f50cbe 0xefc4668349025e 0x26ec1358093001e 0xea2007c0830092))) (q (q (w 0x1ee439885491a7a 0x14bc53d877f0f06 0x6dc107412f86be 0x4be1af852f025e) (w 0x197c434886d10c6 0xefc02486610cc6 0x92451a41c58126 0x15746a4883305ee)) (q (w 0x21842028ce9061a 0x21241af86b1080e 0x21b4433857510c6 0x197c0e2853d10d2) (w 0x24c33286610cc6 0x118c02485ef0abe 0x71600783e7077e 0x2cfc674831510cd)))) (q (q (q (w 0x21b429e840506be 0x198c32f886110c6 0x217c33086b110d2 0xefc23180830092) (w 0x7142f5800f07ce 0x20c2fb8262838b 0x16fc35885e50cba 0x3c1f381c50092)) (q (w 0x219c3a28d3e83c3 0x1ac4331886303c2 0x16ac2df809310d2 0xf9c2318049038a) (w 0x1bd410441c5801e 0x5c40e08b1b0752 0x219c332855d1092 0x1014674830d062a))) (q (w 0x198c431835f10c2 0x24c33088690a7a 0x118c041804908f6 0x71441683f3077e) (w 0x716007886d0d32 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,63),(5,50180425800181033961131493015947657256),(7,15034163329),(9,516155),(17,38689869393186286123597850),(29,1094496220117393614),(36,2064513),(42,16443482241),(43,321265438430319699119964784956359499186314),(44,544755278406032920444406988938),(45,40047192331988312521137636160897663115),(49,1035941171711107135),(65,1695873),(73,1056846),(76,4888575732296960671438803516973135),(77,79173494628367),(78,9150620989088540393569),(80,435805674616520401644369838214),(85,829454586886590367537233018959),(88,8117414157133615882380),(89,1121528813466951794),(93,138544975421531),(104,20462996767273897520049300476042774771490009694267),(105,74961887142613322904313953),(114,76171514204273961841918163),(115,114363102478481),(122,123155503587415),(127,108202698242195238399959087),(129,76171182126839191989092411),(133,109415387251655096578826282),(134,12765664862997775466522),(135,8486466158036507517062),(137,4759620291426068586510),(141,616564870211051010642616639692),(142,138548934877277),(143,1053963823470985419),(147,2332742055024220923773504356761679),(150,9187577559523358728417),(151,3570137404017009263294285739589711),(164,85771571437601),(166,79171347030041),(178,911232676960712175905661231149),(179,222104838832168),(186,7933036814229268684846),(187,13208413748962376736809),(192,128103306305670),(193,1842038771873669164),(197,1040455771018895529),(198,1794177),(212,74962256289190918019350625),(213,74962330121229603585056975),(218,133606837706953),(225,32340684347767820887670790),(226,8929309618496926785665),(227,4908922549542187450466483064209520),(238,8929151952371149299727),(241,71335146770961850973937793),(244,4612208489316584243260),(245,128452353101016640017219596),(252,94905289007702009469853725),(256,3288653839),(262,71334888489514972053102721),(265,1013431426757615773),(281,85768014356507),(283,131953275027600),(284,1925244),(287,11585118260682304167978),(295,616567288468577138173910843565),(296,36272091640008663909163026),(300,579420925823140137023766388902),(303,596758434119136656263451410584),(304,94909975052706117683920943),(309,16107962497),(313,1035927981128999055),(319,66498742218954119836795020),(323,1532033),(325,1396179110363332663),(326,9298280537015010918515),(339,4427475311459307946008),(345,1121523315305160857),(347,136351858475160),(348,123709286916303),(350,34759827421229969580310534),(351,37783101309053563839307835),(353,1414163272303001642),(354,1414163272303001626),(355,1414163272302936090),(356,1414162721943142426),(360,1925249),(368,1040455772025577647),(369,41875732783973988660418461674149298359),(374,74054823978158554413744268),(379,136351656902713),(380,4746653366473757432139193024839814),(382,1135041812513841332),(383,8929151952371149840465),(385,34457559077345613054541842),(391,297137346941367964621597106216),(393,846782120068758970748452814854),(395,9187564043226247192749),(398,827042477460455760500823244872),(403,118211460325511),(407,4908912642396202648349303235002568),(409,1121498023584923801),(419,109412682498185),(422,131951059410991),(424,1013424278857842825),(425,9150566931049000927325),(428,27506272508047443628711954),(432,127007620407462),(434,113813011087535),(435,6774587278111916776881606179225670),(439,8302021236950171861131),(443,1914089222441615402),(446,76473192207292168823758991),(456,5030621959227740592161417774366849),(458,1013398432951787547),(462,1013430327178821832),(463,8966135550450710536373),(466,1504246261309063238),(467,12618694466434170249307),(468,1504246261309063182),(469,1504246261309030414),(470,1504245711217672206),(473,129204361674891),(492,116562259992721),(510,1085468127255666827),(511,9187491979034602627275),(518,93469629595694),(519,4169401060405654708286),(524,3099395317538511470598),(525,9799065678),(526,9150670557827942711496),(527,118208037265542),(546,131955959603329),(547,31133049957884681922330638),(551,17833685210871661313736710),(552,1540279456911474758),(553,188022394642514),(554,132506252378321),(555,188022394642502),(556,188022327492678),(566,87971266175115),(569,1837521980254421017),(571,1103483625746530456),(584,136904298930380),(585,1121520014622720153),(586,136903761952921),(587,1117015867454570701),(590,9187573055923462799541),(592,75264487681039784630943883),(596,1558296054712647754),(597,1558296054712647706),(599,1558295504352788506),(604,123709555318944),(605,123709823721632),(609,106390194929469433955590176),(612,11142617080943813640206),(614,1837537373954220104),(618,123705394077835),(619,37480131907821365445066780),(624,121510733349021),(625,1013428127618662560),(628,38689426536200734379425806),(635,23287824446),(636,12987016787981636993041),(637,4908922549542039583741427319242799),(638,316947410622438421332469669935),(639,58491143595836943550005854831098126368),(640,12987052816778052313120),(641,103372086837123639960862807),(642,12765628834750780792858),(643,1008923428546789520),(649,12987084341976316444752),(650,626472924402985975673557475504),(651,12987084341976316444704),(652,12987084341976316379168),(653,12987084341976047943712),(654,11621863147636018077725),(656,72543814259587258091184289),(679,42041886283446800654808606618464780473),(691,36573880323514957748928556),(692,819750800968704143),(693,8892267496166762283137),(694,14161100934),(695,7627077366491404415415201427030088),(699,1085494517279613073),(702,52176945458194211648724393209652174875),(705,4949432886693967323635782427803794),(708,9150666051479267508390),(710,1540294300586926150),(711,134704738697416),(712,63145347830456800377835441619514777626),(721,130305953980587),(731,13577366650333038387277),(732,123617277286611945135743031),(733,63140926257732844179407098236942032968),(740,1139547610493419733),(742,1080994218401956011),(746,75264524664632913168072911),(747,83571004678233),(752,132506252443793),(764,599235825428872510129172832431),(773,118208037273745),(785,37783396502006285545832488),(787,119857237205085),(789,1117015867252736089),(792,9150404784419448447030),(804,8892389088408227872910),(806,9150548930945954291766),(814,2072690),(831,9335106457972940046507),(839,8264843991236345987214),(841,134706416558269),(843,76473487328188397346496713),(845,70730646913613845308473515),(846,28992077886),(853,213856219643910),(854,14564311239),(855,213308745809960),(856,123709622509772),(857,3023201),(858,222652312666118),(859,224851335921670),(860,224853617901608),(861,136905573990569),(862,133056142303399),(863,4612231017210124419128),(864,2810167),(865,3547451),(866,4722803382616941117472),(867,9335151512112028033195),(868,3186971),(869,108208048306936699987705926),(870,309517351981630540618521722909),(874,3318049),(875,216057524879400),(876,218256548134952),(877,220455571390504),(878,3187043),(879,3187015),(880,1040445326933483655),(881,96218006110353),(882,37783101309053563100954672),(883,5132029055486026288220689879654604),(884,32342160285473544417697806),(886,37783101309046414865981457),(887,8597218666330316988586),(889,1121528812863414441),(890,2744623),(891,3547439),(892,968375636925513896),(893,71333560143779537324466315),(894,9187577558973267247304),(896,38689574245281106435366974),(899,3547447),(900,27717009470),(901,37783396492986988307562525),(902,576493741612089370),(903,7261672156419722481872720093634607),(904,4612122917624525439038),(905,2170443156859309931684232843091982),(906,235851083300934),(908,136355079839911),(909,218258695880776),(910,1135037413930541228),(911,3285347),(912,222656742391880),(913,224306009833544),(914,130307833077937),(915,7505387856700126030729720984199195),(919,3481935),(920,3514703),(922,3514715),(923,128658296430691),(924,9003002018100078502036),(926,316947410253454002462005059616),(928,3514711),(930,1990785),(931,3416411),(936,222108463186019),(937,94905289007684416478355482),(939,70729798237272470224715911),(941,37782916796570231252451357),(944,4612122917624927993888),(945,100949254004974105169363023),(948,13356005721448725102666),(950,4722803382616404246560),(951,1121528813870252208),(958,9298244509318241820880),(966,37480832969660159670714408),(967,106390785351392678063595552),(969,16242204843),(970,1099002567986659442),(971,3481969),(972,623996742093032377856596467912),(973,8523206506205483950226),(974,316950433269082905973854011442),(975,8892375597952793968813),(976,1532018),(981,1670885495037050906),(985,11585118278274758623261),(987,12765709902292852490266),(988,3449191),(989,309521584070549424160954171448),(990,9298280541963484094633),(993,4612231017210392854588),(994,576493741612023834),(995,309521584070576447955929595929),(997,1130582),(998,8117553798961654456474),(999,38690238436166247341850686),(1000,27918336062),(1001,28186771518),(1002,28455206974),(1003,316947410474810426097557692478),(1004,4612194984014522073136),(1006,702645114417979425),(1007,1135030266030686301),(1010,896306371543924372040243961903),(1015,74055635715979087561023695),(1016,11142315338119512449038),(1019,8855419053355559501905),(1020,16242204859),(1024,1103483076057931942),(1026,1117015863091470423),(1028,109412398870107956041179215),(1029,16644964481),(1030,38689795660246588066226193),(1031,111225640025575111036100625),(1034,8043618171438351753274),(1036,27717009467),(1037,7895909108658951888924),(1039,9298172442926029996188),(1042,1139534415280079048),(1045,1040448076048335047),(1047,9150404799263593185330),(1051,111225787599529898527817745),(1054,8486321992267675230262),(1062,8265105217604838694970),(1092,8486466127797655748697),(1096,118209782038662),(1097,9298122867041077305433),(1101,123155504037921),(1108,103372086810108647520862296),(1110,1139534415615697111),(1124,1094495120404390089),(1125,95667176218673),(1126,14832836817),(1127,113813011112078),(1128,4462655056206179551408873255616652),(1130,9150621011627119288416),(1131,1058459725644292241),(1132,3449209),(1133,129204898619563),(1134,12618117945200271351833),(1135,73450914556265487358607560),(1136,911193692718559914615343013959),(1138,4237642543515028428393852329292736487647207468),(1139,28723642430),(1141,13960339591),(1142,4722911475605067776056),(1143,1697920285397155895),(1144,576493191252230170),(1146,4722803380417380991008),(1148,3099395317540793450536),(1149,4722911482202137542712),(1150,3481959),(1151,38689869460746876463071270),(1153,9150666051479267770566),(1154,9335174029561080512725),(1156,136904768684149),(1157,18136064262251954405949466),(1158,599232499111769452597506064552),(1159,1058448728514674830),(1160,91277699689437103546294314),(1161,576494840922431538),(1162,14429905034),(1163,12322888959833724805134),(1165,100949475365900790123339790),(1167,37781108826483329283104794),(1168,96218677321870),(1170,121504357154906),(1172,1044962122311065775),(1173,8338468814851498491950),(1174,123709018415257),(1175,1085491219751624864),(1176,113811198836890),(1177,9298244509318174343337),(1179,136903694131305),(1180,3514721),(1181,1085491219751575712),(1182,3449143),(1183,316941969902793790644325793824),(1184,3416379),(1185,38690238436154151035953181),(1186,96768432914478),(1187,10537361542),(1188,1013431426891784399),(1189,1139534415280070816),(1190,1040449725382910154),(1191,1139534414675706009),(1192,139103322218696),(1193,1080963428250878096),(1194,3481903),(1195,114363102093451),(1198,120406926311558),(1199,14698111110),(1200,136349642858551),(1202,123709823778973),(1203,3449175),(1204,3383639),(1205,8486515704233438339277),(1206,4722830383871055749134),(1209,1121515066753458342),(1211,2892119),(1212,3416445),(1213,1044953869195321459),(1214,113810192179339),(1215,113812004143243),(1216,113811266068650),(1217,213310893555784),(1218,96218006110347),(1219,87971266125870),(1221,1139547611231617208),(1222,13577884572536523063344),(1224,113809252540550),(1225,623997044361407779714067169424),(1226,12550627462),(1228,12215238719),(1229,1040455770549117063),(1230,1117027414004408500),(1231,76473708761179823231574216),(1234,1139543211977187537),(1237,1013428127618302105),(1238,76473745672688418151997656),(1239,9335174030110500782264),(1240,1139547611231748312),(1241,1121523314097250473),(1242,8301989706252201984112),(1243,9187528005075795230806),(1245,16644833409),(1246,9298262511619103187123),(1247,31435871735624144177905702),(1248,284758551638698843234070356047),(1249,123709354016928),(1250,1040432681274720431),(1251,1040432130981970062),(1252,842269349062525062),(1253,8486484121853924925523),(1254,8929260079443331440723),(1255,842269348726947979),(1256,133055537406035),(1257,12550070355),(1258,103371422700298190545748056),(1259,8634085096041432768608),(1260,102816149790859),(1263,9150670557827942449320),(1264,132505715417264),(1265,12766200861180406939674),(1266,1135039063399211180),(1267,1080987070167130256),(1269,127007553347719),(1270,70730683825120790760251596),(1271,3449203),(1273,8634058125027579388042),(1274,8634058125027579117706),(1275,8671005660219421614219),(1276,8929206035155875692742),(1277,833263249520951440),(1278,35063091961364546388115530),(1279,5050894460773731803735195015110694),(1280,38690090848697359949873208),(1281,14429536390),(1282,1761418),(1283,13577312604388663763017),(1284,120407261945998),(1285,1918659564040838266886),(1286,3416435),(1287,91277847263391892178780174),(1289,8486466158039661658246),(1290,12282052742),(1291,1499274),(1293,9187564034978970435768),(1294,13651153631026661179442),(1295,316949223900415307494430392345),(1296,1139543210836074669),(1297,8633913992245169733770),(1298,132505379938511),(1299,114363102224523),(1300,13208332681418425950255),(1302,1058466322848465038),(1303,111829881547431942942285874),(1304,3481963),(1305,103915594293390),(1307,1085494518957400233),(1308,11585073225236054728730),(1310,3416427),(1312,8634058125577939419334),(1314,35063092006408789468790858),(1315,4722848401019082522671),(1316,1085497268072218825),(1317,65591937173778705698422924),(1318,10738679823),(1319,1085491220020134095),(1320,13892706350),(1321,14020088508102268911676),(1322,1925210),(1323,136351858401432),(1324,136905573990505),(1325,13577348635934797389872),(1327,13577366650333239574576),(1328,13577884617068354797616),(1330,1040449725315760270),(1331,8855473083357954695207),(1332,123709890977992),(1333,85770296074299),(1334,94018982756491),(1335,121510599155912),(1336,102261762416683),(1337,114363102478511),(1338,1499222),(1339,9597706286),(1340,1035925232752582790),(1341,13355924648408021327914),(1342,121510196502728),(1343,9298280542513307254996),(1344,88519075405915),(1345,930969599781064652067789275161),(1346,4888640139939974774716667598012592),(1347,38690238350584107506073629),(1348,9298244509318241714380),(1349,9187577559523492823249),(1350,4722911452513108901913),(1351,118761685926023),(1353,75264487744115471537578184),(1354,1950092727203282982),(1355,8486475169637500305608),(1356,118211593576519),(1357,8486466158589753508040),(1358,75264635363109005894017224),(1359,1121520017039089872),(1360,8486331036855090659496),(1361,1139547610493460696),(1362,130307229155533),(1363,13208413754460270772294),(1364,1121523315976634537),(1365,1040455771153162409),(1366,1121523315976364201),(1368,13208386729564038815782),(1369,8560329705974331457736),(1370,1040455772629491847),(1372,1121530463808970968),(1373,123709555286161),(1376,1080981022584717456),(1378,75264118786712700272099528),(1379,9187573055923462799573),(1380,1040450275608510671),(1381,1121528814205984976),(1382,127558852501670),(1383,4612194984016132833342),(1384,14631510227),(1385,123708816728209),(1386,127558852591655),(1387,127000640020519),(1388,38689020838445948128845853),(1389,76171514199766513923891408),(1390,1878060425422848074),(1391,8486331036855090684078),(1392,9187573055923462873301),(1393,1508769654561849426),(1394,12322888955985366491143),(1395,7708172398800220013494626989596701),(1396,2170475350252355925755882562535503),(1398,69521130771167260804972683),(1402,792729753094414482),(1403,11437526291494759424041),(1405,94018647244934),(1406,111225787599529900205940815),(1407,75264524642109967228846280),(1408,136903694680181),(1412,139103053611165),(1413,114852565094406983399596124),(1414,69521536658088626178605256),(1415,1085494518957547718),(1416,1085494518957662409),(1417,1121523315976626377),(1418,132506990485703),(1419,132506990485680),(1420,1504253408134668358),(1421,113259361722383),(1422,198465338834984),(1423,1040432130981437511),(1425,9335137988668561154249),(1426,1085491220020101280),(1427,103367400792108542938767439),(1428,1085491220020125856),(1429,1089990971021205705),(1430,8929264583050610270409),(1431,9298244509318174744777),(1432,1666466566462398514),(1433,8560329705972183711912),(1434,136905572950073),(1435,9335174030110903435477),(1436,136903762043084),(1437,1121523315976560841),(1438,12987070831177098764368),(1439,8560329705974532849870),(1442,9298280542513911234761),(1443,8892389116998885998797),(1444,1139547610493149365),(1445,1135044011537080521),(1446,129206576603275),(1448,1121529912375042229),(1449,1135041812513849533),(1450,1121528813870252205),(1451,9335174030111171870889),(1452,1121520016703463627),(1454,1121523863249158325),(1455,75264192600716640590938286),(1456,8892393620597372199057),(1458,9187573052624927908041),(1459,113809990828177),(1460,76171514199765411257778348),(1461,1044962122311327951),(1462,113810192154769),(1464,73148646198809848877400102),(1465,1121515068766748853),(1466,9187564045425672847533),(1467,9187564044322335940742),(1469,1139547611365736648),(1470,1540284404713799705),(1471,15089954596491553226758),(1472,1040450275608494287),(1473,13651153627726985224245),(1474,8929264587446643253417),(1476,36272091640008665385730100),(1477,127006881923177),(1480,9187564043225576104141),(1481,1058460275534569670),(1482,1085495067505270953),(1483,111611168825483),(1484,113812742340747),(1485,9298244509318241714379),(1486,12322906976431257542726),(1487,8523368657784717525126),(1488,1121530463137759433),(1489,1013430876330262673),(1491,75264524642109965081100456),(1493,13355924648406880313355),(1494,1089990971155439762),(1495,8265123242997524987979),(1496,1139530566184034442),(1497,9150666051479267909830),(1498,1121528812594897041),(1499,100067437764751),(1500,130306356682952),(1501,1121530463137489065),(1503,986402131471908998),(1504,1540294300586934359),(1505,12618090910408166268998),(1506,111225898316026437949849648),(1507,1540350927046377559),(1508,37783101309046415067316241),(1509,9335174027911947329752),(1510,134705007132872),(1511,1139547610023592096),(1513,8892375600151817486536),(1515,1121528813870399686),(1516,1121520016837714127),(1517,9187582063123053093072),(1518,1135041812513890484),(1519,9298280542513306992820),(1520,4464548963385447268384),(1521,114852675792881974466011165),(1522,977397131509285006),(1523,554653358258817627955743113248),(1524,123709890822301),(1526,4464548965584470523936),(1527,8892380097151891718286),(1528,1085463729074946190),(1529,932356186829086859),(1530,981904030141407378),(1531,8486322025257252274310),(1532,9187564045425740357849),(1533,1085496716772638891),(1534,123705595478158),(1535,123707608768654),(1536,114363102445743),(1537,1049465169229701254),(1538,13355929156954645700650),(1539,1040428282691272873),(1540,1085497266528559277),(1541,233104854622267),(1542,4612194984015730008106),(1543,9150670557827942441133),(1544,70428415436174596618125454),(1545,4464548965584940433470),(1546,38689205305889983759122461),(1547,38689869460746876731506730),(1548,8633913992245169840270),(1549,114852675792886373519163437),(1551,7933036814229268979851),(1552,8523413684433464967302),(1553,1630427866859126826),(1554,1040455773166624934),(1555,1085463729074946187),(1556,120407261847691),(1557,69823804979453883109982342),(1558,111829918476942290041921591),(1559,72543814313632103021019278),(1560,1878064824006098994),(1561,4722645732437975711782),(1562,11437499272096421175334),(1563,833266547921584281),(1564,9187577545776375971992),(1565,127008760782983),(1566,117659959230603),(1567,101167352037514),(1568,1089999768187879590),(1569,9298244509316563935374),(1570,1121528813870399654),(1571,72846267097939447437975686),(1572,1508755908451713050),(1573,1013428677307007133),(1574,10268852362),(1576,7600743172038122463310),(1577,1139547610023583904),(1579,25569525822),(1580,1049465171377447046),(1581,827014676888993628745944915982),(1582,1035947225669755014),(1583,87971467477131),(1584,4722884429816101527578),(1585,13651113095330943262770),(1586,1121528814205796553),(1588,111225898279992691517685777),(1590,113257281757265),(1591,13577731441903123890273),(1592,56826413423925238221193362),(1593,842272098110234792),(1594,103371644061172647422779471),(1595,2072634),(1596,1085463729074913426),(1597,96768433111086),(1598,1135037413930442924),(1599,9298244509318241452204),(1600,1531994),(1601,10268786822),(1602,119853948723275),(1604,11745247375),(1606,12483674175),(1607,100616522227758),(1608,8523413693231168536710),(1610,123709286916241),(1611,1094503917571063974),(1612,1925234),(1613,126458199138375),(1615,127008760971335),(1616,995415378779332754),(1617,6862977020473640075402),(1619,9335169526511208620205),(1620,58491143595840572172175143684769849376),(1622,38689795628726339617931296),(1623,1139544860908814445),(1624,2072682),(1625,4722848400468722704410),(1626,12483739711),(1627,8265123232005697019962),(1630,792726998207307791),(1631,10537279627),(1632,103916399558813),(1633,14429937819),(1634,75264635254997872939532440),(1637,235851150450758),(1638,76170628652458287555674268),(1639,6936818044912748806298),(1640,96768768458887),(1641,102815075778694),(1642,79172421165135),(1643,11812593799),(1644,1085466478122492072),(1645,132503232192687),(1646,1062978720112394410),(1647,12282355855),(1648,130304208887976),(1649,12987016787981905813536),(1650,106390084321065885076029457),(1651,132503232192657),(1653,1121528814205984944),(1655,1085491220020134100),(1656,9335174027362191507637),(1658,1139543210835968173),(1659,132505379938449),(1662,13355929156955920621615),(1663,1121523315976298665),(1664,1040455770481959054),(1665,1121524415823773900),(1666,9335151509361906786461),(1667,4243165518152533098566),(1669,1117024664621293736),(1671,4746653365566915461945481910894726),(1672,8597218685024632193230),(1673,8634085116382599127127),(1674,8929233021562488823895),(1675,96768768655499),(1676,8929061902373466046630),(1677,626471413208890032881357258924),(1678,1085491218744606873),(1679,128104850071694),(1680,576949579437753854169768378502),(1681,8634058125027780444298),(1682,138546586230899),(1683,75264524637605818181296335),(1684,8560298174177856389209),(1685,1008925627905581208),(1686,1121528814205788361),(1688,9187568539678377894089),(1689,128106460790951),(1690,76473708761179823500034248),(1691,9298262516566905512115),(1693,130305752514731),(1696,2072666),(1698,67704568661266704762454048),(1699,8855401009271242760281),(1701,100617126535334),(1702,85768416796697),(1703,1630414672786972714),(1704,4746653365566915461932287771361414),(1706,12282118282),(1707,1085495067438088337),(1708,828762948495360138),(1710,11437260581316103290899),(1712,747786514375139103323181146126),(1713,109412398870107956040917039),(1714,114363102257287),(1715,66497856869815823421874316),(1716,114852565094406981922807837),(1717,8671005660219421343883),(1718,9335174025159879524520),(1719,132502896590993),(1720,9003105606939157668018),(1721,1824026575072108616),(1722,113812004118673),(1723,1914089222441812010),(1724,91279803032621260193792047),(1725,932341891634380939),(1726,8523413693231168536719),(1727,614091105900292572028834799814),(1729,986402681496125579),(1731,1121530463808970936),(1732,127008760971369),(1733,623997044324487282614945054891),(1734,123153691680859),(1735,15975398314228970872870),(1737,1013428674152865937),(1739,9187573055923462873297),(1742,921139219441970303187357696050),(1743,8486484144393913065499),(1744,1121528813467697312),(1745,8301994203254759858316),(1748,14314948153214964662301),(1750,1121528813869506649),(1751,891425031574052344718489354278),(1754,123709554401361),(1757,1121528813869989997),(1758,9187564039926302974112),(1759,1121520016233693344),(1760,1121520016233332893),(1762,9335174032310597722319),(1763,1085497268072161446),(1764,1139534415280013472),(1765,86321461862534),(1766,34760565381073157921366066),(1767,1040432681274704047),(1769,8633913992795529773222),(1771,16980459747),(1772,626472924366146514227314466984),(1773,936862535235256395),(1775,103916131229862),(1776,8929061902373466005673),(1777,1121520017038999712),(1778,9187564039927443488925),(1779,9298140851200600817696),(1780,9298276025712023183453),(1783,96768164479022),(1785,932341341543014539),(1786,1121528813870096557),(1787,932341341542989959),(1789,75264635291046463315312792),(1791,788225053955334286),(1792,842269349196734606),(1793,70126220951324129169359015),(1794,12618550336945597931607),(1795,74961702814824861019668632),(1797,91281500088015305449005094),(1798,100953940049995807045902416),(1799,9298140877039728304144),(1800,8265136755452319170704),(1802,8043708259925653831707),(1803,5132066197011603266104679483474121),(1804,1121528813870317752),(1805,623976789503702350425024282656),(1806,1139547609419653304),(1807,111829881506892948957519927),(1808,1824007880823758854),(1810,98967926169768),(1811,108203104088588605979025455),(1812,66497856833785376934101131),(1814,465519862336850895076083253388),(1815,616568194535689516738900566168),(1816,515043206896254624415253381260),(1819,8634085150470546735193),(1820,7896044216647773003834),(1821,8117553800061904306330),(1822,8892344074405005230233),(1823,1085491220019675289),(1825,1139534415481405600),(1826,842273747645841542),(1827,74962256293718160435437736),(1828,75264524642109967430238414),(1829,584378731421040985658298343599),(1831,9150566911255912357917),(1832,91277847339953085911261201),(1835,120407261823110),(1836,914327493124669579),(1837,1085468127255675049),(1838,126458200178759),(1839,623997044324487282064853745838),(1840,11437733490063571353655),(1841,123709823844505),(1843,616566985868164852638689968280),(1844,626472924513770026206316077244),(1846,69520134529876093897367686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2523580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197c0e28455001d 0xe5463b41c58092 0x1cec3a384af03c3 0x24c1af81c51386) (w 0x1d14436840510d2 0x198c431847b10c2 0x2f0400780490cc2 0x198c431874510da)) (q (w 0x118c024847b10c2 0x17841c8420f801e 0x9360e2800f03fe 0x377c34a827d1001) (w 0x11742ae4263831e 0x9d6124890b02e2 0x192a160c7070515 0xb5434a861511de))) (q (q (w 0x124437883304ea 0x126c17b884908c6 0x17b41078a490abe 0x5bc1318159038a) (w 0x6c4126882d0452 0x12433285f10bda 0x93600781c50a52 0xc2c358834f167d)) (q (w 0x14a41ca824c84c7 0x20c13184eb0b8a 0x21240e2820f001e 0x12433188630cca) (w 0x219c04c8860849b 0x218c1268d3508fe 0x198433188690a7a 0x83c0e284630092)))) (q (q (q (w 0x20c42f800f10da 0x9360078491041f 0x1b0c6ef8a39107d 0x26fc3a180f902e2) (w 0x101459388551046 0x218c18a82d50132 0x20c42f804905de 0x1a54510886702de)) (q (w 0x17b42af81b10c9e 0x392427585c50be2 0x198c430853d049a 0x83c24086650cc2) (w 0x118c041804910da 0x2c6a04cc1c5001e 0x197c04c41c58bc2 0x78402440998092))) (q (q (w 0xea2107c00f03c3 0x83c29483bf149a 0x202c244830b09d6 0x1240078099088a) (w 0x1cbc3a384af01e2 0x118c229873f0e76 0xd7c3a2886d080a 0x3c405848110c2)) (q (w 0x3254294400f8132 0x3c6a0409982b6 0x1240498cb10092 0x13bc0b08526801f) (w 0x139c01d8e16841f 0x3c041804912a2 0xd7c658424d84d6 0x20c34c8e0a84c7))))) (q (q (q (q (w 0x4fc023800884eb 0xfec54780d70282 0x1d1c16484af036e 0x2e74399872b0d86) (w 0x924330886906be 0x218c024884901f2 0x21b40aa8817077e 0xc2c1cd89f9061a)) (q (w 0x56c560818d1656 0x9ac29180830a4e 0x12432f8665001e 0x634126413f9066) (w 0x37c09f424d9016 0x36c196413f849a 0x1984620424d8682 0x1bd41d442ef8092))) (q (q (w 0x20b44658b1b04ea 0xd7c1778171031e 0x20c024866110d2 0x2b8a13ac7e30796) (w 0xbbe20287630a5e 0x1d8c17789370155 0x3c43382d110d2 0x21ac3f183cb1016)) (q (w 0x4fc430886d080a 0x9d2177c18d10c6 0x3c0418523049a 0x634431886b04d6) (w 0x2c6c494882c849b 0x12fc4a886e90af6 0x1984434853d049a 0x9ac40580830092)))) (q (q (q (w 0x101443587e30796 0x634431886110da 0x25442bd8aa2849b 0x9ac405800f0092) (w 0x3e43d58c2c84eb 0x101430a86651092 0x3c2938155102e 0x1984434835f04d6)) (q (w 0x124436883304ea 0x1a521c0c18d10c6 0x149c0ac83811872 0x124177824d04ea) (w 0x2184135880b001e 0x1a1c32a413f827e 0x148c1fb857b049b 0x2a9440580830092))) (q (q (w 0x2e8213ac00f04d6 0x12413a89510d22 0x9d6135880b001e 0x148a177c6870091) (w 0xbbc32a834b0d16 0x2a9413a89050616 0x202c0078049027e 0x4fe024865f04d6)) (q (w 0x9d60ad8abb1b91 0x124007826b027e 0x124330811e827f 0x47e09f8083031a) (w 0xe3c0c6866106f1 0x47c2918083027e 0x47e024800f04d6 0x149a09fc69104bd)))))) (q (q (q (q (q (w 0x195212fc4ef02aa 0xbbe55c826b9a22 0x2a5c2ba81e316bd 0x1a1c3448b1519de) (w 0x20c02482ef0c66 0x14120f1c00f08c2 0x1cbc39a8b9d1b6a 0xbdc14587030e0a)) (q (w 0x26ec419884910d2 0x33c18680df03c6 0x1984430853d08c2 0x47c00780490cca) (w 0xe0620285f707f6 0x21221c8c93b1b91 0x7841c84287850e 0x47c00780491376))) (q (q (w 0x33bc328813e83c3 0x18d400789af08aa 0x26bc66280490c66 0xbba09fc00f0092) (w 0x156007808300aa 0x124330853d03c5 0xe040f0886101be 0xfec08f85f7080a)) (q (w 0x78e32e804883c3 0x350402441e183c2 0x3c55141e183c2 0x26a1c0c0491376) (w 0x21a4319871319ee 0x199433086551092 0xefc10e820d105a 0x1a641c085ed0bde)))) (q (q (q (w 0x26ec08f800f0092 0x10821c0c18d10c6 0x37c27d432f865e 0x4bc3b1882d10c2) (w 0xa6c2b583bf0bd6 0xc243198a1b0d2a 0x212443480ab065e 0x3c04186650cc2)) (q (w 0x218c31f81e10ba6 0x16042bf855f031a 0x47c1c0857510ce 0x1244dd865f10da) (w 0x10e432f832e825f 0xe042bf8575025e 0x47c00780830092 0x3882097c18d1376))) (q (q (w 0x1ebc2a384af0632 0x1e0c31487b90e6a 0x14bc2c98a450efe 0x1994424874510da) (w 0x5bc433842b04ce 0x15fc2c085750616 0x47c02486750abe 0x21a41af89bb0c7e)) (q (w 0x14bc4848a4484cf 0x3c4d8886d06be 0x10821c0c0491376 0x2cdc2aa830b0646) (w 0x26c429e838110ce 0x17142df886904ce 0x12409785ab0b8e 0x26ec0f0811f001e))))) (q (q (q (q (w 0x2ae2097c18d10c6 0x1c4c14342678d0e 0x8741df886310d2 0x5bc114882d0136) (w 0x18d42ba865b035a 0x33dc34c8ceb1572 0x2cdc0c682671596 0x47c00780491376)) (q (w 0x1daa133c0490cc2 0xe242a380d115ba 0x21843b1831515d2 0x21242af8d110156) (w 0x12433285ed0be2 0xd7c0f0800f0106 0xb44434852f10c6 0x4bc0f1826710ce))) (q (q (w 0x2182068c11f031a 0x157c68880ab0ec6 0x2ae433800f0106 0x20b45da809b0225) (w 0x874106816f0c66 0x2ac2f78cf10caa 0x3c02486651092 0x3441df89bb023e)) (q (w 0xb44434886303c2 0x63409781e304ce 0x19940e3865a8137 0x26ec31f800f0092) (w 0x3c04d85810de6 0x17dc13382d10ba6 0x26e08f89bb03c6 0x218430a8a59024d)))) (q (q (q (w 0x26c25f805513fa 0xb44434835f0a5e 0x219c43181e1001e 0x26ec09781e304ce) (w 0x218202ac11f031a 0x1ee42a3831505de 0x164c2af86150efe 0xd7c2978381148a)) (q (w 0x1542d585bf10d2 0x4bc0f1826710ce 0x1244dd818d10c6 0x78408f800f0106) (w 0x15fc2f2882480ab 0x26c5e58cee8137 0x154024800f023e 0x47c02a809b0b92))) (q (q (w 0x33ba04dc049001e 0x47c02a86890b92 0x3c32a8049001e 0x304214844a8157) (w 0x32f43f340c181be 0x1dc43988763122e 0x34629783150a8e 0x32f41af8c4918b5)) (q (w 0x1fac429889701f2 0x111a068c0d11042 0x22bc3f68315197a 0x30406c886101a2) (w 0x9e409f82f30d8e 0xefc2f586650cc6 0x33bc330869502b2 0x9d44a883910a46))))))) (q (q (q (q (q (q (w 0x157c2fb825f0cb2 0x2ac4d685750afe 0x78402a80b30136 0x26e024800f023e) (w 0x27e42af812710c1 0x292458a85ed10ce 0x139c34589510a3e 0x3c1c881e1097e)) (q (w 0x198c431866110d2 0x47c024865f10da 0xbdc14740ab80aa 0x20b2059c6991066) (w 0x5c405985f9038a 0x218418a88670aba 0x197c29e81590106 0xc341d4874f0e0e))) (q (q (w 0x2ac29183bf173a 0xd7c257874b0e5e 0x218c3328849072a 0x3c08f83910cc6) (w 0x198443481e100aa 0xa2a041c09b0092 0x20c06f883305ee 0xd7c257874f0e0e)) (q (w 0x21a4431886d072a 0x1984331865f1092 0x26c1c881590cca 0x3c02481e100aa) (w 0x2d5c29e400f823e 0x1262c089b11552 0x171c68286331769 0x20e4fc886080ab)))) (q (q (q (w 0x5ba007c00f0125 0x18d442f8a2516aa 0x24e55c8b370092 0x5ba04dc24d0bd9) (w 0x2ae04d85810b8e 0x2ce04d858102dd 0xc2c31986f90cb1 0xee4576836d01be)) (q (w 0x16042bf800900f6 0x3642a740c18136 0x197c33286631a32 0x20c2068c5f114f2) (w 0x44e6b0885312da 0xeec08fc0d718b1 0x1f544aa811300ba 0x3040688999105a))) (q (q (w 0x2884330809b0452 0x2ac2f8821d0166 0x210a060c665001e 0x152c2a3817b0a5e) (w 0x3462a5817b107e 0x1741dd830d10ce 0x1f543dc89550226 0x266441686650fa6)) (q (w 0x87404d855f001e 0x197c2f886610452 0x2b7a093c0ab0166 0x8a451086630a9e) (w 0x992097c5f1064e 0x14093812f0cca 0x2ac059865f0182 0x101425540ab8136))))) (q (q (q (q (w 0x145439c8a408167 0x179c13d86630d16 0x16fc2bf85c50616 0x26c05586350cb2) (w 0xc343dc80d08183 0x1d41dd87d310ce 0x198412c8235105a 0xc9c0cb80c10be2)) (q (w 0x16042af800f0a9e 0x198c1558cb502da 0x2ac31a865904f2 0x26e32f86650136) (w 0x26a055c07b1b05 0x3c40c409b8126 0x3463b688648183 0x289458486331cd1))) (q (q (w 0x3c3b6412787ba 0x30f209fc3bf025f 0xc087814301d6 0x240c6c07b019e) (w 0x9e415a80c70196 0x15c0c682b4838b 0x1f74432405782da 0x34402b816f0562)) (q (w 0x7147348127097e 0x195432c86bb0bd6 0x3c0ff8dc51516 0xf5c1f083e5077e) (w 0x15e3328cb50cc2 0x34cc068c00313e9 0x19542f582191806 0x15c41680851b8a)))) (q (q (q (w 0x284a02bc6630cc2 0x50a093c37f1122 0x341406f8163021e 0x1bcc06d812702de) (w 0x49e32c82af0556 0x49c03d80811429 0xf5c1ee83e107ca 0x15c54586630cc2)) (q (w 0x15e049809b1b8a 0x24e30189ef0fa5 0x1e4204dc05710bd 0x1552093c5e30e12) (w 0x1f420c6cab30682 0x71e3a381c5801e 0x244a0f0c00f11cd 0x7346ff41e3801e))) (q (q (w 0x83662b8680839b 0x712126c74103c1 0x30c43e842598002 0xa1e39787d484cf) (w 0x9fa168c3770fa9 0x2fa471f42ef9582 0x131428b43239a3a 0x25604a8a4a864f)) (q (w 0x1b121bbc5790be5 0x9e45ae4381801e 0xe8600d832c872b 0xec632a84770cb5) (w 0x8321daca310fa9 0x852106c5ad0d42 0x262a139c21704e6 0x5644a743c5892a)))))) (q (q (q (q (q (w 0xf9e007896c87bb 0xee41dd83691055 0xf4c28c440787b2 0x10b61e3851a8843) (w 0x12ba222c00f0e11 0x111e1af8a7b0bfe 0xe82225c1911bed 0xddc10c85590682)) (q (w 0x8621bbc579030e 0xe8604289f30e32 0x38620afc15f0645 0xeea191cd8717ba) (w 0xd7c168447780ea 0x126e007869c85a3 0x149a255c9d113c5 0x119c39144ad94d2))) (q (q (w 0xa1c3b144af88ca 0x146c4bb8bc089f7 0x13443b6450f88d6 0x3c47a451f8d46) (w 0x153e30b89428a9b 0xc542accccb11cd 0x15c600787d28ad7 0x29ba2dfc3ed14d1)) (q (w 0x17961dc83bb0686 0x17a654f84811619 0x25c00880ef0049 0xd542ad83bb034e) (w 0x15ec190852b0cb6 0x30ec4e34011891e 0x86c036823a804b 0x43e1406d9a2e)))) (q (q (q (w 0x3be23186ca812f 0x14bc3e9856b0f72 0x283412c4321862a 0xed61da859886ab) (w 0x39622cccd0710c5 0x307c5b58a650bd6 0x1a722fcc07901be 0x3c1da45ff952a)) (q (w 0x18a60078a468c27 0x192e0b485c713bd 0x239a344c24911e1 0x8b460346918d42) (w 0x34840e8869a8d33 0x285c00180df13ee 0x2fba34dc16d010a 0x2140018a271806))) (q (q (w 0x17ac08f8c008d77 0x21460180090432 0x17ac668411f8d76 0x47e042811f1aca) (w 0x86c6088d331801 0x2142ba869b023e 0x143c42c411f82d6 0x143e42788510ff6)) (q (w 0x30ca34dc6631761 0x17042ea46bb801e 0x1b1e4bb84528bab 0x243a365c1550975) (w 0x1ba60e98217034a 0x94c72d8cd90429 0x24e2978092842b 0x21ca375c3c70fb1))))) (q (q (q (q (w 0x21fc43d8879145e 0x3c2b546f190ea 0x1bd64eb88a28de7 0x196237ccd371bf5) (w 0xbf617e8425086e 0x3912381c46b0fb5 0x5846f1471381b6 0x163238ccbe915a6)) (q (w 0x2f64482458d862a 0x2f1c43047298572 0xeea396c86d0e57 0x74410a473387c2) (w 0x22746318898842b 0x34dc17689bc8e73 0x1be4221813a85db 0x13c71681550932))) (q (q (w 0x33406f825b05d2 0x5bc2bf8713022a 0xa4c12e8bdf0b02 0xf941bc46f984a6) (w 0x58c0238ce7014a 0x1f74362473b8282 0x43e989671152 0x19c43ef873b08da)) (q (w 0x37c08a80cd04a6 0x122439dc25d001e 0xc06681810612 0x5bc38981cf0cde) (w 0xa4c1298bdf0b02 0x1cfe37c846304ba 0x21842b589cd08a5 0x1f4c4b389ef0de2)))) (q (q (q (w 0x12641b782e30002 0xb8e231800f0616 0x1cfc019804b0d1d 0x8f437c82e30912) (w 0x96c17e8115019a 0x37c0018c590afe 0x16040b787130cde 0xa4c129832317be)) (q (w 0xcc0a1425b84ba 0xbf64e6860485c7 0x21846898d150642 0x3c3e989ef0de2) (w 0x60411e873b0002 0xc243388615019a 0x19bc12d8659137a 0x16040b782e3039e))) (q (q (w 0xc8c62c8b99022a 0xa4c12e8bdf0006 0x58c38980df04a6 0x13c17642e3819a) (w 0x19c41bc404f85d2 0x12c052804707ca 0x60408a8ce700d6 0x5bc0e78003019a)) (q (w 0x10140ee418184a6 0xc5439c891708b2 0x77417e88b283bb 0x223c631888a83bb) (w 0x1cc437881dd136e 0x1f4c473896713de 0x20b41df80010ce2 0x6041718523149e)))))))) (q (q (q (q (q (q (q (w 0x34dc4de8309009e 0x19bc12d86590c2a 0xc8c2c0816f001e 0x94c12e823d17be) (w 0xa5c14982150ba6 0x1994389811501be 0x60603d89ce809f 0x43e989670e59)) (q (w 0x77612e80df001e 0x856007800111cd 0x2b3c3e7850b10c9 0x219212dc00f0002) (w 0x38dc12d86651126 0x351c453425b8abe 0x2c04231865b04b6 0x1ec1dd425b88c6))) (q (q (w 0xd342af8c5914c2 0x1e4412d84d50cb6 0xa4c00780010e12 0x1c4c08a80cd0006) (w 0x77423180df009e 0xa5c3898181105a 0x1d044e98458809f 0xc3406f8861042a)) (q (w 0x13c12e853d0aba 0x332c10a404f852e 0x3c031856a83bb 0x21d46e6887a80c7) (w 0x18e433886d00c6 0x96e30284050e71 0x1f42171cc7510e9 0x185412d8a0d0002)))) (q (q (q (w 0xbb612e823d001e 0xbb432c846300c5 0x974149804f10ce 0x324412e886d047a) (w 0x37c027853d0006 0x218412e82970e26 0x13e338866f01be 0x2eb432c843b084d)) (q (w 0x9762448e1c80c7 0x282149c51910c9 0x21a2050c0030096 0x3c2ee88710b5a) (w 0x361c24682b485db 0x5b45da862d158e 0x365c5aa42fd82d2 0xc8e1e583aa8643))) (q (q (w 0xde6155862f1b0d 0x9543178d7116a1 0xc61d8ca2884f 0x12622b5c18f1922) (w 0x1dbc22089e108aa 0x177224ccd871c32 0x115a302c3370676 0x2d4498468f88d6)) (q (w 0x27dc0ea89c68de3 0x1be604280df142e 0x43a389c4910cb5 0x117462e410f8006) (w 0x5bc0c28dd28e73 0xef41c783ba8e77 0x14a45918950871f 0x1cfe1f0894b1c86))))) (q (q (q (q (w 0x21844368a2f10c5 0x21b23a2c86910ce 0x3c43488670126 0x1d1e23485168127) (w 0x17ca3a4c04f0531 0xab43a445f38b02 0x2ce402b41898312 0xc245a340578746)) (q (w 0x461ed80108e9b 0x309a3a7c4ef12c9 0xc0448847598396 0x108635484208ebb) (w 0x10b2193c6a3064d 0x1a9c069442d8d52 0x1a9e26586cc81a7 0x2a0a2e4c4890b91))) (q (q (w 0x19943de46cd8d3e 0x153e34f854e8ed7 0x2a6a050c1690141 0x45b8469f95da) (w 0x276007809c8ee3 0x1f3a3b9c0851aa1 0x1a8c54346a18d42 0x1dee0a98d928d47)) (q (w 0x24a1bbc22d06ed 0x3c41740938002 0x39e1f180e68eff 0x34a39cc01f0e71) (w 0x1a9450040d38c7e 0x1dc600787708d4b 0x93a180c30109d1 0xaac6ec424f82da)))) (q (q (q (w 0x1aa63548cac89d3 0x31f23bfc0010efd 0xbf6675876f05fa 0x1e064678bb90771) (w 0x306a306c60d08c1 0x16b43ad478385ba 0x224c28f881a8f0b 0xa1c48d478b91ea)) (q (w 0x283412d89cc8f47 0x1314401425b84ce 0x146c28c846b1126 0x742ae444d889a) (w 0x694499432b8656 0xa9447d41938326 0x21d426288828f4f 0x1ebe05d88628f57))) (q (q (w 0x35420d8c5f0011 0xc342a547b18746 0x5ec02e85db076e 0x176e1df83010eba) (w 0x29c052815d068d 0xd1e1f08a2682bb 0x12f425f89490525 0x1d544b3845907f6)) (q (w 0x400787090fa6 0x1f345f94293877e 0x37406b800906e6 0x218c3fe846b10c2) (w 0x205c25f8a8102a2 0x3c47a851f0eda 0x386228fc1450002 0x11a43fe886f01d6)))))) (q (q (q (q (q (w 0x147a3b6c46308d6 0x288a28fc82d077e 0x19b400e87bd8ce2 0x288a3e4c0850f7f) (w 0x1f3600e801f145a 0x1ef633680850f79 0x19a443682490bfd 0x21244198001001e)) (q (w 0x3543de81710ce2 0x21c22ffc7c90012 0x45c2ff47bd8fb2 0x104414988608f93) (w 0x21944a482b9097a 0xc3433188710a3e 0x17fc1b980ab17e6 0xa4e0ff81450f92))) (q (q (w 0x4644af81170f99 0xa4e04282930286 0x2400e85a70435 0x21437883651732) (w 0x92448f88708a3f 0x205c0b8886d0cc2 0x4141d988490cce 0x147c00f8009132a)) (q (w 0x3c437886f91066 0x116228fc0850286 0x218420282910d82 0x34cc35e819716d6) (w 0x248418681710042 0x404283bd0436 0x21b4419824910c6 0x199e00786888bff)))) (q (q (q (w 0x2fe40088bcd0a45 0x15d41f0874d025a 0x1af606d87b08d13 0x1f8c0a58817028a) (w 0x3b4498414b90ca 0x10fc4668bd281db 0x5260a488648e9b 0x2a4a3e4cc6d10d5)) (q (w 0x8b42f947cd887e 0xe941c283668be7 0x1b60ea806c86cf 0x145c28d83c30999) (w 0x89c115816e870b 0x37041f787188f9f 0x1f4e0c8821a87df 0x13bc10784bb0b1d))) (q (q (w 0x12ee1268bc0841f 0x1a521cecd270739 0x1a2c3be47db97b6 0x924385477d8bda) (w 0xd2c2f585848e17 0x8ec38c82f28fbb 0x194434a82790cca 0x325411d42f38362)) (q (w 0xbcc12e85230362 0x9762bd857512a2 0x3c3ea87971319 0xbce65a83b10abe) (w 0x5a43ee80df0ad5 0x1f543978e0c8ad7 0x2b14328c8610002 0xbcc2b58929065e))))) (q (q (q (q (w 0x87400782371cc6 0x14f4331866502d2 0xc14293809f077e 0x197c34a83090c76) (w 0x198429183d502da 0x342a179c1f303ee 0x15ae0b4834b16f6 0xebc2ffc5ff1091)) (q (w 0x7b40b489031666 0x198429e86630cca 0xbcc2b585c9060e 0x27c560865f0d2a) (w 0x7cc0fb85230a4e 0x2fdc001869a8e33 0x198c32f80850bfe 0x2b04179866503da))) (q (q (w 0x1c642918527013e 0x148c293809f046e 0x1c4c0ac82b48bff 0x5a40b685ff0c76) (w 0xbcc2b585270cbe 0x7cc0fb86950a46 0xae459586508bff 0x194600783bf0616)) (q (w 0x21ac4338bc510dd 0x1f543cb8719801e 0x24a432885c90002 0x15ac2ff800f046e) (w 0x198c34a821d05e6 0xefc32f86610a7a 0x7dc2918527013e 0x2c6c08941f783e6)))) (q (q (q (w 0x1bdc0ac82bb121a 0x32340b4816d0d3a 0x2cca089c82d001e 0x17240898ab301be) (w 0x17ac11483ed07c2 0x5a410e81f719de 0x197c330853d0cca 0x44e2918527013e)) (q (w 0x340a0fbc00f0e01 0x8de08984eb09ce 0x8c3328a411c29 0x13bc25f800f0002) (w 0xaee08984dd09d6 0x874634815b0fd5 0x1e5c29588b1001e 0xd7c4e084a90e96))) (q (q (w 0x15fc3ee855f0576 0x12fc11b8951068a 0xaee202811302d2 0x4c179c66510a9) (w 0xbce07c82f287db 0xbcc011c00f0045 0x13bc15d882307da 0x21d215dc113097e)) (q (w 0x23f42a383151482 0x13ac2af800f0faa 0x5a44a883450fba 0x226411b88970a5e) (w 0xbce08984dd0576 0xbcc0098665109d 0xaee08984dd0576 0x197c009866510b1))))))) (q (q (q (q (q (q (w 0xfb600787d485e7 0x1cbc3b18abb05fd 0x227446083a307da 0x21fa17fc11309ba) (w 0x254427582ff1482 0x22cc45d811309ba 0x1f7415d82f30cbe 0x8dc4a883450afe)) (q (w 0xd14041811302d2 0x137432f84e712a2 0x3c56c40838226 0x2a8c3308082846f) (w 0x1cbc1d640838226 0xd7c1d441138faa 0x3c27b84aa8577 0xbfe0e087c485e7))) (q (q (w 0xd7c3ea8a310b25 0x12ae007886310d2 0x20da27bc7930ab9 0x15ae43587e3069a) (w 0xc022e4c5f71689 0x164a0dfc1bf00ce 0x15221c1c3830716 0x1dba0d1c1a30336)) (q (w 0x17521c5cceb0732 0x353443245d58612 0x20f441f45ff8ffa 0x1d2e23488f48ca3) (w 0x86c5fb802101a1 0x7043ae4021810a 0x1d76000849a81a3 0x2bea3b1cbe912c9)))) (q (q (q (w 0x1b8c6b780cb018e 0xa1e00782868fbb 0x40078c9b0225 0x44e431886906be) (w 0x29ec01783190831 0xe0c19b840b0802 0x1c042978505075a 0x28c4397835f0576)) (q (w 0x100647387350faa 0x311467581a5174d 0x1d9c0c1828e8817 0x1f5447e85490a6a) (w 0xd3229ac69d0e0e 0x5222a4c3e307c2 0x389a3f5c1451412 0xdd45f947ed8ac2))) (q (q (w 0x202e5cf83251003 0x304a40cc001025d 0x3c3a5481b898a 0x1ff423c8be08e97) (w 0x20864378001019e 0x2194411c3bf1031 0x19a432f87ae9057 0x1ebe00b8a088cbf)) (q (w 0x20be435834d14bd 0x1fe212dc25b0fa1 0x146aa47f98cd6 0x1d0422948378006) (w 0x210e5128d7e907b 0x21943f184f910d5 0x1d5e001875689f3 0x1f6001807d1cd9))))) (q (q (q (q (w 0xdb40268a27008d 0x254a023c06f12ae 0x6cc2c4406f82d6 0x19415d41b38aae) (w 0xd043068b1090af 0xc2c5b28a890616 0x2ce45638ab91362 0x30aa1a0c5750716)) (q (w 0xc2a1c5cc25003a 0x2e5432d460d871e 0xc9430645818b02 0x13dc00f8c908c1b) (w 0x1ab41d844f78f26 0x11ac49f47938aaa 0x21ce0ad86e290b3 0x1bbe0f78df50ddd))) (q (q (w 0x16fe59485bf09c5 0x83c6d180531a35 0x13bc2948ad3192a 0x34745348e3e80a7) (w 0x136c6de8a68841f 0x1d2413244db9b42 0x19640ca80b704ee 0x1c8a05bce191542)) (q (w 0x1b1447a84c10786 0x239c49c84c308e6 0x9de082898484cb 0xa3a1e1c20b18fd) (w 0x11bc22b44c1854a 0x17962f2852a8987 0x632362c00f0f89 0x27d23e2cb550aea)))) (q (q (q (w 0x348a43dc3bd008a 0x21f61988a13008a 0x2e4a43fc5751b15 0x1c9412e488387aa) (w 0xdf424083bb0106 0x14f41928b6b0356 0xdf604f806e84bb 0x267a143c2871739)) (q (w 0x32244e34885860a 0x23b2445c8db01aa 0x223e000888d801e 0x1ff2445c88b1059) (w 0x1eec4314893819a 0x63c06c8c908f77 0x14f461d8085105a 0x30ec004882d1116))) (q (q (w 0x2266445853d007a 0xb840c786ad12e5 0x15642318972913b 0x3c44e8c2510c2) (w 0x14f4170830d0002 0x2276416818f1116 0xee4454c0df1921 0x22742c485eb1163)) (q (w 0x288c7128003008a 0x63c5c288990432 0x20b4445853d1252 0x1eec4384899859e) (w 0x1ff4332867108de 0xaac154886110de 0xa6c0e88c73122a 0x240648a568f77)))))) (q (q (q (q (q (w 0xf445840c983b6 0x32468b80450bd6 0x2aac3dd89290366 0xc3444c89c5003e) (w 0x21b4445853d05c2 0x352a064c82d031e 0x2aac0c782ab1c4a 0x222c29e8899138a)) (q (w 0x271a064c0c9105a 0x285441680c900f2 0x324445853d004a 0x2c7c22b4025905a) (w 0x373c12a8cda8193 0x337c41641b3938a 0x6b430889c48f77 0x7b4012823b0316))) (q (q (w 0x63c3dd8219138e 0xc346a2418b905a 0xd941a38145077e 0x2184237898514e6) (w 0x1043fe800f14ca 0x32141da4611808a 0x37c648852d0cd2 0x3c001861110be)) (q (w 0x222c0db88690002 0x6cc154837910de 0x7b40c5822d02de 0x63c3dd8219138e) (w 0x288a0c5c82d004a 0x63c3dd818b0cd6 0x62e012888b105a 0x3220d9c1ad186d)))) (q (q (q (w 0x11bc47388ed0e82 0x1ff443780df10c2 0x271414d81b30556 0x89c115816f04aa) (w 0x944168001001e 0x63c6a540c98316 0x772064c82d0192 0x1f243ad418b88de)) (q (w 0x32fc26a881710ca 0x16b442f86ed0fc6 0x37d417a41b390d6 0x1db408e851683bb) (w 0x13540a288650366 0x1d4c43180f11cae 0x2c6c65f881715ce 0xc0e0820900ba))) (q (q (w 0x438487c10eaa 0x6ce4388171001e 0x12fc540852710c9 0x21c41af87010e22) (w 0x19c433289d310c6 0x217c2318001001e 0x7b4338872c83db 0x8543a0886910c2)) (q (w 0xbcc65f823283db 0x8243318b1b10c6 0xc64881710366 0x1cd4430853d10da) (w 0x1a7436186f7042a 0x21a40e08001001e 0x89e1a687f08367 0x3240f681b31091))))) (q (q (q (q (w 0x91420186068367 0x1e1c3c486ab0e36 0x6842ec85bd0f1a 0xcec016800d03ce) (w 0x1bdc55882091866 0x28343ea88fd0d3a 0x14bc1da83870fa2 0x7b6334886c801b)) (q (w 0x832115c2df0f85 0x232453442458c2e 0xaa6297880884ab 0xe5c4c9869707ed) (w 0x71e0e385048677 0x1f0c63084a304cd 0x355a1cbc6170492 0x325c43643b5845e))) (q (q (w 0xc2c18f847687ef 0x1374373431f87b2 0x200c237889e87b3 0x100e22b8459080a) (w 0x13761c888ad1651 0x34741c889511c79 0x184620288608b7b 0xee2334c30d1bb5)) (q (w 0xd14421466b87c2 0xb0a1a2c587060e 0x380c2ab444f889e 0xb5c12182c48b0f) (w 0x1a76383849a8d2f 0x17ac68546e78522 0x21aa376c5550776 0x9164388869048a)))) (q (q (q (w 0x5ba1ecc4eb07b1 0x212224ecb55093a 0x3c09347018206 0xd661ac83a8824f) (w 0xea6330853d1665 0x21b2317c62f10d9 0x17dc31c45378a6e 0x18ee2fb863a8c73)) (q (w 0x14f231ec5f70c79 0x183c436453d8bee 0x1826304886c8c1f 0x145a28dc00f0a35) (w 0x3c3224517801e 0x191e00786468c8b 0x21b2209c41310d9 0x17dc2124417882e))) (q (q (w 0x10a62fb8428884b 0x1a122eec00f0bb9 0x3c2ef4685801e 0x1a0600786808bbf) (w 0x144a28cc00f0a31 0x3c3414513801e 0x19ce2fb86728d07 0x178a316c62d10d9)) (q (w 0x17dc29d45e3801e 0x1c262fb899c8a77 0x2a3238dc5f714fd 0x17dc4fc472d801e) (w 0x1d6e563886c8ea7 0x23ea3b6cae110d9 0x3c2b74787801e 0x1e260078ae68adf))))))))) (q (q (q (q (q (q (q (q (w 0x2d2a3c6c5f71659 0x17dc59547bb8bee 0x1f5600787d68fa3 0x21b23ebc5f71a61) (w 0x17dc5a941b5836a 0x1a4e2fb86929013 0x31a2445c00f11fd 0x237c4364899801e)) (q (w 0x22b60078a1e913b 0x1c323cec00f0f39 0x3c2c8470d801e 0x22c60078c148b23) (w 0x305a0b2c00f02c9 0x3c2dd48b3801e 0x1cf6007873c8b77 0x13f227fc00f09fd))) (q (q (w 0x3c63044fd801e 0x6ae2fb81aa9173 0x1fba406c00f1019 0x3c65447ef8bee) (w 0x23060078be29177 0x1dc2464c5f71bc1 0x17dc28147718bee 0x6a600781a88a07)) (q (w 0x21b2469c5f71709 0xec436439f873e 0xc0600783008077 0x93a072c5f701c9) (w 0x17dc197424f8bee 0xf161e2886c865f 0x143e00785f70a1d 0x13ea168c00f05a1)))) (q (q (q (w 0x3c3a344fb801e 0x156600785588e8f 0x21b2226c00f0899 0xbf4436437986f2) (w 0x1d162fb874485fb 0x18a46dc5f717bd 0x17dc04940638bee 0xc86190886c8127)) (q (w 0x1e2a302c00f0c09 0x3c133478b801e 0x1e8e00787a284cf 0x21b23c1c00f0f05) (w 0x17dc1794427884e 0x176e00785da85e7 0x1e9a46fc00f1965 0x3c1c247a7801e))) (q (q (w 0x6fe00781be870b 0x100217fc00f05fd 0x197c4364401801e 0x17dc007825a8cbf) (w 0x996007826484b7 0x2da471cd9710d9 0x3c42c40b78bee 0xd061a0886c90b3)) (q (w 0x14d227bc5f709ed 0x17dc12e4535801e 0x962fb802484bb 0x320d9c5f70365) (w 0x954436400d801e 0xcee2fb833a84ab 0x21b2007c00f072d 0x17dc1d44397893a))))) (q (q (q (q (w 0x127646584c88753 0x218a264ce4f1155 0x71a085c8670216 0x191a0e3c0010996) (w 0x37c41945f78c2e 0x11143aa84f890db 0x21bc17b87c69197 0x118c35147c78ffa)) (q (w 0xa041738659102e 0xa6c1698a3302de 0x1a74148828f047a 0x21c44328a810f8e) (w 0x26140a280cf10c6 0x199400087a11242 0x5c43388cc301be 0x281403c81d10436))) (q (q (w 0x1182351c0df1066 0xec414d8d3300c6 0x5c434e8481051e 0x1a743e1886e8d3b) (w 0x20cc43188711502 0x261406780070d46 0x199400087a11242 0x86c66180df0ce2)) (q (w 0x1a76502807903a2 0xb4c11e86e710d9 0x40b8869d05aa 0x28140e880790436) (w 0x11c4f6469d9986 0x1f6420f83bf0206 0x2124438886b0476 0x87400188690d3a)))) (q (q (q (w 0xb1a023c16d02d6 0x3e426582df0b22 0xf2460f885e858f 0x2a044328519077e) (w 0xb1c40b827702aa 0x1d543e087351282 0x32d422281e1038a 0x1f8c20fc69d1092)) (q (w 0x32d44318047045e 0x11e43488710d3a 0x14f43bf85750f25 0x33c42481ed0492) (w 0x21922c8c69d0526 0x21ac11d86eb10e6 0x257c149885f0b22 0x32d40b5816d008e))) (q (q (w 0xc434869d10e2 0x8b42c84047843a 0xa4c42f8bc910d6 0x874434869d196a) (w 0x164420f88628b23 0x21c402387cf0fc6 0x16b4168404790d2 0x7b41a0886310d6)) (q (w 0xa44147824905ee 0x299442f8571127a 0x8640db804502e2 0x32d40678047042e) (w 0x21a434e884910e2 0xf24097404780f2 0x11e0238a04842f 0x29521a0c51d0f65)))))) (q (q (q (q (q (w 0x212443888170f66 0x202c42f441f8d3a 0xc9c28c84630792 0x219433688631502) (w 0x107c65f81550fc6 0x205a20fc00310e2 0x261413b80f1123e 0x1bfc49c8941083e)) (q (w 0x21c412482910e0a 0xecc0b8869d1092 0x32d40238c99140a 0x7545fb40478d3a) (w 0x217a20fc00300f2 0x1e2440b4217842e 0x164602289808a3b 0x1a8e0428a650012))) (q (q (w 0x1f4404f825d07f1 0x17e45cc837506e6 0x2994600838f0d46 0x1e40038003064a) (w 0x2994168883484bb 0x20d43928c1e87f3 0xfe40cb82d10432 0x20fc00185ab02d6)) (q (w 0x19ac263883a87f3 0x218416888350046 0x20fc00980f907f2 0x16ac41888391026) (w 0x13de0c784f687f3 0x17e61f6852f1aed 0x1b9e44a8469113d 0x28c42ca852f10cd)))) (q (q (q (w 0x6dc2d5800107da 0xcbe1978a968a5f 0x14be2d0852f10d1 0x173c25e83090849) (w 0x7c42d086630e3a 0x391a37fc041000e 0x117467085e712e6 0x24a417088d30432)) (q (w 0x75c01e853d031e 0x21a2170c5a103e2 0x245427b445d8b42 0x3114105887e89ef) (w 0xf0e1e185568417 0x20cc1248a1d10dd 0x32d4424857113de 0xb841fd820b10e2))) (q (q (w 0x1c742e586ff097a 0x14bc29e85a30ce6 0x16840f881d70082 0x168e168885e85c3) (w 0x16ac424801310c6 0xb84331845d036e 0x2fe05f813a85c3 0x1bfe45d8bff175d)) (q (w 0x4ec05e815d028a 0x120c291415d8272 0x33c71881628e0b 0xadc2c147938286) (w 0x57431c87930e0a 0x78449c86710cca 0x33841f68a310b2e 0x32442bc85e70002))))) (q (q (q (q (w 0x397c0c98c210aae 0x14bc29e81b70b56 0x104003800308ba 0xb3c166803d006e) (w 0xe64184871d03a2 0xb8433285cb0b9e 0x3340aec1f10b42 0x14f414a8c908b07)) (q (w 0x199431c828301be 0xaac35680b68e0b 0x1c1205bca3717ae 0xb3c16685830186) (w 0x338405b80070612 0x172c2e7815d146e 0xb840e881f10cca 0x168429e852f0006))) (q (q (w 0x29437f85968187 0x1aec1f6821d1462 0x40b882151272 0xa643328671105a) (w 0x2f40a2827b004e 0x2dc06181390276 0xe640ae8a3719c2 0x1c742e785cb060a)) (q (w 0x199416682cf03a2 0x10401b803d05c2 0x7c40db85ab0006 0x117429785a10a7a) (w 0xadc0578282814b 0x18e406382cd059e 0x2427b820b0612 0x15e467085e71336)))) (q (q (q (w 0x14bc29e81d90786 0x76c33285cf0b96 0x2960f885a1014a 0x21a442f86a7102d) (w 0x2f60f68862816f 0x168c43440a5814a 0x16840db85ab0002 0x14e421340a5814a)) (q (w 0x2140ec40c386f2 0xf5c1c98a270772 0x2940f885a10b9e 0x1d1c4bb8bc282bb) (w 0x205c43284c708d2 0x363c28741d990de 0xa6c5e183f90e86 0x26c6c38463092a))) (q (q (w 0x2fc0a4886303b2 0x29940c7879b10c2 0x198c32e83a3036e 0x1714343868b0d1a) (w 0xd1c01b8041000e 0xc341f283bf0f02 0x5c469d803d077a 0x29451387251a2e)) (q (w 0x57433281d703b6 0x5c43b885a103e2 0xef4392830d1a2e 0x75c69d803d144e) (w 0x574332865d03b6 0xf605281f10b42 0x17342e583990cfd 0x16840f880a5007a))))))) (q (q (q (q (q (q (w 0x2962b08ab0807b 0x1a5205fc16b09d1 0x389c418415d919a 0x24a0ebc85510a6) (w 0x20ca0ecc8330492 0x32dc1c041f19c4e 0x7c4434427b90a2 0x92446f41f190ce)) (q (w 0xb3627584968533 0x8aa167c0f90045 0xe6c13f42e189a2 0x25402c43478616) (w 0xc2423d8443187a 0x1b2c2948bfd068e 0x1660aa810909be 0x18ea04ac7550a35))) (q (q (w 0x7cc17a43798892 0xe4e262812e85eb 0xe664288cb7025d 0x304a1e1c3bf0be9) (w 0x8c43f143f9877e 0x4bc1df83c90bea 0x1941f344498afe 0x117610e8229105a)) (q (w 0x1e1a1f8c3f116c1 0x78c124885b109a 0x3c40118862892f 0x52434a8133097e) (w 0x2c5c11881f303ea 0x4ce0a288610b8e 0x5241f582310be1 0x5b431d830b1a0a)))) (q (q (q (w 0x92413343eb8b8e 0xe440008496898f 0x11a44324497828a 0x21842f7855f111a) (w 0x21bc2e382310002 0xe442e38d050292 0x13a624b8615028a 0x272c42181f710f1)) (q (w 0xf9c6e388af112e 0x4c40a1805d0ad2 0x5244168695097e 0x874118822903e6) (w 0xc1c58b8b150266 0xe4424b861509d2 0xa1443085c702d2 0x4c60a280010cc6))) (q (q (w 0xd3c1a4877d0d29 0x1c242e38d0505e2 0xd3c3be413382da 0x233421f82cd0616) (w 0x17bc2af888c859b 0x21bc166869503e6 0x5b409884630e12 0x199433080010b8e)) (q (w 0x33c2ff41318cba 0x51426e82f1059b 0x4c40a284dc8693 0x2c2458a8752869f) (w 0xde409e449789e2 0x198409984970d2a 0x5b411881f50292 0x4ce2e3865d028a))))) (q (q (q (q (w 0x35c00486fb0141 0x2860b4816d019e 0x1c243f7832b0a0e 0x4f60a2816d0d2a) (w 0x13c40a4832b0141 0x192c29e83eb027a 0x4cc67a8661162e 0x2860a285c70cba)) (q (w 0x198c0988349069e 0x51426e80a08263 0x12c53681fc8143 0x12e2e3823100d6) (w 0x218c23484bb0cb9 0x284430800110de 0x25842de88650cc6 0xfe2050c131028a))) (q (q (w 0x21bc4328c090c4e 0x51433185c70b7a 0x4c44b0800105e2 0x286050834910c2) (w 0x22e433086290af9 0x1b0c424865d0492 0x5246b7882d0936 0xbc416a80010cc6)) (q (w 0x2f3a098c2eb03de 0x4ce0a28da1134a 0x3132098c0a10262 0x514025813d818e) (w 0x12e09881490bfe 0x171c02a857f07e1 0x4e40828c4c80ab 0x1f4443040b18162)))) (q (q (q (w 0x33ac33085f504b6 0x4e630a857f0cba 0x219c133878d0c21 0x195430a813908ba) (w 0x2c2424a857f0136 0x1ff43f1886309e6 0x19944248249029a 0x198c000804b00aa)) (q (w 0x4e605085c70cba 0x76405881f519d5 0x4e434a86610c2a 0xa140a688490ffa) (w 0x15433285c70cba 0x51405081310096 0x12e050813310ca 0x18cc22a87db19dd))) (q (q (w 0xbc42e384ef0d2a 0x229406888a280ab 0x126c2a686f710a2 0x874114882d0752) (w 0x193c3ed879f077e 0x12c0b4828508c6 0x199434a86330002 0xcba050c5c70cba)) (q (w 0x13ec42940b18fa2 0x96c1248855109e 0xefc1d180b110c2 0x33ac1148ba68163) (w 0x30b40eb413182d2 0x157c430882d0e1e 0x1ee44f7832f0452 0x15c463285f10bda)))))) (q (q (q (q (q (w 0x26c1d181310162 0x1854319853d0142 0xa1433286950cc2 0xbc42e3865d0002) (w 0x2192050c0550cc6 0x2c2404d85c70892 0x12fc02a80010096 0x259c4ea40b18142)) (q (w 0x118c59c85710702 0x28425f84f30162 0x198c32e800100aa 0x2c5458740558096) (w 0x171c330853d1612 0x78c06789608143 0x2c642482490002 0x199420284c71091))) (q (q (w 0x28434a86150002 0x198c43185c705e2 0x28405888608143 0x99a050c0550cca) (w 0x34443340b1880a 0x126c37b88691092 0x329c325882d043a 0x199433080010142)) (q (w 0x78a02ac65d00aa 0x213413d40a18002 0x126c383828b10b6 0x12c33181590002) (w 0x33c32e866500aa 0x218c71081668267 0x814507819f02f2 0x207209cc1c10002)))) (q (q (q (w 0x59c3558e2101e6 0x184148819b0d5e 0x1c1c3f181390056 0x126c13681570dee) (w 0x92400088df0c52 0x1d2c26488268273 0x17c41df812f825e 0x218409c882d0452)) (q (w 0x5644328869019e 0x171c0ef81331092 0x402a804b0cc6 0x4ce330865d0cca) (w 0x205c42480f90531 0x4e6114882d10c6 0x126c383828b1091 0xa1c431419b8002))) (q (q (w 0x67e0b8855d061a 0x199414282f70335 0x363a099c1330cba 0xefc42f849b033e) (w 0x1d642f885ef0742 0xa644168229181e 0x171c431881701f2 0xbdc434853d0002)) (q (w 0x15432e8661050a 0x137443041d78cc6 0x157c1cc819f115a 0x192c2f885ef077e) (w 0x42e3884b0272 0x198443481330a7a 0x198c02580550cba 0x19940eb87fb10b6))))) (q (q (q (q (w 0x1cfc65b8be68273 0x198c0eb885b0272 0x199400080550096 0x22c443241398266) (w 0x198c43188170b7a 0x4e409980550096 0x1bdc6bc404b98ee 0x20b414c849b01e2)) (q (w 0x4e6000821d0452 0x12a0cfc1cb1af5 0x31dc09c85f1077e 0x21a4099865d0b8e) (w 0x28c4085404b8cc2 0x4ce00083a307da 0x4cc04d864f02b9 0x5a413986ef036e))) (q (q (w 0x14f402581310cc6 0x32c414286610cba 0x4ce2e385ef0be2 0x15c46cf87b91c4d) (w 0x157c099882d0532 0x402a86630bde 0x197429e804b0262 0x32c414285c70cc2)) (q (w 0x367c0bd86ba8267 0x8a441682990382 0x1543318133043a 0x14f402581310002) (w 0xa142e386610cba 0x12e33288491962 0x227a02ac23310c5 0x1462099c82701f2)))) (q (q (q (w 0x2c6c08941399272 0xf34289415d90be 0x75e04687f08397 0x3d627780f510c1) (w 0x4c07a824d0e55 0x7dc658401389ca 0x1994009884881eb 0x77e06b860a8027)) (q (w 0x13bc3fe8865029a 0x407a40138026 0x11dc42f40f5880a 0x1ac443084bf01ea) (w 0x1f8c55d8c950686 0x1ff44a88925028e 0x139c2848675102e 0x4e00985ff09d6))) (q (q (w 0xc8c2a1855b10cd 0x1bdc398855f093a 0x424d81e1024e 0xf2c41685d3069a) (w 0x6400d805d0fc6 0x6620d80711912 0x1e8c433866f0365 0x406f87a110c2)) (q (w 0x5c4566401b8746 0x49c37b855f093a 0x174c1a680010936 0x1ac3f183cb105a) (w 0x106c64480190012 0xf9c43340f580ba 0xd3400d883301ea 0x64004806b0fc6)))))))) (q (q (q (q (q (q (w 0x174c644841b105a 0xc3423b401980ba 0x3d668f816e8037 0x228444f82a50d7d) (w 0x12ec40141278976 0x6ce70d883a829b 0x31e20e9c1d30a79 0x16002816f0322)) (q (w 0x1f4a09cc1390f49 0x1c0c3f441ef80fe 0x2ae413e816e83eb 0x7f611682291c32) (w 0x22aa119c40516f9 0x7bc004425b9bd2 0xc34126840284db 0x1f7c2cc424d93e6))) (q (q (w 0x27c53983570526 0x9ee11d815b16ce 0x1bc413d857510dd 0x240d8830d0222) (w 0x60410c85570aba 0x6c629e8ab5010a 0x61c1d884630ab1 0x9f638a81e084f7)) (q (w 0xc3400080c704f5 0x3ac32d427b8aa2 0x45461e898501da 0x1544437827b0012) (w 0x3b60d8853d156a 0x27645cc85eb06f9 0x19c44fa41b19802 0x3b42aa80f50362)))) (q (q (q (w 0x3b633780850a7a 0x3d60c78181142d 0x31c00086710499 0x3b4003866f0c7e) (w 0x2ad20d8c0f510c2 0x2a220e9c44b03a6 0x1bb41b683af0aa2 0x54429e823b00b6)) (q (w 0x30f4337898502ae 0x6044ec81151242 0x6c40e980091392 0x218404280ed0c7e) (w 0x19bc29e405b81ea 0x199403f805b1922 0xb4c12b800881db 0x84403c807f132a))) (q (q (w 0x118c25d886280f3 0x19c400088610cb2 0x1f0a07ac2790502 0x21c443188170996) (w 0x407a886f0363 0x1e416a8cc10ce2 0x1994076818702de 0x3b664182f680f3)) (q (w 0x205c3e184cb1901 0x9b207ac87110de 0x61e08881150596 0x416a82e701e9) (w 0x14f41bb88ca81eb 0x5440b7862b0dd2 0x3d417d8bff02a6 0x16c0c38143028a))))) (q (q (q (q (w 0x91443740f58002 0x191c1478844830f 0x157c2b888d9127a 0x185431c83071566) (w 0x95c05782b70506 0x40768009018e 0x6440b8866f0a7a 0xa4427f883a815f)) (q (w 0x15c4222893d0eaa 0x5440ac8157047a 0x261461e82d3028a 0x5c405781d1022a) (w 0x1562057c00110c2 0x218409e862b193e 0x744337853d0002 0x327c20140ed8436))) (q (q (w 0x21842b889670ce2 0x32c0ac8cd283a7 0x14f400080ed03a6 0x5ba057c0af0cde) (w 0x19bc29e80af1a02 0x199403c805b01ea 0x324400f855c815f 0x7da076c53d00b6)) (q (w 0x21a44e988631502 0x172207ac85f10e2 0x50a0e9caff1c92 0x644338899501ea) (w 0x16c000886101da 0x20b403c86650cde 0x1e6535887080b7 0x99a059c4cb0165)))) (q (q (q (w 0x101445c80230cf6 0x25e40e240ed8492 0x16b42fc40f594a6 0x91610e83c2838b) (w 0x9363d086710851 0x14f41b084170615 0x157451688eb071e 0x10c09a4257802e)) (q (w 0x413e41358072 0x21943a5886e84db 0x1e603c884884f3 0x9ee1de8c9906fd) (w 0x19ca140c87b0435 0x11429e8bf704ba 0x104400483651002 0x2e406e869d08be))) (q (q (w 0x1efa12ec0850572 0x10dc73180e3187a 0x10a404282b90872 0x1c6212ec0b904ba) (w 0x169c4fa42838f22 0x7400f821b06ca 0x105c73180e3187a 0x2e4042825d0826)) (q (w 0x97615c8439086e 0x5640a08c3d04f5 0x10e421b852707aa 0x9ee15c84170826) (w 0x9ec15bc30d04f9 0x104c43083fb0002 0x1114141427b8572 0x40718c2b0dfa)))))) (q (q (q (q (q (w 0x22141c53d0172 0x37422f83bd06ea 0x9ec05c866d0852 0x1bf438c42cb8282) (w 0x10a400f801d04ae 0x37422287910172 0x56416582830002 0x10ec1f083db077e)) (q (w 0x20b415c84370a92 0x10e4293827b04ba 0x2fd212bc2b9086e 0x24b4295852914d2) (w 0x97605c80e302b2 0x117c29581410775 0x97213dc25708b6 0x95e12b827b11d6))) (q (q (w 0x2e429184b11941 0x7b212ec25701be 0x2fd421b827b884a 0x95c06f80b904ba) (w 0x1ff40c5886e84bb 0x326433684288317 0x21c454086e48507 0x10a4431865d00f2)) (q (w 0xb2e435886902aa 0xb2c24f8d410f79 0x1524434886b049a 0xf841df8001105a) (w 0xae421c84370a4e 0x284c10e859085cf 0x7fc14980c90596 0xa0c1738009049a)))) (q (q (q (w 0x10dc21c85270282 0x9741df82b907c2 0x2e412b80db01be 0x95e13d84228283) (w 0x21ac424878510e1 0x197440b886510d2 0x2e406f824d077e 0x3340a08cbf0bfe)) (q (w 0x35043c58864849b 0x41268429093e 0x17fc05c80df077e 0xa0c0668141197e) (w 0x252126c0b901be 0x279c12b409592d2 0x37c0a080b9049a 0x25dc228424d942e))) (q (q (w 0xadc1dd42578a36 0x1ec0008a7507f6 0x146a126ca17049a 0xf9444d81f50d8e) (w 0x383a0fac3fb077e 0x1d5428b87df16ce 0x2ae4402845112d2 0xc1c21d81450d3e)) (q (w 0x108c0a1830d0cba 0x255c1dd8ad10852 0x2e41fd81f50156 0x29d406f80cd0282) (w 0x2ae50b807b049a 0x218c32e80bb10b1 0xfec1ab83730852 0xefc18682568177))))) (q (q (q (w 0x11ac05d83b9077a 0x2ac043889b0ffa 0x2e41fd8a1700f6 0x29d406f80cd0282) (w 0x2192055c14110ca 0xefc04a40bb8282 0x18ac4758453012b 0x2e41fd886101c6)) (q (w 0xdfa0fac0ab0282 0x1c44438424d896a 0x218c41080010136 0x28141dd8373077e) (w 0xd5c1fd845b08be 0x2e41d1841b0176 0x2df404a88ea84af 0x95c43080e308d6))) (q (w 0x2ac05c83fb0ffa 0x10a464c40958176 0x9761b880b904af 0x197213dc0dd0ad9) (w 0x1c4443880b900c6 0xa3c431829b05ee 0x6387f6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,63),(2,8892371074009718390919),(5,50180425800181033961131493015947657256),(6,20605366681673887102344423472401563686),(7,309521584070549409865490980919),(8,1121523315909451977),(9,1139532211961094177),(12,102814136262769),(13,114363102011463),(16,70730646931628243549544618),(17,4243165518152533000218),(18,127005874872366),(29,995415378846400626),(30,1941675),(35,76170849999857679006621728),(36,9335174030110903435433),(37,139104395567159),(39,136901748514995),(41,626470204061668936626499461265),(42,119857236893723),(43,9335174030109829619916),(44,8302021240796919079064),(45,8523359635189950996526),(49,51512006924424794450644973979173314598),(54,72544219934816898037104779),(55,131953543487632),(60,138550948626493),(62,8486434621845811880075),(65,9335174021313803460781),(73,1053968764427460658),(74,8892281016862456872992),(75,563016481593065532),(76,123709823811729),(77,1139547611097399374),(78,1117019163707097185),(80,3758546994),(82,108203325485551235583762470),(85,14161666231),(87,614088082847680097930114859123),(88,4280162589091381624882),(89,104576695600647841765367834),(91,70729761208644442509500458),(93,14161666144),(94,933978),(95,9335174029561080242357),(96,3383355),(97,75264524655616365983866994),(100,15503646766),(104,91277847448039477437923375),(105,1035928528602734689),(114,76171514199764863649734771),(115,123708951314577),(118,309519769796358257985093820442),(119,108208048162776981355307078),(122,4612194984015327379516),(127,108202698242195238399959087),(129,76171182126839191989092411),(133,109416273159295822887477290),(134,12765664862997775466522),(135,1035945575932190859),(137,8634112174271494742030),(141,616564870211051010642616639692),(142,138548934877277),(143,9187564044324550647983),(147,5111781304270406811949900633661465),(150,9187577559523358728417),(151,5030592244735427105547358508138528),(152,75264524664630714949877933),(153,9150566931048664883227),(154,8117481711128026448011),(156,1670888794243072032),(158,1253514),(159,941305654608904224),(160,15101223119),(164,123155772473377),(165,1008920128266567713),(166,65892065497158039223386136),(174,70730646931632093450600495),(175,132506251927705),(178,111234457600773039487164461),(179,222104838832168),(186,7933036814229268684846),(187,13208413748962376736809),(192,932347938948300939),(193,1842038771873669164),(195,76171477301774759091486780),(196,1121499123834757255),(197,136349643104326),(198,8560329705974331482318),(201,623994626214580098034163835014),(205,102262299361335),(207,932341891634405515),(209,1612345298024603689),(212,9150666050926625734753),(213,74962256293718162583183475),(216,76170370118765845412298812),(217,623989486360754796561982472224),(218,132505044328562),(223,3800385095994014294027),(225,32340684347767820887670790),(226,37783175123059703584112682),(227,4612167953620597448730),(229,12987016787981905887309),(230,1058442131310518414),(233,623997044324473768516387455091),(235,747748125482682656079890096145),(236,8634112154473709068347),(238,76171514199764861837590708),(239,14429692049),(240,3506238),(241,34088619008050),(244,4612208489316584243260),(245,128452353101016640017219596),(246,1794162),(247,127005338452103),(248,108207494967663784778072111),(250,74961296972943887549866016),(251,3948017612972844769342),(252,94905289007702009469853725),(254,9187564043225642967215),(256,3288653839),(261,623997044324487282064853688491),(262,4612208498113751007292),(263,1085491219952566425),(265,1013431426757615773),(266,428),(267,7600495458113886093329),(275,91282754466637057448337422),(277,37783396492987538264776733),(281,12618090913706902478873),(283,3394610777814538248221),(284,1925244),(287,11585118260682304167978),(290,1085497268138287153),(294,1053958324973297802),(295,75264524642086874934255731),(296,36272091640008663909163026),(298,8302030249097900466290),(299,1058465773562519698),(300,416),(301,9298276029017134923869),(302,1058463574337904843),(303,139103322177693),(304,94909975052706117683920943),(305,139094328467531),(306,123314012678913476434067481),(307,522480784197009458),(309,75264635318065312367788238),(310,5839142982),(313,8486322025807343861928),(314,139103322177681),(315,96218006134923),(316,9150593914710593617952),(317,14430134410),(318,47834259308606),(319,66498742218954119836795020),(320,70730204160225930347069582),(323,3948013103325702045758),(325,1396179110363332663),(326,9298280537015010918515),(329,14698537135),(332,4243233054552609906714),(339,4427475311459307946008),(340,896306371617738378730550288463),(345,1121523315305160857),(347,109407246106686),(348,123709286916303),(349,12322906976431257542670),(350,34759827421229969580310534),(351,37783101309053563839307835),(352,1950121864529903671),(353,1414163272303001642),(354,1414163272303001626),(355,940939013525403961419945697309),(356,1414162721943142426),(358,123159731994657),(359,34760011924705550338056221),(360,3984978655114472964138),(368,37783396492990287043846173),(369,846820508149536170097108516951),(374,13577938674006771957840),(375,39881302521181481559271841915175305356),(377,70730204155676695080714266),(378,1135011022429913265),(379,136351656902713),(380,4746653366473757432139193024839814),(382,5111783787106199814651092227203186),(383,481918149437284378),(384,463901001343385614),(385,34457559077345613054541842),(391,297137346941367964621597106216),(393,846782120068758970748452814854),(395,9187564043226247192749),(398,827042477460455760500823244872),(399,968390482010407057),(400,9187564043226246914162),(401,12322933991431280402446),(403,12987070831177367224352),(409,1121498023584923801),(413,5050914270538354700687120524247155),(416,37782326473739374294351901),(418,614091105900306089425457766568),(419,544757698065646727009408336024),(422,131951059410991),(424,1013424278857842825),(425,9150566931049000927325),(426,371),(428,6774550139004043850762386988482574),(434,113813011087535),(435,6774587279018832520536411041497158),(439,8302021236950171861131),(448,436899747295903776),(449,1630361895557537869),(450,123323420671523352985853984),(453,8523413693780991590574),(455,113813212414094),(456,1139543211977146528),(457,4612122917624391122976),(458,136904768463029),(459,75264524642104469267742834),(462,616566985831266862540575596744),(463,8338887703498350567538),(466,1504246261309063238),(467,12618694466434170249307),(469,1504246261309030414),(470,1504245711217672206),(472,9187523502580377649304),(473,129204361674891),(474,1085495067438080145),(482,9335174009766783688818),(492,76473192207307015183794383),(494,139103322103961),(499,463901001410535438),(502,3473470),(503,1121520013012082833),(507,1058472919313989746),(510,1085468127255666827),(511,9187491979034602627275),(512,284758551601755814940188852238),(513,103372308143979643743690822),(515,8523382166934332252302),(517,75264524664630714949877934),(518,93469629595694),(519,4169401060405654708286),(524,3099395317538511470598),(525,9799065678),(526,9150670557827942711496),(527,1058472368484507787),(528,12987016787981905428497),(531,9187496482082192269426),(532,981902380672106611),(534,12987016787981637378080),(546,3383358),(547,7343088965789655503642497999257626),(550,871585958027008451779867836448),(551,6368825186185023938097789209231366),(553,188022394642514),(554,132506252378321),(555,188022394642502),(556,188022327492678),(566,87971266175115),(569,1837521980254421017),(571,114363102445713),(584,136904298930380),(585,1121520014622720153),(586,136903761952921),(588,75264524642103368145567896),(589,3539006),(590,91280319496422626523660302),(592,75264487681039784630943883),(596,1558296054712647754),(597,8634058070595042140222),(598,1013430327178756256),(599,1837521980254511180),(604,123709555318944),(605,517963990832963646),(608,11437526295343385591833),(609,1540297598853234713),(614,1837537373954220104),(618,123705394077835),(619,37480131907821365445066780),(621,1121528813467689120),(622,1139543211977138336),(624,121510733349021),(625,1013428127618662560),(636,12987588814957059964960),(637,32342566113845914806902846),(638,34760565381070958293868591),(640,12987052816778052313120),(641,103371644007129452095668311),(642,12765628834750780792858),(643,1008923428546789520),(649,1585320401323098192),(650,626472924402985975673557475504),(652,1585320401323032608),(653,1585320401054597152),(654,940939013525543582905609707579),(655,129206509232288),(656,72543814259587258091184289),(666,2454453844411180794460149293350950),(667,129208120270962),(669,15436898419),(670,15705333875),(676,1013424829015400495),(678,436897547735777312),(679,37783396492986989851140125),(691,36573880323514957748928556),(693,111230030490288337657126959),(694,14161100934),(695,931039717331005828323848421448),(696,3440702),(699,1085494517279613073),(704,1121528812863619241),(707,8560329705972183736494),(708,9150666051479267508390),(710,12618090917005437362255),(711,134704738697416),(731,13577366650333038387277),(732,123617277286611945135743031),(733,7707625169460437423097580949741640),(735,8892344073855115559072),(740,9298280541962477576307),(746,9187564045424532250829),(747,83571004678233),(749,59489078611643519304379446552884011050),(750,1657386792527921232),(751,1657386792527921200),(752,132506252443793),(753,1657386792259289136),(754,8302030243050049241230),(756,75264118786712700137881800),(761,1121528812326477993),(763,13872514559911175979064),(764,4243237584543737692202),(767,123155772538913),(770,1657386792527667271),(772,16443531378),(774,8523364152535823220878),(775,15235440754),(777,481939041164967978),(785,37783396502006285545832488),(787,119857237205085),(788,481918149437308975),(789,1117015867252736089),(790,136905641074802),(791,136905640812658),(792,9150404784419448447030),(798,1135041810500321395),(802,1693419988130267224),(803,1693419988130267192),(804,8892389088408227872910),(806,9150548930945954291766),(808,8634112154473641828406),(814,2072690),(815,7651205213),(819,517946396431958042),(820,936862531476611143),(821,1085491219147604110),(825,1135035763589070963),(832,1711436585663037500),(833,1711436585662906428),(834,1711436585126035516),(836,9187564045425673248975),(839,1540284404713701401),(840,235303877877822),(841,134705007009907),(843,11585073224685896048666),(844,1085494515534741673),(845,139101912785034),(846,14429937839),(847,8486466158589753491595),(848,4612208498113751253054),(849,69823399115038421580660870),(850,4464621029226359275576),(852,4169401058206027333664),(853,213856219643910),(855,213308745809960),(856,123709622509772),(857,3023201),(858,222652312666118),(859,224851335921670),(860,224853617901608),(861,279249568330498086),(862,113811735707805),(864,2810167),(865,3547451),(866,32989308600346),(868,3186971),(869,123709823721629),(870,113643639274792352479641625),(874,3318049),(875,216057524879400),(876,218256548134952),(877,220455571390504),(878,3187043),(879,3187015),(880,1040445326933483655),(881,96218006110353),(883,9150593986729276547159),(885,37783101309056311812931632),(888,113811198836883),(889,463919145969901630),(890,8634112177563386011744),(891,3547439),(892,129206509297839),(894,9187577558973267247304),(896,76171182126839191989338268),(899,3547447),(901,37783396492986988307603485),(902,32989308665882),(904,4612122917624525439038),(905,1121523865665241272),(909,9298280537014675341427),(911,3285347),(912,222656742391880),(913,224306009833544),(915,7505387856700126030729720984199195),(916,76473745650164372164190415),(917,1540350933690376280),(918,544969643463688217),(919,3481935),(920,3514703),(921,1085491219147571342),(922,3514715),(923,128658296430691),(924,15436816583),(925,70729023460508926341406892),(926,34760196396652087829258272),(927,1139543211977072800),(928,3514711),(930,111834272426527470155358258),(931,12987052816778924843040),(932,1121499123901980838),(934,1085495068377948360),(935,139103322112157),(936,222108463186019),(937,8043753311868605218931),(939,8634008573885799587975),(940,132502896615563),(941,9187564043225643262066),(942,432),(944,4612122917624927993888),(945,123709018407069),(948,13356005721448725102666),(949,1121528813870080169),(950,9187564043226247241842),(951,1121528813870252208),(952,1053968764359983142),(953,579425459663930110099156189318),(957,123709554925713),(958,1085496168627806416),(959,136351656902706),(960,1067469673812541582),(961,14020088509751536082989),(964,940939013525403965817992208413),(967,106390785351392678063595552),(970,1099002567986659442),(971,3481969),(972,623996742093032377856596467912),(974,37783212025555599678210098),(976,1532018),(977,34155954825249060804501518),(979,4464634531777159290905),(981,9298140911124588765262),(983,120407261945991),(984,932345738918338694),(985,11585118278274758623261),(987,12765709902292852490266),(988,3449191),(989,1135044009322422387),(994,75264524642109967228846253),(996,131955220553809),(997,1130582),(998,9187559539076595622088),(999,98967926202513),(1000,981902930294153331),(1002,34760417753075723381891134),(1003,9187460451637516640371),(1004,4612194984014522073136),(1006,1085463728202391697),(1007,1135030266030686301),(1010,896306371543924372040243961903),(1013,1008926722719072289),(1014,886401642377635721902182293551),(1016,11142315338119512449038),(1019,8855419053355559501905),(1020,1859771),(1024,1058459725174530187),(1028,1135041810500395123),(1030,4169432578454475628561),(1031,111225640025575111036100625),(1034,8043618171438351753274),(1036,53332488618016),(1037,37783396411922196894187582),(1039,9298172442926029996188),(1041,114905475416096),(1042,1139534415280079048),(1045,123159328817184),(1047,111230030490288337657135151),(1051,1499271),(1054,235851150450770),(1067,100949253950924861789822993),(1081,123706803437713),(1085,8634058125027579355278),(1086,4746653365566915461945483857084550),(1089,1058469621383405766),(1090,9335169526511208890573),(1092,8486466127797655748697),(1093,4243233078742872473638),(1095,66527433523256),(1096,118209782038662),(1097,1499160),(1100,13577312602188029493265),(1101,123155504037921),(1102,71032952232058840738758770),(1108,8523413688831578521734),(1112,3579078221850168524829),(1113,4243233078743140909098),(1116,517946946456313882),(1117,7140032177226632345236223594078240),(1120,14020088505352482938909),(1124,6863017558368448749683),(1126,14832836817),(1127,113813011112078),(1128,4462655056206179551408873255616652),(1129,8523413677836462268531),(1130,9150621011627119288416),(1131,1058459725644292241),(1133,9298280537012527595635),(1134,12618117945200271351833),(1135,481917599077490714),(1136,911193692718559914615343013959),(1137,9187564043226247209074),(1138,4237642543515028428393852329292736487647207468),(1143,1697920285397155895),(1148,3099395317540793450536),(1150,3481959),(1163,12322888959833724805134),(1173,8338468814851498491950),(1175,1085491219751624864),(1176,113811198836890),(1180,3514721),(1181,1085491219751575712),(1182,3449143),(1184,3416379),(1186,96768432914478),(1187,10537361542),(1188,1013431426891784399),(1190,1040449725382910154),(1192,139103322218696),(1194,3481903),(1198,120406926311558),(1199,14698111110),(1203,3449175),(1205,8486515704233438339277),(1212,3416445),(1213,1044953869195321459),(1214,113810192179339),(1215,113812004143243),(1216,113811266068650),(1217,213310893555784),(1218,96218006110347),(1219,87971266125870),(1224,113809252540550),(1226,12550627462),(1237,1013428127618302105),(1241,1121523314097250473),(1242,8301989706252201984112),(1252,842269349062525062),(1257,12550070355),(1258,103371422700298190545748056),(1265,12766200861180406939674),(1266,1135039063399211180),(1267,1080987070167130256),(1269,127007553347719),(1271,3449203),(1273,8634058125027579388042),(1274,8634058125027579117706),(1277,833263249520951440),(1279,5050894460773731803735195015110694),(1281,14429536390),(1282,1761418),(1283,13577312604388663763017),(1284,120407261945998),(1285,1918659564040838266886),(1287,91277847263391892178780174),(1289,8486466158039661658246),(1290,12282052742),(1291,1499274),(1294,13651153631026661179442),(1297,8633913992245169733770),(1298,132505379938511),(1300,13208332681418425950255),(1303,111829881547431942942285874),(1304,3481963),(1305,103915594293390),(1310,3416427),(1312,8634058125577939419334),(1319,1085491220020134095),(1320,13892706350),(1321,14020088508102268911676),(1322,1925210),(1325,13577348635934797389872),(1327,13577366650333239574576),(1331,8855473083357954695207),(1332,123709890977992),(1336,102261762416683),(1338,1499222),(1339,9597706286),(1340,1035925232752582790),(1342,121510196502728),(1344,88519075405915),(1346,4888640139939974774716667598012592),(1355,8486475169637500305608),(1356,118211593576519),(1357,8486466158589753508040),(1358,75264635363109005894017224),(1359,1121520017039089872),(1363,13208413754460270772294),(1366,1121523315976364201),(1369,8560329705974331457736),(1370,1040455772629491847),(1373,123709555286161),(1376,1080981022584717456),(1380,1040450275608510671),(1381,1121528814205984976),(1383,4612194984016132833342),(1386,127558852591655),(1387,127000640020519),(1389,76171514199766513923891408),(1394,12322888955985366491143),(1402,792729753094414482),(1403,11437526291494759424041),(1406,111225787599529900205940815),(1413,114852565094406983399596124),(1414,69521536658088626178605256),(1417,1121523315976626377),(1418,132506990485703),(1420,1504253408134668358),(1421,113259361722383),(1422,198465338834984),(1425,9335137988668561154249),(1426,1085491220020101280),(1428,1085491220020125856),(1431,9298244509318174744777),(1432,1666466566462398514),(1434,136905572950073),(1436,136903762043084),(1437,1121523315976560841),(1438,12987070831177098764368),(1439,8560329705974532849870),(1444,1139547610493149365),(1446,129206576603275),(1450,1121528813870252205),(1452,1121520016703463627),(1459,113809990828177),(1460,76171514199765411257778348),(1461,1044962122311327951),(1462,113810192154769),(1465,1121515068766748853),(1466,9187564045425672847533),(1467,9187564044322335940742),(1469,1139547611365736648),(1470,1540284404713799705),(1471,15089954596491553226758),(1472,1040450275608494287),(1473,13651153627726985224245),(1476,36272091640008665385730100),(1477,127006881923177),(1480,9187564043225576104141),(1483,111611168825483),(1484,113812742340747),(1485,9298244509318241714379),(1489,1013430876330262673),(1491,75264524642109965081100456),(1493,13355924648406880313355),(1497,9150666051479267909830),(1499,100067437764751),(1501,1121530463137489065),(1503,986402131471908998),(1505,12618090910408166268998),(1508,37783101309046415067316241),(1511,1139547610023592096),(1516,1121520016837714127),(1520,4464548963385447268384),(1522,977397131509285006),(1524,123709890822301),(1526,4464548965584470523936),(1528,1085463729074946190),(1531,8486322025257252274310),(1532,9187564045425740357849),(1533,1085496716772638891),(1535,123707608768654),(1536,114363102445743),(1538,13355929156954645700650),(1541,233104854622267),(1542,4612194984015730008106),(1545,4464548965584940433470),(1548,8633913992245169840270),(1552,8523413684433464967302),(1553,1630427866859126826),(1556,120407261847691),(1557,69823804979453883109982342),(1558,111829918476942290041921591),(1559,72543814313632103021019278),(1562,11437499272096421175334),(1566,117659959230603),(1567,101167352037514),(1569,9298244509316563935374),(1570,1121528813870399654),(1571,72846267097939447437975686),(1573,1013428677307007133),(1576,7600743172038122463310),(1577,1139547610023583904),(1580,1049465171377447046),(1583,87971467477131),(1591,13577731441903123890273),(1592,56826413423925238221193362),(1594,103371644061172647422779471),(1597,96768433111086),(1599,9298244509318241452204),(1601,10268786822),(1604,11745247375),(1607,100616522227758),(1608,8523413693231168536710),(1610,123709286916241),(1612,1925234),(1623,1139544860908814445),(1631,10537279627),(1638,76170628652458287555674268),(1639,6936818044912748806298),(1642,79172421165135),(1643,11812593799),(1646,1062978720112394410),(1649,12987016787981905813536),(1650,106390084321065885076029457),(1653,1121528814205984944),(1655,1085491220020134100),(1662,13355929156955920621615),(1663,1121523315976298665),(1671,4746653365566915461945481910894726),(1672,8597218685024632193230),(1675,96768768655499),(1678,1085491218744606873),(1680,576949579437753854169768378502),(1682,138546586230899),(1683,75264524637605818181296335),(1684,8560298174177856389209),(1685,1008925627905581208),(1686,1121528814205788361),(1696,2072666),(1703,1630414672786972714),(1706,12282118282),(1707,1085495067438088337),(1708,828762948495360138),(1710,11437260581316103290899),(1713,109412398870107956040917039),(1715,66497856869815823421874316),(1716,114852565094406981922807837),(1717,8671005660219421343883),(1718,9335174025159879524520),(1719,132502896590993),(1721,1824026575072108616),(1722,113812004118673),(1726,8523413693231168536719),(1731,1121530463808970936),(1732,127008760971369),(1734,123153691680859),(1742,921139219441970303187357696050),(1744,1121528813467697312),(1748,14314948153214964662301),(1750,1121528813869506649),(1751,891425031574052344718489354278),(1757,1121528813869989997),(1759,1121520016233693344),(1760,1121520016233332893),(1762,9335174032310597722319),(1765,86321461862534),(1769,8633913992795529773222),(1771,16980459747),(1778,9187564039927443488925),(1779,9298140851200600817696),(1783,96768164479022),(1785,932341341543014539),(1786,1121528813870096557),(1792,842269349196734606),(1794,12618550336945597931607),(1795,74961702814824861019668632),(1800,8265136755452319170704),(1804,1121528813870317752),(1807,111829881506892948957519927),(1808,1824007880823758854),(1810,98967926169768),(1812,66497856833785376934101131),(1815,616568194535689516738900566168),(1820,7896044216647773003834),(1821,8117553800061904306330),(1826,842273747645841542),(1827,74962256293718160435437736),(1828,75264524642109967430238414),(1829,584378731421040985658298343599),(1832,91277847339953085911261201),(1835,120407261823110),(1838,126458200178759),(1839,623997044324487282064853745838),(1840,11437733490063571353655),(1841,123709823844505),(1843,616566985868164852638689968280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2523580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20cc031817b10cd 0x20b2031c571127a 0x4031828397ee 0x9ec03d80dd0156) (w 0x1a8c290898480c7 0xb2e5b58c2b0696 0x2e04165853d0c1d 0x2ac0a080b900c6)) (q (w 0x18e13d845b01ba 0xb2e52f86b319c9 0x10c1b6804500c5 0xd5c13d837306ea) (w 0x932031c0950176 0x9360558063187a 0x9ee18483690845 0xc1c21d86fd03e9))) (q (q (w 0x2f94214842307ee 0x7c13d824d06e2 0x18c071801d0102 0x2ac05c80bb012a) (w 0x18c067825c80c7 0x142c1e2812e812b 0x114c520813f0fbe 0x9f44328741061a)) (q (w 0x3ac1fd800103c2 0x21840a0814302a2 0xdfc021807b0852 0x2e403180cf04f6) (w 0x2e40658bbf012a 0x1164430406380c6 0x2561fd830d08be 0x2541de80171321)))) (q (q (q (w 0x2e400081e10e82 0x54413b406380c6 0x2e406e8256812b 0x12dc0a140b986fe) (w 0x7c1de838f0172 0x18c0a2856d0102 0x29f421e81348173 0x226c2ff83df063e)) (q (w 0x117c1de83bb071e 0x5140558141187a 0x2ae05c807b00c6 0x415b81451731) (w 0x33c43080b907f6 0xb2a031c0630156 0x14e43ca40ab87a6 0x49c41940b99932))) (q (q (w 0x2c9205dc001029a 0x49e184830517d2 0x18a435582d71b51 0xa6412480f701e6) (w 0xeaa097c17302f2 0x743a4413586b2 0x18c564413f8556 0x2e440a6cb390283)) (q (w 0x7d658a841c83c3 0x1ac2126c4810281 0x41f642579106 0x9ee1ec852284bb) (w 0x5ba13ec1530dc5 0x2cd209fc13f0312 0x99c0f184bb0c2a 0x78e32e88708313))))) (q (q (q (q (w 0x162c00087370c25 0xb2e06d8dca856f 0x2c6c1d68545141d 0x70415b865c85cf) (w 0x35416542eb86be 0x1cc437b82e70597 0x2dc10a849b0c26 0xe8c00082eb10e2)) (q (w 0xd7c0e088670b16 0x35740d08a0a85cf 0x8fc0ef886101fe 0x2c6c0df858b016e) (w 0x1c1c18080690746 0x15c43dc849b0d86 0x5ec35d82d103ce 0x219c17388330382))) (q (q (w 0xd7c15b81e30002 0x2dc0f140ff8382 0x2de1d1858b0382 0xc2a0dfc2f310c1) (w 0x11e41c041e78c6e 0x1a403386aa85a3 0x9a413880b080cf 0x9a634e882c80d3)) (q (w 0x146a138c0010889 0xbae1e482e788d6 0x1c42178c0010a99 0xc945d942f38002) (w 0xc7e0008380860f 0x1302011c0010045 0x14a2195c00102f6 0x81a197c4e309d6)))) (q (q (q (w 0x410242078002 0x80e0008202840b 0xa3a104c0010411 0x4144428f8002) (w 0xa4600082908513 0x1cb21a1c0010ec1 0x420743498002 0xd3e00085708697)) (q (w 0x1f520fbc00103ed 0x44ff43598002 0xda60008ace86c3 0x2f221b8c0011115) (w 0x45f043778002 0xdf60008bec86f3 0x22ca1c0c0010fb1 0x435d43998002))) (q (q (w 0x7a600081e88743 0x2a1d4c0010d49 0x4350400b8002 0xebe000880c875b) (w 0x379a1dec0010d51 0x460943c38002 0xf3600086f2878b 0x184a106c0010419)) (q (w 0x434843d58002 0xf7e00084fa87b7 0x1e8a133c00104cd 0x425543eb8002) (w 0xfc600087a687db 0x10021fbc0011ab9 0x413243f98002 0x1006000881a84cb)))))) (q (q (q (q (q (w 0x1baa207c0010a69 0x400744138002 0x36000800c801f 0x1272143c001050d) (w 0x40d844178002 0x9e600082788363 0x85a170c00105c1 0x40e242178002)) (q (w 0x8ae000822a838b 0xe4a20ec0010975 0x416743938002 0x3d600080f4859f) (w 0x283a211c0010bf1 0x40c344258002 0x3b600080ec830f 0x622214c0010981))) (q (q (w 0x40df41898002 0xb4600082d0837f 0x2c20d9c0010365 0x403440b18002) (w 0x1d74383828e8003 0x1a6420882d14ce 0x1ca221bcde51b41 0x64c0cc443987c2)) (q (w 0x11e14280468327 0x284a057c69d015d 0x21920ccc3730006 0x5a40cb443b8352) (w 0x212445c8832832f 0x11164668e3a887b 0xdcc26c80630979 0x112415c83b88893)))) (q (q (q (w 0x30bc25e42b986e6 0x112615c837300c6 0x21840cc8e1904f1 0x50c0b180cf01d6) (w 0x11141df82b90fd6 0x233c27083b9144a 0x9e2075c3730892 0x1044430819901ca)) (q (w 0x7b422280eb097a 0xee41df8a250cc6 0xae41b987eb0892 0x12fc41583b881cb) (w 0x39c0318145097a 0x1ec07283731852 0xef446240e5822e 0x8542fe883c81d7))) (q (q (w 0x28615283f10142 0x177a08bc5e50a51 0x9c41d087910a82 0x83e0ac820e8333) (w 0xb1215cc3631755 0x21a2162c2c3005e 0x74004436394e2 0x32c378800887e3)) (q (w 0x131439e444992fa 0x76c0cb8a228897 0x76e2a08602832f 0x93e2ba824f16d1) (w 0x20b2164c4470591 0x84c13f41cd839a 0x51c414427f88f6 0x51c3f944478fea))))) (q (q (q (q (w 0x1c2c40b4451904e 0x11660b8829088a7 0x116e3f18147102d 0x389222eca231059) (w 0x86610c821b035a 0x16626f80590a4d 0xcec223809708a1 0x16fc4a48255192a)) (q (w 0x12e429584bf09b2 0x86e3fe81450a4e 0x86c358836f0011 0x16433180d701ba) (w 0x1e40a280cf01be 0x198c06780df00b2 0x16606e895f028a 0x1f8a10dc0dd12bd))) (q (q (w 0x33c3fe81471852 0x35c06e88170012 0xd1c3b14147828a 0x51c06784df0d96) (w 0x51402c84110436 0x514614889a80b3 0x16602c8a05019e 0x22e20a3c0b710d1)) (q (w 0x118c0a0421b80f2 0xb360ef82cc84ab 0x28c05381af004d 0xb34067889a804f) (w 0xec3e88be88147 0x29e3588c4b0a4e 0x33c0d7c45b0ff9 0xcee0a280a7059b)))) (q (q (q (w 0x9fa1b7c14509c5 0x24241810500a2 0x51427680d70a4a 0x146166836f01ba) (w 0x9fe0678b2905dd 0xcc13f84ed0675 0x2814082897d18be 0x1641668051028a)) (q (w 0x35bc41640338146 0x21bc115887080a3 0x3262115c849102e 0x1c044248055087a) (w 0x32fc03c83f300b2 0xfa4358827501be 0x1660518033140a 0x11fc358804d004d))) (q (q (w 0x1ac06e89ab0a56 0xf8c02c404d828a 0x28c0198a05009a 0x13664c88688067) (w 0x219202cc0771059 0x191203bc56118de 0x1f3c416427f8c2e 0xbbe117882c859b)) (q (w 0x218a19dc3e90d61 0x21aa1b7c0971b1a 0x35c08a81430032 0xf8e5028033028a) (w 0x49c33880a709c5 0x45426a80cf035e 0x51401983e3140a 0x19c35740338146))))))) (q (q (q (q (q (q (w 0x14440f2868480cf 0x1c842ee85df02ce 0x28e31085b70c46 0xf441e286770bb9) (w 0xa8c14f86450146 0x223c4bc87910f6a 0x28e234825904e2 0xf52053c6f11059)) (q (w 0x2aca017c02f0062 0x8a441641e5965e 0x7260e4882c8453 0x219a1f1c9b31059) (w 0x21721f4c85f079a 0xa3a208c84f0896 0x38bc70c444782e2 0x1a640b7444b9b0e))) (q (q (w 0x21c4262834a88a3 0xb8a1a5c86b10be 0xb8e1a78967083a 0x20b2208c41110a1) (w 0x17cc416445b97e2 0x11ee4b3872a88bf 0xed223fc8d31c8d 0xf4417843b58aea)) (q (w 0x28e2b080a287a3 0x217a241c1f71101 0x1d1c44044978826 0x954430449b99c6) (w 0x5c402e842484ab 0x218224ec55d0776 0x118c234849f8282 0x50419282568957)))) (q (q (q (w 0xc1e183814084af 0x1462258c6b9095d 0x20b21e0c3c1099e 0x126c461447f88fe) (w 0x238458c449b8e8e 0x11c41c2438d871a 0xe161e085010e46 0x101e203842b09ad)) (q (w 0x20b2069c0e101a5 0x11d42dd40e18502 0x13141c9834308e2 0x1652140c2710f82) (w 0x14a25ac1bd0b6a 0x34c0ec405382c2 0xc7c3a3864310c2 0x34e13887551092))) (q (q (w 0x295225bccd510bd 0x20b225cc6170502 0x1e6433544bb8eae 0x227a260c3e11886) (w 0x27ea263c8b50b1a 0x39243b78e1903fa 0x13262ba818d0f8a 0x21721cbc581072d)) (q (w 0x17c226cc84f0726 0x12fc25e403d807a 0x121624285c889c3 0xbf2271c2ad1191) (w 0x15d41178577113a 0x146c19387f6845f 0x50423e860c85fb 0x5c45c5888e864f))))) (q (q (q (q (w 0x1396628888088fb 0xd02273c7f110d1 0x2b5c19143418996 0x1382274c2071132) (w 0x11d41e844e187f6 0xcc051886087a3 0x90c16c86288147 0xb6629984b48487)) (q (w 0x70e12582410385 0x24e418f874704a9 0xfc460c4241842a 0x21649880850de2) (w 0x32ba006c00d1451 0x129413385970c2a 0x96451e84bf0946 0x34404783008497))) (q (q (w 0x185c140408f8382 0x387c710875084ab 0x104042428181da 0x7aa020c9310042) (w 0x23943f882dd0112 0x338c18a83668113 0x7ae2338465078e 0xe4a1b3c4690779)) (q (w 0xbf407543c78792 0x126c3d5825b08d2 0x1d9c0c1828a81d7 0x3c30182dd0a62) (w 0x1c1c124853f0c2e 0x3e1a789ef0eba 0x1092006c00d19f9 0xb5c16d80f300ce)))) (q (q (q (w 0x9243148299025e 0x1d1a033c75d0dee 0xc9a097c8810f56 0x134446041838fae) (w 0x9aa16bc5ad04b7 0x8cc45042fd87f6 0x76c32342339022 0x76e1248617186a)) (q (w 0x2fa21f8c46f0141 0x84e59482131276 0x10961f085d51b7d 0x20b2232cbb308c1) (w 0x7544164185830a 0x6460c8882c83ab 0x20b203fc07f1059 0x7fc11a422d845a))) (q (q (w 0x7460e8882c846b 0x20b20c7c18f1059 0x844416407380e6 0x6560ff81948423) (w 0x20b2233c1ff13f5 0x28cc416436586ca 0xece1d9882c88eb 0x20b224dc4a11059)) (q (w 0x27cc41644a191ae 0x13ae0ff8c208947 0x20b2276c1ff1855 0x322441644f195ea) (w 0x13de68b882c89e7 0x2dda27dcd591059 0x335c41644ff83fe 0x142e600882c8a13)))))) (q (q (q (q (q (w 0x20b2287cc471059 0x348441645118ee6 0x146e0ff8ba68a2f 0x20b2290cdf31059) (w 0x392c41645259c02 0xff61fe882c8a5f 0x397a298c1ff14f1 0x33fc416453583fe)) (q (w 0x1516324882c8a83 0x20b22a6c6e31059 0x260441645518eb2 0x1566498882c8aab) (w 0x20b2139c2731059 0x604416411f823e 0x156e39d882c8303 0x20b22b4c6f91059))) (q (q (w 0x7fc0c942938526 0x147e28f882c8327 0x102a036c06d1059 0x7fc1c5440b83fe) (w 0x86010882c8717 0x20b22b6c7dd1059 0x9dc416407d80fa 0x15c6439882c84ef)) (q (w 0x105a2bbc1ff0b0d 0x2724416441783fe 0x25604a882c8af3 0x20b20fec1fd1059) (w 0x67c416457d956a 0x15fe400882c833f 0x20b2105c20b1059 0x107c4164047808e)))) (q (q (q (w 0x16002882c883f 0x20b20f7c1ef1059 0x306441640af815e 0x161e6e9882c8b07) (w 0x1a213ec27d1059 0xed4416406983fe 0x86610c882c83ff 0x20b20cbc1971059)) (q (w 0x114441643b58892 0x1146271882c8893 0x20b2042c0851059 0x8bc41644e38dc2) (w 0x106020882c845f 0x81a2c8c03310c1 0x3162046c091011a 0x35aa00ac0a9002a))) (q (q (w 0x10140c4459980f6 0x10407280848313 0x4ac092870c8083 0x15ec5bd86588257) (w 0x237c09186288b43 0x239416e8a528247 0x75e04881d68b47 0x14de2968e1f0a6d)) (q (w 0x127e231846b093d 0x215a23ec30d08f9 0x11f421445b78796 0xec59445bb8986) (w 0xed60a883b48077 0x1bdc0dc821f0405 0x5ec2b0875d081e 0x103e06787fc8373))))) (q (q (q (q (w 0x11a42dec47910c2 0xe4a2dfc2930786 0x173643185cb877e 0x1f8c186866d08ee) (w 0x16fc0bd880f0a96 0x302c2b0879711fa 0x219c432886b10e2 0x76a2e7c6611092)) (q (w 0x13342ee8c990b72 0x1e5c3da870713de 0x1d741a783d106fa 0x21c42b08c0b04e2) (w 0x219c432886b0f92 0xdf62e786611092 0x219443580a310e1 0xdf433080a390ce))) (q (q (w 0x7b41e1437d90de 0x1ed40ed8c98899b 0x27bc3ae870704e2 0x212443881db869e) (w 0x12e62c584b88b73 0x32622e7c66d0785 0x21941be85d30972 0x217a1bec66110e2)) (q (w 0x51428f84b9879a 0xa3a2eec8670b22 0x17963ae870702f6 0x19043f1801b0a95) (w 0x10040f483bf011a 0x5ec2c8866d10c6 0xd3c3dc875d0dee 0x159c322401b90ce)))) (q (q (q (w 0xf1459e84cf0cf6 0x1b5c368814f011a 0x164423482dd05be 0x1bdc13887b50eaa) (w 0x6c25c408d8eba 0x1794151829f011a 0x5ec3ae87070656 0x212443388710bba)) (q (w 0xdf42c884690cc2 0x1f2a00dc86f10ca 0x23609e87fd08de 0x32620edc1db1091) (w 0xbda0f4c86308a6 0x107c43385b9027a 0xa4214fc661050a 0x6e43ae87070492))) (q (q (w 0x162c424886702f6 0x76c43341b9853e 0x83c0f441db90e2 0x21c40ed82f702be) (w 0x21ac00d82851092 0x6e43786610372 0x196c32c8b311a21 0x54c3f141b98902)) (q (w 0x218c3c48ce5102e 0x219443588710a3e 0x1d54330866d03b7 0x1d7436182710f82) (w 0x7a642482150e6a 0xef41c981eb0f95 0x21ac438885f0f92 0x9c43aa886710ca)))))))) (q (q (q (q (q (q (q (w 0x162c0f482150e62 0x7a6142841f0cc2 0x219c0f5c17b0521 0x1d7438388490492) (w 0x1ff20f4c1e9053f 0x1d04195c68f027a 0x21c428f8e5d07b6 0x107c330886510d6)) (q (w 0x31c279437d850a 0xcc0a2837c8803 0x7a614f81e90b22 0x14720b0c16107dd) (w 0x19b428f886302aa 0x218a1bec8711092 0x218433684538b1a 0xdf442f8a050973))) (q (q (w 0x1d040f48285083e 0x219c43583db0e6a 0x9c43e0866110e2 0x37020f4c75d0d86) (w 0xf6e0aa8c4b17b2 0x23e20f4c29f03d1 0xe4c43144cf8ac6 0x326228ec8710f92)) (q (w 0x47c2a241e983d2 0xefc0a8845f0762 0x1e241c98463102e 0x218c33088710786) (w 0xa1452882930a3e 0x219c432824903d6 0x9c43e081e91092 0x1cd43ae86c30e0e)))) (q (q (q (w 0x7ae64c801b042a 0x17c22b3c59d0771 0x17041eb836b0a5e 0x218471c84108a5f) (w 0x11ac39e441190a2 0x167640b83b50ffa 0x7ac14f81450a3d 0xcc21241eb9932)) (q (w 0x15445c4425828a 0x19b41ed80791092 0x326400d81eb0cc2 0x147e0ab856c83d7) (w 0x1f841778bfb00a1 0x212c26c83bf0792 0x7a4336866110a2 0x14244a344d983d6))) (q (q (w 0x205c3f1827d05de 0x21c42628789042e 0x9c43e0886510c6 0x85439a875d0d86) (w 0x7ac336866109b2 0x397419544d983d2 0x1d042c8803310ca 0xa1420f84d9042a)) (q (w 0x326414f8c9903d6 0x13cc2f58dee8657 0x99c0b8841512f6 0x17a41fd8c3519de) (w 0x2a5c438829b161a 0x120433081b9090a 0x2124124832b03d2 0xd3c4f7875d0e0e))))) (q (q (q (q (w 0x1d0425c801b03d6 0x7ac433885f042a 0x3b200dcc99053e 0x10720dcc86300aa) (w 0x21bc432886308d2 0x25604a813c83d3 0x7ae40b813d8ffa 0x218c1de88b108f2)) (q (w 0x219443587c910be 0xd9c42f426790de 0xcae437886510d6 0x9dc501436790c2) (w 0x1b3220ac15501ba 0x83c17b87fd11de 0x11c385886110c6 0x107e142881710e2))) (q (q (w 0x13e4207c479081d 0x295225cc86503be 0x162c3308871001e 0x3e00d884910de) (w 0x30f226cc1790521 0x3c64c44f382ae 0x12542d0865a801f 0xf8c70282b28a13)) (q (w 0x14de29b886287c7 0x79a2b6c01b1092 0xbbc1fa41e78af6 0xfd65658ceb0f76) (w 0x1f043aa866103b5 0x1cd43ae86c304e2 0x29c00441db842a 0x76c2b681450afa)))) (q (q (q (w 0x76e1a789ef0036 0xac432d81e70cb1 0x1fec24a83e302de 0x534430840516fa) (w 0x6c0078851109e 0x154c2d441e78cda 0x14841ba857f00da 0x1d040f3406d83aa)) (q (w 0x2184336821503b6 0x1744036800f029a 0x21920edc01b0cc2 0xdd633081e78a3a) (w 0x25140a184f30475 0xdec2d3803f0086 0x8ee33683748087 0x8446be437b83b6))) (q (q (w 0x6dc33380f10286 0xa142a080430b52 0x6c1a789ef0a6e 0x19842e8866d001e) (w 0x21242c88033028a 0x1672021c1db06f6 0x10141a088651502 0x21c400480a710c6)) (q (w 0x60c3c0886100da 0x3c424824914a2 0x138c184866d0cc2 0x1b600d804306d6) (w 0x29e44d83b50291 0x10e02184a100da 0x101402a8b7d0279 0x2194438886301da)))))) (q (q (q (q (q (w 0x3b610a874100db 0x10c1ba88490b22 0x320a021c66d0cc2 0xefc3fe8b4d13d6) (w 0x218c1e18393093e 0x198400d886510e2 0x21c414088628307 0xd3c38389ef09b2)) (q (w 0x212412485910eba 0x14fc2c5818303b7 0xdd40c1c6610036 0x14fc2c5804303b6) (w 0x10e33686610036 0x125470c82b30665 0x19b433084110423 0x3c02181e10baa))) (q (q (w 0x198407642818036 0x784430866d0502 0x29c00d8043001e 0x3c021801b03fe) (w 0x11c0368860814f 0x118c0fe8cea8503 0x218c0e983430b36 0xace4328871008e)) (q (w 0x6a184c3951acd 0x10c33686610566 0x522159c0a7001e 0x38441cd889b0612) (w 0xfd402884490f76 0x74c2cd85a51596 0x29c15981450066 0x6c02185750cc2)))) (q (q (q (w 0xac41d84051801e 0x118c2c08e1902de 0x218c1c98343077e 0xa1411c857510ca) (w 0x10c336800f0036 0x15dc2b38aca814f 0x226c6ab83e500ea 0xcc2ba85d50422)) (q (w 0x74c1aa856c8423 0x29c01985910422 0xa14336804300a2 0x10e330800f0036) (w 0x14633080470035 0x218420283410b39 0x218c12484c500a2 0x1984424886510e2))) (q (q (w 0x19b40c140518cda 0x131409c405180a2 0x219443888630ada 0x14411d40a790c2) (w 0xad424380a68273 0x19b438d863d1b0e 0xefc09882310a0e 0x15d45aa85c316ea)) (q (w 0x3c14280510272 0x5a40b686610036 0x3b442440438086 0x19b402185910cc2) (w 0x6c29f858b03b6 0x10e33680430cc2 0x21241ed81b910e1 0x19b412688610cc2))))) (q (q (q (q (w 0x14600d800f0086 0x2184053c18910c5 0x3b612480470cda 0x178c1038ad70755) (w 0xfbc1df834d1636 0x1ecc40b81551b82 0x1cc4076866d10c6 0x8543c886f70d86)) (q (w 0x217c12482710eba 0x6c424887110d6 0x14400780430cc2 0x14b46dd879c80a3) (w 0xec47338079035a 0x21c41248e6302aa 0x4b430a82851092 0xa3470c8da10e36))) (q (q (w 0x6c2ba8bf90cc2 0x6e0218051001e 0x16443368249014d 0x3264007801b1092) (w 0xbdc04f849a801f 0x5c4067817509ee 0xa2c148887d032e 0x8443d8739003e)) (q (w 0xa1452880410cc6 0x924007875d0e0e 0x185423182fc8037 0x7643a2842d0c0e) (w 0x99c435885f0e6e 0x27bc138875510ca 0xa1400d8663069e 0x10e4248249001e)))) (q (q (q (w 0x14607881090435 0x2944072845908b9 0xd5c270409f801e 0x1cdc3b48ce30c0e) (w 0x21c4435885f10d2 0x27bc138875510ca 0x27c12c8a3d069e 0x3c3ae870700a2)) (q (w 0x27e02188490492 0x30bc09d806f0189 0x11401b8def13ce 0x65c0b880d702ea) (w 0x9f400f829110fa 0x3c416a8079076a 0x6dc43d86670586 0x1c1c1428a510042))) (q (q (w 0x924007875d0d86 0x79c04f80431092 0x1d12010c043013e 0x924019834f13de) (w 0x10e200889a806f 0x198c028854d0286 0x840a28849006e 0x8942674021801e)) (q (w 0xf2c1bb835b06d2 0x12d43b4861f0c3a 0x21a439b81d90fc6 0x219c438886b10be) (w 0x1442b88259147a 0xa1442486630526 0x2a7201bc021001e 0x28bc30a88610fae))))))) (q (q (q (q (q (q (w 0x6c424409f8c06 0x27c30b886e8037 0x218c434873703b2 0xd3c4f7886710e2) (w 0x8400782850036 0x6e4248249006e 0x23e204fc48104d5 0x2a9c0bb861b0622)) (q (w 0xfec217809f10de 0x181c30a85b10b5e 0x1cdc0ec83ed0e8a 0x219c435885f10d2) (w 0x27bc12487b9050a 0xcec19740c5869e 0x312076c15b04ea 0x212401b8021001e))) (q (q (w 0xaa4434401b8036 0x21c4435885f10c6 0x5fc505402190ce 0xdc42a38409033a) (w 0x12d415c86070c3e 0x21a439b81d91cba 0xa14433887110be 0x92412c8a3d0f72)) (q (w 0x33f201bc34f13de 0x1cdc0f880d10bb2 0xa14433886b10d2 0x1ee43ae86f71092) (w 0x3c12c8a3d069e 0x7a4430401b8036 0x10b2062c2930356 0x31442f832b0b7a)))) (q (q (q (w 0x9c43aa886b10ca 0xf743bf40c590de 0xc341fd8464825b 0x3e41e583a513c6) (w 0x350433187e306be 0x21a420a80ed102e 0x6fa07cc85f10d6 0x254331813180aa)) (q (w 0x4b407c83490ffa 0x14f4142886f018a 0x1cc442482490036 0x31600782150e6a) (w 0xc9c231805909f1 0xa4c05340598282 0x2cec02c80a790c2 0x16613887550492))) (q (q (w 0x3e619c82871a81 0x14fc18e835f1a81 0x4ee0c48d408273 0x3e44c186df0272) (w 0x10b46718431071a 0x219402c885f0f92 0x9c43c887550492 0x16643582150e62)) (q (w 0x29e124824d014d 0x198c3a9830d050d 0xefc0ad8ac11a82 0x12044a885230a4e) (w 0x164053885f1626 0x16409d886080b3 0x92400d853d018a 0x16600788691092))))) (q (q (q (q (w 0x205c09582cf1a81 0x21bc1a487fd012a 0x29e2c888490492 0x29c2c882490275) (w 0x10a02cc84900b2 0xb9c3fe404380e6 0xa4c40b87c9012a 0x2194140886105ae)) (q (w 0x21c4435804710d2 0x1f043aa80590036 0x3c10a874104e2 0x4f403c40a79092) (w 0x3c43781870692 0xa3429140c580b2 0xda42af818d167e 0x15c442f87e30796))) (q (q (w 0x31433980510526 0x21c4435804710d2 0x16400d800f0a7a 0x29e05388490492) (w 0xefc0c6855f06d1 0x14403640c59b82 0x51442480430286 0x1b610a87410b22)) (q (w 0xa4c0a184591af9 0x2124124867300a2 0xcc0a2801b0a7a 0x29c007875d0e0e) (w 0x1d4203405180b2 0x10741c4812903d2 0x904430837909f2 0x9c43aa81ab0956)))) (q (q (q (w 0x21ac432886f07a2 0x218425c881680b3 0x16442f832b00ce 0x6c29e886f15ee) (w 0x1d7438382710eaa 0x3c43486290532 0x16602888490492 0x118c0a0818910c1)) (q (w 0x198c431824b063e 0x16bc60240a790d2 0x10c4125812909ae 0x1f242168ce301f2) (w 0x219402c80a710be 0x28f413887550036 0x704435867504b2 0x21a431482d50532))) (q (q (w 0x1444248249001e 0x4dc074834680b3 0x5540298ac10d96 0x205c3a784ef04be) (w 0x4b457b885f00ce 0x1d74383828510de 0x18a416a829901e2 0x152033c24910d2)) (q (w 0x1f8a053c3db0cc6 0x218c02a85b700a6 0x19c053885f0cc6 0xa6431482d500b2) (w 0x854398886b10d2 0x2124124800f00a2 0x1f8c1e9882e80a7 0x884258405990d6)))))) (q (q (q (q (q (w 0x217c24b83c1085a 0x1640ef886116ce 0x9c43c8875510ca 0x90c3ae86c304c2) (w 0x92431482dd01e2 0xa64435805310e2 0x144007884910d2 0xfec25e886281d3)) (q (w 0x2c2c50e84bf094a 0x217a07cc35701e2 0x4a61ed83ef0ad6 0x3a40aa80f910de) (w 0x70414c85ad0b2e 0x21ac434887104c2 0x1b0c13887c10f22 0x28f41a789ef0eba))) (q (q (w 0x924007805104b2 0x260a029c0531092 0x72c3558619066e 0x3ec6168bc3078a) (w 0x198c43180fd0496 0x1d04138875508d2 0x9241a789ef042a 0x1ddc0b282e481d3)) (q (w 0x350471080010e2e 0x19c43240018cea 0xb54000863f01d2 0xa64314812309b2) (w 0x21ac43482490382 0x1e4400d853f1092 0x1443ae870704e2 0x60298591001e)))) (q (q (q (w 0x6e34786d5029d 0x2cf40d0830f02ce 0x1f24637841306b6 0x21ac2d6859110be) (w 0x1645b38059010e 0x1d0413887910eaa 0x4a44324067842a 0x165c07c886f00ce)) (q (w 0x16b413080f105ba 0xa6431481230486 0x21a443882490382 0x1f043c8884910d6) (w 0x27bc3ae86c304e2 0x14412c8a3d069e 0x40298145001e 0x1892028c65d0003))) (q (q (w 0x14e1d6831f0866 0x19e192838f0299 0x3942074c4470b05 0x16fc43740f98446) (w 0x2bf442f412390ca 0x219443781230ac2 0x21ac434886710e2 0x3c02882710f22)) (q (w 0xa4c25583c28247 0x48c028886510de 0xcac02388608257 0x48e02881230256) (w 0x1dc2cb83570bb5 0x21bc2b085ad06d2 0x1bdc3c8886710e2 0x28f41a787b90eba))))) (q (q (q (q (w 0x21a40e0886b04b2 0x2124007805104e2 0x197c2d140778246 0x14fc095c87110de) (w 0x28f4435886900ee 0x9c412c87910f82 0x2124000812310ca 0x50a03bc00f00a2)) (q (w 0xd2a074c04301d2 0x7b413b8863010a 0x21bc16b8469102e 0x514435887110ca) (w 0x9c43e088690b22 0x51400780e88247 0x2124000812281d3 0x48e03b800f00a2))) (q (q (w 0x1dc02880a310dd 0x21ac095886480ef 0x1f0451e80770a7e 0x48c13882590f22) (w 0x144424800110d2 0x54c3c74077801e 0xa14149804110c6 0x7b40f340a3801e)) (q (w 0x1f0416b88170146 0x212400082710eaa 0x21c4007886910d6 0x1f22051c86500a2) (w 0x11ac17383c30526 0x25402387fd10c2 0x1d543e082d7102e 0x21a4435884904e2)))) (q (q (q (w 0x21940288871001e 0x11ac1f440a38146 0x51404a80410ffa 0x1f0416b88170b22) (w 0x212414280a304e2 0x21c4432800f10d2 0x22091c86b00a2 0x50c22e80b50322)) (q (w 0x205c091804304ee 0x51413887c105ae 0x21a443588490146 0x21940288871001e) (w 0x35cc3d680528147 0x88410f81670db6 0x1b0c0cc8a07047e 0x9c43ae8c0d0f22))) (q (q (w 0x1dc31f800110ce 0x14443885ad10ca 0x212405181c110d6 0x14a091c00f10d2) (w 0x8fc38f87ad0cbe 0x1d7460686c30a66 0x4091853f0382 0x21ac03b863f1092)) (q (w 0x144438800f10d2 0x6a029c0a310ca 0x87c50581670636 0x6641fb802d0442) (w 0x1c1c2c8817b0602 0x6e10a87410eba 0xeb40e5842f1711 0x2df434786051ae6))))))))) (q (q (q (q (q (q (q (q (w 0x1d9436a814f08d6 0x165c043801b0a66 0x28f402c82d7047e 0x1e443e086c30e82) (w 0x85412c8c0d0eaa 0x14c2c882710eba 0x21942d680a30382 0x4435886910e2)) (q (w 0x18fc00780511092 0x7b4081401b80ee 0xa140ac80950082 0x6c4248001001e) (w 0x55413b808c80a7 0x7b443182c7102e 0x219c02982f70752 0x21ac00d88490002))) (q (q (w 0x1f04437887110d2 0x1cd43ae86c304e2 0x14e0078285042a 0x1de40b82c70179) (w 0x130a043c869012a 0xbdc214846f08fa 0x2184043c0870ffa 0x1d0439a8053008e)) (q (w 0x8543e087070d86 0xa1443782710eba 0x21c400788490002 0xb1c40b40a380a2) (w 0x48e14983db10c6 0xefc24083df10c1 0x55425f8dc10a4e 0x7b44318103057e)))) (q (q (q (w 0x2124433812310be 0x144438886910d6 0x1f0400d80a30002 0x1cd43ae86c304e2) (w 0x312095c00f042a 0x40c1f681550a5a 0x48c02381ed10be 0x1f0436187350256)) (q (w 0x2124138875d042a 0x21ac02888710b5a 0x28c000800f10d2 0x9dc04240a38036) (w 0x296c04440c582aa 0x7041a687e3105e 0x1f9405e40898b5a 0x224073812b90be))) (q (q (w 0x16b42cb8357025b 0x6c000886f10e2 0x1bdc3e0879104ba 0x21ac12c8a3d0eba) (w 0x14413888690382 0x4de0518849001e 0xf3c03080f70831 0x134c3f885df067a)) (q (w 0x1f8c17f8685048e 0x98440b834d105e 0x6c1ed80e700f2 0x1bdc13887c10f22) (w 0x165c1ab875d0d86 0x21c42d688490382 0x28f4435886900a2 0x3c051813704b2))))) (q (q (q (q (w 0x21ac43488710256 0x96451e80011092 0x186028800f0146 0x1f0438386c3010d) (w 0x9c43ae87410e6a 0x21c4029886f042a 0x16444248001050a 0x14e007805100c2)) (q (w 0xaea051c00103d9 0xefc3f18a5f0116 0x218c0818dc107de 0x1cd4091885f0146) (w 0x1e443e086c30e62 0x21c4138875d042a 0x6c424886b10d2 0x3c0288061028a))) (q (q (w 0x4b4437405380a6 0x9c43e0879104ba 0x165c1ab875d0dee 0x28f40e0886b0b5a) (w 0x49407a40a384b2 0x21c403c881705fe 0x21c4051812901ef 0x21a4138879100a2)) (q (w 0x6c424800110d6 0x3c0298061028a 0x161c17b8e608003 0x3c14282ef0a3e) (w 0xb0a00dc0011092 0x189a028c1bd05b6 0x217c1e488190cc6 0x189c12080d280a7)))) (q (q (q (w 0x21bc0cd80530526 0x1d74383801b0fc6 0x6e000804b001e 0x6c029c0950efd) (w 0x6e4248249050a 0x395c14886c10e55 0x11a42c18171003a 0xcc2c880430286)) (q (w 0x3c124801b028a 0x1974432886f1092 0x15426e81be8037 0x83c0af815907ba) (w 0xa14124877e80c3 0x4424801b00c2 0x122c4da401b801e 0x174c0ac83911a3a))) (q (q (w 0x6c32e40618cea 0x1d1c12588628037 0x70406788610cc6 0xa6443782151272) (w 0x2124124862905aa 0x28e00788690036 0x1adc19b835d0e45 0x2f0c2548619078a)) (q (w 0x30b412580fb01fa 0x13643318863080a 0x21bc051859108d2 0x85439a87410382) (w 0xd3c4f7875d0e0e 0x92431482d50532 0x3c434801b1092 0x223c6c488668147)))))) (q (q (q (q (q (w 0x30d423c817102f6 0x14f405182f70ffa 0x1c1c4378849050a 0x6e007801b0eba) (w 0x355c1f2801508ed 0x219400d865c802b 0x28e160875c8037 0x6c03082f70cba)) (q (w 0x6e00082851092 0x52030c51f0291 0x77c0a9801580ea 0x3ee58e857281a7) (w 0x69c2848b390931 0x146c2bb85c50092 0x1262ba85570816 0x129c01780ad0201))) (q (q (w 0x1b6c0de82b70cce 0x36743d487ad0d92 0x1ff4145829d0542 0x18fc33a8121012a) (w 0x181c434875d0e0e 0x27bc124800f0e6e 0x1b6a017c01b069e 0x68c6ce87ad00a2)) (q (w 0xbc40b80a304de 0x21a404988670e6e 0x1b0c31f8675001e 0x27bc12487b90eba) (w 0x1974424801b069e 0x30d414d8d86805f 0x155c0b781710c6a 0x15d4025853d0a82)))) (q (q (q (w 0x1c1c007802f0cba 0x6c00088490eba 0x7040bd800c805f 0x1ee443488670e6e) (w 0x361a78259147a 0xbc4248675001e 0x375c024404b8cba 0x3c142802f0096)) (q (w 0x24a00dc01b0002 0x924017c86f1a4a 0x12e007801b1092 0x10f416280ad0d69) (w 0x11ca028c249050a 0x19ec18f85190706 0x1dd46d7817f00a2 0xa9c0b386d70d72))) (q (q (w 0x12d4303828b0346 0x219c39b88710c3e 0x174c43488650126 0x1b0c38382710eaa) (w 0x96451e87b90eba 0xd3c4f782490c7e 0x400d804b1092 0x19e467e404b801e)) (q (w 0x24c39b800d0c52 0x92412c8a3d10d2 0x6c036804a801b 0x360078849001a) (w 0x185404f803710c1 0xfec091828503b2 0x21c41248607005e 0x3442488690e6e))))) (q (q (q (q (w 0x1d7436182710f82 0xd3c4f782150e6a 0x10da006c00f0036 0xa7c006402f82aa) (w 0x117c01e8272801b 0xf600681ec806f 0x218c23c82c703d5 0x7b4025c8710786)) (q (w 0x1b0c13887c1001a 0x212410a87350eba 0x14600d800f10d2 0x5bc3f1811f042d) (w 0x25411482ef0762 0xefc40b845f006e 0x218c40c8463058e 0x21bc0f6865f0786))) (q (q (w 0x21a4432887100a2 0x9c43e0800d050a 0x85439a875d0d86 0x4424800f0036) (w 0x218404683cc806f 0x314109827710be 0x218c163881702aa 0x219c4348001007a)) (q (w 0x9c43e0875d0d86 0x6c10a873510e2 0xbc03b4051801e 0x21a4438805110de) (w 0x1b0c13887c1001a 0x6c10a87350eba 0xdc028c001001e 0x34c3f140379092)))) (q (q (q (w 0x7e4047885f102e 0xf4431839301fe 0x21c4361800110ca 0x21a443380d1043a) (w 0x1d7437b80371092 0x2a203bc00f0036 0x56c4318a6906a2 0x2c6c07f83f30bc2)) (q (w 0xbfa046c05d10be 0x24e03c808f80aa 0x23426083db007a 0xc0410e805d00ee) (w 0x21a443381c101a2 0x6c3ae86f70002 0xde01b8849001e 0x218c078850510bd))) (q (q (w 0x7b40a180410cbe 0x85439a82850086 0xdc0078869028a 0x2f201ec00d10ca) (w 0x1f8c00a885f01fe 0x344180821d0116 0x2124433803d0382 0x1d7437b800d0002)) (q (w 0x3c4348033028a 0x144424400d806e 0x13040464015801a 0x344180821d00ba) (w 0x212443488670382 0x6c3ae86f70002 0xf600a800d001e 0x21a421b84db0125))))))) (q (q (q (q (q (q (w 0x3c00d80011092 0x5140068015007a 0x9f43f1400d806e 0x47442f81090792) (w 0x9e402587470526 0x9c43e0875510ca 0x85439a875d0d86 0x924029401590de)) (q (w 0x21c4378285083e 0x21bc0238861002a 0x1f04006884910e2 0x1d043ae86c30e0e) (w 0x9c443482150e6a 0xa14007801b0002 0x191419e856e802b 0xe1442f84ab06f2))) (q (q (w 0x2bdc3c186b90ef2 0x42e982490c2e 0x1ed43aa800d0a7e 0x8fc38382710f82) (w 0x21243ae86c30382 0x90201bc01b10e2 0x141201ec00d0cbe 0x11a40fb8303015a)) (q (w 0x218c1e184c508e2 0x217c1e0850103da 0x9c43aa8037007a 0x6c43882150e6a) (w 0xbdc0af8260806f 0x6c14280a30492 0xf64248001001e 0x1e417f81ed00a9)))) (q (q (q (w 0x2cbc42483e10ec6 0x4007801b001a 0x91c58d81348083 0x1dfc1df83f30856) (w 0x57c3b1830b10c2 0x2dc0aa81270426 0x10442f81ed10c6 0xdc4328b2f007a)) (q (w 0x1b0c006884910de 0x21a410a87310eba 0xa14007801b0002 0x2540304015802a) (w 0x414280e905ee 0x1ff41078862806f 0x92430b83490162 0x21c44378037010e))) (q (q (w 0x1f0400682851092 0x1d74361870704e2 0x410a87350e82 0x542c8800f0036) (w 0x19f404883c4806f 0x1b542cb84e7029e 0x282c0b380310056 0x18a457b84d90f06)) (q (w 0x287417080a1015a 0x1f0414c82490c2e 0x27bc38386f704e2 0x8fc12c8a3d069e) (w 0x1b0c01b88690382 0x21c4424800f0eba 0x21bc43284690036 0xe82015c0150b22))))) (q (q (q (q (w 0xa8c0b9888f0342 0x1b7416c86d88063 0x115a025c6cf0da6 0x18840b38721066e) (w 0xf1434185b50b66 0x1f0416f84d104b6 0x8fc10a874104e2 0x11a4018875d0d86)) (q (w 0xa942dd40518382 0x8543a0875d0e0e 0x75c32f83c480a7 0x12c0288053029e) (w 0x2194234802b0062 0x28f437b800d0a7e 0x21bc00a859104b2 0xdc43481c1047e))) (q (q (w 0x2124007875d0d86 0x14a015c01b10e2 0x2dc0af87fd08de 0x10442f81ed10c6) (w 0x21a4437802b007a 0x1d74361800d1092 0x542c8800f0002 0x205404b4015806e)) (q (w 0x2e6c3c0885e8057 0x1f8c1df83c91596 0x11041778bb705e2 0x38646c3824f08c6) (w 0x31140b88c350536 0x1c1c2ba82850a7a 0x36b434040318eba 0x33ac1df85ab05e2)))) (q (q (q (w 0xde13887c10ede 0xdc0fe84630999 0x3201bc86510e2 0xf0a01ec01b008e) (w 0x7b4020c7fd08d6 0x1e401e8861012a 0x3400a8031006e 0x3c00d80011092)) (q (w 0x6c036403190ca 0x7fc11740378062 0x52404a889a807b 0xc40198037007a) (w 0x3400d8001050a 0x11646224031802a 0xa3a01bc53d0492 0x115c14d830d15aa))) (q (q (w 0x118c430862f1b0e 0x7f456d8a9f02de 0x1db463f8455045a 0x15d401880370642) (w 0x1d74383800d002a 0x442482150e82 0x1642018c00f0036 0x19f440c8513095e)) (q (w 0x5cc0bc86b9089e 0x21943f88203005a 0x33ac1df88e3043a 0xf542d585b31596) (w 0x14f411f84b519fa 0xc429a81c10a5a 0x1d5437b86c3147a 0x21c4138875d04b2)))))) (q (q (q (q (q (w 0x4142884910d2 0x54006800f0036 0x1134246875a8003 0x20ca006c3bf144a) (w 0x562b4800f8002 0x11741b2837301c1 0x2942a38171061a 0x22ac37a88a511aa)) (q (w 0x12ec0d488a71146 0xd3c3dc8a51001e 0x10ea00dcc99002a 0x6e00d800f0976) (w 0x5429e847f1065 0x20e2016c01b0002 0x12ac32e81ed0366 0x6c016883b108a))) (q (q (w 0x6e00d80c90002 0x85439a87270219 0x96451e834f13de 0x1cdc3b4402d880a) (w 0xc6435886910e2 0x218450983570059 0x2944434873701be 0xa54694841c806f)) (q (w 0x1142068517019a 0x37c43085111426 0x294441b8d410cc6 0x11e0728a16807b) (w 0x37c50983570061 0xf45288259147a 0xc60078837002a 0x218a01ec19f0ab5)))) (q (q (q (w 0x12e43487e30156 0x58c31684f511a1 0x18c06682970172 0xdb417a82cd081a) (w 0x261c01e80450072 0x284c2888007021e 0x326429c842701be 0x3c41b865d008e)) (q (w 0x6e00d803114a2 0x6c018c0c9001d 0x21408789868037 0x6c00a8033028a) (w 0x10c2c185588073 0x20cc01c818f0ad2 0x6e000801b028a 0x1f0400d866106f9))) (q (q (w 0x85413886c30e6a 0xf201ccc990eba 0x10e248869b0106 0x10c1828b590661) (w 0x10e40b783bb0772 0xe425d801b017e 0x161414a87128087 0xffc25985230f76)) (q (w 0x2406c8a1312d6 0x10c33980e508ba 0x6c22880390976 0x1f5c21c88248087) (w 0xdc6a040518902 0xe400784bb1092 0xdc03c8186806f 0x6c52880c50086))))) (q (q (q (q (w 0x27d201bc039001e 0x83443840439a1e 0x2e430a886b10d2 0x1142068063052e) (w 0x1e406f8a130a22 0x197452880c5008e 0x6c00784bb006e 0xc2a00dc0310072)) (q (w 0xde2428b3916e6 0x34b432b858f0cb5 0x284c2d3859f0a2e 0x20dc2a282ab006e) (w 0x7d201bc52f0cc2 0xeec1ab85930b56 0x35b201cc3e10cd6 0x10c022845b0a2e))) (q (q (w 0x6c33184bb1426 0xee41b6889080a7 0x6c029805707ae 0xb445240538976) (w 0x27442886f5112a 0x12ec4308a1306ae 0xb60238a5101be 0x1ce42f6868b149d)) (q (w 0x22141bf83fd068a 0xb41f0866b0a16 0x3c00d8661008e 0x11c339402d94a2) (w 0x3c016801500af 0xdc0298672802b 0x294400a8451008e 0xf200ac00f0036)))) (q (q (q (w 0x6c1fe816f0452 0xde4488042805b 0x6d4031839f0615 0xb406f8a1306da) (w 0x12ec29c8047006e 0x54528801b1932 0x5600780c9001e 0x285200dc3e1022d)) (q (w 0x20dc016c0df0b32 0xefc3344037801e 0x14e06d800e807b 0xc4c2d7835d0b2d) (w 0xa4072846f10c6 0x62c00487fd0636 0x37c43080d5019a 0x21bc433886910d6))) (q (q (w 0x8543a0803706c6 0x3c00a8259147a 0x17403a8226806f 0x3c06d803680c3) (w 0x1b606a841a806f 0x1972016c02d001d 0x28f426080390e6e 0xb4036886904b2)) (q (w 0xdc1d1809d10ca 0x308a016c053001e 0xc944a6849d06ae 0xc3424e40378382) (w 0x173a01cc53d1786 0x219401684ab0cc2 0x11c007406d90de 0x28f41df803680ef)))))))) (q (q (q (q (q (q (w 0x96417888610dee 0x21a4431841d0eba 0xb425580151092 0x2194437807700da) (w 0xf0a03bc1ed00db 0x1b401684ab0cba 0x1b6432886f00ee 0x153c40b81550f61)) (q (w 0x36c4318871080a 0x19b4430884900ef 0xb4036866104ae 0x2e8a041cc99001e) (w 0xd342a4815b07b2 0x541b180770742 0x5c41838861008e 0xb429e88d30b12))) (q (q (w 0x20c03680859092 0x118c01c4087801e 0x11c339886304f6 0x1bdc51e803710c2) (w 0x8543ae82590e82 0xb41f0801510d2 0x3c03680871092 0x353c07340378106)) (q (w 0xd8c43880890b5a 0x212400a886b10d2 0x1f0437b8a3d0073 0x1d7412c825d0f22) (w 0xdc32e808304e2 0x23c434404780da 0x2cbc3b180791092 0x197402383e103da)))) (q (q (q (w 0xb400a8083006e 0x17fa016c86f00da 0x11e1658037819a 0xac42e406d8296) (w 0x32642c8807700f2 0x19840a286bd0cda 0x4016883300da 0x4cc1a980228057)) (q (w 0xac42d889f118e 0x19842c881450d7a 0x4419866d1932 0x214036402b805a) (w 0x401688330056 0x1dc32e803880ef 0x1e443e086f7147a 0x9c43ae825904ba))) (q (q (w 0x4419802b00da 0x2852015c86f005a 0x1b4015801b00f6 0xb40a2883301b6) (w 0x371434a401b8002 0x5bc2e38b551bea 0xb65cd83b88057 0x349c1ce809b0b91)) (q (w 0x2a6a01cc3e10746 0xe642d583571a5a 0x11ac39540778846 0x243fe80e50107) (w 0x37c43080d5019a 0x8543a0883710ca 0xb2c40b4085801e 0x2260428c98810f))))) (q (q (q (q (w 0x21c416b808700b1 0x54424886b10d2 0x9c443287910f82 0x214044800f0cba) (w 0x19b42e68b4c810b 0x219441b88710012 0x3c06a800f0cc2 0x2262358892810f)) (q (w 0x3a011c6270045 0xabc61f408b81be 0x46c34f85311a56 0x37c17883bf0a2a) (w 0x118c0438837002a 0x198c1d1809b1646 0x236042801b001e 0x2ab45a4874d0055))) (q (q (w 0x2c8c29e808d0aea 0xe8c04d865d0cc6 0x21c00d800f010a 0x21c02b800e8057) (w 0x172c34f40578056 0x37c43888630012 0xac02b81ed036a 0x354042800f106e)) (q (w 0x414714408d801e 0x1b0c0b781f9102e 0x110c3af8bbb087e 0x2894006862d0eb6) (w 0xb40f6886310e2 0x212443480090836 0x15d441b80150746 0x7b4061802b03ba)))) (q (q (q (w 0x2184007808700ae 0x6c042808d03c2 0x36432800f01aa 0x1b0c43887350f11) (w 0x205c33087c1042a 0x218c1ed80c10eba 0xae336801b1092 0xcd415e4057801a)) (q (w 0x21840be805f04da 0xe843f8830d0662 0xd343f183b701be 0x1bdc073843900c2) (w 0x1d741ab838710e2 0x20dc15b81c50846 0x20cc434836310ce 0x6c000884910d6))) (q (q (w 0x15e0068057002a 0x3cc128405f9932 0x3d417f8629086a 0xf6c40b8079041a) (w 0x2124435886910e2 0x6c31f80150002 0x17c042c00d0cba 0x14403b405780ae)) (q (w 0xac339886906c6 0xf8400d801510ce 0x3402b801b0072 0x14c43298c3e8057) (w 0xbe45428b9b149e 0x6d406f8a9b0d3e 0x20dc32e8c9903da 0x15c1f0802b001e)))))) (q (q (q (w 0xae00d800d002a 0x19b4438878910c5 0x6742f140398cc2 0xee41d0800b077e) (w 0x56c16d8357069a 0x3504362810d0d2e 0x14fc00080a718a6 0x21a403083630f22)) (q (w 0x85439a86c30072 0xf6c40b82710f82 0x2184435875d0dee 0x6c006802b049a) (w 0x358a005c0151092 0x21c4130820d0bf6 0xe4434800b00f2 0x1f0439a86c3147a))) (w 0x8543ae8259102e 0x212443583db04e2 0x2e00d800d002a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(2,8892371074009248358446),(5,1080977722505584672),(6,123159195369504),(7,1523894),(8,1121523315909451977),(9,1139532211961094177),(10,13893058606),(12,102814136262769),(13,16644694202),(16,896344759624742164816830513267),(17,65892213071115576970764314),(18,127005874872366),(19,515043508537341656271311437958),(21,126457730252832),(22,76171219020335036124225678),(23,136905372737693),(24,15503671342),(25,1761313),(27,123157584511009),(29,72846082648517507166765170),(30,932323193627697223),(32,9298140881437774766112),(33,579425459663930110096941596806),(35,123157584420897),(36,76473745654668521614262319),(37,579421830155952271253500723232),(38,933994),(39,136901748514995),(41,1523847),(42,119857236893723),(44,111230030490288337657274415),(45,8523359635189950996526),(49,1728719),(51,1121523315238363278),(52,8855473083357954768943),(54,123159195344929),(55,131953543487632),(57,9731956782),(62,8486434621845811585070),(63,9597673518),(65,103371201321300480488038425),(66,8855491111505326129184),(68,100611824230487),(69,1761466),(74,10537345070),(76,123709823811729),(78,1117019163707097185),(87,74961924054142260064706606),(89,104576695600647841765367834),(91,47152313304554536801099823),(93,623996741244247920398138277975),(96,3383355),(100,15503646766),(114,14698537099),(117,58491143595847221928563082456961048608),(118,139103322169489),(119,108208048162776981355307078),(123,623978000606336855388887310369),(124,91278068826993755846729745),(125,36271907132028932963270696),(127,8485984209099603533871),(133,109416273159295822887477290),(137,8634112174271494742030),(142,138548934877277),(151,7140032177226632345205983198953504),(152,70730204191755524509687867),(159,1121499123834781831),(163,70727916345067194701799471),(174,70730646931632093450600495),(175,132506251927705),(176,136904298438801),(192,932347938344099886),(194,100616656707630),(195,9298276037814301646908),(197,136349643104326),(199,127005875298350),(201,76171219020307545581469743),(202,1035920284480225327),(215,85772108693537),(216,9298140883638408863804),(223,8634058128876406464538),(225,284758549830683712087677796358),(226,4612203994514123972650),(227,4612167953620597448730),(228,102815948431406),(230,1058441029919817774),(232,102815813951534),(233,623997044324473768516387455091),(234,129204093018158),(235,91277847348960285098778641),(239,14429692049),(241,1015922),(242,5111763977949877277288990491984078),(243,9298240000220116664352),(244,1117015867520868439),(246,1794162),(247,127005002620974),(248,108207494967663784778072111),(251,481935743771099215),(256,3288653839),(258,1360113478899417102),(260,1360112928808026126),(261,623997044324487282064853655598),(263,132506252435609),(265,1085491219684130973),(266,428),(267,927794855726546961),(268,833264898251276334),(276,132503030833198),(277,9298276008122253205596),(281,846827157241300861127171514455),(282,797231703320035375),(283,3394610777814538248221),(290,1085497268138287153),(298,309521584070644009649404862496),(300,416),(302,424),(305,139094328467531),(306,15052980063343929983001),(308,14429937710),(310,5839142982),(312,413),(314,139103322177681),(315,87971467452462),(316,1117015858729320480),(319,13872514559911175979096),(321,8486322022506594091054),(324,1396146674501828646),(326,9298280537015010918515),(328,170427993702438),(348,13355924648407215857675),(349,12322906976431257542670),(350,34759827421229969580310534),(356,60154585300451411963409791226657194010),(357,12282208401),(360,544988887400054809),(369,8486484171882576412759),(373,106389051186294267465375761),(374,13577938674006771957840),(377,563003285842837578),(379,136351656902713),(380,4746653366473757432139193024839814),(384,463901001343385614),(395,9187564043226247192749),(399,53332488683552),(401,12322933991431280402446),(422,131951059410991),(423,420),(428,4243215057748501389391),(432,616564265231168433073143865382),(433,128655343083563),(435,9150666047630171815968),(439,8265123198468243742780),(440,517972787932479526),(443,4612194984014454849553),(444,544988887132012576),(448,563012083009585200),(453,8523413693780991590447),(458,136904768463029),(459,9187564043225643221106),(466,1504246261309063238),(467,12618694466434170249307),(471,508963937799495697),(473,129203757473838),(478,508960090113040416),(481,1135026959375073312),(483,4612122917624323768337),(486,56630755123279),(493,136904298848413),(499,463901001410535438),(501,4169428079254035374094),(503,1121520013012082833),(504,544998782669348889),(508,34760565381073707878440974),(510,1085468126852767790),(513,103372308143979643743690822),(518,93469629595694),(519,118205620953177),(523,11142482000992471924750),(525,9799065678),(526,63228026224727),(528,12987016787981905428497),(529,517973337956999210),(530,9187564045425270448161),(541,9150666050929377599622),(546,8080651302515938771098),(549,5050916748231932676825507436077208),(552,9187316318854703898670),(553,12618554794364931596367),(557,1085462629361762350),(563,833263249386504239),(566,87971266175115),(570,103915459821614),(573,1896135304252645464),(577,74961001415156162498355282),(585,1121520014622720153),(591,1040445319886348313),(593,8634058125027579084846),(596,1558296054712647754),(598,1013430327178756256),(603,113259362263121),(608,623996742093032377857737351310),(611,846825948758500339643409162319),(612,75264524642109967228846224),(618,123705394077835),(621,1121528813467689120),(626,9150512885652033036366),(628,61151262878699353175269125449089949710),(629,8523413684433464639535),(630,69823804979453883109654575),(632,792727003308638254),(633,963870386621128843),(637,828762946549137454),(638,34760565381070958293868591),(639,9187564044321865908271),(641,103371644007129452095668311),(647,72846267097939447437639726),(648,579425459663930110096673128494),(651,576949579437753851419110195246),(652,1585320401323032608),(658,842268247806033966),(666,623997044324487282064853745711),(669,15436898419),(670,15705333875),(680,132502762119214),(682,113811266027566),(693,111230030490288337657126959),(696,123705394077742),(700,842267148361449518),(705,8633913987296629211182),(708,9150666051479267508390),(710,12618090917005437362255),(712,704545),(740,9298280541962477576307),(747,83571004678233),(752,132506252443793),(753,1657386792259289136),(763,13872514559911175979064),(767,123155772538913),(772,16443531378),(787,119857237205085),(789,1117015867252736089),(792,9150404784419448447030),(806,9150548930945954291766),(808,8634112154473641828406),(814,2072690),(815,7651205213),(836,9187564045425673248975),(841,134705007009907),(847,8486466158589753491595),(865,3547451),(883,9150593986729276547159),(891,3547439),(896,76171182126839191989338268),(899,3547447),(909,9298280537014675341427),(917,1540350933690376280),(919,3481935),(920,3514703),(921,1085491219147571342),(922,3514715),(923,128658296430691),(927,1139543211977072800),(928,3514711),(932,1121499123901980838),(934,1085495068377948360),(942,432),(945,123709018407069),(949,1121528813870080169),(951,1121528813870252208),(952,1053968764359983142),(957,123709554925713),(958,1085496168627806416),(964,940939013525403965817992208413),(971,3481969),(976,1532018),(983,120407261945991),(987,12765709902292852490266),(988,3449191),(998,9187559539076595622088),(1007,1135030266030686301),(1014,886401642377635721902182293551),(1020,1859771),(1028,1135041810500395123),(1039,9298172442926029996188),(1041,114905475416096),(1045,123159328817184),(1051,1499271),(1092,8486466127797655748697),(1095,66527433523256),(1101,123155504037921),(1108,8523413688831578521734),(1117,7140032177226632345236223594078240),(1133,9298280537012527595635),(1134,12618117945200271351833),(1150,3481959),(1163,12322888959833724805134),(1173,8338468814851498491950),(1175,1085491219751624864),(1180,3514721),(1182,3449143),(1184,3416379),(1194,3481903),(1198,120406926311558),(1199,14698111110),(1203,3449175),(1212,3416445),(1215,113812004143243),(1219,87971266125870),(1224,113809252540550),(1226,12550627462),(1257,12550070355),(1258,103371422700298190545748056),(1266,1135039063399211180),(1271,3449203),(1274,8634058125027579117706),(1284,120407261945998),(1289,8486466158039661658246),(1291,1499274),(1294,13651153631026661179442),(1300,13208332681418425950255),(1304,3481963),(1320,13892706350),(1322,1925210),(1332,123709890977992),(1338,1499222),(1339,9597706286),(1355,8486475169637500305608),(1356,118211593576519),(1359,1121520017039089872),(1366,1121523315976364201),(1369,8560329705974331457736),(1373,123709555286161),(1376,1080981022584717456),(1389,76171514199766513923891408),(1394,12322888955985366491143),(1421,113259361722383),(1426,1085491220020101280),(1431,9298244509318174744777),(1437,1121523315976560841),(1462,113810192154769),(1471,15089954596491553226758),(1473,13651153627726985224245),(1483,111611168825483),(1485,9298244509318241714379),(1511,1139547610023592096),(1535,123707608768654),(1556,120407261847691),(1566,117659959230603),(1569,9298244509316563935374),(1570,1121528813870399654),(1577,1139547610023583904),(1592,56826413423925238221193362),(1594,103371644061172647422779471),(1597,96768433111086),(1601,10268786822),(1607,100616522227758),(1608,8523413693231168536710),(1610,123709286916241),(1612,1925234),(1631,10537279627),(1638,76170628652458287555674268),(1639,6936818044912748806298),(1646,1062978720112394410),(1650,106390084321065885076029457),(1706,12282118282),(1716,114852565094406981922807837),(1722,113812004118673),(1731,1121530463808970936),(1744,1121528813467697312),(1765,86321461862534),(1786,1121528813870096557),(1795,74961702814824861019668632),(1826,842273747645841542),(1838,126458200178759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2523580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2e0058c990109 0x2ab411a877d0bc1 0x54000853d1066 0x1dbc34483170aea) (w 0x6c015800d07c2 0x182462240398016 0x119c11a8d87034a 0xe41cb874d0bc2)) (q (w 0xf842ba83170ede 0x3401580110016 0x1e22005c01b002a 0x205c3e087350d86) (w 0xf6c13882150eba 0x124a006c87110c6 0x19b40064011855e 0x360368c990cc2))) (q (q (w 0x21a41ed8c5301ed 0x2124006814510d6 0x2c000883300da 0xbe2006c0150036) (w 0x24bc6d0848f15b6 0x10941f0873f09b6 0x20cc06d806d001a 0x6c00581450066)) (q (w 0x2241de400b8002 0x2184007800b10be 0x36432886b0116 0x86200aca770011) (w 0x13ec647807f0556 0x8042a5401b8012 0xfac3c888fd0bc6 0x30412e85610796)))) (q (q (q (w 0x219c43787e31cba 0x2184005884910be 0x36c06a895c8057 0x114c43340398ae2) (w 0x1d04005805190be 0x140a02bc861042a 0x31d202fc87509ca 0x17c18a84c71112)) (q (w 0xaf4136405f8806 0xf2c57283a506b6 0x158c4af85710fc6 0x1cdc15c854701b6) (w 0x2c42f8e5d10d2 0x28c447e872f10c2 0x2124007866d04ba 0x186433808b001a))) (q (q (w 0x2184005845310bd 0x8543a0800f01be 0x186435886700c2 0x9dc6aa406d83da) (w 0x1c0203bc15501aa 0x1e600580770cba 0x184036800f1932 0x150c1914061801a)) (q (w 0x30a46aa406d882e 0x1f8a03fc15b01aa 0x21bc2b0807f075e 0x2c435885f10ce) (w 0x2c6c03683ae810b 0x219c03f806d8fc6 0x1cbc005886b10be 0x184006825d12aa))))) (q (q (q (q (w 0x118c1ac4087801e 0x21c4076827510c2 0x2c42f88490f12 0xb2c40b8c99011b) (w 0x1cd44a089790fc6 0x85412c83af10d2 0x21bc431856101fe 0x2124435885f10ce)) (q (w 0x184006808f8016 0x132048c087001e 0x218c40b80ff011a 0x2c424885f10ce) (w 0x25e44a082150e6a 0x184006816104b2 0x219a043c091010e 0x2c435885f00da))) (q (q (w 0x2554397808700db 0x324030c06104ba 0x3b40df4087801e 0x35a4046c8710cc2) (w 0x1fc40b805510c6 0x21bc424800b0596 0x1f8c58d84e88123 0x24404bc34d0127)) (q (w 0x217c030800f001a 0x25543cb82150e62 0x21c12c897904ba 0x32640a3409b8016) (w 0x27e165807f10c6 0x27c3f180f90099 0x3412e89550136 0x217c4248087001e)))) (q (q (q (w 0x232026c86b0016 0x205c02a88630f12 0x2124005816100fe 0x3c0068097011b) (w 0x85439a873100c2 0x250412e89550f2e 0x21c026825912f2 0x218a030c00b10be)) (q (w 0x1f8c0b0807f016e 0x18464c886901f2 0x2554006884910be 0x2c043804d04ba) (w 0x12b2006c86b001e 0x262026c15b1576 0x134244848f14d2 0x20cc06d843a809b))) (q (q (w 0x33444d40618002 0x27941828026810f 0xd466e86610ba2 0x73450b8b9703aa) (w 0x1cc066857101b6 0xcc01c8056804f 0x18400680011066 0x184013807f00f2)) (q (w 0x40068833028a 0x20cc042808e804f 0x9e03080270002 0x3401380330055) (w 0x21940118862804f 0x406688328047 0xd606a8dca8057 0x400680471065)))))) (q (q (q (q (q (w 0x285c1d985828073 0x15e2b8818f00e6 0x18612c89790121 0x1e600088330072) (w 0x2c424809f10bd 0xe403c805780ae 0xe60008833004e 0x1cbc005809310bd)) (q (w 0x9743cb807992aa 0x20cc01380c9069a 0x9e43580390002 0x20cc01cc047010d) (w 0x122464a40478002 0x23203fc275179e 0x96439a894112f2 0x11c0008833042a))) (q (q (w 0x21464c8700810b 0x2c02683ef00fe 0x340138047028a 0x51413b801a80ff) (w 0x6e000883301aa 0x1cbc4aa807f00d9 0x9c006801b04ba 0x9743c880788037)) (q (w 0x21ac03b834d0182 0x20cc023807f1092 0x6bc00d800d0002 0x9c023807f0022) (w 0x40068833028a 0x4606d809c801b 0x57200dc865001e 0xc400d40278016)))) (q (q (q (w 0x219408e822a80db 0x36c331803500f3 0x175c1bc407f801e 0x21bc3f183c9019a) (w 0x1fc007800b10be 0x98c11b407f90ca 0x189c4318079102e 0xd4005884910be)) (q (w 0x1b403f800f01b6 0x9e453a403590ca 0x2c42f87e30792 0xd64328035001e) (w 0xd400080611065 0x2401f844480c3 0x14a459285270f5e 0xfe08480d51412))) (q (q (w 0x219c430846f0799 0x2c42f803101be 0x21bc006820f0ffa 0x218472e818a80db) (w 0x22a203cc00b01be 0x14f41b1820902e2 0x19403c80db0cda 0x1f8c3ae86f700da)) (q (w 0x3c030800b10be 0x18601a800d041e 0x340aa84df007d 0x19603b8034807f) (w 0x21c433080df037d 0x218c40b80551ad2 0x1f04032800b1092 0x21bc030800f04e2))))) (q (q (q (q (w 0x218c46e87fc80cb 0x57c109886100db 0x8543a0800d02aa 0x21a201ac03500c2) (w 0x21c433083630592 0x218c40b80551ad2 0xd4005884910be 0x1f043618a310e6a)) (q (w 0x9c43ae825d042a 0xd6437806100ca 0x20cc165803f010d 0xb2c043403f8002) (w 0x1b2030c0011066 0x1d0401f806102be 0x1644006886f042a 0xdc419403f806a))) (q (q (w 0x19601f80350002 0x207c06a8c290011 0x17841f980131c0e 0x44198033028a) (w 0xd401581af001a 0x4e0298065007e 0x21943fe82eb0fc5 0x9c43aa800b10be)) (q (w 0x1634403402b90c2 0xaa01ac7ff1006 0x37c06a8009197e 0x340178047019a) (w 0x3c06d800f0026 0xfe005885e8057 0x397439b80ef0799 0x174c00580011256)))) (q (q (q (w 0x218429d800d0c7e 0x5bc155825d11fa 0x343368a170aa2 0x22c009800f08a2) (w 0x2cc438403f807e 0x212440b886300aa 0x1cd4430802b00a7 0x19601f808b042a)) (q (w 0x198400581311091 0xfc015806500db 0x218201fc0310116 0x198433680df00a6) (w 0x208a032c2150e6a 0x157c33185ed023a 0x16ac06f8e5d0a8e 0x1cdc43485950216))) (q (q (w 0x34432886706c6 0x2c12e8a3111fa 0x3c01f802b00ca 0x16ac2af824480cb) (w 0x108c2a38917040a 0x1cdc4348b1b1cba 0x3442f886706c6 0x23f4397875d0dee)) (q (w 0x22c430800b04ba 0x4c032804d0cda 0x1b4029403f807e 0xfc06f804d90c2) (w 0x3c01582150e6a 0x85439a804c807f 0xcc02384db009b 0x34009803f028a))))))) (q (q (q (q (q (q (w 0x37c0e9403f8056 0x2c33686630a7a 0x4e006803f0026 0x3c00980df0099) (w 0xae0f680138056 0x1dc165803b004d 0x3400d8c9902aa 0x3c009802b0016)) (q (w 0x21a40e381e28037 0x217c431881700aa 0x9e64c800b1092 0x6e009802b0036) (w 0x219408e8469063d 0xf1c3f1403b90de 0x217c432886310e2 0xac32e82cb0016))) (q (q (w 0x29d201fc00f0026 0x3c009865d0076 0xefc15d403b807e 0x85405b87310ec6) (w 0xc443188691636 0x2c424885f00ae 0x326432e8b2f03da 0x6c006803b001e)) (q (w 0xdc030801b8026 0xc6000801b1066 0x1cc437b81d70575 0x1f8c58d82150eba) (w 0x2c42f886310d2 0xac03b82cb1092 0x6c41980311932 0x9a000c0130002)))) (q (q (q (w 0x600080130056 0x1f8c3db82cb00a9 0x212410a82170e6a 0xd7c32e88710cbe) (w 0x326443481ed10c6 0x2c42f8013001e 0x5ba005c04710ca 0x9a007c55107fa)) (q (w 0x4005802f0026 0x600981ed001a 0x19c4000400b8cde 0x4e1298000801b) (w 0x200dc1190001 0x41c0004027822a 0xc608880008057 0x201bc6650001))) (q (q (w 0x1e84000403b85a6 0x11e0e48000807f 0x2026c1d10001 0xba40004053839e) (w 0x15e4ca800080ab 0x2030c9d30001 0x333c000406597fe 0x1e6638800080db)) (q (w 0x203fc7f90001 0x1dac00040858a4a 0x22e0c08000810f 0x2046c7490001) (w 0x1f4000404f809e 0x23e2bc800080fb 0x2048cd750001 0x2bc000409384d2))))) (q (q (q (q (w 0x2664bf8000812f 0x202dc05b0001 0x391400040198032 0x609f80008137) (w 0x27615681850119 0x194442386310c01 0x11c000808e813f 0x10c00f84a28003)) (q (w 0x2c021c07d14a2 0x286049800d00fb 0x28e45e8255117d 0xbcc3ef80950465) (w 0x1014051835f03ee 0x4bc07585d310c6 0x1d544b38861006e 0x24c005834f04e2))) (q (q (w 0x22542c68876812b 0x259c04a80a59146 0x3443080a1069e 0x24c02140958126) (w 0x10c17188608087 0x120a053c0930016 0x1b9c234850d080a 0x10c4348861014e)) (q (w 0x34049800b012a 0x10c1a78967014a 0x24c430800d0016 0x18ac18f4043807e) (w 0x334315841c812b 0xfc0088895110e 0xc46aa40118126 0x3400840a5804e)))) (q (q (q (w 0x24c03e40118086 0x1f623582e28087 0x174053c11310bd 0x23c00a82828153) (w 0x218403e8035018e 0x10c04982150e82 0xd200ac03f001a 0x32c01f803580fa)) (q (w 0x10c10a80150e82 0x56006809310c2 0x9b2021c0cb0069 0x21dc18a8895080a) (w 0x54050803f1146 0x560498861001a 0xec14a839511b5 0x4027808b0a2e))) (q (q (w 0x20dc06a8037142e 0x54008803f14a2 0x13450b40018126 0x1f606a84fa809b) (w 0x1f4157804110c1 0x1dc2020c00d0126 0x29dc20681711cba 0x104432408b8126)) (q (w 0x401b804d0116 0x4400a800b007e 0x24c41b85108003 0x24c00581bf0023) (w 0xfc020c02701e2 0xe400a800d0002 0x3c40df4001802a 0x1d040288860802b)))))) (q (q (q (q (q (w 0x24c050800d042a 0xb540c34039807e 0x23e1bb87e280a3 0x142050c04d0071) (w 0xfc005803b006e 0xa5c20640518142 0x284028809b14ee 0x42028c03901b6)) (q (w 0x102008c0270036 0x29402840418036 0x1dc0d840518072 0x21bc01f803b05aa) (w 0x2840008037001a 0x3c04d40778072 0xe406d80770026 0x4400a400f80a2))) (q (q (w 0xfc020800e8023 0x1bc0b7400f8072 0x84528855508ea 0x13401b85710076) (w 0xfc12e8a31013a 0x3c00680010016 0x13c01c40138072 0x145c5cd4015801e)) (q (w 0x24c528850f07c2 0xbec054845a8043 0x24c006807d0556 0x4c010802f0076) (w 0x36c0268037002a 0x400780390016 0x5400980210116 0xfc06d804d006e)))) (q (q (q (w 0x4401c80010016 0x24c006800b007e 0x340f340018072 0x21c2008c037001f) (w 0x21a4435885f011e 0x561b788708027 0x8643880611439 0xbe43880b310c5)) (q (w 0x8a403680b509e1 0x82c043816f1bea 0x2c01b803f0a7a 0x25c01f40398002) (w 0x13600080470083 0x146528847500d9 0x31c17b82891065 0xb5401d8079047a))) (q (q (w 0x24f42c48171030e 0x5a4005853d069e 0x134049805b006e 0x102026c03f0002) (w 0x136000804d02da 0x402381ef0011 0x104013c031004e 0x212018c001009a)) (q (w 0x1a4c291404180e6 0x13656084890cb2 0x202432c83a710c5 0x2406382b5009a) (w 0x1d04006847514ee 0x7bc028800f042a 0x9c0208031006e 0x16c0b68169008e))))) (q (q (q (q (w 0x20ca007c0010126 0x3c01d823d0522 0x32441a78171127a 0x1440f7800b0a7a) (w 0x16c0b68047004e 0x6ba007c0010126 0x1b40048055018e 0x1040078145130e)) (q (w 0x5b4023802703de 0xfc049800100b6 0x5616a8014801f 0x5401d823d0041) (w 0x21841a789ef006e 0xb5402a81b0802b 0x157c326888e8043 0xec11e8ab30512))) (q (q (w 0x2cbc06382f70042 0xdc3ae8707002a 0x144005800d0a7a 0x31ec0b8886f02da) (w 0x24c02d80470452 0x9c01c80050012 0x16c0b681690aa2 0xfc00780930002)) (q (w 0x601f8001004a 0x21bc41987ed10d1 0xc6c0e1400590ce 0x7141b885650522) (w 0x21c443481f102f6 0x6ec07d400f90ce 0x561f383010342 0x13fc0ca816b11b5)))) (q (q (q (w 0x9fc4384021811a 0x13cc0a1402590de 0x13f4452402780d6 0xe600c886a8063) (w 0x1f9a020c99100cd 0x9b420288950842 0x24e43ef830d10d6 0x14f410a815109d6)) (q (w 0x2640728027187a 0x10443080090016 0x10600880370002 0x1646728a5510d1) (w 0x1e4410a89390fc6 0x127c18f404784e2 0x244063811d0ffa 0x21ac4388865008e))) (q (q (w 0x4401b80010082 0x7403f855c8083 0x7600880410652 0x1dc40318a990785) (w 0x240bd800b01ca 0x10643288671066 0xdc00e80110002 0x9c1a6804a808f)) (q (w 0x2194004800b01ca 0xdc023886b10e2 0x3a023c0110002 0x1c1c43588330016) (w 0xdc1a787b90eba 0x7400080d710c2 0x344fa400f808e 0x20400f801d8016)))))))) (q (q (q (q (q (q (w 0x3c023c003003f 0x8c430400f8022 0xac07880dd0023 0x3e00780570036) (w 0x218443280890785 0x3c01b800d01be 0x51400c8142801f 0x20c432401990d6)) (q (w 0x31c3fe85910066 0x3410a87410032 0x15a011c00f0033 0x12e01585ff0196) (w 0xef2007c00f0046 0x21ac432886f081e 0x3c1b3800f10be 0x14f427680048047))) (q (q (w 0xd3c3dc800b000b 0x21ac011800f0002 0x3420e8862809b 0x21bc026886108d2) (w 0x8c023800f10ca 0x218400681e88047 0x3e011800f01be 0x3e007804b0031)) (q (w 0x7c40bd855f06c1 0x6641988670e6e 0x8e00080490a69 0xa4418c8b7f04c9) (w 0x1cdc0bd8a290ffa 0xd3c38387b910ce 0x20cc42f88630eba 0x14f401180cf10ca)))) (q (q (q (w 0x400480290016 0x572014c00d001e 0x2c29e80498992 0x340148009004e) (w 0xd2013c00f0002 0x228a014c2150e82 0xa443b883b0062 0x34005853d0046)) (q (w 0x9c06380d710c2 0x1ff2013c00f0002 0x77c3ef886f05a2 0x33c10a89391176) (w 0x2194013800d006e 0xdc0c98c908053 0xbcc27e88b68063 0x1014051835f013e))) (q (q (w 0x85449c8863025e 0xc4432834f13de 0x14f40148861006e 0x174c000800d0016) (w 0x2ea013c027001e 0xa606588610c56 0x8c10a87410085 0x2184006853d001e)) (q (w 0xa4013800b01ba 0x9c01b800d01ba 0x228c0e98028806b 0x3406e886109fa) (w 0x2c29e88a5006e 0x9c01a88771076 0x252013c00f0002 0x32fc23681570fbe))))) (q (q (q (q (w 0xd606f80268053 0x7ec3ef882b0be1 0x14c01d805503e6 0xab40278a1702de) (w 0x40e980210556 0x2c00680370a7a 0x10e01a800f004e 0x244ea80291175)) (q (w 0x1d0406680d50c56 0xd402182151272 0x36c013800d006e 0xdc0204027804e) (w 0x2c000853d09da 0x52014c02701ae 0x21c41e18b83067e 0x219c434873703e2))) (q (q (w 0x27bc3dc88651066 0x14644324015869e 0xcc43ef83bb077e 0x24e40a18c4302a2) (w 0xe8c071841b042a 0x310c198801c806b 0x7402e8014803b 0x18fc0118035000e)) (q (w 0xdc29e85d30002 0x2c006800f0052 0x218400681e9004e 0x1e01380470052) (w 0x15d414a844b11b5 0x1caa00acc451676 0x7631582150e82 0xec0b7805502c5)))) (q (q (q (w 0x11415582ad07ca 0x310c50980210d3e 0xdc00e804f002a 0x33450b809900f6) (w 0x14f4007800101be 0x1c013800b001a 0x15c003c00701b6 0x3c4008401581ba)) (q (w 0x54003801b0056 0x24035889a800f 0x5c018800e8023 0x5140a1800b0a7a) (w 0x3e00080070066 0x3c06a80cd0021 0x1c0a28143002e 0x174005800d014e))) (q (q (w 0x1c01981450286 0x226a007c0070096 0x50c00b80751906 0x3c02581450132) (w 0x1c40a14007800e 0x461f8886e801f 0x11ea00ac15b16d9 0x1354004401788c6)) (q (w 0x2b0454f401d800e 0x86240828d0e36 0x1e4443584b705d9 0x1c010855f04e2) (w 0xfec3dc80188043 0x31142e48a97069e 0x1c24080210326 0x74000800b0a7a)))))) (q (q (q (q (q (w 0x15ac4384021806e 0x21ba011c86910be 0x219a013c8710bee 0x132c2af83f90aae) (w 0x2c6c4348863004e 0x3442f881710e2 0x1e443da80230326 0x7401082f704e2)) (q (w 0xdc000800b0a7a 0x19410980388043 0x38c003802102aa 0x149c1f987cc8043) (w 0xb8c231852b199a 0x207c19684eb00be 0x9e43082150e82 0xdc01380170ef5))) (q (q (w 0xd3c006853d02b6 0x5e000800701ae 0xdc0ae80310045 0x35c1388791002e) (w 0x2c29e8021001a 0xd3400940178002 0x86006815c8027 0x429e801303a6)) (q (w 0x9e26a80128047 0x942af81e50041 0x1ff4430886f08de 0x9c13887b50a7a) (w 0x2426a80370046 0x1c005801701be 0x5e00b80d50002 0x20cc433817b0ee1)))) (q (q (q (w 0x1c2408461061a 0x2c000853d0716 0x1a2010c01700c6 0x8417b84c1000a) (w 0x243dc807b006e 0x14f4000838b069e 0x38c00380170016 0x13ac00c400581ae)) (q (w 0x10141d3826d061a 0x14f4000800d10c6 0xd3c3dc82150e82 0x14005800710c2) (w 0x20cc00887fc8033 0x1443080190023 0x9b401e84a8800b 0x101426583810e6a))) (q (q (w 0x218c40b886b042a 0x21c4430803910d2 0x15d434f4019869a 0x355420d8c43005a) (w 0x5400c83e10746 0x34000803701aa 0x1cca010c00707b6 0x5542018019061a)) (q (w 0x34004809900f6 0x218401b82150e82 0x5400280df0042 0x40058007002e) (w 0x374002c00501aa 0x3e0ad800e802b 0x7c29e80490025 0x40058037001a))))) (q (q (w 0x1c002800f0006 0x544308011002a 0x72001c00501b6 0x22002c0c70196) (w 0xc40ae40098132 0x14f4067800d0072 0x50c06380cb0016 0x400380cd02b2)) (q (w 0x32c0048003000a 0x1c00180c702b2 0x218401788168003 0x15c10a873501ba) (w 0x400d802b01e2 0x3f006e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h75 h79 h95 h96 h97 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2523580 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3929,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1135,Z2070,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u79 Z344 79),Z4112,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u82 Z1332 82),Z2255,(R Z3199 u61 61)⟩,⟨(R Z640 u15 15),(R u63 Z1571 63),(R u63 Z2390 63),Z3575⟩,⟨(R Z938 u17 17),Z1905,Z2691,Z3806⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3955,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1189,(R Z2111 u97 97),Z2977⟩,⟨⟨Z400,Z4132,Z400,Z400⟩,Z1402,Z2277,(R u63 Z3266 63)⟩,⟨Z671,Z1778,Z2479,Z3639⟩,⟨(R u18 Z983 18),Z1955,(R u125 Z2735 125),Z3837⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4046,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1239,(R u98 Z2157 98),Z3086⟩,⟨⟨(R Z506 u66 66),Z4162,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1464,Z2330,Z3337⟩,⟨(R u79 (R u75 Z755 75) 79),(R u98 Z1826 98),Z2598,Z3722⟩,⟨Z1038,Z2013,Z2782,Z3873⟩⟩,⟨⟨⟨Z306,(R (R Z4068 u32 32) u96 96),Z306,Z306⟩,(R Z1282 u81 81),(R (R Z2217 u111 111) u123 123),(R u127 (R u125 Z3152 125) 127)⟩,⟨(R u75 Z558 75),Z1519,Z2362,Z3496⟩,⟨Z818,Z1867,Z2652,Z3765⟩,⟨(R u18 Z1081 18),Z2045,(R Z2883 u55 55),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3935,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1155 u55 55),Z2080,(R u125 Z2943 125)⟩,⟨⟨Z357,Z4118,Z357,Z357⟩,(R Z1363 u59 59),Z2261,(R u125 Z3209 125)⟩,⟨(R u79 Z648 79),(R u98 Z1739 98),Z2435,Z3582⟩,⟨Z951,(R u34 Z1916 34),(R Z2699 u114 114),Z3813⟩⟩,⟨⟨⟨Z194,Z3960,Z194,Z194⟩,Z1212,(R Z2116 u97 97),(R Z2991 u50 50)⟩,⟨⟨Z404,Z4138,Z404,Z404⟩,Z1423,(R Z2297 u61 61),(R u63 Z3272 63)⟩,⟨Z681,Z1791,(R (R Z2485 u111 111) u128 128),Z3680⟩,⟨(R u82 Z999 82),(R Z1982 u55 55),(R Z2749 u119 119),Z3842⟩⟩,⟨⟨⟨Z247,(R (R Z4050 u32 32) u96 96),Z247,Z247⟩,Z1248,(R u98 Z2163 98),(R Z3094 u59 59)⟩,⟨(R u75 Z541 75),(R Z1473 u61 61),Z2336,Z3441⟩,⟨Z790,(R u98 Z1836 98),(R (R Z2616 u55 55) u59 59),Z3737⟩,⟨Z1051,Z2020,Z2795,Z3877⟩⟩,⟨⟨⟨Z319,(R (R Z4074 u32 32) u96 96),Z319,Z319⟩,(R u18 Z1293 18),Z2229,(R u127 (R u125 Z3162 125) 127)⟩,⟨(R u75 Z595 75),Z1534,Z2368,Z3524⟩,⟨(R u82 Z906 82),Z1880,Z2656,Z3784⟩,⟨(R u18 Z1094 18),Z2052,Z2901,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3939,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1167,Z2091,(R u125 Z2956 125)⟩,⟨⟨Z373,Z4122,Z373,Z373⟩,(R (R Z1367 u11 11) u59 59),Z2267,Z3220⟩,⟨(R u79 Z656 79),Z1752,Z2450,Z3594⟩,⟨Z962,(R u98 Z1936 98),Z2710,Z3826⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4034,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1224,(R u34 Z2128 34),Z3001⟩,⟨⟨(R u65 Z437 65),Z4154,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1436,(R u125 Z2308 125),Z3323⟩,⟨Z704,(R Z1796 u97 97),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3686⟩,⟨(R u82 Z1009 82),Z1988,Z2757,Z3849⟩⟩,⟨⟨⟨Z282,Z4056,Z282,Z282⟩,(R Z1259 u17 17),(R Z2191 u59 59),Z3112⟩,⟨(R u75 Z547 75),(R u125 Z1493 125),Z2345,Z3470⟩,⟨(R u79 Z804 79),(R u98 Z1840 98),Z2630,Z3745⟩,⟨Z1063,Z2028,(R Z2805 u114 114),Z3882⟩⟩,⟨⟨⟨(R u79 Z331 79),(R (R Z4078 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u18 Z1306 18),Z2235,(R u127 (R u125 Z3166 125) 127)⟩,⟨Z618,Z1546,Z2374,Z3539⟩,⟨Z917,Z1892,(R Z2671 u50 50),Z3791⟩,⟨(R u82 Z1109 82),Z2056,(R (R Z2909 u119 119) u128 128),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3949,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1180 u95 95) u119 119),Z2097,Z2968⟩,⟨⟨Z387,Z4128,Z387,Z387⟩,(R (R Z1389 u95 95) u123 123),Z2271,(R u63 Z3236 63)⟩,⟨(R u79 Z660 79),Z1765,Z2459,Z3613⟩,⟨(R Z969 u81 81),(R u98 Z1943 98),(R (R Z2726 u55 55) u61 61),Z3830⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4040,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1233 u96 96),(R u98 Z2148 98),(R Z3012 u114 114)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4158,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R Z1445 u96 96),(R u125 Z2321 125),Z3328⟩,⟨Z721,(R u34 Z1801 34),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3716⟩,⟨Z1025,(R (R Z2008 u111 111) u119 119),Z2768,Z3861⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4062,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1271,(R (R Z2196 u11 11) u59 59),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u75 Z554 75),Z1507,Z2356,Z3489⟩,⟨(R u79 Z810 79),Z1854,(R Z2643 u119 119),Z3760⟩,⟨(R Z1072 u81 81),Z2041,Z2872,Z3886⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4108,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u82 Z1325 82),Z2242,Z3195⟩,⟨Z628,(R Z1550 u96 96),Z2379,Z3553⟩,⟨Z934,(R Z1899 u97 97),Z2680,Z3800⟩,⟨(R u82 Z1119 82),Z2063,Z2920,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3930,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1151 u55 55),Z2074,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z345,Z4113,Z345,Z345⟩,Z1337,Z2256,(R Z3200 u61 61)⟩,⟨(R u79 Z645 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2394 63),Z3577⟩,⟨(R Z941 u17 17),(R u34 Z1906 34),Z2693,Z3808⟩⟩,⟨⟨⟨Z158,Z3956,Z158,Z158⟩,Z1192,(R Z2112 u97 97),Z2978⟩,⟨⟨Z401,Z4135,Z401,Z401⟩,Z1403,Z2283,(R u63 Z3267 63)⟩,⟨Z674,Z1780,(R (R Z2482 u111 111) u128 128),Z3641⟩,⟨(R u18 Z985 18),Z1958,Z2736,Z3839⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4047,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1242,(R u98 Z2158 98),Z3087⟩,⟨⟨(R Z507 u66 66),Z4163,(R Z507 u66 66),(R Z507 u66 66)⟩,(R Z1469 u61 61),Z2331,Z3339⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1827 98),Z2604,Z3724⟩,⟨Z1039,Z2016,Z2783,Z3874⟩⟩,⟨⟨⟨Z307,(R (R Z4069 u32 32) u96 96),Z307,Z307⟩,(R Z1285 u81 81),Z2223,(R u127 (R u125 Z3153 125) 127)⟩,⟨(R u75 Z562 75),Z1520,Z2364,Z3498⟩,⟨(R Z829 u96 96),Z1868,Z2653,Z3771⟩,⟨(R u18 Z1083 18),Z2046,(R Z2884 u55 55),(R (R Z3903 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3936,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1156,Z2083,(R u125 Z2944 125)⟩,⟨⟨Z361,Z4119,Z361,Z361⟩,(R (R Z1364 u11 11) u59 59),Z2262,(R u125 Z3211 125)⟩,⟨Z651,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2446,Z3589⟩,⟨Z952,(R u34 Z1917 34),Z2700,Z3816⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4017,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1214,Z2117,Z2992⟩,⟨⟨(R u1 Z423 1),Z4139,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1424,(R Z2299 u61 61),Z3317⟩,⟨Z687,Z1792,(R (R Z2486 u111 111) u128 128),Z3682⟩,⟨(R u82 Z1000 82),(R Z1983 u55 55),Z2753,Z3845⟩⟩,⟨⟨⟨Z276,Z4053,Z276,Z276⟩,Z1251,Z2166,(R Z3095 u59 59)⟩,⟨(R u79 (R u75 Z543 75) 79),Z1481,Z2339,Z3445⟩,⟨Z792,(R u98 Z1837 98),(R (R Z2619 u55 55) u59 59),Z3738⟩,⟨Z1052,Z2021,(R Z2801 u114 114),Z3878⟩⟩,⟨⟨⟨(R u79 Z328 79),(R (R Z4075 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u18 Z1297 18),Z2230,(R u127 (R u125 Z3163 125) 127)⟩,⟨(R u75 Z597 75),Z1535,Z2369,Z3531⟩,⟨(R u82 Z907 82),Z1881,Z2664,Z3786⟩,⟨Z1100,Z2053,Z2904,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3944,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1176 u95 95),Z2093,(R Z2962 u123 123)⟩,⟨⟨Z382,Z4123,Z382,Z382⟩,(R u75 Z1370 75),Z2268,Z3222⟩,⟨(R u79 Z657 79),Z1754,Z2456,Z3595⟩,⟨(R Z964 u81 81),(R u98 Z1937 98),(R (R Z2721 u55 55) u61 61),Z3827⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4035 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1227,(R u34 Z2131 34),Z3003⟩,⟨⟨(R u65 Z440 65),Z4155,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1440,(R u125 Z2310 125),Z3324⟩,⟨Z718,(R Z1798 u97 97),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3688⟩,⟨(R u82 Z1011 82),Z1991,Z2761,Z3854⟩⟩,⟨⟨⟨Z287,Z4059,Z287,Z287⟩,Z1262,(R (R Z2193 u11 11) u59 59),Z3117⟩,⟨(R u75 Z548 75),(R Z1494 u95 95),Z2348,Z3471⟩,⟨(R u79 Z805 79),(R u98 Z1841 98),Z2636,Z3756⟩,⟨Z1064,Z2031,Z2859,Z3883⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4103,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u82 Z1316 82),Z2236,(R u125 Z3175 125)⟩,⟨Z624,(R Z1547 u96 96),Z2375,Z3540⟩,⟨Z922,Z1893,(R Z2673 u50 50),Z3792⟩,⟨(R u82 Z1113 82),Z2057,(R (R Z2910 u119 119) u128 128),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3950,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1181 u95 95) u119 119),Z2102,Z2969⟩,⟨⟨Z393,Z4129,Z393,Z393⟩,Z1394,Z2273,(R u63 Z3246 63)⟩,⟨Z663,Z1766,Z2460,Z3620⟩,⟨(R u18 Z972 18),(R u98 Z1944 98),(R u125 Z2731 125),Z3831⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4041,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1234 u96 96),(R u98 Z2151 98),(R Z3015 u114 114)⟩,⟨⟨(R u65 Z450 65),Z4159,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1446 u96 96),(R u125 Z2322 125),Z3331⟩,⟨Z722,(R u34 Z1802 34),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3718⟩,⟨Z1027,(R (R Z2009 u111 111) u119 119),(R Z2776 u50 50),Z3863⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4063,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1273,(R u75 Z2200 75),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u79 (R u75 Z555 75) 79),Z1508,Z2357,Z3491⟩,⟨(R u79 Z812 79),Z1855,(R (R Z2645 u119 119) u123 123),Z3762⟩,⟨(R Z1074 u81 81),Z2042,Z2878,Z3895⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4109,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u82 Z1328 82),Z2250,Z3196⟩,⟨Z637,(R Z1552 u96 96),Z2380,Z3561⟩,⟨Z935,(R Z1900 u97 97),Z2681,Z3801⟩,⟨(R u82 Z1120 82),Z2064,Z2921,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3931,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1153 u55 55),Z2076,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u79 Z346 79),Z4114,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1341,Z2257,(R Z3201 u61 61)⟩,⟨(R u79 Z646 79),(R u98 Z1735 98),(R u63 Z2396 63),Z3578⟩,⟨Z948,(R u34 Z1910 34),(R Z2696 u114 114),Z3809⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3957,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1201,(R Z2114 u97 97),(R Z2989 u50 50)⟩,⟨⟨Z402,Z4136,Z402,Z402⟩,Z1404,Z2285,(R u63 Z3269 63)⟩,⟨Z675,Z1789,(R Z2483 u111 111),Z3642⟩,⟨(R u82 Z997 82),(R Z1979 u55 55),(R u125 Z2744 125),Z3840⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4048,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1245,(R u98 Z2160 98),(R Z3092 u59 59)⟩,⟨⟨(R Z509 u66 66),Z4164,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1470 u61 61),Z2332,Z3341⟩,⟨Z777,(R u98 Z1828 98),Z2610,Z3733⟩,⟨Z1043,Z2018,Z2793,Z3875⟩⟩,⟨⟨⟨Z310,(R (R Z4070 u32 32) u96 96),Z310,Z310⟩,(R Z1286 u81 81),Z2224,(R u127 (R u125 Z3154 125) 127)⟩,⟨(R Z586 u11 11),(R Z1526 u32 32),Z2365,Z3500⟩,⟨(R u18 Z890 18),(R Z1874 u33 33),Z2654,Z3773⟩,⟨(R u18 Z1087 18),Z2047,Z2897,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3937,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1158,(R Z2086 u33 33),Z2946⟩,⟨⟨Z362,Z4120,Z362,Z362⟩,(R (R Z1365 u11 11) u59 59),Z2265,(R u125 Z3212 125)⟩,⟨Z652,Z1746,Z2448,Z3591⟩,⟨Z960,(R u34 Z1922 34),Z2706,Z3817⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4019 u32 32) u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1215,(R u34 Z2122 34),Z2994⟩,⟨⟨(R u1 Z424 1),Z4140,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1429,(R Z2300 u61 61),Z3318⟩,⟨Z695,(R Z1794 u97 97),Z2488,Z3683⟩,⟨(R u82 Z1007 82),(R Z1984 u55 55),Z2755,Z3847⟩⟩,⟨⟨⟨Z277,Z4054,Z277,Z277⟩,Z1254,Z2170,(R Z3096 u59 59)⟩,⟨(R u79 (R u75 Z544 75) 79),(R u125 Z1482 125),Z2341,Z3458⟩,⟨Z795,(R u98 Z1838 98),(R (R Z2620 u55 55) u59 59),Z3739⟩,⟨Z1053,Z2025,(R Z2802 u114 114),Z3880⟩⟩,⟨⟨⟨Z329,(R (R Z4076 u32 32) u96 96),Z329,Z329⟩,(R u18 Z1299 18),Z2232,(R u127 (R u125 Z3164 125) 127)⟩,⟨(R u75 Z598 75),Z1536,Z2370,Z3536⟩,⟨(R u82 Z910 82),Z1882,Z2665,Z3787⟩,⟨(R u82 Z1103 82),Z2054,(R (R Z2906 u119 119) u128 128),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3945,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1177 u95 95) u119 119),Z2094,Z2965⟩,⟨⟨Z383,Z4124,Z383,Z383⟩,(R u75 Z1375 75),Z2269,(R Z3229 u128 128)⟩,⟨(R u79 Z658 79),Z1763,Z2457,Z3596⟩,⟨(R Z966 u81 81),(R u98 Z1938 98),(R (R Z2722 u55 55) u61 61),Z3828⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4038,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1229 u96 96),(R u34 Z2134 34),Z3004⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4156,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R Z1441 u96 96),(R u125 Z2319 125),Z3325⟩,⟨Z719,Z1799,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3697⟩,⟨(R u82 Z1012 82),(R (R Z2005 u111 111) u119 119),Z2762,Z3858⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4060,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1265,(R (R Z2194 u11 11) u59 59),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u79 (R u75 Z550 75) 79),Z1500,Z2349,Z3473⟩,⟨(R u79 Z807 79),Z1850,(R (R Z2641 u119 119) u123 123),Z3758⟩,⟨Z1065,Z2039,Z2870,Z3884⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4104,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u82 Z1319 82),Z2240,Z3177⟩,⟨Z625,(R Z1548 u96 96),Z2376,Z3542⟩,⟨Z924,Z1894,Z2678,Z3794⟩,⟨(R u82 Z1114 82),Z2059,(R Z2911 u128 128),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3951,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1182,Z2103,Z2971⟩,⟨⟨Z394,Z4130,Z394,Z394⟩,Z1397,Z2275,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z664,(R Z1770 u33 33),Z2472,Z3632⟩,⟨(R u18 Z974 18),(R u98 Z1948 98),Z2732,Z3833⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4044,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1235,(R u98 Z2152 98),(R Z3016 u114 114)⟩,⟨⟨Z497,Z4160,Z497,Z497⟩,Z1447,(R Z2324 u111 111),Z3333⟩,⟨Z723,(R u34 Z1811 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3719⟩,⟨Z1032,(R (R Z2010 u111 111) u119 119),(R Z2779 u50 50),Z3866⟩⟩,⟨⟨⟨Z300,Z4064,Z300,Z300⟩,Z1274,(R u75 Z2205 75),(R Z3123 u128 128)⟩,⟨(R u79 (R u75 Z556 75) 79),Z1509,Z2358,Z3493⟩,⟨Z814,Z1860,(R (R Z2646 u119 119) u123 123),Z3763⟩,⟨(R Z1075 u81 81),Z2043,(R Z2880 u55 55),Z3896⟩⟩,⟨⟨⟨Z342,Z4110,Z342,Z342⟩,(R u82 Z1329 82),Z2252,Z3197⟩,⟨Z638,(R u63 Z1566 63),(R u63 Z2385 63),Z3572⟩,⟨Z936,(R Z1901 u97 97),Z2682,Z3803⟩,⟨Z1126,Z2065,Z2922,(R (R Z3925 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3934,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1154 u55 55),Z2077,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z353,Z4115,Z353,Z353⟩,Z1342,Z2259,(R u125 Z3208 125)⟩,⟨(R u79 Z647 79),(R u98 Z1736 98),(R u63 Z2399 63),Z3579⟩,⟨Z950,(R u34 Z1911 34),(R Z2697 u114 114),Z3810⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3959,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1211,(R Z2115 u97 97),(R Z2990 u50 50)⟩,⟨⟨Z403,Z4137,Z403,Z403⟩,(R Z1420 u32 32),Z2294,(R u63 Z3270 63)⟩,⟨Z677,Z1790,(R (R Z2484 u111 111) u128 128),Z3661⟩,⟨(R u82 Z998 82),(R Z1981 u55 55),(R u125 Z2746 125),Z3841⟩⟩,⟨⟨⟨Z244,Z4049,Z244,Z244⟩,Z1247,(R u98 Z2161 98),(R Z3093 u59 59)⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z4167,(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,(R Z1471 u61 61),Z2333,Z3437⟩,⟨Z788,(R u98 Z1829 98),(R (R Z2615 u55 55) u59 59),Z3735⟩,⟨(R Z1044 u17 17),Z2019,Z2794,Z3876⟩⟩,⟨⟨⟨Z316,(R (R Z4073 u32 32) u96 96),Z316,Z316⟩,Z1288,Z2228,(R u127 (R u125 Z3161 125) 127)⟩,⟨(R u75 Z594 75),Z1532,Z2367,Z3517⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1877 u33 33),Z2655,Z3774⟩,⟨(R u18 Z1089 18),Z2051,Z2898,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3938,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1161,(R Z2088 u33 33),(R u125 Z2955 125)⟩,⟨⟨Z363,Z4121,Z363,Z363⟩,(R (R Z1366 u11 11) u59 59),Z2266,(R u125 Z3213 125)⟩,⟨Z653,Z1751,Z2449,Z3593⟩,⟨Z961,(R u98 Z1932 98),Z2707,Z3823⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4032,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1218,(R u34 Z2125 34),Z2995⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4153,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1430,(R Z2302 u61 61),Z3321⟩,⟨Z699,(R Z1795 u97 97),Z2499,Z3684⟩,⟨(R u82 Z1008 82),Z1985,Z2756,Z3848⟩⟩,⟨⟨⟨Z281,Z4055,Z281,Z281⟩,(R Z1256 u17 17),Z2171,Z3111⟩,⟨(R u79 (R u75 Z545 75) 79),(R u125 Z1491 125),Z2343,Z3469⟩,⟨(R (R Z798 u15 15) u32 32),(R u98 Z1839 98),Z2623,Z3741⟩,⟨Z1057,Z2027,(R Z2804 u114 114),Z3881⟩⟩,⟨⟨⟨Z330,(R (R Z4077 u32 32) u96 96),Z330,Z330⟩,(R u18 Z1303 18),Z2233,(R u127 (R u125 Z3165 125) 127)⟩,⟨Z608,Z1545,Z2371,Z3538⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1887,(R Z2670 u50 50),Z3789⟩,⟨(R u82 Z1107 82),Z2055,(R (R Z2907 u119 119) u128 128),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),(R (R Z3946 u32 32) u96 96),(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R (R Z1179 u95 95) u119 119),Z2096,Z2966⟩,⟨⟨Z384,Z4127,Z384,Z384⟩,(R u75 Z1381 75),Z2270,(R u63 Z3235 63)⟩,⟨(R u79 Z659 79),Z1764,Z2458,Z3603⟩,⟨(R Z967 u81 81),(R u98 Z1942 98),(R (R Z2724 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4039,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1232 u96 96),(R u98 Z2145 98),Z3007⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4157,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R Z1443 u96 96),Z2320,Z3327⟩,⟨Z720,(R u34 Z1800 34),Z2525,Z3703⟩,⟨Z1023,(R Z2006 u111 111),Z2767,Z3860⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4061,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1267,(R (R Z2195 u11 11) u59 59),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u79 (R u75 Z551 75) 79),Z1506,Z2354,Z3488⟩,⟨(R u79 Z808 79),Z1852,(R (R Z2642 u119 119) u123 123),Z3759⟩,⟨(R Z1071 u81 81),Z2040,Z2871,Z3885⟩⟩,⟨⟨⟨Z336,Z4105,Z336,Z336⟩,(R u82 Z1323 82),Z2241,Z3194⟩,⟨Z626,(R Z1549 u96 96),Z2378,Z3543⟩,⟨Z926,Z1898,Z2679,Z3799⟩,⟨(R u82 Z1115 82),Z2060,Z2912,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3952,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1186,Z2106,Z2972⟩,⟨⟨Z399,Z4131,Z399,Z399⟩,Z1398,Z2276,(R u63 Z3265 63)⟩,⟨Z669,Z1777,Z2476,Z3635⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),(R u125 Z2734 125),Z3835⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4045,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1236,(R u98 Z2154 98),Z3071⟩,⟨⟨Z504,Z4161,Z504,Z504⟩,Z1455,Z2329,Z3335⟩,⟨(R u79 (R u75 Z751 75) 79),(R u34 Z1813 34),Z2594,Z3721⟩,⟨Z1037,Z2011,Z2781,Z3868⟩⟩,⟨⟨⟨Z303,(R (R Z4067 u32 32) u96 96),Z303,Z303⟩,Z1277,(R u75 Z2211 75),(R u127 (R u125 Z3151 125) 127)⟩,⟨(R u79 (R u75 Z557 75) 79),Z1510,Z2359,Z3495⟩,⟨Z816,Z1866,Z2647,Z3764⟩,⟨Z1076,Z2044,(R Z2881 u55 55),Z3901⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4111,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u82 Z1331 82),Z2254,(R Z3198 u61 61)⟩,⟨(R Z639 u15 15),(R u63 Z1568 63),(R u63 Z2388 63),Z3574⟩,⟨Z937,(R Z1903 u97 97),Z2690,Z3805⟩,⟨Z1129,Z2067,Z2932,Z3928⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
