import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3252619) (lf 548875) (lf 548875)) (lf 96218878664843) (lf 14832771277) (lf 132507057873101)) (node (node (lf 25840603750411) (lf 10469269532) (lf 25840603750411) (lf 25840603750411)) (lf 97318524493969) (lf 1089990970954121427) (lf 1135043461982617780)) (node (node (lf 84122774184073) (lf 119858445107246) (lf 84122774184073) (lf 84122774184073)) (lf 106115288719513) (lf 120410684874907) (lf 3162371)) (node (node (lf 6509797401) (lf 136353267253326) (lf 6509797401) (lf 6509797401)) (lf 1679561) (lf 133606435250403) (lf 3162443))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (lf 1417387) (lf 936862535504150670) (lf 7449960495)) (node (node (lf 927837190347636870) (lf 136349911810076) (lf 927837190347636870) (lf 927837190347636870)) (lf 63225610018867) (lf 14832803989) (lf 13872528070710125199448)) (node (node (lf 32437539397651) (lf 126456051843126) (lf 32437539397651) (lf 32437539397651)) (lf 67623924949019) (lf 68725987057693) (lf 3391763)) (node (node (lf 368681) (lf 136354072559706) (lf 368681) (lf 368681)) (lf 127007486173319) (lf 128108608643239) (lf 3473755))) (node (node (node (lf 110511187435657) (lf 113259361976336) (lf 110511187435657) (lf 110511187435657)) (lf 61026049810447) (lf 114912858316945) (lf 132506990543024)) (node (node (lf 82814444134824463330082835) (lf 16107044894) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7852204085) (lf 66526963769369) (lf 8255135803)) (node (node (lf 837755303000948874) (lf 136351925076026) (lf 837755303000948874) (lf 837755303000948874)) (lf 16980074669) (lf 139103322218653) (lf 3457327)) (node (node (lf 127005338443943) (lf 131957099724906) (lf 127005338443943) (lf 127005338443943)) (lf 14564270217) (lf 128108608430249) (lf 3457383))) (node (node (node (lf 13624270987) (lf 100065759117336) (lf 13624270987) (lf 13624270987)) (lf 35737416622125) (lf 8855378520966094717072) (lf 68727597867123)) (node (node (lf 810733705035423890) (lf 15033172003) (lf 810733705035423890) (lf 810733705035423890)) (lf 11437260579116744491030) (lf 123709622395033) (lf 1007711)) (node (node (lf 17044242358287) (lf 14630469699) (lf 17044242358287) (lf 17044242358287)) (lf 4228341815) (lf 6510321753) (lf 3522875)) (node (lf 15637815465) (lf 129207314800843) (lf 129758144512170) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (lf 129205167055019) (lf 14832738445) (lf 130307900154029)) (node (node (lf 43433863667727) (lf 102265050841116) (lf 43433863667727) (lf 43433863667727)) (lf 132503030849681) (lf 1744981) (lf 2039991)) (node (node (lf 119309428007063) (lf 128654538260526) (lf 119309428007063) (lf 119309428007063)) (lf 136902151184565) (lf 120960977551514) (lf 3285391)) (node (node (lf 4362280977) (lf 1753189) (lf 4362280977) (lf 4362280977)) (lf 1630279) (lf 827491) (lf 3440975))) (node (node (node (lf 13355835527) (lf 3506559) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 1712209) (lf 1974385)) (node (node (lf 114908697059465) (lf 11677319198) (lf 114908697059465) (lf 114908697059465)) (lf 63225610002451) (lf 119311441649815) (lf 16712016089)) (node (node (lf 32437673615371) (lf 136351656640566) (lf 32437673615371) (lf 32437673615371)) (lf 11585104751532957909018) (lf 123709890977997) (lf 3490079)) (node (node (lf 1482921) (lf 128657893703776) (lf 1482921) (lf 1482921)) (lf 5436416071) (lf 66528037642343) (lf 3375457))) (node (node (node (lf 900812294652502150) (lf 9664503824) (lf 900812294652502150) (lf 900812294652502150)) (lf 91277957943850287122169870) (lf 132506252353743) (lf 67627817787491)) (node (node (lf 10403111059) (lf 11677319203) (lf 10403111059) (lf 10403111059)) (lf 1482931) (lf 136903762043093) (lf 14020102025499227619436)) (node (node (lf 1286173) (lf 14362869824) (lf 1286173) (lf 1286173)) (lf 12953428125) (lf 8265136760400524181660) (lf 3424565)) (node (node (lf 8486322024707362447522) (lf 133057014022256) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 58829174317131) (lf 136904835670185) (lf 3211625))) (node (node (node (lf 7453250302387237781643) (lf 113259898847256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 26941189333009) (lf 1728595) (lf 68727329415221)) (node (node (lf 30238650327059) (lf 15704809578) (lf 30238650327059) (lf 30238650327059)) (lf 1515577) (lf 1794139) (lf 778303)) (node (node (lf 2080612377) (lf 15704342595) (lf 2080612377) (lf 2080612377)) (lf 4228309023) (lf 106390194929471084095537232) (lf 3547567)) (node (lf 8560118009301034123400) (lf 981897982156300426) (lf 68727060930667) (lf 3482023)))) (node (node (node (node (lf 89070240874630) (lf 3219847) (lf 89070240874630) (lf 89070240874630)) (lf 8633913991695816810658) (lf 100949364644900102929465414) (lf 1135037413930401964)) (node (node (lf 113809185431687) (lf 14362574876) (lf 113809185431687) (lf 113809185431687)) (lf 106114751733905) (lf 7852499029) (lf 1892567)) (node (node (lf 972861642219094152) (lf 138550143057966) (lf 972861642219094152) (lf 972861642219094152)) (lf 136901614182553) (lf 53332555817037) (lf 3416479)) (node (node (lf 319523) (lf 16242098290) (lf 319523) (lf 319523)) (lf 12027736542807803314182) (lf 1892455) (lf 3277139))) (node (node (node (lf 7305658333200028598407) (lf 9663922192) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 44535523123217) (lf 111225898279995991998988336)) (node (node (lf 7674638247921714299016) (lf 548894) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 102816619585683) (lf 14430134423) (lf 8389615723)) (node (node (lf 50031738707979) (lf 113262180548666) (lf 50031738707979) (lf 50031738707979)) (lf 102816283967642) (lf 121510733455517) (lf 3309861)) (node (node (lf 30239724216359) (lf 138553498501216) (lf 30239724216359) (lf 30239724216359)) (lf 14027399367) (lf 66527500754985) (lf 3162467))) (node (node (node (lf 5033287691) (lf 133050571571216) (lf 5033287691) (lf 5033287691)) (lf 97318524477583) (lf 123709085556881) (lf 13651140117479000129618)) (node (node (lf 14161436819) (lf 12483584058) (lf 14161436819) (lf 14161436819)) (lf 2007221) (lf 123709622509721) (lf 16980549853)) (node (node (lf 10537312397) (lf 126456722931776) (lf 10537312397) (lf 10537312397)) (lf 16979959965) (lf 6510338127) (lf 3473719)) (node (node (lf 3825541159) (lf 138554706460786) (lf 3825541159) (lf 3825541159)) (lf 99739700883462732043010058) (lf 1925227) (lf 3457387))) (node (node (node (lf 112710479126669) (lf 10201374744) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688721) (lf 12470404363979179180050) (lf 112434676543674628493180980)) (node (node (lf 118207768879251) (lf 16644333688) (lf 118207768879251) (lf 118207768879251)) (lf 66524279136297) (lf 52232909905947) (lf 8658067553)) (node (node (lf 2080579601) (lf 16912449603) (lf 2080579601) (lf 2080579601)) (lf 11806492703664705568816) (lf 15101296848) (lf 3260741)) (node (lf 58827831877675) (lf 1679437) (lf 68726792478765) (lf 3391859)))) (node (node (node (node (lf 4764917767) (lf 3441021) (lf 4764917767) (lf 4764917767)) (lf 3288703019) (lf 114912858300615) (lf 7584211023)) (node (node (lf 783705509597364358) (lf 126454307012636) (lf 783705509597364358) (lf 783705509597364358)) (lf 7084346957107568115856) (lf 14832836821) (lf 2039929)) (node (node (lf 972878684850651272) (lf 113261912113206) (lf 972878684850651272) (lf 972878684850651272)) (lf 9150449853405433495704) (lf 68725718605853) (lf 3547567)) (node (node (lf 1368227) (lf 126458467762266) (lf 1368227) (lf 1368227)) (lf 127008023060679) (lf 13208364209916567371846) (lf 3342681))) (node (node (node (lf 110510650499207) (lf 100065222246416) (lf 110510650499207) (lf 110510650499207)) (lf 61026184060967) (lf 62128917192777) (lf 132507057660081)) (node (node (lf 1204243) (lf 15033171998) (lf 1204243) (lf 1204243)) (lf 8929043885775664726162) (lf 66526963769429) (lf 8255332443)) (node (node (lf 120407060603019) (lf 126456320278586) (lf 120407060603019) (lf 120407060603019)) (lf 16980123835) (lf 139103322218709) (lf 3309867)) (node (node (lf 56628540203047) (lf 131956831289446) (lf 56628540203047) (lf 56628540203047)) (lf 14564335817) (lf 108807751488355205353373736) (lf 3342691))) (node (node (node (lf 11476770955) (lf 10200793112) (lf 11476770955) (lf 11476770955)) (lf 96768768688270) (lf 132505178546321) (lf 16443662547)) (node (node (lf 99516071190675) (lf 13825761358) (lf 99516071190675) (lf 99516071190675)) (lf 31339772698647) (lf 136904298930389) (lf 1056879)) (node (node (lf 2080595991) (lf 136352327729216) (lf 2080595991) (lf 2080595991)) (lf 4362592315) (lf 6375989279) (lf 3391803)) (node (lf 11342766217) (lf 113813212455051) (lf 109412288176132714901618730) (lf 3244397))) (node (node (node (lf 25839664226315) (lf 133051108442136) (lf 25839664226315) (lf 25839664226315)) (lf 106114751783085) (lf 120410819158163) (lf 139104933028021)) (node (node (lf 819738705199775878) (lf 105564793733166) (lf 819738705199775878) (lf 819738705199775878)) (lf 66524816023577) (lf 104576584825607806998102042) (lf 8658034753)) (node (node (lf 6509813777) (lf 126457662455886) (lf 6509813777) (lf 6509813777)) (lf 614467) (lf 63229100089443) (lf 3211591)) (node (lf 58827831861259) (lf 7315628109) (lf 110016382146554406048989228) (lf 3539315))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3375481) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204361732267) (lf 15906513101) (lf 132507057873069)) (node (node (lf 43433863536651) (lf 10940022812) (lf 43433863536651) (lf 43433863536651)) (lf 132503030849705) (lf 981902380739747986) (lf 2040051)) (node (node (lf 101715094462613) (lf 123156980039726) (lf 101715094462613) (lf 101715094462613)) (lf 136902151184567) (lf 120960977617098) (lf 3187075)) (node (node (lf 4362313745) (lf 138552290541646) (lf 4362313745) (lf 4362313745)) (lf 1745097) (lf 128658297348258) (lf 3244363))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (lf 11611234445) (lf 114363102478478) (lf 7449927759)) (node (node (lf 1187857) (lf 138548935098396) (lf 1187857) (lf 1187857)) (lf 63225878454323) (lf 9003002018649834406036) (lf 13872528070710125199416)) (node (node (lf 50031738724379) (lf 128655075131446) (lf 50031738724379) (lf 50031738724379)) (lf 67623924883483) (lf 105180088500219139439820828) (lf 3277079)) (node (node (lf 10773348927599370633250) (lf 138553095848026) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 1035941177416278150) (lf 15638257831) (lf 3490139))) (node (node (node (lf 110512261177481) (lf 14362476560) (lf 110512261177481) (lf 110512261177481)) (lf 61026049777679) (lf 123709085573321) (lf 132506722107568)) (node (node (lf 10134659219) (lf 16241279006) (lf 10134659219) (lf 10134659219)) (lf 7852171285) (lf 66526426767385) (lf 2072701)) (node (node (lf 981870491076804746) (lf 138550948364346) (lf 981870491076804746) (lf 981870491076804746)) (lf 16980074653) (lf 139103053717661) (lf 3506479)) (node (node (lf 100617059360903) (lf 133056611369066) (lf 100617059360903) (lf 100617059360903)) (lf 15638012041) (lf 136905372803273) (lf 3506535))) (node (node (node (lf 11476885643) (lf 102264782405656) (lf 11476885643) (lf 11476885643)) (lf 26941189365777) (lf 8855446076609906966672) (lf 66528306159701)) (node (node (lf 954862087519248530) (lf 15033720928) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416639143) (lf 136904298930329) (lf 1007679)) (node (node (lf 52228882915343) (lf 15033172035) (lf 52228882915343) (lf 52228882915343)) (lf 4228341807) (lf 70925010313297) (lf 3350935)) (node (lf 12416524425) (lf 120410416439435) (lf 129758144315562) (lf 3408241)))) (node (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (lf 129204361715851) (lf 15906480269) (lf 139104396091597)) (node (node (lf 96216999387275) (lf 105563585773596) (lf 96216999387275) (lf 96216999387275)) (lf 106114751766673) (lf 6241820755) (lf 1990887)) (node (node (lf 119309428007061) (lf 131953073193006) (lf 119309428007061) (lf 119309428007061)) (lf 106115288604825) (lf 120410617757850) (lf 3293443)) (node (node (lf 6509764625) (lf 15436791910) (lf 6509764625) (lf 6509764625)) (lf 56630151028807) (lf 860261) (lf 3457359))) (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (lf 1417357) (lf 53331750412365) (lf 62129722695761)) (node (node (lf 114910844559497) (lf 12214255646) (lf 114910844559497) (lf 114910844559497)) (lf 63225878437907) (lf 14564384919) (lf 136905641238745)) (node (node (lf 50029859659787) (lf 138550679928886) (lf 50029859659787) (lf 50029859659787)) (lf 11585104751532957843482) (lf 139103322218715) (lf 3522847)) (node (node (lf 1482925) (lf 131956428636256) (lf 1482925) (lf 1482925)) (lf 5973286983) (lf 62129454243913) (lf 3440993))) (node (node (node (lf 1138699) (lf 126453501706256) (lf 1138699) (lf 1138699)) (lf 91277957943850287122137102) (lf 123709085573265) (lf 64329148555347)) (node (node (lf 12013723795) (lf 11678277678) (lf 12013723795) (lf 12013723795)) (lf 1515701) (lf 119311441764505) (lf 14020102025499227619420)) (node (node (lf 10537361557) (lf 119859653066816) (lf 10537361557) (lf 10537361557)) (lf 16980123821) (lf 9298154428528259072156) (lf 3359031)) (node (node (lf 8486322021408760414342) (lf 136355548954736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 58829040082955) (lf 1117024664621465768) (lf 3359083))) (node (node (node (lf 86321394720907) (lf 14362542104) (lf 86321394720907) (lf 86321394720907)) (lf 62125695688745) (lf 63228026200147) (lf 64329148440629)) (node (node (lf 30238650327047) (lf 16107462768) (lf 30238650327047) (lf 30238650327047)) (lf 66524279136309) (lf 51133398278219) (lf 14093889000143992897598)) (node (node (lf 2080612369) (lf 16107044931) (lf 2080612369) (lf 2080612369)) (lf 4228243487) (lf 123709890961617) (lf 3178821)) (node (lf 1400875) (lf 1053955576194228362) (lf 62129722712141) (lf 3506545)))) (node (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (lf 8633859947400709554314) (lf 100949364644900102929465358) (lf 1135039063399170220)) (node (node (lf 113811198713999) (lf 119857237147676) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607913) (lf 14564368595) (lf 1892535)) (node (node (lf 972878684850667668) (lf 102266795671606) (lf 972878684850667668) (lf 972878684850667668)) (lf 9150449853405433594024) (lf 68725987057755) (lf 3449251)) (node (node (lf 352291) (lf 16644751480) (lf 352291) (lf 352291)) (lf 118211393167559) (lf 61029942616163) (lf 3293523))) (node (node (node (lf 9740205152083657170950) (lf 9663963152) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 26941189349415) (lf 62128917192783) (lf 111225898279995991730552880)) (node (node (lf 936845489248256140) (lf 13825064990) (lf 936845489248256140) (lf 936845489248256140)) (lf 133603213598867) (lf 14430036119) (lf 8389615707)) (node (node (lf 102814874558611) (lf 14362820666) (lf 102814874558611) (lf 102814874558611)) (lf 12953542837) (lf 139103053766861) (lf 3326245)) (node (node (lf 56628003282983) (lf 15704342629) (lf 56628003282983) (lf 56628003282983)) (lf 14564270279) (lf 66528037642313) (lf 3195235))) (node (node (node (lf 5033385995) (lf 136349106503696) (lf 5033385995) (lf 5033385995)) (lf 96218744414351) (lf 132505178579089) (lf 13651140117479000129586)) (node (node (lf 7748434236364146507923) (lf 12885426211) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499191) (lf 136903762043081) (lf 16980484317)) (node (node (lf 121506572181645) (lf 128655746220096) (lf 121506572181645) (lf 121506572181645)) (lf 1135012671697354924) (lf 6510338079) (lf 3506487)) (node (node (lf 7046897705) (lf 138555109113976) (lf 7046897705) (lf 7046897705)) (lf 99740291233316286277107722) (lf 109412288176133265261609034) (lf 3506539))) (node (node (node (lf 918828891648401546) (lf 126454038577176) (lf 918828891648401546) (lf 918828891648401546)) (lf 62126769446957) (lf 120410953392339) (lf 112434676557187076642734132)) (node (node (lf 100615582834823) (lf 16912769148) (lf 100615582834823) (lf 100615582834823)) (lf 66524279136281) (lf 104576584825608357357961290) (lf 8658067521)) (node (node (lf 4362330137) (lf 14362984526) (lf 4362330137) (lf 4362330137)) (lf 12953526449) (lf 15101264080) (lf 3293509)) (node (lf 32438747488267) (lf 5436448843) (lf 59930564993069) (lf 3424627)))) (node (node (node (node (lf 4765048839) (lf 3473789) (lf 4765048839) (lf 4765048839)) (lf 7315234859) (lf 114912858300559) (lf 7584210991)) (node (node (lf 927820697673220230) (lf 128653330300956) (lf 927820697673220230) (lf 927820697673220230)) (lf 8855234388183685070992) (lf 16443449557) (lf 66528306077785)) (node (node (lf 1269787) (lf 14362787894) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 68725987057749) (lf 3383707)) (node (node (lf 1400995) (lf 128657491050586) (lf 1400995) (lf 1400995)) (lf 118210990497927) (lf 13208364209916567371814) (lf 3359067))) (node (node (node (lf 92919001325703) (lf 102264245534736) (lf 92919001325703) (lf 92919001325703)) (lf 34637770743847) (lf 62128917192721) (lf 132506789224625)) (node (node (lf 1812127763) (lf 827422) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 53332287332377) (lf 8255332411)) (node (node (lf 120409073885339) (lf 128655343566906) (lf 120409073885339) (lf 120409073885339)) (lf 12550840477) (lf 123709890928797) (lf 3359023)) (node (node (lf 56628003266567) (lf 133056342933606) (lf 56628003266567) (lf 56628003266567)) (lf 15638077641) (lf 136905372803303) (lf 3359079))) (node (node (node (lf 13624254603) (lf 10200834072) (lf 13624254603) (lf 13624254603)) (lf 96768768655502) (lf 132506252353681) (lf 134706483716307)) (node (node (lf 117108257235091) (lf 1753123) (lf 117108257235091) (lf 117108257235091)) (lf 11437260579666835947558) (lf 123709622493337) (lf 1056863)) (node (node (lf 2080595983) (lf 138551351017536) (lf 2080595983) (lf 2080595983)) (lf 4362592311) (lf 1843297) (lf 3440955)) (node (lf 15637749927) (lf 129207314784459) (lf 130307900334283) (lf 3309933))) (node (node (node (lf 25840603766799) (lf 136349643374616) (lf 25840603766799) (lf 25840603766799)) (lf 97318524526737) (lf 133605361377491) (lf 139104664330421)) (node (node (lf 963870385950048390) (lf 11677491246) (lf 963870385950048390) (lf 963870385950048390)) (lf 106115288719541) (lf 121510733439179) (lf 8657969249)) (node (node (lf 6510092319) (lf 128656685744206) (lf 6510092319) (lf 6510092319)) (lf 680003) (lf 106993846205060452603936802) (lf 3260743)) (node (lf 90067113590792198824411146) (lf 14027432139) (lf 110016824868412175078228012) (lf 3228021))))) (node (node (node (node (node (lf 1138823) (lf 3408249) (lf 1138823) (lf 1138823)) (lf 129205167038635) (lf 14027432077) (lf 139104127639757)) (node (node (lf 25840603750407) (lf 95667980976156) (lf 25840603750407) (lf 25840603750407)) (lf 106114751783057) (lf 1089988771796639890) (lf 2040039)) (node (node (lf 119307280507029) (lf 11677769774) (lf 119307280507029) (lf 119307280507029)) (lf 101717107875993) (lf 990912328639266970) (lf 3195139)) (node (node (lf 6509797393) (lf 14631485530) (lf 6509797393) (lf 6509797393)) (lf 1745101) (lf 133056343859362) (lf 3359055))) (node (node (node (lf 10134610055) (lf 3441023) (lf 10134610055) (lf 10134610055)) (lf 15906218155) (lf 114363102445710) (lf 7449927727)) (node (node (lf 82209907429028706310520840) (lf 286750) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 32439284424723) (lf 14564384979) (lf 13872528070710125068344)) (node (node (lf 32437673615379) (lf 131953610063926) (lf 32437673615379) (lf 32437673615379)) (lf 11584834533905444192282) (lf 105181121517887267174711324) (lf 3293463)) (node (node (lf 1482915) (lf 15033213024) (lf 1482915) (lf 1482915)) (lf 1035945575462789254) (lf 1044962122311188646) (lf 3244381))) (node (node (node (lf 110512261243017) (lf 119856431841296) (lf 110512261243017) (lf 110512261243017)) (lf 91276186993368266130636814) (lf 132505178595529) (lf 1085497268139327664)) (node (node (lf 10403094675) (lf 16643981342) (lf 10403094675) (lf 10403094675)) (lf 11363716797751741530132) (lf 12691792317210304249880) (lf 68727329366109)) (node (node (lf 981886983818403986) (lf 12885450816) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953493661) (lf 139103053652125) (lf 3522863)) (node (node (lf 127005875364007) (lf 136355146301546) (lf 127005875364007) (lf 127005875364007)) (lf 8560262142083443769480) (lf 136905372803241) (lf 3539303))) (node (node (node (lf 13624369291) (lf 105563317338136) (lf 13624369291) (lf 13624369291)) (lf 62125695688749) (lf 8855446076609906933904) (lf 66528306159669)) (node (node (lf 1237015) (lf 15436374118) (lf 1237015) (lf 1237015)) (lf 12282388647) (lf 136903761928345) (lf 909407)) (node (node (lf 52228882882575) (lf 827459) (lf 52228882882575) (lf 52228882882575)) (lf 4228341791) (lf 6510321745) (lf 3375425)) (node (lf 15637881001) (lf 129206509461643) (lf 129207784521898) (lf 3441009)))) (node (node (node (node (lf 1335435) (lf 3539321) (lf 1335435) (lf 1335435)) (lf 129205167022219) (lf 8707854109071898132620) (lf 139104396091565)) (node (node (lf 113809185431691) (lf 10469531676) (lf 113809185431691) (lf 113809185431691)) (lf 132504104607917) (lf 7852433491) (lf 1990871)) (node (node (lf 119309428007049) (lf 133052584837166) (lf 119309428007049) (lf 119309428007049)) (lf 136902151184553) (lf 1810525) (lf 3326211)) (node (node (lf 6510092313) (lf 15705227370) (lf 6510092313) (lf 6510092313)) (lf 56630151012359) (lf 893029) (lf 3490127))) (node (node (node (lf 13355901063) (lf 83572547584016) (lf 13355901063) (lf 13355901063)) (lf 1941677) (lf 62127843434573) (lf 111225898279995991999184976)) (node (node (lf 792713258540826760) (lf 12482723870) (lf 792713258540826760) (lf 792713258540826760)) (lf 92484965266054652776169490) (lf 14430134471) (lf 1121530463204868280)) (node (node (lf 50031738740763) (lf 105565599039546) (lf 50031738740763) (lf 50031738740763)) (lf 94905178124557991190806554) (lf 123709890977949) (lf 3178789)) (node (node (lf 98967590600866) (lf 133055940280416) (lf 98967590600866) (lf 98967590600866)) (lf 7047028807) (lf 62129454243881) (lf 3490145))) (node (node (node (lf 1812062219) (lf 128652524994576) (lf 1812062219) (lf 1812062219)) (lf 91277957943849737030778894) (lf 132505178595473) (lf 64329148555315)) (node (node (lf 12013756563) (lf 12215148598) (lf 12013756563) (lf 12013756563)) (lf 12416622741) (lf 123709622509769) (lf 14020102025499227553884)) (node (node (lf 10537361549) (lf 123158187999296) (lf 10537361549) (lf 10537361549)) (lf 16980123805) (lf 9298167940976408625308) (lf 3408183)) (node (node (lf 8486322024707295297670) (lf 138554572243056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 58829979639883) (lf 1080992019110232232) (lf 3391851))) (node (node (node (lf 112709673787531) (lf 119856968712216) (lf 112709673787531) (lf 112709673787531)) (lf 35737416622097) (lf 63228026183699) (lf 68727597867093)) (node (node (lf 10256524826167014998022) (lf 16241680498) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 35737953558553) (lf 51133398278171) (lf 8658067577)) (node (node (lf 4362330141) (lf 16241279043) (lf 4362330141) (lf 4362330141)) (lf 1581121) (lf 123709823844560) (lf 3195205)) (node (lf 32438747504683) (lf 1053962173263995018) (lf 62129722712109) (lf 3539313)))) (node (node (node (node (lf 1543626759) (lf 3391869) (lf 1543626759) (lf 1543626759)) (lf 8633913990596238000266) (lf 100949364644900102929432590) (lf 7584211051)) (node (node (lf 113811198697611) (lf 123155772080156) (lf 113811198697611) (lf 113811198697611)) (lf 132503030800529) (lf 14832804051) (lf 1761463)) (node (node (lf 7969822186296669536392) (lf 105565330604086) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9150449853405433594008) (lf 53332555816989) (lf 3482023)) (node (node (lf 417827) (lf 16913186940) (lf 417827) (lf 417827)) (lf 127007486189767) (lf 57731273482311) (lf 3342675))) (node (node (node (lf 84122371432583) (lf 10939924496) (lf 84122371432583) (lf 84122371432583)) (lf 26941189349391) (lf 53331750412305) (lf 132507057856721)) (node (node (lf 936845489248256136) (lf 1753118) (lf 936845489248256136) (lf 936845489248256136)) (lf 6863008549520194945170) (lf 972895731106496662) (lf 8389615675)) (node (node (lf 120407060603027) (lf 119859250413626) (lf 120407060603027) (lf 120407060603027)) (lf 12953542829) (lf 121510733389981) (lf 3162411)) (node (node (lf 56628540153895) (lf 16241279077) (lf 56628540153895) (lf 56628540153895)) (lf 15638012103) (lf 66528037642281) (lf 3260771))) (node (node (node (lf 5033517067) (lf 138548129792016) (lf 5033517067) (lf 5033517067)) (lf 792729753094504590) (lf 132506252353737) (lf 13651140117478999998514)) (node (node (lf 1220629) (lf 12886237248) (lf 1220629) (lf 1220629)) (lf 31339772796967) (lf 119311441666201) (lf 139104597410012)) (node (node (lf 14832345237) (lf 131954281152576) (lf 14832345237) (lf 14832345237)) (lf 1135009372759752860) (lf 6376087631) (lf 3522871)) (node (lf 11879653543) (lf 120410416455883) (lf 109412288176133265261609002) (lf 3539307))) (node (node (node (lf 918828892453707914) (lf 128653061865496) (lf 918828892453707914) (lf 918828892453707914)) (lf 62126769446953) (lf 118211795902611) (lf 139104933028083)) (node (node (lf 118207768879239) (lf 100067235512366) (lf 118207768879239) (lf 118207768879239)) (lf 66524816023605) (lf 104576584825608357357961242) (lf 8658034801)) (node (node (lf 6509813785) (lf 119860592590926) (lf 6509813785) (lf 6509813785)) (lf 12953518256) (lf 123709823844560) (lf 3342661)) (node (lf 58827831894059) (lf 6241755211) (lf 68727060930637) (lf 3473779)))) (node (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 113813078204559) (lf 7449960551)) (node (node (lf 927837190414786698) (lf 131951865233436) (lf 927837190414786698) (lf 927837190414786698)) (lf 1466419) (lf 14564368533) (lf 66528306077753)) (node (node (lf 32437673631771) (lf 119858981978166) (lf 32437673631771) (lf 32437673631771)) (lf 32439015923739) (lf 53332555767837) (lf 3326217)) (node (node (lf 1466531) (lf 131956025983066) (lf 1466531) (lf 1466531)) (lf 127008023109831) (lf 13208364209916567142438) (lf 3391835))) (node (node (node (lf 110511187370119) (lf 105562780467216) (lf 110511187370119) (lf 110511187370119)) (lf 25841409253391) (lf 123709085573325) (lf 132506990739664)) (node (node (lf 3422773267) (lf 15435874334) (lf 3422773267) (lf 3422773267)) (lf 3825639475) (lf 66526426865689) (lf 8255266907)) (node (node (lf 120409073868947) (lf 131953878499386) (lf 120409073868947) (lf 120409073868947)) (lf 16980074677) (lf 139103322218701) (lf 3408175)) (node (node (lf 100617059377319) (lf 136354877866086) (lf 100617059377319) (lf 100617059377319)) (lf 14027399305) (lf 132506789404873) (lf 3408231))) (node (node (node (lf 10403045515) (lf 10939990040) (lf 10403045515) (lf 10403045515)) (lf 96218677297294) (lf 8855446076609906966728) (lf 1099011914909499570)) (node (node (lf 99516339658901) (lf 1753251) (lf 99516339658901) (lf 99516339658901)) (lf 11437260579666835947542) (lf 136903762026649) (lf 1056831)) (node (node (lf 6375596059) (lf 13825065027) (lf 6375596059) (lf 6375596059)) (lf 4362592303) (lf 6510338141) (lf 3473723)) (node (lf 12416589993) (lf 120410282221707) (lf 130307900137643) (lf 3342701))) (node (node (node (lf 43432789811215) (lf 138548666662936) (lf 43432789811215) (lf 43432789811215)) (lf 132503030849709) (lf 120410953375891) (lf 1117027414004367540)) (node (node (lf 1253401) (lf 113261375242286) (lf 1253401) (lf 1253401)) (lf 101717107974297) (lf 121510733439131) (lf 8657969217)) (node (node (lf 1946361873) (lf 131955220676686) (lf 1946361873) (lf 1946361873)) (lf 811075) (lf 106994141352965631956762658) (lf 3293511)) (node (lf 90068884532266470469812234) (lf 14832738507) (lf 110016824881924623227781164) (lf 3277173))))) (node (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (lf 102816082649227) (lf 15906611405) (lf 139104127639725)) (node (node (lf 43433863536647) (lf 100066027552796) (lf 43433863536647) (lf 43433863536647)) (lf 132504104607919) (lf 1089990970819895442) (lf 2040023)) (node (node (lf 101715094462601) (lf 126455514972206) (lf 101715094462601) (lf 101715094462601)) (lf 106115288703129) (lf 120960977617050) (lf 3219847)) (node (node (lf 6510092317) (lf 15034138720) (lf 6510092317) (lf 6510092317)) (lf 14228750536) (lf 133056612294818) (lf 3408207))) (node (node (node (lf 11208351879) (lf 3473791) (lf 11208351879) (lf 11208351879)) (lf 1450157) (lf 113813011087502) (lf 7449731119)) (node (node (lf 97316511015049) (lf 1335326) (lf 97316511015049) (lf 97316511015049)) (lf 63225878470707) (lf 14564384967) (lf 13872528070709319761976)) (node (node (lf 50029859659795) (lf 133053121708086) (lf 50029859659795) (lf 50029859659795)) (lf 11585104751532957909034) (lf 123709890978005) (lf 3408159)) (node (node (lf 1417385) (lf 126458870415456) (lf 1417385) (lf 1417385)) (lf 1646665) (lf 1908841) (lf 3318163))) (node (node (node (lf 900812294115631238) (lf 123154966773776) (lf 900812294115631238) (lf 900812294115631238)) (lf 91277957943850287122169894) (lf 114912858284177) (lf 1990771)) (node (node (lf 12013707411) (lf 16912449566) (lf 12013707411) (lf 12013707411)) (lf 12416622771) (lf 123709622509781) (lf 114852675792889672658419804)) (node (node (lf 981886983818403978) (lf 113262583201856) (lf 981886983818403978) (lf 981886983818403978)) (lf 16980123829) (lf 9298167940976811344076) (lf 3309875)) (node (node (lf 127005338427527) (lf 138554169589866) (lf 127005338427527) (lf 127005338427527)) (lf 1663051) (lf 132506789159081) (lf 3178857))) (node (node (node (lf 13624500363) (lf 10201096216) (lf 13624500363) (lf 13624500363)) (lf 35737416622121) (lf 8855446076609772716176) (lf 68727329415253)) (node (node (lf 30238650343447) (lf 15704342563) (lf 30238650343447) (lf 30238650343447)) (lf 828762948696850582) (lf 9150562459341049888920) (lf 909375)) (node (node (lf 86441664369572064459407374) (lf 15435874371) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 4228309039) (lf 6510288977) (lf 3522881)) (node (lf 15637749897) (lf 129207314768011) (lf 1941613) (lf 3457393)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (lf 6862972516324592599178) (lf 1695823) (lf 1080994218401956012)) (node (node (lf 96216999387271) (lf 113260167282716) (lf 96216999387271) (lf 96216999387271)) (lf 132503030833297) (lf 7852466261) (lf 1990839)) (node (node (lf 828746454143238280) (lf 136351119769646) (lf 828746454143238280) (lf 828746454143238280)) (lf 136902151184537) (lf 53332555817045) (lf 3350935)) (node (node (lf 6510092305) (lf 16107880560) (lf 6510092305) (lf 6510092305)) (lf 12027628456416746422278) (lf 958565) (lf 3162451))) (node (node (node (lf 13356032135) (lf 85771570872336) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 62127843434569) (lf 111225898279995991999184944)) (node (node (lf 936828446616682632) (lf 12885426206) (lf 936828446616682632) (lf 936828446616682632)) (lf 102816485367955) (lf 118211661586583) (lf 8389615731)) (node (node (lf 50031738707987) (lf 12482797626) (lf 50031738707987) (lf 50031738707987)) (lf 12550758555) (lf 139103053766869) (lf 3195173)) (node (node (lf 1368103) (lf 136354475212896) (lf 1368103) (lf 1368103)) (lf 7047159881) (lf 66527500755017) (lf 3514795))) (node (node (node (lf 2885804043) (lf 131951059927056) (lf 2885804043) (lf 2885804043)) (lf 97318524510351) (lf 132506252353741) (lf 64329148424243)) (node (node (lf 14161240211) (lf 12482723875) (lf 14161240211) (lf 14161240211)) (lf 1482901) (lf 136904298930391) (lf 16980549869)) (node (node (lf 14832345243) (lf 12885729344) (lf 14832345243) (lf 14832345243)) (lf 16980025501) (lf 6510338139) (lf 3424567)) (node (node (lf 1384489) (lf 136355683172466) (lf 1384489) (lf 1384489)) (lf 58829174300683) (lf 1117020816129196200) (lf 3441003))) (node (node (node (lf 95118293082253) (lf 123155503644696) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446959) (lf 12470512453668838203458) (lf 68727597867061)) (node (node (lf 100615582834835) (lf 16643981347) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023607) (lf 52232909905995) (lf 8658067569)) (node (node (lf 6509813789) (lf 16643981379) (lf 6509813789) (lf 6509813789)) (lf 4362543153) (lf 15101296856) (lf 3227973)) (node (lf 58827026571307) (lf 1053962173398212746) (lf 68726792478797) (lf 3359091)))) (node (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (lf 1417261) (lf 100949364644899552838074382) (lf 7584211047)) (node (node (lf 113811198697607) (lf 10469810204) (lf 113811198697607) (lf 113811198697607)) (lf 132504104607889) (lf 16443416787) (lf 1117025763931635894)) (node (node (lf 972878684850667656) (lf 12214362166) (lf 972878684850667656) (lf 972878684850667656)) (lf 9150418326558640242840) (lf 68725718605909) (lf 3514795)) (node (node (lf 811043) (lf 123159932829786) (lf 811043) (lf 811043)) (lf 113812943986823) (lf 57731273482279) (lf 3211609))) (node (node (node (lf 92918464454791) (lf 95667175669776) (lf 92918464454791) (lf 92918464454791)) (lf 61026184060971) (lf 62127843434513) (lf 132507057856689)) (node (node (lf 936845489248239752) (lf 14630469662) (lf 936845489248239752) (lf 936845489248239752)) (lf 8929061901273753084066) (lf 1777753) (lf 8255332459)) (node (node (lf 102814874558603) (lf 123157785346106) (lf 102814874558603) (lf 102814874558603)) (lf 12953542813) (lf 139103053766813) (lf 3260715)) (node (node (lf 30239724199943) (lf 128658296356966) (lf 30239724199943) (lf 30239724199943)) (lf 13490512009) (lf 108807456308923179341512744) (lf 3309923))) (node (node (node (lf 9597722763) (lf 85772107743256) (lf 9597722763) (lf 9597722763)) (lf 96768768688294) (lf 123709085524113) (lf 13651140116928103333938)) (node (node (lf 86321931657363) (lf 1335363) (lf 86321931657363) (lf 86321931657363)) (lf 31339772796951) (lf 136903762043033) (lf 1056891)) (node (node (lf 990878240020267148) (lf 133053792796736) (lf 990878240020267148) (lf 990878240020267148)) (lf 1135012671294636188) (lf 6376087583) (lf 3359035)) (node (lf 12416524455) (lf 129206509478091) (lf 109412288176133265261412394) (lf 3178861))) (node (node (node (lf 1171471) (lf 131951596797976) (lf 1171471) (lf 1171471)) (lf 62126769446929) (lf 133605361361107) (lf 139104664576213)) (node (node (lf 118209782161559) (lf 102266258800686) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023593) (lf 104576584825608357357895706) (lf 8658034785)) (node (node (lf 4362330129) (lf 123159127523406) (lf 4362330129) (lf 4362330129)) (lf 581699) (lf 1859683) (lf 3162439)) (node (lf 58827026554891) (lf 5167996941) (lf 68727060930605) (lf 3506547)))) (node (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (lf 11879686315) (lf 114363102478534) (lf 7449960527)) (node (node (lf 927837190414786694) (lf 133051376877596) (lf 927837190414786694) (lf 927837190414786694)) (lf 32439284441139) (lf 16443482325) (lf 66528305946681)) (node (node (lf 50029859676187) (lf 123157516910646) (lf 50029859676187) (lf 50029859676187)) (lf 67623924949035) (lf 68725987057741) (lf 3375377)) (node (node (lf 1859747) (lf 133055537627226) (lf 1859747) (lf 1859747)) (lf 118211393151111) (lf 13208364209366475784230) (lf 3440987))) (node (node (node (lf 92919001391241) (lf 9664225296) (lf 92919001391241) (lf 92919001391241)) (lf 61026049810471) (lf 132505178595533) (lf 132506990739632)) (node (node (lf 5570453523) (lf 15704342558) (lf 5570453523) (lf 5570453523)) (lf 7852171315) (lf 66526963769417) (lf 8255266875)) (node (node (lf 120409073868939) (lf 133053390143546) (lf 120409073868939) (lf 120409073868939)) (lf 12550774941) (lf 123709890863261) (lf 3440943)) (node (node (lf 96218610196615) (lf 138553901154406) (lf 96218610196615) (lf 96218610196615)) (lf 15638143177) (lf 132506789404841) (lf 3424615))) (node (node (node (lf 11476787339) (lf 95667712540696) (lf 11476787339) (lf 11476787339)) (lf 1450033) (lf 8265082710607389065360) (lf 2007157)) (node (node (lf 117108525703317) (lf 14631067738) (lf 117108525703317) (lf 117108525703317)) (lf 11437260579666835849238) (lf 136904298930377) (lf 1007727)) (node (node (lf 2080563215) (lf 1753155) (lf 2080563215) (lf 2080563215)) (lf 4362592287) (lf 53332555800657) (lf 3506491)) (node (lf 11879653513) (lf 129206375243915) (lf 129758144512202) (lf 3285391))) (node (node (node (lf 43433863553039) (lf 10469228572) (lf 43433863553039) (lf 43433863553039)) (lf 106114751783081) (lf 133605361344659) (lf 1135041812513849524)) (node (node (lf 5972893719) (lf 14362722350) (lf 5972893719) (lf 5972893719)) (lf 106115288719529) (lf 121510733373595) (lf 8657838145)) (node (node (lf 4362313753) (lf 133054732320846) (lf 4362313753) (lf 4362313753)) (lf 11953940565911115726914) (lf 106994141370980030466244642) (lf 3342663)) (node (lf 102816082665643) (lf 15906480331) (lf 139104396091627) (lf 3342709))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9de138827711f1 0x9dc41b826f1079 0x18642a8841084ef 0x18644bc49d58866) (w 0xdf42cc49d78c2e 0x65c2cd49d986ee 0xee41c349db8322 0x109c1d8842293bb)) (q (w 0x26e430d890693bf 0x185c312890a93c3 0x1ec12449e193c2 0x1eee41087ba93c7) (w 0x26ac4f2c17b1181 0x27a60bd88bc93cf 0x26ba4f5c8090e7d 0x21ca4f6c9a70b52))) (q (q (w 0x20843b249ef8982 0x27ce0bd88c493e3 0x24c4fac4410845 0x1d9e38c876693ef) (w 0x27be4de89ef134d 0x1f924fcc809100d 0xe1a4fdc8071012 0x208439d49fd89aa)) (q (w 0x28062d486a093ff 0x280e38d881f0dd5 0x281638988070d49 0x207a503c8210f51) (w 0x20843ab4a099042 0x230421d88309417 0x283e38a87c0941b 0x28244014a118b3e)))) (q (q (q (w 0x185c509c6eb1413 0x27c439d4a159402 0x285e0bd88b493e3 0x4250cc3e10a05) (w 0x277250dc02500c2 0x287e2128a1d87f6 0x207c510c8210fc1 0x110422383869447)) (q (w 0x106c1de8030944b 0x1cae38c872a944f 0x17ec3b788010fb1 0x82412e45fb86fe) (w 0x28ae0dc82469453 0x1baa516c9ff0fc1 0x82445648299052 0xda44574a2f9152))) (q (q (w 0x18744dc4a31922a 0x287c2134a338c2a 0x153c2a988b6943f 0x265c2ab88b8946b) (w 0x7d41244a35946a 0x5ec0bb8846946f 0x28ee17782da9473 0x27c612389f106e1)) (q (w 0x28f6376866f0d91 0x28fe1938a0b0ec9 0x252c4a6852b12b5 0x290e2ff863c9483) (w 0x15bc2b884931439 0x1dba522c5090a0e 0x148c1bf87a51002 0x256c19b89428a47))))) (q (q (q (q (w 0x292618381ac948f 0x24b2525c4e10ae5 0x291e523834d0686 0x42526c4490ae5) (w 0x1c6c4094a4f91ba 0x22bc1a688c694a3 0x29563d787ac94a7 0xdd23c5c7e90f15)) (q (w 0x11542b94a578526 0x1e363d7878c94b3 0x1c4c3a74a5b8e86 0x297e1b088ac94bb) (w 0x298609a81390021 0x250a3cdc8210f35 0x1d7a531c9350d66 0x205c3ac475f8e2e))) (q (q (w 0x1e8a533c72714cb 0x1bfc49b475f8ebe 0x1bcc4d84a69925a 0x265c37f894a94d7) (w 0x2344530893494db 0x237e46f801094df 0x29bc09d8133026e 0x29c63cd881294df)) (q (w 0x42539c8f30021 0x238c00848d591aa 0x2346468801094eb 0x29de1ba822706a9) (w 0x1ccc1bf870f0ee9 0x29ee221838694f3 0x15bc2b9853d0a72 0x29fe1ce841e94fb)))) (q (q (q (w 0x1baa53dc52914f5 0x10f42b84825904a 0x138426d83870a7a 0x14e41c34a8194fa) (w 0xc2c5244a838a7a 0x14cc1ea85089493 0x27f626589fc950b 0x2612543c1c504ad)) (q (w 0x2a044b94a898aaa 0x2a3638a87409517 0x2a3e38d873b0495 0x5160a3800b0289) (w 0x251c0a3c43d070d 0x25cc2ac88b49523 0x2a56410874a9527 0x14ac2b88a1d0a05))) (q (q (w 0x19f420186d4952f 0x1c643f64a99870e 0xd9445747ed8c66 0x32407d4a9b86b2) (w 0x2a7e4668010953b 0x1bac3a087e9104d 0x1d12550c24b0e83 0xbbc4c94aa38e32)) (q (w 0xe1a552c9491236 0x205c40a4aa78a66 0x1c5e38b87289553 0x247c4a682ef135d) (w 0xccc13f81ac8e53 0x2ab629383869557 0x244c4668aab11e9 0x2aac47f4aaf844e)))))) (q (q (q (q (q (w 0x2aae113893311ba 0x23cc48882790359 0x292619a8a489563 0x1b2a466c913119a) (w 0x9fc4884ab38d5e 0x23740d64ab19562 0x2ad63b5837e91bb 0x22ca479c8f30359)) (q (w 0x16da55bc8c10c32 0x1cca55cc61b0c4a 0x22aa387c1a30e1e 0x82412b473386b6) (w 0x2af610485e29577 0xca455fca650e99 0x42561c2e11583 0x16042f04ac587c6))) (q (q (w 0x2b264108784958f 0x26523cec8170f39 0x2b364c98acb8dda 0x2562567c6ed118d) (w 0x264a568c6f30dda 0x11244e64ad38df2 0x1bf44ac4ad59306 0x16ec4c54ad78dea)) (q (w 0x1bb44d74ad9931e 0x1bdc4624adb8de2 0x1bec4d74add9172 0x1bdc4ac4adf8dea) (w 0x1be44d74ae1929a 0x24a2570cae10dfe 0x1d3a571c91f0dee 0x16f454149eb93d6)))) (q (q (q (w 0x12840aa80e295cb 0x18404c4ae7859e 0xe1a574c425083e 0x2bae2b8841f07fa) (w 0x30c5734aed887a 0x14a40a2806895df 0xd9447b4af187fa 0xd8c4564af39152)) (q (w 0x261257acaf306d6 0x140a57bc8b50aae 0x185445f4af987c6 0x188c4594afb9182) (w 0x187c45f4afd917a 0x189c4a34aff9166 0xd744544b0191f2 0xdac47c4b03915e))) (q (q (w 0x2682581cb0306be 0x1672582c8c50aae 0x15644c04b078b52 0x232c0084b09918a) (w 0x25cc311898a9197 0x236646c80109617 0x2c364c385531169 0x2c3e4d385531179)) (q (w 0x2c464618579117d 0x154c4d685791351 0x154c4534b139622 0x14d40ab4b1591c6) (w 0x269c37b89bc962f 0x2c6e10382589633 0x190431f83bb0b9d 0x187430b89c0963b))))) (q (q (q (q (w 0x26ac37b89ca963f 0xefc3214adf95be 0x1c543f34b218772 0x2704310890a8fcf) (w 0x186c30a89089647 0x18844d44b239646 0x14644cb4b259206 0x178a593c8951362)) (q (w 0x184a594c221045a 0xe142334b2b8806 0x20843e54b2d8706 0x1a9a598c803165f) (w 0xcaa599c62d13f6 0x6a418a4b3583ea 0x6ac18b43158632 0x1d641934319834e))) (q (q (w 0x2ce623484b4966f 0x1d6c59dc8090fe5 0xa9c1948653167b 0x100c1128610967f) (w 0x190c31f82571683 0x6bc0dc89ab1206 0x1a8c16d85a713da 0x1c6c38888030e9a)) (q (w 0x1b6c32987ef0fe2 0x269c2bc86e90dc2 0x26bc4d886611352 0x109c1fd83ec9687) (w 0x17c0564b45884a 0xa1c4814b4780b2 0xb6c4f681b91356 0x1c44401874d0d46)))) (q (q (q (w 0x2d0c3f787f10e36 0x1ba437086db0ca6 0x19844d489a70af2 0x1f2a5a4c9af1362) (w 0x2d363178b4b9442 0x18fc4d54b4f8baa 0x2d4e2f385e916a3 0x190c31f84010c21)) (q (w 0x27b44cb89ab0a06 0x1a8c1e384ef08d2 0x1fbc40285d30ca2 0x205438d87110f96) (w 0x7945a986c91026 0xc641b982cb062e 0x15e437286e10db6 0x26c433089a9134e))) (q (q (w 0x26b41748691135e 0x29244c386950d1a 0xba45a482a7126e 0x1a5448f869111c6) (w 0x13be4c3868d135a 0x27b42ea8b310d45 0x1b9437086db0bd2 0x20843f74a49935e)) (q (w 0x2d2616583129043 0x2d564c3869503ba 0x179c5a981e51639 0x1b8452485d51356) (w 0x28d25abc2e90dca 0xc4c0d383570276 0x18fa5acc3310596 0x1a8c2d386431682))))))) (q (q (q (q (q (q (w 0x26ac3e5871b1006 0x2d640f58a4916ae 0x2d0c14e82a7126e 0x15e433084ef16aa) (w 0x1a3448f89a7135a 0x26c44d486950d22 0xba436d8987135e 0x18fc201861089df)) (q (w 0x2d560f28b418c86 0x17525abc5cf0c85 0x17a42d4862d1696 0x22fc5878b111182) (w 0x2d6637286e10db6 0x2d6e0d381ab0625 0x141c28583fd07d5 0x142c256842696bb))) (q (q (w 0x154c2a88a351166 0x2d86110821296bf 0xf5420e89fd0969 0x2d8e23e80f10a16) (w 0x2d962f485a90c59 0x111438d88c10fc2 0x11cc32883870fde 0x109425a842908d2)) (q (w 0x1b8436d839f01ea 0x1a3446186610dca 0xb1c1ab4b6793fa 0xe1c06d853101a6) (w 0x3c428384b50726 0x27f45b3801108fa 0x28d45af83e307aa 0x154445988c7162a)))) (q (q (q (w 0x2c343488b0f0aa6 0x244046801096d3 0x2da45b1818f1062 0x15444598b15146a) (w 0x2da65868553115e 0x22cc048818f1061 0x2d9a5b5c5530aa2 0xe7c5b5842707aa)) (q (w 0x2da40c3887f14c2 0xc545ad8b0f1622 0x22bc34a86910d1a 0x2c5446388bf1166) (w 0x15444628b0d146a 0xcc25adc4ef0aa6 0xa7415388ad0276 0x1fbc2ec865303d6))) (q (q (w 0x1a94401871b0f96 0xf545b388590982 0x1b6c1cf8427078e 0x154445986e50dc2) (w 0x230c33086951156 0x204a5b4c5530d1a 0x1b1c2e98b6d965e 0x109422288c10bd2)) (q (w 0x143429883870726 0xf54008847d0a0e 0x29845af83c707c6 0x1b9437086db16d2) (w 0x15444598b15146a 0x230c3308691161e 0x2d7e2a98b0d0d1a 0xa7415383311159))))) (q (q (q (q (w 0x1fbc2ec865303d6 0x1a94401871b0f96 0x445b188590982 0x1b8436d83c707c6) (w 0x22ac2a888b30dca 0x154c34688c30d2a 0x11145b288c096d3 0x1b6c2008429070e)) (q (w 0x12b45744b658dca 0x25438d87e116ca 0x194400887ef011a 0x1424234847d08e6) (w 0x1b845308b690a16 0x230c33085511166 0x1f825b7c5530d1a 0x2d943288b719042))) (q (q (w 0x142420f846908e6 0x230c33086e10a16 0x19044604b658d1a 0x174c12f82710bce) (w 0x1b8439d87cb0496 0xe1a5b9c6e90dca 0x169c25a83c508e6 0x200c35286a3096e)) (q (w 0xf5420d8b730e36 0x2dce03b86db078e 0x2dd63f888170e99 0x2dde153865305b6) (w 0x2dcc5b2813b115a 0x9445488310372 0xe7c04b8091003a 0x1ba43708b5f16de)))) (q (q (q (w 0x15444598b15146a 0x1a4458786951156 0x2c3434688c30cc2 0x204c5594b5f8aa6) (w 0x1fbc5bcc71b16df 0x10042a64b7b8db6 0x11a425a85030932 0x9420f8b7b0ca2)) (q (w 0x1b8402e8099073e 0x142a5bdcb0d146a 0x1fba5b2cb65095a 0x194c3658a5194a2) (w 0x1b8436d82a716fb 0x25c0488b7a96ff 0x4f458a805d0022 0x1a344618b7f115a))) (q (q (w 0x231c58686951156 0xe7c2134b7b946a 0x2dec09f80111703 0x2c5451a8b65027a) (w 0x2dfc4568691161e 0x22ac34688c30cc2 0x2dee4638b0d0d2a 0x22cc5b3818110b1)) (q (w 0x6b25b3c5530aa2 0xb2c1b98b5916aa 0x32c18c833103d6 0x109425a842901e2) (w 0x141c2a6849916b6 0x2d9c008813d08fa 0x22cc5bd83e307aa 0x2dfc4568b150aa2)))))) (q (q (q (q (q (w 0x22fc5af887f0a42 0x230c462866105d2 0x1a44587868d1622 0x231c58686951156) (w 0x2d6651a84ef0aa6 0x16a42f3863d1181 0x204c35186c70b4e 0x194c3f7871b1006)) (q (w 0x12cc20c80d3053a 0x141c2a684a116b2 0x2d9c008847d027a 0x22b458a86e10db6) (w 0x22ac461866116fe 0x2dec1ea83e30d2a 0x231c5af887f0a42 0x1a44587868d1622))) (q (q (w 0xba446288bf161a 0x13bc2a985511166 0x4f45b4454d946a 0x6e45b94b59800e) (w 0x24400e88a91062 0x2d640088a1b012e 0x2dec1f1854d083a 0x21fc2908b7f115a)) (q (w 0x2c44461866116be 0x1a4434688ab161e 0x231c45f88b30d2a 0x23145868a35162a) (w 0x13bc2a9855105d2 0x153624c84b489df 0xd5250dc1e50789 0x200c3534b5b8596)))) (q (q (q (w 0x1b2c389881896d3 0x1a344dd4807900e 0x1a2c4c84b738d22 0x2cca5b9cb731316) (w 0x1b9436d85e90b52 0x2e0e55488049667 0x13bc5c2c6871619 0x9344f582da89df)) (q (w 0x2e264f5824c970f 0x1b9415381f5170d 0x2d841984b878dd2 0xcc402f8b609717) (w 0x1cb44078700971b 0x7dc5c7c1a30006 0x5ac42341ef83de 0x29d45c9c0911723))) (q (q (w 0x4ec09e8977112a 0x17445c8a350ab2 0x26b45c38937171a 0xa74118807711c6) (w 0x2e5e33186a4972b 0x162c0d185ed0b71 0x146c33386ca8b73 0x16e40d085ad0bfa)) (q (w 0xf2c1bf84bb172e 0x3b40fb85d50bb2 0x1f5c38287230006 0x1c24396876b0f8e) (w 0x1de43bd87030e0e 0xeb400c838f0eee 0x166c2cf858b06ee 0x1f343a787bf05be))))) (q (q (q (q (w 0x1c4438988031026 0x1cec39e873f0e36 0x1ba437286e10db6 0x6862bc85530aa2) (w 0x7de4ac86871291 0x20c409e80910021 0x17451a8b151166 0x154c2a888ad0662)) (q (w 0x26400981ee8797 0xcc402e82311162 0x12ee0f5829d032a 0x12ea2dcc5531159) (w 0x28c13485b91176 0x93412581eb0796 0x2e1c15482a10342 0x65403b86e90dca))) (q (q (w 0x154c4618553053a 0x154c45f41a1972a 0x6860d083cb9352 0x2c3225dc4c10d49) (w 0x6860d086678d1a 0x2d0c383c687130d 0x199c4d647098b22 0x1cfc125825f0e12)) (q (w 0x68416d874f0e26 0x1c2637286e900ee 0x2312391c41b0c85 0x1a1c32987778cc2) (w 0x2c344638b111186 0x1fc438485530cce 0x68416d874d0e22 0x16e20d0c6e90dc2)))) (q (q (q (w 0x14845bf8b7b16b2 0x2d7c330801110fe 0x23144618097012a 0x22cc46388bf1152) (w 0x2c5451a85510aa6 0x16e6586868d0d0e 0x39c16f8b790e95 0x2d8c283886f0a1a)) (q (w 0x198437486db027a 0x1a344d68687135e 0x199e23e855912ee 0x24da384c8170fe1) (w 0x25453a866716ee 0x15643308977012e 0x240c45c89af135a 0x1a3458985b91362))) (q (q (w 0x1b845868a350d0e 0xb720d0c1a10dd2 0x1ba4370865316ea 0x184432089aa8ccf) (w 0x7ac12782211492 0xa7415389370662 0xf5420d80e70cce 0x16445b1850b10de)) (q (w 0x1a1c4d786611352 0x29d423e89ad1362 0x15644bb8095012e 0x2c4c2dc89031172) (w 0x6e45868a350d1a 0x2cfc49b46678342 0x199c08d877b827a 0x25dc04b809514ea)))))))) (q (q (q (q (q (q (q (w 0x26bc4d685590cc2 0x16e44d889031172 0x28d4343868d1626 0x1b840d081b9161a) (w 0x1a444c341a18dd2 0x2c343488b0e8b73 0x264a0d0c1a10ccf 0x26544c586610d0a)) (q (w 0x1a544554a4996e6 0x2d0e2a981a1167f 0x2c325acc1f50499 0x1a544c34b439686) (w 0x6860d08b43123e 0xb825a1c2f310dd 0x1ba4370865316ea 0x445c9889496eb))) (q (q (w 0xa9c49b813d0276 0x1742ac897711c6 0x7bc39e824c96ef 0x1fc407480eb0e22) (w 0x1b845bb865316ea 0x238403b86e90dca 0x29d25bac9a512c6 0x46c37486e10ef6)) (q (w 0x240c0dc8b748ef7 0x15e402e877b012e 0x1b223bdc55912ee 0x166c12f85a716a6) (w 0x204c39e87bd0496 0x1fbc3f8871b0e22 0x1ba437286e10db6 0xa9c5c6893696a7)))) (q (q (q (w 0x6e45a98653053a 0x238c03b86e11206 0x29d25a9c9a90af2 0x2d8c5a98097012a) (w 0x22e42ac89770ef6 0xbac179886f146a 0x269c4d6866105e2 0x1a44346891f135e)) (q (w 0x26a44c386950d0e 0x423bdc1a11362 0x25458a885916c6 0x14845bf88ac96a7) (w 0x2984008887f027a 0x25451a8b1516a6 0x154c2a888b3012e 0xdd4053810e96a7))) (q (q (w 0x26400880f1018a 0x17458a88af10b2 0x2dde0a5810e96eb 0x45c199849d01c5) (w 0x21645bb8141021e 0x1c00e8025115e 0xbbc2a984ef16ea 0x1a642c8869716a6)) (q (w 0x684179864705a6 0x11a24ec05d0ef6 0x2d8c5624b538782 0x2c54459885916ca) (w 0x27f408b4ac5946a 0x22cc42c8b6507aa 0x1a5c2a98551146a 0x191c16986990b22))))) (q (q (q (q (w 0x2b1400e80250af2 0x154c2a884ef093a 0x15e40d082f30ef6 0xb4c34c85910d2e) (w 0x1dec2a988c70c8e 0x1a444c941a18cce 0x1a1c4c5449d937a 0x127624e84ef8d0a)) (q (w 0x154c58686871189 0x231a0d0c1a10ef6 0x6845c286678eee 0x6863bd8553117e) (w 0x1dde34186871321 0x1ddc4e7868d1325 0x2c3434688c2958b 0x6863bd85530342))) (q (q (w 0x2d9648d868f1321 0x2d9434a868d124d 0x68459f8b0c96cb 0xa0d0c77b0aa6) (w 0xe92380c7030e02 0x281440c47038762 0x281653287bc8ef7 0xb8417982a71589)) (q (w 0x2aa43f14ac585be 0x2cfe01684248fc7 0x1c0e21387030845 0x1cf25bac21f0429) (w 0x2de63ac8b77902e 0x2dee12e8b7504b5 0x2dec0cc819b04b9 0xbb4177887a96f7)))) (q (q (q (w 0x7260cc81c896ff 0x2e164a081f5121d 0x2e4e47a82ef11f1 0x17625cac2c90571) (w 0xcc40f586cb16da 0x2db637286e10db6 0x2df25ccc8130d95 0x14341e38b6d053a)) (q (w 0x1b8436d85070a16 0x174c2f489aa96db 0x1c4c1c387cf088a 0x10943f983c707aa) (w 0x12b42398651084e 0x198437286e108d2 0x1a344d68687135e 0x27f45a186a496fb))) (q (q (w 0x11345c84b43896e 0x1b842e985e91356 0x109c1e384250dca 0x2e6e2ac8977073e) (w 0x3d45cec16910dd 0x1c6c4018b43096a 0x109c1ea8b9b0f96 0x4fc44a8a75073e)) (q (w 0x1b6c5b6813d0276 0x26bc3308695123e 0x2df434689ad0d0e 0xca23e5c55912ee) (w 0xa9c37486e10236 0x247c34689ad126e 0x14343654b438d2a 0x1b8436d85071737)))))) (q (q (q (q (q (w 0x1c4c409875b1686 0x194c3f787f30e36 0x2df43e58937054e 0x22e4330855912ee) (w 0x26a448f89af135a 0x1a540d086e11362 0x1a345898a350d0e 0x1f2e5868691161e)) (q (w 0x2d7c3f7c18110fd 0xf544fe885905e6 0x22cc51a84a7084e 0x231434a88ab0aa2) (w 0x1b2a5a1c5530d0e 0x2db409d887f0a42 0x1b8436d82a7115a 0x9744544b5f8aa6))) (q (q (w 0x12d25bec1af0372 0xb842cf80e50712 0x1c445be874d0f7a 0x1b845af86530fe2) (w 0x1a5445586e90dca 0x230c34388c50cc2 0x140a5afc68d0aa6 0x7ac2ec83c71736)) (q (w 0x1b6c3e7881916be 0x2c3c51a86e50dc2 0x1a1c46286610d22 0x2d0c34685531186) (w 0x109c1ea8b669687 0x4fc008887f073e 0x22b45b6813d0276 0x1c4c3f98653054e)))) (q (q (q (w 0x2c5451a86e11686 0x15444598691161e 0x231433086951156 0x1a342a988c30d0e) (w 0x174c2f488c09687 0x1c4c1c387cf088a 0x10943f983c707aa 0x12b42398651084e)) (q (w 0x230c3308b4308d2 0x22cc46388bf118a 0x2c4c3e585510aa6 0x1a443468a35161e) (w 0x1b840d08b0d0d0e 0x157436341a18dca 0x198437086db1026 0x230c4638687118a))) (q (q (w 0x28d41f085df0bce 0x154c2c285511166 0x2c34348868d162a 0x11141c3455d8342) (w 0x101c20f86130f97 0x142c28484ad08e6 0x9406480109687 0x1b84153832c96bf)) (q (w 0x6e41264b678dd2 0x1d5c5b38a2f16db 0x1dc2ae871b0e76 0x1a5445586e90dca) (w 0x46c0f588c3161e 0x177c2f282251686 0x1a443468b150b0a 0x154445981a107c2))))) (q (q (q (q (w 0x15765868a350aa6 0x2d9c38cc7190ec1 0x1b1c456873b903a 0x140c008850d027a) (w 0x18c21384ad073e 0x7ac5a1811b0aba 0x179433085e7044a 0x22ac46288c30bbe)) (q (w 0x1a4434683e10b0a 0x22cc46386950d0e 0x1b6c5868a35162a 0x154c2a881a10dc2) (w 0x1d5e33086ca8abb 0x26023b0c5e70d91 0x12ea5bec9730d0e 0x6e42cf44bb85e6))) (q (q (w 0x2e860cf8584973f 0x17925d1ca0b1025 0x17825d2c06300ca 0x261a5d3c1eb0bce) (w 0x109a5d4c9ad0d1a 0x19844d64bab87c2 0x2eb6343868d135e 0x143449b873b0d8d)) (q (w 0x12b453a8503027a 0x46c37086db073e 0x1a5448f89b1175a 0x17940f58ba5135a) (w 0x25dc1f085df0bce 0x2e8451a88b90ab2 0x2c34348855d0d1a 0x1534281473b8342)))) (q (q (q (w 0x2cac222838708e6 0x109c20f8b5f0806 0x17942ef82250e76 0x2e844bb8ba507c2) (w 0x22e4348868d0ab2 0x157447181a1161a 0x8945a1454d946a 0x2e841f085e50bbe)) (q (w 0x22e239dc6910d1a 0x1cec471c9770ab2 0x15740d08a350a9a 0x17c03085e48343) (w 0x6860d08b0c8a9b 0x17822aec5a90d4d 0x28843c24b438bfe 0x15442a988b28f0b))) (q (q (w 0x28d41f088e391c6 0x2d7e32f86d49443 0x2ebe38887590651 0x1b525d8cabf05b5) (w 0xbcc4354bb38bfe 0x21642a9886e976b 0x2ee63698508976f 0x23145ddc2ef115d)) (q (w 0x2c3434387290aa6 0x1a244d74bbd85a6 0x1a1c48d4bbf923e 0x154c4554bc18d12) (w 0xa9c32b4bc3923e 0x1a143418584978b 0x1a3c3498584978f 0x2a9e2978aa69793))))))) (q (q (q (q (q (q (w 0x11f42854bcb8a06 0x1b945b64bcd827a 0x14bc1c34b6d8dd2 0x12b41c986050a06) (w 0x1a345d084270bbe 0x68458688e30d22 0x22ba5e7ca351442 0x28d25b5c55316d6)) (q (w 0x1a345d085df1772 0x6845108b0d0d22 0x25c197820e97a3 0x179402f88e3162a) (w 0x2e842ef8607179e 0x288458686910d1a 0x425e9cbd10342 0xee425a4bd5962a))) (q (q (w 0xe1c1c9841f17af 0x324281852f17b3 0x2f445e98bd508fa 0x17942ef805f0c0a) (w 0x238c348868d1742 0x288451a8bcf161a 0x61c4574a218342 0x29025e7c55310fe)) (q (w 0xce45e788b91472 0x68429b84e90d86 0x5a444a4bd1946a 0x2f3c5edc8b917a7) (w 0x68419c8a350a6e 0x141c4718b63176e 0x2c345ea847d027a 0x29842834bcf946a)))) (q (q (q (w 0x3c425a4a618a6e 0x6144184bdd93fa 0x2f6c2a98bdf90fe 0x28d423e8bdd176e) (w 0x6e45c34be1961a 0x22a40498be0970f 0x230c45682f3170e 0x154c45f88ab118a)) (q (w 0x2f3c5ee8bb717b6 0x238c51083d5083a 0x2c3c34686870d2a 0x11f453080770d22) (w 0x28d458a8bd5161a 0x14cc5ec4a618342 0x142c28180c90a5e 0x6845ea847d14c2))) (q (q (w 0x29864718a35161a 0x107c297853313b9 0xbcc5c34bcf8a06 0x230c45688a9170f) (w 0x154c45f88ab118a 0x2e2a5f0cbdb17b3 0x13fc29b8be1172a 0x2c5451a8a210342)) (q (w 0x2c3c34686870d2a 0x22e25cacb0d0d22 0x154c5ed4b6b96d6 0x141c09d833916d6) (w 0xf544fe8bb7172a 0x25c0d0839f179e 0x1dc530800711c6 0x2f8651a8b0d094a))))) (q (q (q (q (w 0x154c5f1c171108d 0x2f840a0834d16d6 0x27f45db8b950a0e 0x6842528bcf07aa) (w 0xe7c0038077146a 0x298404b8091161a 0x2e1c4814b6b91c6 0x247c4d789ad126e)) (q (w 0x1fc25c3cbd91352 0x7d432b8b6d16ee 0x22b44548b95854e 0x1b8445f88ab1186) (w 0x24dc5ca8902979f 0x154c4d4891f135a 0x2e5658986e1179e 0x9a407482eb03dd))) (q (q (w 0x2db412582e105b6 0x1fc4388873d0e9a 0x1ba437286e10cae 0xd040d642698372) (w 0x2f3e0f781cf067a 0x175432885e716bd 0x1cf438887cd0fe2 0x2e3427e8bcf16da)) (q (w 0x9a414e82a10552 0x26bc4d68903108e 0x258c4d289a9123e 0x1b94370855311c2) (w 0x1a1c58a8a350342 0x2e5404880131626 0xe7c5b584b508d2 0x238c5308097004a)))) (q (q (q (w 0x1a343488b0f00ee 0x9a65108b0d0d2a 0x20c40c78339115d 0x11a45ca82691172) (w 0x25c0128b6b096a 0x684530839f0122 0x1a3434a88e31442 0x1dc5868691161e)) (q (w 0x1fc619e82b884d3 0x142c2348b95171a 0x2c02e809500c2 0x28840d0807704d2) (w 0x1a544718b15146a 0x2c343488b0f0d1a 0x14043f88b8a84d3 0x12b423e842707c6))) (q (q (w 0x10923f8c68d0d2a 0x32c1c3839317ae 0xcc428382b90a5e 0x29863468695150a) (w 0xe1c36a84450c1d 0x3d40704a858cfa 0x22ba070c4b50946 0x2d7e2a98831031e)) (q (w 0x2d7c5b5cbe31171 0x240c2a988a896bf 0x2e3603d88469717 0x3844fe8b5f176d) (w 0x2a1436a860f089a 0x109451a842707aa 0x1a1c3468269073e 0x2c340d08a2111c6)))))) (q (q (q (q (q (w 0xdc425d81f681c3 0x169c0f4825f17b6 0x1d9440187c10b36 0x1d2c3a8871b0e2a) (w 0x7c16f8bb7062a 0x12d407280f50056 0x2ef4070865f0936 0x10941ea84ff150a)) (q (w 0x4f45ea839f084e 0xd040d6821314c2 0x1b6c1a18339067a 0x2c4c34386e90dca) (w 0x1a545e181b90d1a 0x1fc43488b0f1716 0x28d458a88e304d2 0x3860d08a21161a))) (q (q (w 0x14bc0fbc13d0a0d 0xe4c1cf838717aa 0x684211842507aa 0x9a44718a35161a) (w 0x12d407a8bd48427 0xf5420c89fd17ba 0xc564718a35161a 0x38409f83e30a15)) (q (w 0x2c3451081a10fe2 0x9a44718b15146a 0xe4c5538af881c3 0x12ee1f18427095a) (w 0x109c2818393154d 0x1c6e55f83268e2b 0x22b415381f5158a 0x1d2e37486e11186)))) (q (q (q (w 0x3943a585531719 0x111c5db84b5170e 0xe4c2128315143a 0x1a34343852f070e) (w 0x6e451083cb0976 0x2c3c5c586951786 0x1c541ea80e10d22 0x28d40d08b0d04d2)) (q (w 0x1fa43e8431591c6 0x17643e0c75d0e97 0x29860fa8b670fe3 0x1b9437089ad126e) (w 0x230c53088ac958b 0x141c08d8ac50aa6 0x1b8438a83c7062a 0x238c51a81a10dca))) (q (q (w 0x1a343488b0f1626 0x2c3434a8bc304d2 0x3845c58a210796 0x69c0d48a8481c3) (w 0x13ec1c38a270392 0x109c2128bd507aa 0x12c4256847d08e6 0x1a1c34a8a2101c2)) (q (w 0x9a425d868d0d22 0x6845868a3511c6 0xc5616886d481c3 0xe1c2228a850c1e) (w 0x96411486d48797 0xf2c0d582210cfa 0x11cc27d83cb884a 0xf543468687095a))))) (q (q (q (q (w 0xe1c1c983ca944f 0x9621e5c68d0d0e 0x972530c221044e 0x2f540158b7b065e) (w 0x1b5424d84b50192 0x238c13484bb1442 0x141c07081a1161a 0xcbc10a4a85946a)) (q (w 0x2a14307863904b2 0x141c25d8b150832 0x28d41ea83cb144e 0x29845108b0d11c6) (w 0xf2e0d0826901c2 0x72c542c1d504b1 0x84c1cf8b7b042a 0x2c5453083cb084a))) (q (q (w 0x289c25d86910d2a 0x28d4471826901c2 0x84e0d08a21161a 0x9740ea802b0395) (w 0x2f4410a43cb84b2 0x111c25a83cb0442 0xe1c1c98425143a 0xf5451382130a5e)) (q (w 0x1a4434a8b151442 0x28d447182690976 0x38607081a1161a 0x109c109c4ad0e29) (w 0x238c13480e10797 0x3860d08b0d146a 0x68636a82d10cf9 0x175a134c2a70651)))) (q (q (q (w 0x1f0419544bb83ea 0x205c3e647158bae 0x1092471c74d0f83 0x20243e74a21888a) (w 0x1fce32885d30fe6 0x922513c719064d 0x6bc2d24a35945a 0x1f365bb87cc958b)) (q (w 0x1b9437085d90492 0x1d3c16d4b0d8dd2 0x174a389c29d0e26 0x179c31e474f8bce) (w 0x1e3e407878e961f 0xf443b5880f0f01 0x19844c143d186fe 0x1e062938a7a8ed7))) (q (q (w 0x2c4e2b78a7b8ae6 0x255258ac4490ad9 0x9b44274b5f8c86 0x2dde118826f1216) (w 0x1b322aec6db0ab9 0xbcc4ac4b878bd2 0x2e362ac88ae9717 0x142a5cac6951291)) (q (w 0x17a43184bb788f6 0x1efe40487be977b 0x2a425e1c39d084d 0xe1a548c9470886) (w 0x14a42b84bcf8a52 0x2f5624c838697a3 0x2cda5ebc5290a05 0x1c463a681eb0e22))))))))) (q (q (q (q (q (q (q (q (w 0x15ba59bc6911291 0x2ab42b64bd9892a 0xf5425384190726 0x10942638a90955b) (w 0x15644a38aad096a 0x22ba556c0e1115e 0x2ab45edc94b0aae 0x10945ec8a90955b)) (q (w 0x129425680e1128e 0x173a556cb8d155a 0x2f6631e864103c2 0xe1a556caad1291) (w 0x91a5f0c4c7099a 0x112432049eb93d6 0x2f9626f838697c7 0x2bb25f3c3b3070d))) (q (q (w 0x2ab420e8381070a 0x2fa65f08572883b 0x2ab420d8949083a 0x10765f084b48837) (w 0x251a20dc41b01c1 0x15ba20dc41b171a 0x252420d8503094a 0x1072556cbdb01c2)) (q (w 0x3842008a91092a 0x106c4a3841f155a 0x2f3a20dc949171a 0x129c2b9441d8a4e) (w 0x2f6a548c41b1292 0x2ab420083870a4e 0x106e20d8a910762 0x106c4a68553115d)))) (q (q (q (w 0x154e14e83308837 0x1e1a548cabf05b9 0x251a3acc759102e 0x155c2ac894b1626) (w 0x106c07084ab115e 0x1e1e3a585d68837 0x51a20dc41b1291 0x8b45954aad8886)) (q (w 0x2e36224841e9657 0x423a2c7ed0e89 0xa9c54847ed90ba 0xdd242ec6e916ce) (w 0xa945c74a918596 0xb443404b67853e 0x11541c346818da2 0x15cc200856e88ab))) (q (q (w 0xe041c284e717b7 0x2a26544897297d7 0xdd253cca790345 0xee42b74bed844e) (w 0x126c36a4bef8ae2 0x2614091889097e3 0x27ae4f582e097e7 0x256a021c043070d)) (q (w 0x1faa5fac6f10dfe 0xf6c28447eb8f5e 0xf8420f4bf78a66 0x2fee228857097f3) (w 0x28263758a090d49 0x1e744114bfd8cc2 0x300637584f317ff 0x161634686910b09))))) (q (q (q (q (w 0x141c281806507d5 0x301620386109807 0x174a603c2930c7d 0x302635886150bd2) (w 0xe1a605c5bb0c85 0x2f92606c4e109b6 0x113c22a4be589b2 0xf3408f84f688ab)) (q (w 0x8a46024c0f8d7a 0x1e82608c6430c7a 0x176427987d10fd2 0x11cc1f447a1879a) (w 0x5ac42b47d1870e 0x7402447e9905a 0x29e2609c0b70166 0x144c27b4c158542))) (q (q (w 0x2a1412e4c178d66 0x10940138ae8950b 0x19402e84229833 0x19443d787f69837) (w 0x18142ef4c1d8f46 0x1eb63f587ac983f 0x10e62d584390c59 0x1a23f5c4330c59)) (q (w 0xa441ba4c2180d6 0x30960b788849847 0x208a613c8230dd5 0x1b1c3758815102e) (w 0x1dd63ba837e902b 0x23d2411c8130d91 0x10a42b64c2986d2 0x207c50385689857)))) (q (q (q (w 0x281e38c882a903f 0x18b2616c6eb065a 0x27842d48a0113f6 0x1d524fdc9071216) (w 0xb7441587558ed2 0x47c45447698dd6 0x30c634688fe985f 0x30ce2118029083d)) (q (w 0x1eb631687ad0ad1 0xdd261ac2e906e9 0xa4c3218c3783ca 0x30ee2248c329873) (w 0x10cc4ea87850c59 0x30fe2148570987b 0xe92620c75505c1 0x15b2621c41f1866))) (q (q (w 0x284c5004c45899e 0x101c201856c9427 0x288e51186ea988f 0xdfa624c5a90b31) (w 0x1f8c363476f8ede 0x19d436a4c4b8c5a 0x2f5e1ed8bd68ceb 0xdfa626c12d09ed)) (q (w 0x8742fd47738ee6 0x207e40f86ea8bf7 0x23e4627c17b1151 0x314e0c788f898a3) (w 0x20da62ac18711f1 0x5ec0bc88f9052e 0x1e8e3d787a298af 0x1baa3d7c13f0a15)))))) (q (q (q (q (q (w 0x31544424a07940e 0x242c4f08a1298ab 0x37c2514a13920e 0x316e29786d498b3) (w 0x17842ef806707d1 0x281e503832898bb 0x1b52614cc291151 0x318633b8c5f8a72)) (q (w 0x13d2631c6d51221 0x15ca27ac6eb17fe 0x31962b88bff8932 0x1b52633c5a70c7d) (w 0x169c3504c699506 0x16ee2dd863c98d7 0x7322c1c19f0b05 0x67c2c341cd8332))) (q (q (w 0xae60ce82b88b0f 0x842107c19b041d 0x66c10a42118336 0x72e0cc81ca842b) (w 0xad215bc19d056d 0x67c5e342b5833a 0x2dd60cd8b74978f 0x1a025e4c19f1791)) (q (w 0x67c2c24681893e 0x280637a8a008b0b 0x19c22dbc58b0b6d 0x1ad451e46718b1e) (w 0xe461bb8390947b 0x7f21e9c37907a5 0x163c33941fd8326 0xab60ca82ac8ce7)))) (q (q (q (w 0x17e22fec58d0bf9 0xdec23745f98b1a 0x11c61bd847088df 0xe3a0fdc19303f5) (w 0x65c2be438f86ee 0x15ee0cb857a8afb 0x23322bfc1970afd 0x162c55c48cd8602)) (q (w 0x305e2a78c169573 0x2cd251dc35b1475 0x14ec2b74b358d6a 0x30f637d8c3c98db) (w 0x2b0a578c53f15e1 0x64c0f74ac386c2 0x1eb637d87ac83df 0x2d82576c38115d9))) (q (q (w 0x1c2c0014b618336 0x1c3638680028e17 0x302001c7050005 0x1cb40d140c18e42) (w 0x1c8639781a28e0b 0xb120d1c7310345 0x1db41bf42c58e92 0xdfe3b8837e8e5b)) (q (w 0x1baa397c82b0dd5 0x205c06046eb904e 0xb1640482c48183 0x1cd2398c80f0f61) (w 0x20443d94735901e 0xe40880028e93 0x1cb2390c8110e41 0x20043fd472d9022))))) (q (q (q (q (w 0x1dbe400876e8edb 0x1cda3b8c7df0f69 0x1f7c1bf47378fbe 0x1c963d3872486ff) (w 0x1e4a3bec7a70ef9 0x1e9c38547938f4e 0x1dce3d387728e17 0x1c3238ec7630e39)) (q (w 0x664008470d8ec6 0x6960d280108333 0x420cfc19f0021 0x674008419b8336) (w 0x1d8e46b8010833b 0x423d3c8a70021 0x23b400847b191ca 0x1ed647580108f67))) (q (q (w 0x423efc8830021 0x23a400847fb91e2 0x4641a80109003 0x6b2004c0090359) (w 0x3c0d6400d801a 0x6b61be857c801f 0x15fa2bdc37d0af5 0x16240d6457d86fa)) (q (w 0x15ee2c4857a835b 0x2cd22bec5890af9 0x186461e436386c6 0x20262048af08aff) (w 0x15ca407c389083d 0x69c5ab4811899e 0x2f6440bc6110452 0x20ae0918328904f)))) (q (q (q (w 0x20d66138aa90d91 0x220e00680090339 0x229e2d785b114f1 0xcc23a3c7930e8d) (w 0x235e00580cf16c2 0x310a472ca230c61 0x182c5ec48e987aa 0x1e8c60788a891d7)) (q (w 0x23b630f86bd1052 0x107c478c06107d9 0x131c47f4af1884a 0x190c1148610966b) (w 0x1d2c3754b578c7a 0x24244858b231812 0x31be2248570987b 0x317c638c22d0c1d))) (q (q (w 0x31ce38687b898bf 0x1b2263ac53f17f5 0x244654c778fc6 0x282263cc00d001e) (w 0x17a44724c7b85e6 0x31f61fd850291cb 0x13da5b7c79b16dd 0x177c1e38901185e)) (q (w 0x31fe2ab88a8985f 0x22145958b6f185e 0x17a44848ba10a76 0x1ae421489e11896) (w 0x30c448685271202 0x14e4488890b0a1a 0x2aa43654b6f870e 0x242c2d48b6e985f))))))) (q (q (q (q (q (q (w 0x14e4488890d0cc2 0x2dbe6188907070e 0x320647f86951851 0x179c36388131406) (w 0x243c33086b918ba 0x241c3118ba1121a 0x240422488fd0aaa 0x242464088ec9907)) (q (w 0x14ec442850d1906 0x155429c89111862 0x243c5b7844911fa 0x2dbe1c385271202) (w 0xe1a640caa90f79 0x23fa5b7cb6f17fe 0x2dbe5b78bff8d22 0x31e2641c68711fd))) (q (q (w 0x2dba642c309061a 0x97c61a4b6f9906 0x141d28424990f 0x310c1f683a580c2) (w 0x18b43c284109913 0x193c36547858c32 0x2dbe5b7856e8c9f 0x1794645c2250c25)) (q (w 0x179c3164c8d8bbe 0x19842f489fa991f 0x3246013819893f7 0x198428c88070d49) (w 0x2cd45b748078d72 0x1dcc3ed4b6f870e 0x1a444834c938bf2 0x325e639857a992b)))) (q (q (q (w 0x30224fdc9fb1215 0x19842bc8a011662 0x23d407981109663 0x23dc46582a7006a) (w 0x242264cc13b0272 0x30cc4654c9b8bbe 0x23d264ec5011836 0x19845098c7b0d26)) (q (w 0x3d44654c7b8d5e 0x17d453c4c9f97ba 0x97c31945f58bee 0x3286174869d06ea) (w 0x328e1ba82270535 0x1f844018ca10d4d 0x18b2650c8030d42 0xf1c2814ca59446))) (q (q (w 0x3232654c469194f 0x19846314c8d87c2 0x2f6c5b74c638cbe 0x32b618a8a989957) (w 0x13ca657cb3b0f3d 0x2cc260ec6b9183a 0x177c4858909079a 0x1a442c2890717b2)) (q (w 0x101c1fe840111fe 0x243c5b78c31121a 0x16144fd8c9a9963 0x100c22788ff0d22) (w 0x32c42b8842907f6 0x243c5b78c31121a 0x100c65649fb896e 0x27ec488853d0ae2))))) (q (q (q (q (w 0x23f45b783851862 0x17f24fdccab1202 0x326e2ec85d30436 0x3002655cc311219) (w 0xe42600c61f079a 0x10cc40f4cad802e 0x2ffc483481f8c32 0x15141c34cb18c46)) (q (w 0xd3447c4cb38a86 0x5ec65bc885196b 0xc2c63c4cb982de 0xd2c65dc34706ea) (w 0x18cc627825f11f2 0x32fe21985a9197b 0x325265cccb91151 0x32e44884c958c46))) (q (q (w 0x330635c88289973 0x31e25f8c49917e1 0x682661c295051e 0xd346284cc597e2) (w 0x309c5548ab2998f 0x332e30c8cc98cc2 0x2aca666c5e90d8d 0x2aa465c8ccf8cc2)) (q (w 0x2f6265cc90f184e 0x169c5874cd18d22 0x32e66588cb8961f 0x32de0c68181196d) (w 0x2442669c57b0ca5 0x144c28a8885198e 0x32fc4834cb99972 0x32e665c8caa997f)))) (q (q (q (w 0x331e185830718f1 0x33561da83b10c79 0x335e32083bb0c7d 0x32b62098cad0821) (w 0x243266cc2970c85 0x330c22f4cdb8d1a 0xe0c1c2863d0c7e 0xb4435085a70342)) (q (w 0x330e48786d50cbe 0x23e441b82971975 0x32dc42f8187030a 0xfae1ff83ea9977) (w 0x31e266ec34518f1 0xd2c1ba83470522 0x23e4670c83719bf 0x1492671c187030a))) (q (q (w 0x11c2292c76f0f4a 0x1e963298651017e 0xf4a672c3450019 0x15e420a841100a2) (w 0x1e3c2b287a50b2a 0x16bc3b78ab50f06 0x23ec48286610d42 0x1e3441289f91676)) (q (w 0x241c28d851f1052 0x1a34486890f17fe 0x14665c88ff1962 0x198c1e48cbb0a49) (w 0x241c2bc86510ba6 0x11cc1c383a70d22 0x182c4848c0308d2 0x330c2f385ff0c1a)))))) (q (q (q (q (q (w 0x243c20788fb120a 0x2cec47f850d0ab6 0x309c3e0882513f2 0x240402889111962) (w 0x32d21e9c6471972 0xfe42cac63106de 0x16cc67188850a4a 0x241450486a105d2)) (q (w 0x1f9c41289f911f6 0x217a3c1c9110dd6 0x60467188f9198e 0x1df46564cb5830e) (w 0x23e413981a30b52 0x2214292834d07ea 0x18c42da85b3196a 0x318c2f3822d0c5a))) (q (q (w 0x23ec48287830cca 0x1f9c3c6850d1192 0x20a421989110dd6 0x22142f385948a4b) (w 0x122428e8b970342 0xf4c48584330a4a 0x27e4286890f0c8e 0x32c437587e7104a)) (q (w 0x336c65c80511222 0xa3466e405191fe 0x1a545c983750526 0xfe42fd43d385d2) (w 0x14762d4862d0c66 0xfd61fc83f50ba5 0x309a028c56100a1 0x198466d4525985e)))) (q (q (q (w 0x182c60145958a4a 0x5bc45445fb9986 0x1e0e29b877d910a 0x15e432884690bf6) (w 0x1a842d38a431212 0x27e459d855b121e 0x191c3488907104a 0x14dc14b8c54972f)) (q (w 0x30be2ff8bb30c82 0x2214284814b1931 0x32ec4fe8657078e 0x182c234847d0ba6) (w 0x330c2fd85e70c1a 0x191c65b885f0ab6 0xd2c47c45fb9212 0x14dc4428cbb030e))) (q (q (w 0x30bc48485790bf6 0x1a444838b970cbe 0x1f0441289f91676 0x16544888cdb184e) (w 0x15a42148435106e 0x242c64a882914aa 0x144487840f103e 0x165665c890111fe)) (q (w 0x1a4448386231991 0x23fc028868d121a 0x88410745fb921e 0x12d25cbc507065e) (w 0x2e5c5538cd5193e 0x11cc27d81a0972f 0x17841ed83e7172e 0x17fc3488ba10bbe))))) (q (q (q (q (w 0xf242f985d2972f 0x13c0fd4c2f8e0a 0x104c2e985d90be6 0x1cdc1bf842b0792) (w 0x194c3d282a70f22 0x13e30f88fb120a 0xdfe30f8c2f1569 0x232c154804b0e01)) (q (w 0x39407880f50ed2 0x6821e4c8c911f6 0x174c19885e709fa 0x23dc02583cf16c2) (w 0xa7415482a70e02 0x12d423484730cae 0xe340da837f0792 0x19942cc859b0712))) (q (q (w 0x23d4027869b0d3e 0x1a4448385790d2a 0x1efc59d87c10f1a 0x187c4128c271052) (w 0x24144868b971212 0x12fc25b88c911f6 0x130442f88ff0972 0x32e4480890f0b2a)) (q (w 0x23fc34685fb1222 0x24445ff8cbe809f 0x1654260885f1996 0x186437587e7121e) (w 0x2434027890b00a2 0x1463308ccc809f 0x13a1bfccb51109 0x1422027c8ff0d1a)))) (q (q (q (w 0x1df21e4c13f07ce 0xdfa1e7c5070276 0x11cc0d086070686 0x242435d88f7079e) (w 0x243435789110d6e 0xae21bfc04f11fe 0xdfa1e7c3310592 0x290a1bfc8ff0d1a)) (q (w 0x2442215c3b9077e 0xdfc48686af0f06 0xdfe47f868d009e 0xdfc48086b91955) (w 0x3c4465404f809e 0x33c242437f81ea 0xf6c5eb85958a12 0x15c22fdc3850a52))) (q (q (w 0xefc5ab469f88aa 0x34606888d68e6f 0x17d417b827506e1 0x1b34365866f0cda) (w 0x45c57781188f07 0x1a7c263856e8f23 0x13c48188ff11af 0x2d862668a5895df)) (q (w 0x2e8462e49fb93f6 0xe042de8b5697ff 0x141c2348654985f 0x2bbc29489fa98ab) (w 0x240c47f840f16de 0x240c47f8b61009e 0x31ec42f4aef809e 0x2d862b784b709a2)))))))) (q (q (q (q (q (q (q (w 0x23fa63dc3c70a11 0x1864027890316c2 0x242c488890d121e 0x14345594b6195de) (w 0x18646138aa916c2 0x19843578aef1216 0x30c4488890d121e 0x100c1c281a095df)) (q (w 0x2d865f7857116de 0x1f9c4848c8f18b9 0x10a42d486eb11da 0x242c4838ba113c2) (w 0x13344fd86910ae6 0x221448086b911fe 0x2a0c29e85410a56 0x2bbc2078b610a1a))) (q (q (w 0x243c486804f1206 0x23b635d8a02809f 0x23fa027cc31009d 0x30c07149fb899a) (w 0xe1a061c1170232 0xdd2577c5350a62 0x101c6454b61852e 0x13a645c5df0bca)) (q (w 0x18042ef404f9906 0x134c2648386992b 0x83a64cc8ff09a7 0x177c2f2860900c6) (w 0x139426e83868c13 0x1396187837489bb 0x277624c840113b9 0x140a64fc6010c79)))) (q (q (q (w 0x4d428345958b2a 0x307e1ed8c1e995b 0x7ee382873503f5 0x1cd64128b3b0ca1) (w 0x45a33fc2d10cfd 0x87c14c4cb1807e 0xe0c1c28b6e8533 0x32d622a8a4296df)) (q (w 0x140a64fc455193d 0x1eb265bc40707fe 0x10041c347ad8bce 0x32ee1a185489973) (w 0x323a65fc0bb0e15 0xf1c4074c8f8fce 0x322c1c285949987 0x124c2ca4ccb991a))) (q (q (w 0x5d44544ccd9432 0x15602a83d099b7 0xf4620f83b31885 0x165266ec4931431) (w 0x8941074ce387aa 0x24404688ca99cf 0x195c15f867299d3 0x125c50c4ceb8ca2)) (q (w 0xf846654ced893e 0x33be57785089997 0x33c64428185106d 0x33ce1c386050341) (w 0x179467ac05f0845 0x126466e4cf787ca 0x32561eb8c9499bb 0x30cc1078bcd1195))))) (q (q (q (q (w 0x177c2f2822519ee 0x33c64e4cf787c2 0x32761f08a190a12 0x1de267cc0db01a5) (w 0xd1c63c4cfb8e5a 0x10ec1748ce099fb 0x24442b486a711f2 0x19843d48803189e)) (q (w 0x16a44f08a131406 0x1eb2670c9071216 0xf8467b85df0852 0x16a467086b91202) (w 0x13c47e890b13c2 0xd2c67e47ad920e 0x33441c1854899fb 0x24442ff8bb307a6))) (q (q (w 0x1a84353865f0cc2 0x33646784549921e 0x152435285a707a6 0x1984559881913f2) (w 0x23e461c8cfd1222 0x243c4818cf7189e 0x83a2a4c585192a 0x314c11083e50672)) (q (w 0x24442ff85e10bbe 0x6144424c538cc2 0x27e462986a507a6 0x11342b488370f56) (w 0x1a443d685490852 0x240c4868c83121e 0x152602788fd0b0a 0x9ce13982750e1d)))) (q (q (q (w 0x9d648885671979 0x280c3f088130eae 0x16a44f084c110be 0x159e34889071216) (w 0x23dc627833911f1 0x1abc35d89110f57 0x333c48745678ace 0xf4e1e9877c8f5b)) (q (w 0x61461c844d106d 0xccc19a888518f2 0x23dc62788f9066e 0x1a8c2c98653054e) (w 0x241c34a88f507a6 0x208402788fd0d22 0x27e43308b991406 0x243c48887ad1032))) (q (q (w 0xe4c20c8cd087a7 0x23dc19c8b928efb 0x19542c982a70d46 0x241c34a88f5183a) (w 0x1e7c4fc8b3b0d22 0x83a3cfc90109e6 0x318c11084951976 0x13cc3ce8c270f3e)) (q (w 0xdfc3be84b508d2 0x177c48083c707ca 0xf4c2ff8b970bc2 0x3254260885f096e) (w 0x320c48785490ace 0x23f42c28903121a 0x2e5c480437f809e 0xdfc35786b91222)))))) (q (q (q (q (q (w 0x12dc260885f0ace 0x243c48689030a92 0x1d5c488437f9906 0x10a447c8c3919fa) (w 0x1a446708569189e 0xf4e50188130f52 0x242c2d4805104e9 0x217c50188130fc2)) (q (w 0x241c30e83d30982 0x166a13ac6b70d22 0x30522a4c5b1036a 0x1b1c32985f10bde) (w 0x1eaa2b3c6b70cc2 0x159c4888653054e 0x12fc25c87bf0a92 0x204c4128b3b07a6))) (q (q (w 0x15e435b861d1406 0x1a5447a8691120e 0x159e48288fb1192 0x113403b80a5106d) (w 0xfdc10c841f084e 0x174c2ea83c707e6 0x1c8438e85f30066 0xe3c3bc877f0e5a)) (q (w 0x16642cd83890036 0x15242b386650d36 0x12fc25c84c104ea 0x1c7c3df87c107a6) (w 0x15e45018825184e 0xdfc48486b70c3a 0x1a5434888f5120e 0x23f446488fb120a)))) (q (q (q (w 0x320c4878903009e 0x331c66f4033921a 0xce01988fe814b 0x108a13ac3fd17a9) (w 0xf5c4fa437f87ca 0xfce1ff863c87a7 0x1f2a1fbc3d7083d 0x2fc41c34567887e)) (q (w 0x10922d8c5ff0856 0x17ce1ce8a7f11e2 0x205a34dc39315e1 0xb2415a471d87fe) (w 0xfce1f98b56856b 0x301a38ec71d17b1 0xacc198471f8b7e 0xce61880328e43))) (q (q (w 0x1f9c2ea843900a9 0x309c3758c3d0f82 0x13c47d89050af2 0x242c2f48b230d5e) (w 0x169c5ab40559212 0x108c1c483d50b32 0x29c02343d5884a 0x2e843048c8c814f)) (q (w 0xf84284813b0d22 0x33a41d084268873 0x33c09c8b2d1196 0x332c28485951742) (w 0x182664e8a1907c2 0x326a3abc47f1959 0x182c0d044eb89d6 0x100c1c3477d870a))))) (q (q (q (q (w 0x243c33086c88f3f 0x17a450188130d0a 0x2424357890b1646 0x144c480850d193a) (w 0x13c47e89030066 0x30e41a48c788f53 0x22143d48c51068a 0x240c01989110a42)) (q (w 0x10e430447a9921a 0x19842f488348873 0x182448789091646 0x23f448586910d0a) (w 0x144c480850d009e 0x240c0198521110a 0x1826488890d0d5e 0x31ea3d5c1791151))) (q (q (w 0x179c67485d3026a 0x1efc3e0864107aa 0x22a44128c2718ae 0x241c02a85790c3a) (w 0x143464e87a91212 0x2434357851f0a36 0x148444287ab106e 0xcc48885131202)) (q (w 0xf5602788fd1206 0x1824483843900a9 0x1eac41b83d5089a 0x146c286804f11fa) (w 0x221428989010a3e 0x240c01989110a42 0x292019cc31121a 0x336c47c885f0696)))) (q (q (q (w 0xce4818033189e 0x20da02ac5a90c65 0xce48180330f56 0x23fa052c6611425) (w 0x2ab42b843d597c2 0x13c47e803316de 0x2ab41ea85728873 0x14fc02788fd16de)) (q (w 0x29221cc0330872 0x133c1ce890f17b2 0x23f40198b6f155a 0x23fc25b86af009e) (w 0x152c1c08aed080e 0x2dbc55685730ae2 0x244402788fd0066 0x1d7c19540a58872))) (q (q (w 0x2ab45e88be08873 0x13c47e803316de 0x2ab42b980a511fe 0x13c47e803316de) (w 0x2a0c67940a59956 0x1d7e54185708c13 0x23f45b78aad014a 0x2bc2052c033009e)) (q (w 0x27ec05247a98766 0x10ac57840a58066 0x15ca215c3810766 0x23f45b78aad014a) (w 0x15c2019c033009e 0x171467e404f8a56 0x1eae3058c98814b 0x1eac3d6cc0719f9))))))) (q (q (q (q (q (w 0x243c37f88f9014a 0x244437d890b0dee 0x1b3c35647ab8de2 0x2943d6860d190a) (w 0x243c37f88f90f56 0x244437d890b0dee 0x243a052c9030de2 0x244437687ab9906)) (q (w 0x137c54147ad8066 0x15ba3e5c5730ae2 0x1bd43d548179506 0x1d7a3d5c0331216) (w 0x182c1ea4837877e 0x2942b988370c7a 0xf563d587ad0066 0x1f4a41bcb3508a9))) (q (q (w 0x20dc2b748858f1a 0x1eac1ea84550a72 0xce01980a50f5a 0x18f2052c7190655) (w 0x300a1eac387080e 0x2f923d5c3870926 0x14ac63747ad887a 0x1b54355863c906f)) (q (w 0x8b431f46ab8c16 0x1dec55948c9851a 0x2bd419b8c248ef7 0x22a648180331152) (w 0x24a2465c7290d45 0x82419848f185f2 0x16062c085e491eb 0x17d247bc5e9169d)))) (q (q (q (w 0x2ef22dac5b30b6a 0x1ac45c348f98c2a 0x494094870c91fb 0x241e3608c4c920b) (w 0x49e093812b0e15 0x242629f853b070d 0x2a7a485c3d713ed 0x247a487c00f001a)) (q (w 0x20e4488c8ab02f2 0x27ee004890e93eb 0x95a509c1771155 0x23c12d45a38b46) (w 0x2bd60bd88aa9567 0xc5a591cbe11235 0xa2412c4b2d8596 0x2d3e13e8258966b))) (q (q (w 0x2a1654281cb04b9 0x33325b7c17510c1 0x12645e74b8787c2 0x142406785029727) (w 0x20e45098914972f 0x160c32e86969427 0x17841ff83e88b07 0x112c2b84b998bca)) (q (w 0x2f3e1858374977b 0xd144874bd18522 0x22ac5b78bd10692 0x22aa487caf5122a) (w 0x243c4438b6f82de 0xd141a48008921f 0x2f44455816f110e 0x243e4878af5122a))))) (q (q (q (w 0x22aa60ac34513f5 0x243c4308c1d82ea 0x15cc63a8b22921f 0x2c8e487891f0896) (w 0x108c21283fd17cd 0x3096253891a97cf 0x22ac5918169110d 0x30346128aec9647)) (q (w 0x15cc6328b2310c2 0x243e487891f0896 0x304a576c3491829 0x2c8e05b81e70786) (w 0x95a609c1db0395 0x89c3204c158382 0x55c1158072984b 0x30c6091836280e7))) (w 0x30f6183830b13f5 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(25,95663820357678),(33,954875282531164297),(39,139103322202320),(40,7707632599821125231960260919255132),(42,911162559004888583535002779696),(57,66498447057536491931697290),(82,15975429841075831128090),(83,7379494858986439647366),(96,126033542186047456325828627),(97,65289816507438526236926088),(104,1053958323832209555),(112,1835103),(147,122407096840658888262115334),(162,119859250954395),(163,1013426478418354376),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(208,9335169527061367455956),(209,14905419600110310195234),(210,99515601338502),(214,194621209362531),(228,1035927981531660455),(229,1035927981128999046),(230,1035927981531652230),(247,2170465435547780508135207559380998),(251,990912328639144083),(253,2028384577127457100133599765872650),(254,10994736881380184383498),(263,837765199746654346),(264,1053944579064430763),(265,76472638732917312979525774),(266,1053944578930204810),(308,94905178363250421312970778),(313,123616834470152191827386402),(314,121510599155912),(315,864786795631353905),(332,7084346957107501006992),(342,11289668611578937106450),(346,102266796662930),(347,1089973376620331187),(348,1089971177462849682),(354,15532680958410100195348),(394,139104060407989),(396,1116994424628682904),(433,11585118287070851620890),(447,1058460275534053515),(455,1468216364308684806),(456,1468229558448218118),(466,69521130771167260804972683),(484,1058466873409495179),(485,9335038907826820432014),(487,8929066404872709161106),(488,8486479672687237652682),(489,1058459725644046478),(490,8892375600151817486536),(501,1067481768373346442),(505,9298244509318241714379),(506,109412288176132714901774413),(507,1058460275534569670),(525,12885680192),(526,123709890977992),(533,76473450403172853042766025),(540,12802589860397788250138),(554,132506252378321),(567,1522279352254496851),(568,1522266157712302098),(590,983142),(605,896305464738883709021490470959),(617,136903762043084),(622,136903761952921),(626,136902151110809),(629,4059228375605383596624255433863513543893737548),(631,2039910),(634,2596450519885927888721682251628570),(654,275381985895248969211676247904023964546144418740633666),(657,2028478672963555933725056765018140),(658,316950433490448339557239455806),(676,108203325463027739284398121),(678,129207784038539),(681,102815746965555),(686,113643491664804369251631160),(691,132505379938511),(701,194620672491619),(702,194621209395299),(703,34156139369260888311283782),(704,1094503917571096746),(705,614092012594657280801826586802),(706,1859799),(707,16242262243),(714,8929215044004330766538),(721,1049465718582927530),(728,1139543212648243404),(730,20771641885508748347590385332159676450),(731,13282160193960348811304),(732,15503982688),(733,1121528814205984976),(761,70730683825120790760251596),(762,20771479616325677961960456857401491490),(764,13429734148749316948012),(765,8929282601297611768013),(766,13429788193594314162220),(772,76473708765686172778922184),(807,940873120095352197866945404979),(819,1135043453391888414),(824,13724936101522781667380),(825,13724936103172250435636),(826,1139547611231781084),(831,138554908754132),(832,16645005533),(845,70730204196260227071967433),(847,132506252443860),(853,76473745654662473696542925),(885,15643415502335595233342),(896,14351864145614343323654),(897,8486466158039661658246),(898,14315123789751604543522),(899,16711942240),(900,3416435),(901,14942159955973048975366),(902,15089733908562725388294),(903,15089887040847405711394),(904,11474644996457991987250),(905,15532964688485360787494),(906,2474726351099091641509265270980634),(907,3514655),(908,3547451),(909,11474424287090700599338),(910,623996742093032377856596467912),(911,1085497268072095913),(912,1094477525197996179),(913,8892375592454631850127),(914,3318039),(916,9150593972441799458873),(917,3547423),(918,14499591248083033849922),(919,15938563407514948059198),(920,3187043),(921,100059920719902),(922,2596450521700091462463364203692094),(923,76171219020326789786992841),(925,9298217479472999424154),(928,11179303436497883742270),(930,91580853711258267641577520),(931,2777395),(932,3219811),(933,3481963),(935,109416530981314513498554442),(938,3547447),(939,1094495670428213395),(940,2744635),(943,139103322112200),(944,14020592919508079820916),(945,80273610948675),(947,3547457),(948,2596450519885927753594450164989974),(949,9298086821201158496334),(950,3252597),(951,14647165200672710262850),(952,3285347),(953,14942313105852063088706),(954,15052993570294320398402),(955,2039922),(957,316950433453554854158465171512),(958,9335169527061703000269),(960,1013431426891784399),(961,284378990019264943986674732126636339133730541925810210),(962,2596428236361126785952045410631750),(963,128452869835063674763034666),(965,3481935),(966,3514703),(967,3187027),(968,995414277253963912),(969,3318099),(973,3383643),(974,3416411),(975,130306356682952),(976,20272958265725159303583896166506029098),(977,3514715),(978,916177787804466874361016172628),(979,80273610948638),(980,70730204205267426326708425),(981,70730278001255868154872008),(982,1121520016837714127),(983,986403780672577675),(984,1035908187906162790),(985,1089951383434608754),(986,1080944184179867760),(989,3383655),(991,3449191),(992,3416427),(997,139104932864208),(998,2973999),(1000,64987548258139110620332170),(1007,702641815480746012),(1009,3121521),(1011,3481969),(1012,702645114417438744),(1013,911162558709727166457323462735),(1014,684627416971264024),(1015,85768416772121),(1016,95207409795660822098821162),(1017,2474741208495294084009736333312074),(1021,1116972981198831736),(1024,1053922586415644778),(1027,316950433453550337364429570077),(1028,68010231737543660301041803),(1031,114363102478407),(1032,136904298914000),(1034,2596457951153752797660602337820734),(1035,139103322177736),(1039,2596450520792732942904845803315262),(1040,3383667),(1041,15200693646216638922860),(1042,15495841549745918820414),(1043,623996742093032377856596476104),(1044,15790989454925271646270),(1045,94905178255164030256037917),(1050,316950433490448339558178996286),(1051,1139543211977171151),(1070,284754923200821343185946230806),(1089,810746350761476242),(1090,2974031),(1107,20106703344301110340738612848971055138),(1108,1008912431080783918),(1124,132506721984685),(1125,62478746394127924395127306217507848288),(1126,869296443176206390),(1128,837749804301860922),(1130,864771402066083904),(1131,132506252443863),(1132,927821796849270862),(1134,117659825176744),(1135,981864992377716826),(1137,2974007),(1138,21270183535850636224066439779113746480),(1140,69521315265630145689002184),(1141,76473708761179823231574216),(1142,124826313759667768529502267),(1144,9150404751430072582169),(1145,1135006073687965820),(1146,1058448728716075162),(1147,21270183535850636224066445277879730218),(1148,111225898334040836727767088),(1150,14020102025498623565916),(1154,123615100291544634567647238),(1155,104575551798932479471476767),(1156,123709890822301),(1157,1058459725644292241),(1159,113811668475958),(1160,123157516566545),(1258,12322934001327489499206),(1259,126457662546031),(1260,1612349146718330947),(1261,1612349146718330915),(1262,14832836817),(1263,113813011112078),(1264,131956831797359),(1265,747749031476021552104815714321),(1266,131948912320577),(1267,131956428636225),(1268,126450683093057),(1269,2231218577591130044095430696157206),(1270,9150621011627119288416),(1271,9150621011629736509529),(1272,2596420795723388815156560611590182),(1273,136347495702593),(1274,123157517303862),(1275,932357836364963985),(1276,3449209),(1277,819754099772031030),(1278,119311441690777),(1279,3383599),(1280,13872496542763753201752),(1281,15237587132713985097790),(1282,2941243),(1283,316949526353262665233898815514),(1284,2596450523211285630467598665105464),(1285,3383611),(1286,1080943081916342302),(1287,3481959),(1288,15680227915243555700774),(1289,105565331259446),(1290,2596450523211285643983345752408126),(1291,14362091585),(1292,1058466873409683663),(1293,65289669010057027776749704),(1294,119311240405195),(1295,977397681265098894),(1296,1085481323140268174),(1297,13614273654227544555582),(1298,116562259992721),(1299,15975429841075831193642),(1300,1058448728514674830),(1301,747749032988717620942231429162),(1302,3023151),(1303,1058439924568932382),(1304,105565330604095),(1305,131956831281259),(1306,111527465422395325798498318),(1307,747749033136291575730931097614),(1308,123154966519839),(1309,11437526296992653131814),(1310,14020088512500382261301),(1311,11843359168564891631658),(1312,8154325639884241059904),(1313,1139543212648366288),(1314,123709823869082),(1315,86319984803898),(1316,138552827355238),(1317,123709018415257),(1318,132506252411087),(1319,117657543196806),(1320,3121523),(1321,86319984803870),(1322,3514721),(1323,132504104665257),(1324,132506252411081),(1325,2744623),(1326,3449143),(1327,102258809692190),(1328,11745468558),(1329,1135026965348048954),(1330,3416379),(1331,2580767),(1332,1008911882130563130),(1333,1135030260057505857),(1334,1008926176184377434),(1335,707150362641645626),(1336,3121499),(1337,1134987379708313724),(1338,1008886590141939808),(1339,9298028310144627409052),(1340,2028448957264014187371642338213922),(1341,1013431426891841743),(1342,139103322177743),(1343,1040449725382910154),(1344,139103322103961),(1345,139103322218696),(1346,8486322025257252274310),(1347,1040432131049119914),(1348,119861130412127),(1349,1139534415145410638),(1350,3481903),(1351,124825649438156246720233486),(1352,12953493680),(1353,14362984543),(1354,3383607),(1355,9335065931624279081170),(1356,626472622208433566263493066932),(1357,12885418043),(1358,963870386218524806),(1359,819735405792378934),(1360,2596450519885927753590051581509646),(1361,3547439),(1362,1117010368218447929),(1363,139103053766856),(1364,3416445),(1365,963876435008110638),(1366,123709286916303),(1367,7121262964894740168750),(1368,9298028306845622304814),(1369,792729752825897095),(1370,14315123807345938333762),(1371,131955220668446),(1372,13282155690358707970088),(1373,1058448728581857446),(1374,1062978718233223343),(1375,2580791),(1376,11474424287090700599322),(1377,36874414461772357402050582),(1378,1044962122311188519),(1379,1094504467595583658),(1380,3383631),(1381,138552827453561),(1382,138555109851265),(1383,138547123134494),(1384,136352327803005),(1385,136353804197953),(1386,9298172437973059895374),(1387,136352327802993),(1388,1121524414682103910),(1389,136354475286653),(1390,136354475286558),(1391,136355549806721),(1392,136354475802753),(1393,1117015865105063990),(1394,9335137996915838034141),(1395,14832279698),(1396,7674777888649368436870),(1397,8301989710653403234502),(1398,869294794916208694),(1399,121510733349021),(1400,8634058125577939419334),(1401,102266258841646),(1402,100062068219958),(1403,14631485535),(1404,990912328639307915),(1405,131957099716638),(1406,126457662529566),(1407,128656685785118),(1408,927847088032440384),(1409,12886327359),(1410,136354072559711),(1411,108203325476542386792874022),(1412,136353267253343),(1413,126458200178799),(1414,264948790594866604011866636302),(1415,132505110683753),(1416,1089999759597133854),(1417,123709756735695),(1418,1085491220020134095),(1419,8080597228530393317516),(1420,1117019166458519654),(1421,842269899086741643),(1422,9150670557827942449320),(1423,131957099716711),(1424,132505715417264),(1425,8597119583838369095820),(1426,1053965469784858720),(1427,9298167939323382202461),(1428,15772237997),(1429,138554573168849),(1430,1116994424628641944),(1431,3383659),(1432,309521584070648513799190675530),(1433,2535600816102068336287974356025400),(1434,1085463728873414798),(1435,15503720512),(1436,972895730300797011),(1437,3449203),(1438,3039547),(1439,936862532081139847),(1440,9298244509318241452204),(1441,1139543212648317098),(1442,8634058125027579117706),(1443,792727552393306248),(1444,1116998273120780456),(1445,3023211),(1446,109714741005477705530802224),(1447,1085463729074946190),(1448,8707908161061572706400),(1449,977373487780929670),(1450,76171219020309195453202601),(1451,9298244509318241714380),(1452,747749033136291575730863915022),(1453,1135009373095297180),(1454,8634062630277010899082),(1455,8560226104488653357120),(1456,132504104665233),(1457,66196621656182437952249999),(1458,933942),(1459,16616688732438838669006218255830958086),(1460,15200693644016407478328),(1461,123154966773785),(1462,91277699838055891182370830),(1463,100062068129821),(1464,3039601),(1465,933990),(1466,1053944579265749130),(1467,1080943079768596527),(1468,2580783),(1469,8633913992245169733770),(1470,13825409102),(1471,1116976274834137143),(1472,968387732895285383),(1473,3121529),(1474,9150422825756194070571),(1475,73148683047312037668110543),(1476,93998041037982652673867790),(1477,9150449786876590481433),(1478,1085491219147604166),(1479,2028404384168011861222355525255174),(1480,1008885487810895901),(1481,1013431426891849928),(1482,12886401088),(1483,120960977551507),(1484,8670987648019868237962),(1485,14020520861914041892980),(1486,1008889885857407005),(1487,108202919603130169624551471),(1488,16242229475),(1489,3121467),(1490,129207784136843),(1491,129207783759915),(1492,15033319520),(1493,1058466322848465038),(1494,1008924522420543584),(1495,15385134030717125541914),(1496,11621728020403931463718),(1497,1139544862318485724),(1498,963853891261636663),(1499,1094495120404332698),(1500,1139541012551123098),(1501,864757652734271518),(1502,123709823770769),(1503,123153356161078),(1504,2039862),(1505,1040449725315760270),(1506,111830139837875022511693879),(1507,2040035),(1508,1859767),(1509,1139531116342493384),(1510,986406529451647123),(1511,106114684625049),(1512,106114214731921),(1513,1008892084880662553),(1514,121510599164104),(1515,1058469622188753101),(1516,9150670557827942711496),(1517,15101264077),(1518,7933045819780329840787),(1519,85771571437598),(1520,123709622509772),(1521,1085497267669557424),(1522,136904298930380),(1523,8154438278260954095758),(1524,123709488234700),(1525,1117016417008984216),(1526,12953518253),(1527,15101296841),(1528,139104060383445),(1529,981902376980406299),(1530,138551351058529),(1531,1139539913039519898),(1532,1058466322915647686),(1533,123709823754385),(1534,21270183535853054260186620573977657400),(1535,73148720008360226878767308),(1536,2596450518979233524010710370738238),(1537,8634067138824709456076),(1538,1135037413930541228),(1539,1085497268139204777),(1540,13356005721448725102666),(1541,1121528813870252208),(1542,123709622419609),(1543,856686849419560108616812060701),(1544,9298244509318241820880),(1545,1049465169229701254),(1546,1040428282691272873),(1547,12765709902292852490266),(1548,7674777888649368625296),(1549,114363102093451),(1550,100062068129817),(1551,1139539913509396685),(1552,61057026490673648194666635),(1553,106115221495953),(1554,132506990543021),(1555,15348267597156242407486),(1556,100067235586094),(1557,123709823844433),(1558,2596450519885927753596099096821786),(1559,9298244509318174605513),(1560,94905289007702009469853725),(1561,114363102478471),(1562,12953452601),(1563,128106058088617),(1564,132505111371945),(1565,1085491219147604103),(1566,7121276478450052571190),(1567,15101296721),(1568,15975159621249294188566),(1569,8486466158589753508040),(1570,1121520017039089872),(1571,130307229155533),(1572,108203325476542386793103430),(1573,21270183535851543029125133690326450256),(1578,916142128071627733735354294322),(1580,73752592536779443454320793),(1581,1139544861982810325),(1582,8707921672962785788108),(1583,76473561182725834091962572),(1584,1139544312227045589),(1586,15101239504),(1587,132506990280809),(1588,1139544861982859464),(1589,13873000952519625441368),(1590,123709555384477),(1592,131957302051020),(1593,13097485548602093813766),(1594,123708816728209),(1595,13614273655877617483884),(1596,810743601982406702),(1598,990912328639324365),(1599,95663887704110),(1600,3121511),(1603,12952477745),(1604,579425459663930110651060027592),(1605,9298240006267967611082),(1607,128457112667268170233217104),(1608,91819019985034),(1609,2271899778577775247328590166507564),(1610,1085496717980852429),(1611,262474119589653374185372729350),(1615,8892389116998885998797),(1616,8356830640249743220153587906314320),(1617,8855306451275415355536),(1618,2596450520793212621307754507272254),(1619,120960977616971),(1620,120960976576587),(1623,3039579),(1624,7969822195092963901585),(1625,139103053611165),(1626,9335137998015416770772),(1627,130306826453197),(1628,121510263660744),(1631,122406174359336165880971270),(1632,129359785583222627934887998),(1633,114363101438023),(1634,9335169527061367455961),(1636,2596457951153937287620437081817150),(1637,623994928667413969166757707983),(1639,14020102025499160502364),(1641,916182623507745332878251966514),(1642,132506990485703),(1643,132506990485680),(1646,1058466323519676623),(1649,73148129640483477639520461),(1650,869289297358069899),(1651,1067455377946534026),(1653,7545972485668694533214476157222994),(1654,1103511116020621519),(1655,986399382491603098),(1658,936862535503929483),(1660,64383048328715367900954771),(1661,12064621030353373036610)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125e32c84970cf9 0x313644a816d1171 0xbb439484d710dd 0xe7c0488424989f) (w 0x314e553850698a3 0x18b262bc2a70ca5 0x179c2ea4b7196e2 0x69c13e8b1c98c7)) (q (w 0x166c11985d498df 0x1f9c507874b0c5e 0x31ee37086e50db6 0x28d23a2c7450495) (w 0x206a51ac8f903ea 0x32c0ce4c8398f6 0x142424a8cb8833b 0x69c10a4c858a16))) (q (q (w 0x18c5bd8a850396 0x17c43644c8d950a 0x326e10383ce9933 0x32760cd819904b9) (w 0x44a655c1f51351 0x313c48f4cad81ae 0x32ae6558936989f 0xae25d8cbb10651)) (q (w 0xc9a65cc3310666 0x32f61248cbb96f2 0x331e2f28ce70bbd 0x3212666c3890b3d) (w 0x334621384230762 0x195a66cc3e10bc9 0x6cc5c74cdb88d2 0x15e432841b38376)))) (q (q (q (w 0x337e59e86548377 0x154a670c2711075 0x154e12382e103d6 0x339e1bb8cfb071d) (w 0xb6a674caa3048d 0x16245c74cf1854e 0x2a5416d458986fa 0x1f043de4cf38eca)) (q (w 0x33ee5c186a299ef 0x184a33fc6d10cfd 0x32ec1264cfd845a 0x1b943748cbc9977) (w 0x14dc2844cbd8dc2 0x121424a850899ff 0x2e0c3644d018f5e 0x340e24a84849707))) (q (q (w 0x2882682c1b9134d 0xed42124397872e 0x1dea1dac44516ae 0xc9a3bdc6610982) (w 0x2ab21b0c361053e 0x15bc2b98a218a76 0x15cc6328be696af 0x15c2683c44b177a)) (q (w 0x1eb6070856f0f5a 0x1b220ddc6e10375 0x15e43294d098bd2 0x170c31e4d0b8dc2) (w 0x17841ff85e49a1b 0x1fc04488309a1f 0x22cc03d88409a23 0x6044454d119a22))))) (q (q (q (q (w 0x22cc0bd89469a27 0x10dc3194d1592ee 0xdac1b388aa9a2f 0x3416682891e9a33) (w 0x253445781791079 0x22cc08e888e9a37 0x47444e4d1d9262 0x346a68fc93d1182)) (q (w 0x104a690c0b71472 0x1bec3f54d238866 0x343c67e85e08fd7 0x289e513872e99fb) (w 0x2244574d258d6a 0xa144ab4d27928e 0x243d94d2990a2 0x9e40044d2b801a))) (q (q (w 0xd944664d2d84fe 0x66c12b48cd86d2 0x240cc800d0012 0xc2c1838d2f801a) (w 0x3400488d09a63 0xd9c6988c789a67 0xc2c18089fb001e 0x297c4554d31860e)) (q (w 0xc0419a88cd14bf 0x34be0078d2e919b 0x3242466c8cd1a61 0x324612c825700ba) (w 0x34c61b483651225 0x30a2699c00f1a65 0xdcc4664c299a32 0x297e6988a5e919b)))) (q (q (q (w 0x1cce518835f0e65 0x3c004800d0f4d 0x34660c788b89463 0x95a698c2271461) (w 0x7fc69882e385c6 0x1a8a698c8ad1462 0x2e0e37186dd1706 0xbf45818a9b1a61)) (q (w 0x34c64668733060a 0x2469ac00f11a9 0x34d269bc1ff040e 0x2e0a69ac009001a) (w 0xb8a5c1c5e90b52 0x24b469b8d35044e 0xbf41828d3106be 0x233454d8b030e66))) (q (q (w 0xbf6346894885c7 0x23360ee81d704ad 0x442241c4950905 0x181c2f0403d807a) (w 0x25f254dc2030c0f 0x228a21ac4350876 0x2222581c5130a2a 0x18fa698c8630302)) (q (w 0xf342084d378bfe 0x240c1b3891e9a73 0x224c29089a29a77 0x1dac4bf4b039606) (w 0x215433088508ed7 0x2d420280749a7b 0x2abc1ba4d3f815a 0x1cca557c86105c6)))))) (q (q (q (q (q (w 0x28c26a0c2e306ea 0x350413f82790666 0x35063998c2910b2 0x1ccc6a08369155d) (w 0x2abe61482310636 0x3506518836913f5 0x15ca5ccc2091731 0x8242f24d43896e)) (q (w 0x351e34585829a8b 0xcd419988cd1a5d 0xe041c1854a9a93 0x2c0e5818b268a97) (w 0x2302593c54b17dd 0x2aba6a5c92506d2 0xcdc1b4888702d2 0xc341ba4d4d8e66))) (q (q (w 0x354634888b49a9f 0x2d046a58b83117a 0x199c4668209117e 0x231417988c71186) (w 0x22d25c1c1e51156 0x35345c18d4b8d1a 0xce41998d411a9e 0x30a45578733066a)) (q (w 0x22f2557c73306ea 0x17a445f4b838d22 0x9fc1998d409a9b 0x30a43998aaf04f2) (w 0x2abe25b856e8e67 0x8245a04c298a1a 0x6fc5594d4184ae 0x81c0cd8a311567)))) (q (q (q (w 0x22c0cc4d5383fe 0x354c12c8257011e 0x146452288b69aa7 0x22c3d34d558a1a) (w 0x33cc1b84d57811e 0x3566271856e99e7 0x356e2288457070d 0x14226aec6ef0d91)) (q (w 0x35861f38d5f8272 0x11926b1c61b0c65 0x1e9a231c4630702 0x22da232c08d0122) (w 0x2a0c46386b3083a 0x96c02f82149acb 0x75c0d388cd1acf 0x16a43174d6983ba))) (q (q (w 0x35b6312826f1ad7 0x35be14782951461 0x22da6b8c0410221 0x30ba6b9c8c30d72) (w 0x20c2617c38308aa 0x22d26bac87f0306 0x6344574d778d0e 0x137c52c4d7990b2)) (q (w 0x35f60c688589af7 0x21626bfc7c10ba9 0x1fbc42c418b8316 0x36061e688b68fdf) (w 0xe1a6c1c3cd09ed 0x4ec2834d8588b2 0x1bbc2f48ca49b0f 0x36260fa85d4994b))))) (q (q (q (q (w 0x1baa6c5c513116d 0x1ffc3384d8d8d6a 0x36461f084229b1f 0x364e22580930845) (w 0x365645686b5118d 0x2b6c4d886f713a5 0x2fd4535894c95b7 0x15e450886ea94d7)) (q (w 0x1a544354a118d6e 0x1a5445a4bf590c2 0xd9418d8a5f1b2f 0x261c260886a86cb) (w 0x130626088589b33 0x9fc6cdc2ff06e9 0xe0c1c284609b3b 0x36666cc89929b3f))) (q (q (w 0x1b226d0c7e10c59 0x32042cd4a5194a2 0x368e02f82569903 0x28c26d2c3bd008d) (w 0x45a6d3c349068a 0x96a6d4c03b01ea 0x303452c4da39b46 0xa345184dab8702)) (q (w 0x116c6884dad8526 0x76c12d4daf8892 0xe041da41db83c2 0xe041f689de876b) (w 0x36ce2e28b409b63 0x28e651c8d191061 0x3466145829113f5 0x2ab26dac52d1489)))) (q (q (q (w 0x36de2b78571098e 0x28da6dcc0dd0231 0x127c33f4a378c42 0x30f61808c3c8cff) (w 0x316a51cca391a35 0x155c4834c5b8cee 0x23e637788f8920f 0x220a3f5c6190fd5)) (q (w 0x1ad41b04883801e 0x34362228d0c86c3 0x23f2667c6ed199d 0x155460748fd8dde) (w 0x20ae359882a981f 0x22a2215c3b90855 0xdb462748a981c2 0x346e30c8d22989f))) (q (q (w 0x345a2c4c1970b11 0x1afc6c44d178c32 0x35b637a8d6c9a47 0x142403c6ed100d) (w 0x12645f340518d6e 0x36260d38db297cf 0x2ff250ac6f51429 0x15543d04bfd8dda)) (q (w 0x312e3778c4a8f43 0x207a474c38111d1 0x1af4600481f8df6 0x17d62c685f49803) (w 0x34922dac58b0b69 0x6440d9435986b2 0x6ce2c588a68323 0x2842453c6151949))))))) (q (q (q (q (q (q (w 0x188451a4a118c3a 0x328637a8ca0946b 0x147241ac6ed1069 0x1404f451d8c2e) (w 0x154468d409d813a 0x32963108d22813f 0x326a028c6f500a1 0x1abc5fe4c9b8016)) (q (w 0x1e8630f87a097fb 0x30022a8c551103d 0x1bcc1ac481f8aaa 0x1dee376877a86b3) (w 0x28d2453c6b1114d 0x1bd428e4a358dde 0x3006112860e8a3b 0x346e4d8816f1145))) (q (q (w 0x50600280070281 0x3342691c5790b35 0x17ac53c4db387c2 0x19c112821494f3) (w 0x2f942b942158bba 0x36ee3dc857c844b 0x8b41108a8718dd 0x7140de8b1c9b7b)) (q (w 0x323e647880a838b 0x15c261fc50d187d 0x16a44e94dbf84ea 0xd1c5184dc1937e) (w 0x1254230856c9b87 0x83a6e2c383070a 0x371e2f085df00ce 0x3726423843712ed)))) (q (q (q (w 0x372e2f08d0f0c25 0x37364dd85a9139d 0x373e4db85a91389 0x23726e8c00f1939) (w 0x1ec26e9c27904fe 0x9e4696800d001e 0x3c3fd4d2d84fe 0x1c0a6eac009001a)) (q (w 0x26526ebc00507ca 0x17626ecc9910cc2 0x15b44a64ddb879a 0x377e34a898e9bbb) (w 0x2f82205c40b00e9 0x32043644de18a7e 0x1b8c36e85e90af2 0x19846954c818dce))) (q (q (w 0x3400787fb14e6 0x3c0cf47fb8012 0xdd2539c009001a 0x16a43514de384fe) (w 0x379e09d85089bcb 0x28c26f4c73314bd 0xcd41998deb8522 0x61c4578ded86ea)) (q (w 0x1eba6f7c1851062 0x1f8c47c47af87ce 0x1ccc45647e391fa 0x23e26f8cd9706ca) (w 0x5fc43f4df3886e 0x19842d48c809beb 0x372c11485e09903 0x37de13888308453))))) (q (q (q (q (w 0x332637686af1991 0x6046f7830b10b1 0xccc518833710fe 0x32426f7c8b9066a) (w 0x1acc2924df9827a 0x15bc0ef87908a4b 0x320c3644dfb86ea 0x17a437786610b52)) (q (w 0x37f615382dc9907 0x29463578a510ca5 0x37fe1b2873310c5 0x3806436855710b1) (w 0x384701c52917d1 0x381e700886b1c0b 0x38470387811c01 0x21a42ac88589c03))) (q (q (w 0x1fb2700ce011c0f 0x1fb6004800d001e 0x46c2348cdf0659 0x337e1b285090a06) (w 0x3c00680091001 0x3c004819a9003 0x3400488d89c13 0x6e448c4e0b801e)) (q (w 0x18844db4e0d92f2 0x2bcc0194e0f8c4a 0x384608e889295e7 0xd1c1a5868711b9) (w 0x7d431087149c27 0xcaa38ac3650d7e 0x114c1c34e158d7e 0x38460968e109c2f)))) (q (q (q (w 0x384c70cc2931a9d 0x329447182da9c27 0xa9c1b385790372 0x386e0f5825691c7) (w 0x1fc4bf4e1d835e 0x1aec35b893a9c3f 0x388e073886a9c43 0x389648981f51245)) (q (w 0x34007800914e9 0x33c61b28cf09c4f 0x38a6091812d10fd 0x38ae2aa85571165) (w 0x246a69cc61f1a71 0x340084e239c46 0x3c00487b09c5b 0x3c6954e2f801a))) (q (q (w 0x92452d84129a57 0x33a6674872e94b7 0x38c649481b91379 0x18f2719c44d0c85) (w 0x36322edcc110bb6 0x281a6c6c3650dde 0x19242cd4a0786ca 0x21ba71ac6a30c93)) (q (w 0x181a71bc8b902e6 0xa941704607840a 0x68a71cc3650176 0x7462c781d10582) (w 0x38ee07880f50335 0x19e6535867915c1 0x37c2535c08912ed 0xdac6f8435f86be)))))) (q (q (q (q (q (w 0x1a8c2cb8cf09c7b 0xef405480469c7f 0x2ddc13b89549c83 0x248c0dc89b684ef) (w 0x272a491c24b146e 0x32925bbc6fd0df2 0x14fc6064ca58bd2 0x391626888911c87)) (q (w 0x16a40dc8a8f1941 0xecc2b94a8f8c36 0x17fc14b86409c8f 0x1b0421c84f69c93) (w 0x392e0e385a48873 0x11545c68e47070d 0x391e28d8772971b 0x1dd2726c51f0365))) (q (q (w 0x1792727c51f0a36 0x147c7234e5187ce 0x394e3db81ac9c8f 0x1c3a72ac5b30ee9) (w 0x241a72bc2f105d6 0x376462b4907878e 0x315e4ca86b51322 0x2a4a72cc20b04b1)) (q (w 0x22c58d4e5b8126 0x39763a585d49637 0x2396358861511c9 0xc9a72fcc33149d) (w 0x30ca59ec653167a 0xf8c2114e6187c2 0x4a43804e63811a 0x399e60685729ccb)))) (q (q (q (w 0x3632734c11d1121 0x1ad430a85e91cba 0x397622d86409b1b 0x305a052c0a50e5d) (w 0xf1c1f08985025a 0x310c1c18b8c982f 0xf5c2f14e6b8892 0x336c2854e6d8c02)) (q (w 0x4b42f289850aee 0x20841948c170236 0x1ad41b28a0b0f36 0x2a4c1f08af68f37) (w 0x39be225857299b7 0x356a738c1590ed1 0x15cc739c56f0a76 0x39de63a8c0d1ceb))) (q (q (w 0x5dc0b688431122 0x5ec4c3817310d6 0x39ee4a488b51cf3 0x261457b812d140d) (w 0xd2446e4e7d916a 0xd2418588dc9cff 0x36d44484e8186ea 0x3a02741c11b023a)) (q (w 0x10f44744e81868a 0x3a1e6068b129d0b 0x39fa744c1af04ad 0x2d6a745ca911a9e) (w 0x3a36740837514c2 0x374e74083451ba5 0x338e1c2852919c5 0x3a2273fc3451cfd))))) (q (q (q (q (w 0xba45ad82db0442 0x1a2c4c54e8f86ea 0xa1c4c786171d23 0x22446e9886a9d27) (w 0x263274ac16f02ea 0x72c4b98ac70c3e 0x210c12b8093011e 0x2d6c0b58221045a)) (q (w 0x3a045e78e8d1122 0x299c0b34e9786ea 0x2c2a533c3650656 0x75c12d80930d16) (w 0x5a442188911cfe 0xdd474b886b02e2 0xd144484e939d26 0x9e442188dd02d6))) (q (q (w 0x2b0274bc27f050a 0xd944488e8f023a 0x2b0649986b50d86 0x388c46687111bf9) (w 0xa9c5608dd31cfe 0x246c1b28e931322 0xba449986b50d86 0x39ec45a8e9706ea)) (q (w 0x23c34581ca8e23 0x8845e78e8d04ae 0x1b0c1ba8e8116b6 0x3a04448816b1086) (w 0x3a3645a8e7b1d2e 0x3a0e0968e831309 0x7ac03b8e5b14cd 0x1ad4741825704b6)))) (q (q (q (w 0x210c4488e7f03ae 0x21ac711817102d2 0x3a544c389331d1a 0x39ec45a8e9706ea) (w 0x22d47408ac09cb7 0x1bb40ae87689583 0x3a2c53289930652 0x5a46fe88910e9a)) (q (w 0xa9c560886b1c46 0xba43888e5b1322 0xd9445a8e9706ea 0x39ec49986b51236) (w 0x1c465f98a0682bb 0x3032560c0eb0e01 0x2a2c4c34e5b887a 0x15ba21bc43b086e))) (q (q (w 0x16a45b94a8b981a 0x26343028a8a9d17 0x845a94a8b8d7e 0xb2c1678113021e) (w 0x3a3666b8aa696a7 0x3032747c0271825 0x12343394e938806 0x1c2408d8c54891b)) (q (w 0xd9473e8c27140e 0x1dc12c46738d76 0x3842958af698ab 0x1a7c26c856e9cfb) (w 0xd9435d82689d2b 0x15c426d8d5a84d3 0xd1c46e4e978ade 0x5744ca827f04f2)))))))) (q (q (q (q (q (q (q (w 0x34dc6b44e999cf6 0x21aa74dc37503ca 0x22445e78e9d82d2 0xd1c1a5834d11ba) (w 0x3a6473d815d132a 0x1bd46f2415d916a 0x3a6635d89909bcb 0x3a7e43581691169)) (q (w 0x1ab2750c34b11b9 0x1b4446e830d0b92 0x2a0c26f83470696 0x23fc312849c8b93) (w 0xa9c5b946d18d32 0xa9471c8a069d47 0x3a961b2872f0eaa 0x1c143db857d0a91))) (q (q (w 0xe1a753c7010e16 0x2c863208b21080e 0x3aa6632869f0ae6 0x19a43294eab88b6) (w 0x1c2c3dc81a30af6 0x6dc0d880bb0e1a 0x1ad41b28cf11bfa 0x2c8c3224669854e)) (q (w 0x138c20384091d5b 0x116c2b9857117ca 0x9bc136898f1086 0x1c6c16d4eaf84be) (w 0x246c751871b86ca 0x3ac631289950d6a 0x1a8c3e384bf1571 0x15ec4fc87310d4a)))) (q (q (q (w 0xa9c1938b3d0eb6 0x3ac40d88a4916e6 0x24cc35a891b06ca 0x18844ca89870de2) (w 0x264c0ae88ff0c4a 0x12e428f8c928f8f 0x1a9466786c9097e 0xa9c3cd88031026)) (q (w 0x7ac0f68a4916e6 0x246c4c4895f0f8e 0x261c37889330d6a 0x18844c6861b132a) (w 0x23fc31389730c4a 0x3a423cdc99302ba 0x1c2a3e3c8ff0c4a 0xb84040808501d2))) (q (q (w 0x1edc5468a5d048a 0xc9c2bd875d0eb6 0x26446ec82a7167a 0xd9446d895f0f8e) (w 0x24cc4ca86b51236 0x57447f86250c42 0x1a2c62b42459326 0x241459d87b90af6)) (q (w 0xb641938a670eb6 0x9140db824305aa 0x1ad41b288db12be 0x18840708933132a) (w 0x57447f86251316 0x246c4c988b50f36 0x204c28f86ca8487 0xa9c52888210bf2))))) (q (q (q (q (w 0x1a2c4c88dd918ae 0x395c3dc87dd0af6 0x26243cd824303da 0x24cc35a891b11b6) (w 0x26544c386f1116a 0x18944c586210c36 0x90e4c9815d11fe 0x210a122c15d0f8d)) (q (w 0x3ac64b42d982f2 0x1c240b38c5701d2 0x257c3a9874d0e2e 0x2e3a2fcc36511b6) (w 0x1ad438d479b85e2 0xa9c11c8237132a 0x97c1228c351322 0x39ec499891b0486))) (q (q (w 0x38ca11bc15d11fe 0x8dc56c82d9052e 0x1894313898f12e6 0x39ec0ae88ff0c36) (w 0x2e3a11bc987116a 0x1b340db81b1043a 0x1dc2868249049a 0x4a44c28cd10a12)) (q (w 0xcac152811b025a 0x26244af832706c2 0x90e35a836511b6 0x28f42cd866d1c99) (w 0x15dc0dc86c90d9a 0x178c2f2898b0bce 0x90c0f581ed0b02 0x1ad446d895f182e)))) (q (q (q (w 0x6e45b942438de2 0x191c1b2824d05b3 0x59c0758ea686c3 0x1f1e1b2829f063a) (w 0xb6c07582eb0f35 0x6e475287c705c2 0x1cbc3aa88290e2e 0x7cc1b288250f7e)) (q (w 0x1594366479b83da 0x2b1c1e385e70826 0x7ac3cd898b0b02 0x90c4b9808906c2) (w 0x246c46d898912be 0x1e8c3c6899311fe 0x1cbc38c8aa31052 0x20943df8a031026))) (q (q (w 0x261c37880e10d6a 0x17443238365132a 0xd8612f8e808487 0x159617881b105b5) (w 0x90e499815d0485 0x97c0b08c3505bd 0x262c0dc8247049a 0x7d41b28e150d16)) (q (w 0x23fc48d8243131a 0x1d545518e7b02ba 0x1bc435a872f0e32 0xd940708995130e) (w 0xd9469242439266 0x332428686728f8f 0x2632339c2a706ca 0x376433947dd83ea)))))) (q (q (q (q (q (w 0x246c4c982431322 0x1bc407088b51266 0x90e11b8995130e 0x2244b98c1719a1) (w 0x4b44c2811b00ee 0x9340dc84ee947b 0x29260928e6489df 0x224455183610495)) (q (w 0x1cbc38c8269023a 0xd8645a83650d6a 0x1c2c3dc81d119a5 0x6e40db8669120a) (w 0x28f40ba886b06c2 0x20a43d18269024a 0x2cec39787190eaa 0x7cc1b286b5104a))) (q (q (w 0x1f1c0fa898d03da 0x236c45a86f1054e 0x1a0c4c8895f1312 0x3844c382370486) (w 0x26540ae88ff1236 0x31aa092ce7b1266 0x179c58a863d096e 0x204c66786c90a1a)) (q (w 0xc9c3ad8a0b13f2 0x74622486b506ca 0xe542ed8c190b49 0x139c5c682970b7a) (w 0x15c4722853f1642 0x262c4488c650ae6 0x189c4b984490c4a 0x8de47f861b131e)))) (q (q (q (w 0x315c17582f10b11 0x2cec67880e901d6 0x7b43ad85f91586 0x9a4120823f03e6) (w 0x376411b811d03a2 0x22d44ca86b51326 0x189431086e50db2 0x189c4b9861b131e)) (q (w 0x1b444c882a711fe 0x246c312898b0d16 0x2db474841d191fe 0x1d7454688ff1236) (w 0x1bb435a8a65184e 0x4940e889951326 0x24cc1b2815d1cf6 0x108c2258842846f))) (q (q (w 0x336c11b807700f6 0x309c54988b511fe 0x264c37686b514ca 0x39ec09281d1132a) (w 0x8de499836502ba 0x179c2f48be3131d 0x191c5b68b728483 0xd94195875d151a)) (q (w 0xed44c742438d6a 0x15c42868b9311fa 0x1ec421844b1cde 0x8dc4c6824300ee) (w 0x204c6138a9315ee 0xd941958a0b14ca 0x74435a88ff1236 0x22d40928e8302ba))))) (q (q (q (q (w 0x264c37689331cf6 0x1e6c5b94237932a 0x191c46d898912be 0x90e37686b503ea) (w 0xf4c16f8c0d1c45 0x25cc42182f11cde 0x22403d823d16ce 0x281c1218077010a)) (q (w 0x246c46d898912be 0x26340f681f31d06 0x1ad4397875503ea 0x2b02121c3650dda) (w 0xf442b9436181d2 0x1eec3f0862d0852 0x39ac4c785a90b36 0x3a142bb85e70372))) (q (q (w 0x16042f285e31316 0x90c5498af719b6 0x8dc0f581f5131a 0x23fc48d89930dda) (w 0x4940e888b5132a 0x8de499815d1cf6 0x39bc3d6852917c9 0x6dc0d88b668487)) (q (w 0x39ba2c0c1ed03e6 0x25cc42183d317ca 0x162603b808900f6 0x263211bc683046d) (w 0x11a42868a190482 0x204c32a8ccf0d92 0x97c3ad8a0b1676 0x1ad41b28cbd064e)))) (q (q (q (w 0x3032120c6ed054e 0x39bc43585710a52 0x217442182f30896 0x9040b2816300f6) (w 0x37643e38a9315ee 0xa9c45a89950dda 0x2a3427742419322 0x13be48d83650eba)) (q (w 0x2614448852d1d29 0x108a2d2c12d023a 0x210c1da8e6f1b7e 0x1ec2c48daf12e6) (w 0xcb427780770112 0x1ad41b2898f0b4a 0x246c15388b5132a 0x1ec1388cbc876b))) (q (q (w 0x2a4c57b82431086 0x264c1da86ef0f8e 0xa9c45a89950482 0x2642120c91b1322) (w 0x37644ca86ed0ce6 0x179c2bb8a508487 0x90c66d85e30bca 0xa9c4ca86ed1bb2)) (q (w 0x3a0c50342439322 0xa9c4ca86b5116a 0x11521dac91b1322 0x44c2b785730942) (w 0x39471184e3061e 0x2ebc39344ef82ce 0x1bbc4c785a509de 0x265435a8365076a))))))) (q (q (q (q (q (q (w 0x264c2c48991054e 0x263448d81eb0486 0x22d40e8824103ea 0x2f1c2f243b591fe) (w 0x90c4c983b519b6 0x9040f581f5131a 0x24cc09281d1046e 0x39ec0ae88ff1236)) (q (w 0x7460dc8e90824b 0xd9431081f5144d 0x9061b28bb0846f 0x2d9c3868dbb0a91) (w 0x9c44214243854a 0x252450b8986876b 0x162669b898e89df 0x169635d86831321))) (q (q (w 0x8e411f8a3f06e1 0x1aec5b9423986ca 0x17e63b283708bb7 0x1236329848d0cad) (w 0x1c3c39887ff0af6 0x58445a46558e0a 0xd2c5e788dc82c3 0xbcc4358669868e)) (q (w 0x93412f816105be 0xd941958673848e 0x1622368c1b90c4a 0x167412f85a70b52) (w 0x189400a80190496 0x92c12f8d368b13 0x169c2d48017131e 0x1ee42be859b0b3e)))) (q (q (q (w 0x90c2c482df1cae 0x263436881f303da 0xd9446d898912be 0x3852368c1b90c4a) (w 0x19ce1b281f50ce6 0x7b41758589171d 0x159416d82e103e6 0x236c4c4895f064e)) (q (w 0x1b42393c1b906ca 0x19cc4c68727054e 0x299455187550f7e 0x309c39788251d4a) (w 0x19ce1b286250372 0x1c7c393c3471d41 0x18844c7898d0bfe 0x4940ae88ff0c36))) (q (q (w 0x97c334479b89de 0x584435824b10bb 0x3a42482c2e105e6 0x33c2513c6f70ce6) (w 0x24161b282a7120a 0x68c2bd86650ca5 0xd344484a3d8f6e 0x28f43858121147f)) (q (w 0x7cc0f68905036e 0x9a411b83270aca 0x1d545138991054e 0x1cbc53287091546) (w 0x19cc4c5879b184e 0xd9446d898912be 0x57447f891b1266 0x1bdc27780e1024a))))) (q (q (q (q (w 0x385a090c9871326 0x17fc3208cd718b6 0x994131898f1086 0x20445a426384be) (w 0x263c2ff8b1c8f37 0x1e6c5b381cf04d6 0x91c00a825f04c6 0x236c4c4895f049a)) (q (w 0x24160dc859106ca 0x16a44c782931a6d 0x646394a278b4e 0x29462cd859d0afa) (w 0x19c2513ca270e4d 0x15f425c87710ffa 0x1bdc2cd86a30d4e 0x1dc64fc87bf0ce3))) (q (q (w 0x6e41b2890505bd 0x283c40186708ffb 0x1cfc3fe8751152a 0x26344c986c30ee2) (w 0x1dc614f81b91322 0x98c5b380851169 0x257c12682470f36 0xbc41b288db1312)) (q (w 0x59c45a47fd9326 0x24cc1b28017120b 0x1c2c3cd8904802f 0x16742be87b7002e) (w 0x1d0c3df87170b36 0x236c4af87fd0e7e 0xa940dc80e106ca 0xc7c3b882d70642)))) (q (q (q (w 0x26144c68991144e 0x1b7c35f86bb0d82 0x23fc092898709de 0x246c4c9893302ba) (w 0xd9442e824685af 0x294407488b48643 0x246c0dc88db12be 0x1c2a3b8c15d11fe)) (q (w 0xc8c3b880170182 0x1e4c237832103e6 0x366425c82c30f6e 0x1a8c35386710afa) (w 0x1c5c401859b0b3a 0x1d3454a8a8d141e 0x257c16d87510ea6 0x384361836511b6))) (q (q (w 0x1b0436f89870dee 0x57447f891b0372 0x1afc4c686bb144e 0x49427789931266) (w 0xc9200bc12105ae 0x1d5438c82e102c2 0x1ee42be859b0f8a 0x93412382631cae)) (q (w 0x26341b288db1312 0x3b2060c1b91322 0x29443db81290e4a 0x167471c80190afa) (w 0x1efc19282e10b36 0x1cf439f8a6514ba 0xd9446d895f0182 0x22d2060c2f30372)))))) (q (q (q (q (q (w 0x1f143aa82e106c2 0x1c143dc857d0b36 0x3040f981ed1cae 0xb5c00b82eb05e2) (w 0x26244af81b9144e 0x23fc48d836511b6 0x264c277812502ba 0x261435f898d0dbe)) (q (w 0x24cc09086bb0d82 0x5600a8b66802f 0x1c12060c5db1265 0x302076c36105d6) (w 0x2fca00bc121002e 0x27c4b940c1869a 0x178a090c3c707c2 0x7ac06081211772))) (q (q (w 0xb8408d8161131a 0xa9c1348237064e 0x29943aa86831322 0x20a4613872f0f1a) (w 0x186c48d83650372 0x1274709898f0df6 0x23fc34c80e11266 0x13bc092801702ba)) (q (w 0x20438540c1930e 0x16940604081810a 0x190200bc933002e 0x13400a40c18bfe) (w 0x26340fa8e15049a 0x263c421845b0182 0x9bc136826704c2 0xdc451d82df04be)))) (q (q (q (w 0x29943b38aa30eaa 0x26244af8c270e5e 0x189437c836511b6 0x116c06040158372) (w 0x9bc136898f1086 0x162416f404d84be 0x27fc54a87bb0486 0x27c43b281f303da)) (q (w 0x257c4c6804d06e2 0x1be41b288db1312 0x2a0a090c1b90c4a 0x15cc2b880b50782) (w 0x56445a412980ee 0x299452e832b05be 0x4a45b6873d0e7e 0x9b44c7884308b6))) (q (q (w 0x7d44f8825f04de 0x189437c83650242 0x1f7200ac0150372 0xd94679871b009a) (w 0x90c15380148487 0x15c200ac1b90df2 0x54751426188b6 0x5c4c98949154a)) (q (w 0x246c0ae88ff024a 0x28f45b942639266 0x2ec0f981ed0e16 0x208416e8329064e) (w 0xdc43b28a951416 0x26244af898d009a 0x6dc00a836511b6 0x90e37c82430362))))) (q (q (q (q (w 0x116c3218ae50ae1 0x9bc136898f1086 0x282c3b2837104be 0x98c12181f5064e) (w 0x544c586f906ca 0x5c4c98949154a 0x246c0ae88ff024a 0x388c45a40159266)) (q (w 0x98e74188b48487 0xd9439e8a650656 0xcac0b082de84cf 0x309c3978a650eaa) (w 0x318422a416186ca 0x2d9a161c5ff0182 0x112c4b980870106 0x9c413588430252))) (q (q (w 0x97c161898f04ca 0x257c133824d048e 0x26441b288db1312 0x19cc5b94083854e) (w 0xa4c39340879236 0x1eec36841298586 0xa9c4ff8a951416 0x15742148d428587)) (q (w 0xb0c3f088030c66 0x2634094898f144e 0x363a16bc2a71322 0x1574351870f091e) (w 0xb0c16b880304d6 0x4a44c78b73144e 0xb6404181ed010e 0x1b0c46d8989131a)))) (q (q (q (w 0x246c1538991053e 0xcac55f82de8107 0x58445a816302ca 0x7d41b28267049a) (w 0x5860b88842810f 0x39f4540886b177a 0xb6404341639526 0x20e48d82a70106)) (q (w 0x1cf453282631c29 0x3194590408786ca 0x25cc4218e6f177a 0x22d46d7808900f6) (w 0x21c126824704be 0x2c82043c1f506ca 0x74404341658932 0x1bd44c78129131a))) (q (q (w 0x246c15389910106 0x2a3c5b940839326 0x210c25b843700fe 0xa4c1488dfb131e) (w 0xd941ba872704be 0x2a044b982e9010f 0x20c15382f310d6 0x24cc1538991048a)) (q (w 0x4940ae88ff1236 0x20e00a8993002e 0x191c48d82d90e35 0x1784369856e84c7) (w 0x166c2ae8577096e 0x1d4454a8a0f1006 0x6e43398a2705b6 0x263c37a868b1316))))))))) (q (q (q (q (q (q (q (q (w 0x7ac0fa898d0252 0x98e48d836504c6 0x25cc1748647010d 0x98c179886b1502) (w 0x23fc49982451236 0x264c00b812502ba 0x2242043c083002a 0x25cc1a68a811d3a)) (q (w 0x6e451e42458c4e 0x7b42b282db0e16 0x3ac07481f503e6 0x1da461687090eaa) (w 0x98e1b28c270e5e 0x1c120b1c1631169 0x7cc0f682bb06c2 0xa4c146824911ba))) (q (q (w 0x25cc044866904be 0x297416e8e231502 0x1d743ad81b1151a 0x263c1b282690482) (w 0x3a0c0b182630dea 0x246c4c888b5048a 0x264c4af898911b6 0x15bc7498cc482c7)) (q (w 0x190a122c52b0ae2 0x58c47f42638892 0xa4c37a898e82c7 0x2fcc3938a89140e) (w 0x189c1a68375048a 0xbcc4358a8112e6 0x20c043816305d2 0x246c4998993002a)))) (q (q (q (w 0x5c092815d11fe 0x1f2c22d8842802b 0x1a0c00a40838312 0x19ac2788470810f) (w 0x1e542bd86530cae 0x1c2c38686550f6e 0x2ec0fa81f303da 0x280c6fe8269064e)) (q (w 0x8e454a8a0b1042 0x1d940dc81b70362 0xa9c1b2837119e6 0x138c6d588168177) (w 0x58c041886a82c7 0x257c05d86fd131e 0x1a6436188db1312 0x20e48d88ff1d5e))) (q (q (w 0x189c37e8a890e21 0x25cc4c785410a56 0x138c54081630ade 0xa9c04182ed10d6) (w 0x24cc4a480871322 0x4940ae88ff1236 0x15ba041c015002e 0x28fa043c4e30b92)) (q (w 0x22d4043886b02d2 0x5c09280150106 0x26440908e90802b 0x246a041c6bf0d76) (w 0x26440ae88ff03a2 0x21e49980150d76 0x1b5c1b2808319e5 0x21c35f898d009a))))) (q (q (q (q (w 0x252448d8993154a 0x49400b8933002a 0x15ba026c15d11fe 0x19d4302808397ca) (w 0x264435f898d009a 0x2614092852b0d76 0x5c49980150d82 0x1b5c74586a6809b)) (q (w 0x26440268129131e 0x5435f898d0d76 0x21e09280171266 0x287454b865b0bbd) (w 0x2fbc2b88c6118d2 0x1afc4c68a8b0ade 0x261429586bb1322 0x323c63040bb8d82))) (q (q (w 0x139c2148a27010e 0x2fbc2b8898b096e 0x264c179868b0ade 0x14ac36f86d71236) (w 0x4a44c786c1130a 0x1afc4c686bb1322 0x5402680bb10d6 0x1a0c4998125002e)) (q (w 0x24cc00a86bb1322 0x15340318cd0802b 0x114c6c240178bca 0x21e0fa8326809b) (w 0x23b205dc5791b19 0x30a450a41218c4a 0x14b42b841259992 0x5762e383868253)))) (q (q (q (w 0x189c36083cd0975 0x15c4228808282c7 0x20c22b8a828107 0x2de470a40838f96) (w 0x292a0e8c1f5146e 0x2d4c173423988ae 0x1c9a133c2c90352 0x5473d826985fe)) (q (w 0xdd414887268587 0x26da161ce7b0586 0x266a16bca33163e 0x267a16cc6b10d66) (w 0x144c4d042e78d5e 0x16fc719432193a6 0x97c21480b08647 0xb9e35982e6864b))) (q (q (w 0x10de35886af1385 0x972228c68b15f9 0x18544be446f812e 0xf0c02344b98c3e) (w 0x2104219884e8787 0x1ae44e84435886a 0x1eca173c2e71346 0x18944bc44bb8d5e)) (q (w 0x1ac44d444ef8c4e 0x157637789aa89e3 0x190a292c5130a49 0x15f622685c5052a) (w 0x7fc2c4c27b04b1 0x2dfc47888608b4b 0x2dfc5c588648b93 0x19560068e088bb7)))))) (q (q (q (q (q (w 0x196e007800d0285 0x19a635c86bd1385 0x2a82335ca231ac5 0x1cba338c6250372) (w 0x186c4be46738d72 0x17741f546758c4e 0xd7448143eb80ce 0x9bc69345dd929a)) (q (w 0x1c466c588c68da3 0xcc238dc7010fad 0x2522392c8830caa 0x268a3a8c9870dfe) (w 0x162c35047538d6a 0x1adc4cf458f8b1e 0x50a334c6691336 0x17820a1c005000e))) (q (q (w 0x3c7164205840a 0x10405b47718012 0x14c406f81568f27 0x1d4e36087528f2b) (w 0x32c23cdcb851389 0xa541914305860a 0x1ede2da8d628647 0x2ba3dccb8905c1)) (q (w 0xa9c50347dd80d6 0x217601f810e8ffb 0x271a077c0ef0f4d 0xb6616c89a30d7a) (w 0x220e24c84a10221 0x23c619f833b1461 0x34004800f0fbd 0xd441a78d32920b)))) (q (q (q (w 0x262606f811292e7 0x34004800f0f69 0x97c03b80b293e3 0x18fc1168b409417) (w 0x271c289899a9447 0xd4c1158156944f 0x4bc098870a9467 0x28fe0b7888a8e17)) (q (w 0x222a525c5e91895 0x182c2dd45158a2a 0x294635d892c8b77 0x1952544c13711a9) (w 0x6e4691421f843e 0x24fc35f89c29517 0x1adc4e34a8f9c42 0x22240b788ac952f))) (q (q (w 0x270470989c49543 0x5bc44d4aa5938e 0x1afc4564ab9917e 0x5e44174abf917e) (w 0x37dc4604ac182de 0x228461889a0958f 0x2b664a089c513a6 0x24ea1b1c11d06c5)) (q (w 0x5e441d4ae58d6a 0x1afc3588942963f 0x1bec37889cc9643 0x2d4e68d88c6967b) (w 0x2d9e49e81f51381 0x2db645f86b1118d 0x2de60d481ab0535 0x22b25bfcac117bd))))) (q (q (q (q (w 0x231a5c2c9310112 0x7d465d4b8991f2 0x2e36670893c9717 0x21025c7c33716fd) (w 0x1ff25d7c97d04e2 0x1aec46147fd8d76 0x1d4e3a98a629763 0x22da531c6551b95)) (q (w 0x27425dcc8ad0d82 0x24fa5efc6bb0d6a 0x2f7c4a18be38d5e 0x22e45c8889497e7) (w 0x39a44994b9196fe 0xccc19a88dc982f 0x30c630d898e9833 0x315e35c86c1127d))) (q (q (w 0x5ec634c17510c9 0x24d435d899e98d7 0x5ec6be4c7398ae 0x21b435c8878991f) (w 0x3400488de9927 0x5bc42b48df801e 0x1fbe3f78c9782ea 0x360a658c5ff0e3d)) (q (w 0x6044824cbb8d7a 0xa5c4f84cbd8fda 0xa446a74cd38516 0x62e0bc818a99c3) (w 0x62c41881751059 0x349617f8a5699e7 0x350e4ba807f1089 0x21146a182710495)))) (q (q (q (w 0x24ca6a1c675133a 0x37643654d7d86ca 0x34aa6c1c9951326 0x2c845724d85868a) (w 0x362e1f08cc695cb 0x2f8a6c6c69313c1 0x17fc6e34bdf97be 0x10dc54b89d097c7)) (q (w 0x2c8457289c6886f 0x10ec1388a34952f 0xd246724a3580f6 0x2c8609c850495cb) (w 0x2f7c672cdd91429 0x264c6cc898f1316 0x2ff44e44bdf932a 0x7d44e34d8f939a))) (q (q (w 0x2ec4e54dbb9286 0x273c4de89c50f36 0x264a05dc94113a6 0x272a6fbc6950d12) (w 0x280c5b44d8f9b1e 0x369a704c5a916d3 0x1b146d04e179846 0x16a450a85511406)) (q (w 0x5d470b45518866 0xbfc1a48a309b43 0x20c40ba8da105f6 0x5d407e87ef0316) (w 0xa4c2df8b408317 0xd244f84da1834e 0xd244004e17868a 0xd143f74e23868a))))))) (q (q (q (q (q (q (w 0x20b461187ed1c5b 0x1dc271cc375044e 0x5e45608e4d868a 0xd245398a629ccb) (w 0x1edc3184a63868a 0x39a60b7889c8f6f 0x38e23dbc61b0f6d 0x9c46b140a38146)) (q (w 0x204a71cc5a90876 0x3c36487b10242 0x34ac2f38009001a 0x34cc47987fb1b8e) (w 0xd141ba83490526 0x38f45bf8bf30462 0x9246eb8d108243 0x8a40f5820f00be))) (q (q (w 0x38f41ba834904be 0x2dfc735c23113c2 0x4844f0872f1546 0x1a543478bc917e6) (w 0x1a243498e3d0462 0x19ae2d4866a8243 0x2245c28d1d0149 0x17c55182491bae)) (q (w 0x8a439781eb041e 0x2784531825f0516 0x28c5e88b6106ea 0x1a543478bc917e6) (w 0x62c71e82310242 0x28d442540a38d26 0x26e449c89bf136e 0x213c2f48d6a8243)))) (q (q (q (w 0x342251ac855109a 0x26fc4dd89b70cc2 0x35c08749bb9372 0x38e45b3824894c7) (w 0x2ec0908a3500f6 0x1f841188e7f0526 0x38f43978aa31406 0x48612f8e0f152e)) (q (w 0x23cc65285791375 0x2ec6958e231a66 0x4845b08bd119a6 0x8c41a283750692) (w 0x309c3e08a031026 0x48654b8e3d1c1e 0x22446c185211329 0x280c4098bf50242))) (q (q (w 0x383c34a868f0d12 0xb4c34980a3152e 0x28e6cb818b1c7a 0xbfc17d83490fd9) (w 0x325c0c580a30602 0x62c051830110b2 0x2162090c34d0147 0x28d6090818b192e)) (q (w 0xd1c54bc2911209 0x347674c89329a13 0x2b041ba834b1a11 0xc0409080a302de) (w 0xd1c6f54ac1946a 0x2dfc684c3750696 0x48451a83011582 0x17a440a40a38146))))) (q (q (q (q (w 0x325c19b80a28243 0xf2468187ae946b 0x28a3d7c2e7086e 0xcd454b4ac1971e) (w 0x5bc19b83750666 0x28c51a83011582 0x2b041808dec946b 0x62c0518a3510b2)) (q (w 0x62e1b28d308147 0x2b405983bd0091 0x28d61168b1c8093 0x102a54bce1f10a1) (w 0x74720422f845e 0x9de11882768817 0x25ca560c29119a5 0xd9419449738686))) (q (q (w 0xcae1b2832a8653 0xc9a196c3650659 0xd94415432786ca 0x28de1b28a369057) (w 0x34e25c7c3651c29 0x1af43d04c978aaa 0x23b61b288ec8f43 0x35aa669c30b1bf5)) (q (w 0xd940e84d038dea 0x21e35f808683a3 0x37123d7c00b0f5d 0x64c0fd4d318926) (w 0x10e61b2843883f7 0x99a11bc6bf046d 0x6542c042678596 0x16061b38670832b)))) (q (q (q (w 0x296a338c3651859 0xd944914a5b8c4e 0x149637885249247 0x1ee2052c3650149) (w 0x18845c547b986ce 0x30b62bc8c829717 0x337a4ddc4371375 0x1bb43db4c838d76)) (q (w 0x1e0e37e87828f6f 0x37f2624c6171891 0xd9c2b24cdf86ca 0x340e30b8d028acb) (w 0x21a2aac5551975 0x1ebc5f9408786ca 0x317e33b8c5e8f5f 0x2392491ce0f1245))) (q (q (w 0x153c29248e58dde 0x153e35f8b8a8a4b 0x28025c5c6b11859 0x1dae4be89790ed6) (w 0x2372500c2911b35 0x26a2616c34b1a4a 0x1aec4314cbb8bd2 0x218a6b5c8791a73)) (q (w 0x166a6cdc8750d7e 0x8ee2bc85d50476 0x7d45b382711099 0x2cbc11d8a029b8b) (w 0x17a468187e10f76 0x261a11dc61b0d5e 0x16a411d4deb8146 0x15cc63284e68477)))))) (q (q (q (q (q (w 0x37ee5f584611bdb 0x262c4c7823b1319 0x30a45fe423b932a 0x37f66be8cc89853) (w 0x186c1b285191991 0x24cc4c28e7f1122 0x38564ca8993131e 0x385270fca011831)) (q (w 0x48c4514e239402 0x390629384549c73 0x15cc32283bf1bd9 0x30a66148dfc9d03) (w 0x2ff46e04dfd932a 0x5c44624e8396d2 0x21b2745c85310f6 0x3a4645b884502e2))) (q (q (w 0x2372749c171105d 0x2c0c6644e999402 0x3a764d789ad1362 0x2154750c16b1145) (w 0x14644484ea3918e 0x38f47518cc9130a 0x21440b5889e930b 0x26144c94ea39186)) (q (w 0xcdc1188d8d1d46 0x261619983351d32 0x58643581611169 0x264274cc2ff11b9) (w 0x26140b08a011c2a 0x39ac11d80ba9c2b 0x1a4c5bc8ba106aa 0xb9c3758a8d0462)))) (q (q (q (w 0xc041ba822704be 0x388c71e89851c2a 0x2ee6188991130a 0x228a3f4c7e910b1) (w 0x22724c2c8c702d2 0x16a45bcc8c102d2 0x1a843498cdd1376 0x2fbc25b84e71bf6)) (q (w 0x143440188130ade 0x19843578cc91406 0x3a2c19b87e9130a 0x26ee6f580bb1c7a) (w 0x30c619a83331ba9 0x34aa4ddce1f1375 0x26426fdc3350666 0x28742ca49bb9376))) (q (q (w 0x138426d8b930ae2 0x143474b4e1599a6 0x37544798cc91c3f 0xccc19a8e151946) (w 0x38546954ca38602 0x26ec19a83331946 0x2ec71e82311bd6 0x389a4ddc2311b1a)) (q (w 0x371c11d4ca3868a 0x97c1138ba10c26 0x2fac11883750d26 0x8ee4dd8deb1d16) (w 0x30a41a4898510f9 0x8ec17482fb1d32 0x26ec6f58e3d1d16 0x16cc3b185228477))))) (q (q (q (q (w 0x24006800f0292 0x263a309c35513e2 0xaec46d895f0f6e 0x139c35084890c26) (w 0x15bc5f78429096e 0x14342c683f90ae2 0x1f843308cc90d92 0x38f450188131006)) (q (w 0x139e4ca822704be 0x139c1ba82e91bf9 0x2fcc05d84e90146 0x28044dd8deb1c7a) (w 0x8ee4c889930476 0xdd41138e150535 0x356c733429b8602 0x139e74b85270a52))) (q (q (w 0x2ec1188deb0536 0x2f246e340bb8476 0x363405d423b834e 0x5f443f40bb8462) (w 0x349442c88311b4e 0x5a4749429b8176 0xa6c73f86138fd2 0x1ede05d82971a4a)) (q (w 0x3a0422d86130535 0xdd474c8349045a 0x28c4c387b71522 0x136c34f429b8176) (w 0x5ac44847b78ade 0xc045b088b51086 0x349473f80bb0536 0x64205dc6890176)))) (q (q (q (w 0x33a415582a300f2 0x7d411b8a370bda 0x340c2f3823b1352 0x211c4d387e1151a) (w 0x28043498a030dd6 0x389c30d83650d76 0x26944d689ab126e 0x28c1188963135e)) (q (w 0x58203cc37504be 0x2a642b840a39402 0x5ac3ef41619506 0x136c0b0423b8022) (w 0x1e40518cd309c2 0x2ec1a383390696 0x1ea203cc0bb0e4e 0x14ac5418a7d155a))) (q (q (w 0x9a403c40a38a72 0x2ec1a38c2d0176 0x2aea03cc68f0d12 0x188c4be40bb837a) (w 0x37320b0c9d71372 0x31e2134cb691d06 0xa6e5798333066a 0x62e1b2818b126d)) (q (w 0x1c9e4d3862312ed 0x30623d4ccbd1c4d 0xbfc3d448db84fe 0x236c5488375066a) (w 0xc0455583748f53 0xcdc18d88a90f52 0xa145c847a980f2 0x2a1c0c58bde9377)))))))) (q (q (q (q (q (q (q (w 0xdd41aa83010442 0x28520c5c9bb1522 0x37543fd8d2d06ca 0x36641a28d3313e2) (w 0x9e413f818b17e6 0x26ee0c58dd30d26 0x2a441ba83491d31 0x22a43d4818b1376)) (q (w 0x1e447f418b80f2 0xbfc60c47a991b6 0x22f23d4c7a906ea 0x2de4672889902d2) (w 0x35f41428bf30fd2 0x1ea403c8af30d26 0x14345f98d828fd3 0x263a454c4b70ade))) (q (q (w 0x204c50188db8c2e 0x1fa44c588a99152 0x1a4c5f9818b1afa 0x9fc73f89930f52) (w 0x1fa603c87a915e6 0x15cc1e884e104e9 0x345c214876b0ae2 0x34f43f088031942)) (q (w 0x16a430b8a151406 0x213c0b588c08ed7 0x24cc1b2876b113a 0x369408c476b97e6) (w 0x5ac45e49bb8ae6 0x12dc3b588991096 0xb3c13380f31376 0xa1413f825f06aa)))) (q (q (q (w 0x492133c30104f2 0x1fec695861706ca 0x385c5588d331a5a 0x2fcc0c58267068a) (w 0x2bcc349827904fe 0x4963f480790f52 0xd14450816b1189 0x9e40928dd510a6)) (q (w 0x1ea4579827f050a 0x9a46c7412580f2 0x2fcc45488db04cf 0x62c4c9898b1afa) (w 0x4941ba82e90f52 0x2a4469741258d26 0x349414d82870317 0xcd46de8af284d3))) (q (q (w 0x1e40928269051a 0xa6e30b8e08824b 0x1f9c47e8c3f0c59 0x1a9c402880b1552) (w 0x492353c5a90bd2 0x2de443b41258d1e 0x166c00d8ce68ed7 0x1fa60b888528f53)) (q (w 0xe3a402c17510f5 0x17d46ae438f8efe 0x1dfe23d85028beb 0x22a643c8169113d) (w 0x270a4ebcaa3146d 0xd8e44f893f06c6 0x20c24e1c519199d 0x184c43f885902fa))))) (q (q (q (q (w 0x2a1e30f89788c27 0xce4092c6950249 0x28c40b489049557 0x1a5403c4ab18fda) (w 0x95a03ccaab15e6 0x2aae13f81bd1ace 0x26b25bccbb11159 0x23725d8c9370d76)) (q (w 0x4941a3834b1b3a 0x1afc4d4407980f2 0x384445b4bdf926e 0x1a5403c4beb9c52) (w 0x30660458e5880f3 0x30a643181751159 0x12612c82230091 0x12ea111cc6b1af1))) (q (q (w 0x1b4412644bb8f5e 0x82467e46d1848e 0x2e5473c8d968f5f 0x25525cac0790d2a) (w 0x4cc54449e593ca 0x2a26457816f1116 0x3a1bfc08d06fd 0x30b601f8351069e)) (q (w 0x3251fca3f115d 0x82c7284c3f807e 0x254c35b895698f3 0x24c635d89309943) (w 0x21fa28ac5151295 0x28fe51f818702f6 0x254265ec5370a0d 0x5ec3d349e993d2)))) (q (q (q (w 0x28fc544813319cb 0x339667288d49513 0x33d2674c041015d 0x28444a94cf580ce) (w 0xe1a67ec95112ae 0x8845a14d1791d6 0xffc5ec4d2d97c6 0xffe578841f0702)) (q (w 0x2bc61c2843f1a2d 0x45269ec6d31d19 0x26da1d9c3b3076e 0x10c1e243b7950e) (w 0x159c20f4a878b8e 0x256c290888a9acf 0x1874311897a9af3 0x187445f43b7876e))) (q (q (w 0x1743814d7d917a 0x285c4a4470380ca 0x2a2250bc69500f2 0x398a544ca3f026e) (w 0xa8c0c84d83889a 0x363623b8aac8323 0x1b6c65285e91699 0x15644ba4b4d8dca)) (q (w 0x2e824bace2b116e 0xf845d58cc70742 0x9c40e84cc7800a 0x4744c7898d00f6) (w 0xe5c6f64d8f916a 0x365e54980e10892 0x2d34448834d1329 0x210c1388d8f169b)))))) (q (q (q (q (q (w 0x263c2bc85a91a0e 0x365c5b2898b1266 0x1a244c982d31d0e 0x362c4c688ff0d26) (w 0x3843478ce31792 0x365e73d80051526 0x363c2d482711699 0x1c525a6c98d131e)) (q (w 0x23fc49988b5182e 0x38422486410bce 0x2c3412f81291526 0x2d3461d8449078e) (w 0x24cc421857903ea 0x3844c68b651316 0x1a4c344899305a6 0x2a4c048807711fe))) (q (q (w 0x146c58e7b1b2e 0x2c4a094cbc91526 0x2dec6c88aad19ba 0x38409481c3012e) (w 0x106a094ca93000a 0x22d409483391cf2 0x1e943a382ac8837 0x14415e848b017e)) (q (w 0x206c35186511a16 0x17a463d880b0fea 0x16a420d89951bb2 0x2d944c5898f0af2) (w 0x13a416986e10db6 0x4a418d86891326 0x23fc349868f131a 0x112473e8570855b)))) (q (q (q (w 0x2c4a20dc0e11526 0x106c41383f3077e 0x1a241568c3b0892 0x38454986931d0a) (w 0x125c1c18c52855b 0x1b540d0832f067a 0x16a447b441b9cfa 0x2d944c5898f0af2)) (q (w 0x1b6c600841b132a 0x264c16986e10dca 0x3a14347898d0d12 0x11bc0f580e10d26) (w 0x4a40e1825b04be 0x125e54982ad012e 0x209c38ac33d0011 0x125c22483970506))) (q (q (w 0x25c237825b03fe 0x1a4c74282ad0386 0x4a4549868901c2 0xf8419785e4812f) (w 0x30cc2218c851792 0x2a4c094809707c2 0x15644bc409781c2 0x15644be4129917a)) (q (w 0x1a5404b41c39182 0x155c45e409795ee 0x155c46342ad9332 0x1a5404b43979346) (w 0x231c2ac8982812f 0x26742ab88c0892f 0x1e9663f89008e8f 0x24cc42185791699))))) (q (q (q (q (w 0x2a4c19c8bbd1322 0x1a244c9898d01c2 0x1fd673d8e7d11fe 0x1fd44ca8b8b1321) (w 0x264c4c6868f11fe 0x1fd64c5898f0d12 0x3a405c34b0c1d 0x68433d834b1556)) (q (w 0x19ee344880b0daa 0xac41988c010835 0x3845498ce3027a 0x39ea158c68915ee) (w 0x338c73e82b10cf6 0x2bdc070868f1526 0xac63fa8097149e 0x302459788131ab9))) (q (q (w 0x106e2bc85e90dc2 0x204c1c487bb1891 0x14343c08051083e 0x19ee2bc80e1172e) (w 0x376433d83c70835 0x264c15889951322 0x1a3c549898d0d12 0x293c4c7898b15ee)) (q (w 0x39f45cb42b1812e 0x293c15883e11996 0x2bdc3478ba1012e 0x4fc68042b19526) (w 0x149c242441b8016 0x1c0c070850b0a12 0x1a3c57b800b07c6 0x25e54980970562)))) (q (q (q (w 0xac64cd8557117d 0x68204bc695012d 0x14ac601847318e2 0x15644bf467b81c2) (w 0x302458885790e07 0x17a431687e1165e 0x25ea3fac6e50db6 0x230a405c8bf0ab2)) (q (w 0x11a40dd47038e06 0xf1c3f085031042 0x16a433087f50c5a 0x202c2f486e50db6) (w 0x155c46147f58e06 0x2d2c316481b933e 0x1b8437286db0ba6 0x17a45b881ba91ef))) (q (q (w 0x3312480c6e50db6 0x183a499c52b045a 0x14ac6628933170e 0x382307c0e119c6) (w 0x20de57b8097106e 0xf445c98cdb0e6d 0x11244748a4d0ae2 0x20dc39bcaf701c2)) (q (w 0x133468b4097812e 0x1a5404b4837898e 0x11242678836812f 0x2f64203882691d3) (w 0x382413c3ff0726 0xefc1f949338ae2 0xfce1e883e10e3a 0x25e34a80971525))))))) (q (q (q (q (q (w 0x25ee1f18c1b0a11 0x140a555c47d03ed 0x3312586cc0307ce 0x2d2e2678be10806) (w 0x25a1dac3b5131d 0x156448c40978d26 0x140a2acc0971156 0x20840dd84690e3a)) (q (w 0x125c33086a51006 0x133425b86db0efa 0x134470382f317c2 0x3846228b090ada) (w 0x1c0c40585591526 0x31f460141bb8252 0x684623867a8ab3 0x329c598467b81c2))) (q (q (w 0x6ec25b84a50386 0x2c2438180e10ada 0x2a4c34881290d0e 0x11540e141bb9016) (w 0x10a42ac87f508e6 0x1a1c58480e10376 0x6ee54986910252 0x2f8466284a5196d)) (q (w 0x19ea38ec68701c2 0x15b42ac847308aa 0x3840dd84970e3a 0x2f5a0ddca930d0e) (w 0x6ec2b78be1094a 0x246a0ddc0e11526 0x2f840704559812e 0x17a42bc88f68cf7)))) (q (q (q (w 0x10f433d856e8e3b 0x1fd607081bb1266 0xed42d38e4b11fd 0x1b9436d88f90c5a) (w 0x293c63b898f0bd2 0x140c0fb8419076b 0x10a437086db15f2 0x26342f485870896)) (q (w 0x24cc22487f5131e 0x293a0fbc1bb01c2 0xe861d084190836 0xed220dc3e30835) (w 0x1b6c0fb84790742 0x2ab422584290dc2 0x263c4c685e90b0e 0x106c07089330892))) (q (q (w 0x24020fbc1bb0fea 0x16a44c8871d1952 0x24cc224898f0852 0x37644ca81bb01c2) (w 0xe863fa898d1326 0xe844c581f70029 0x264c6ec8995012e 0x33742b741f78fea)) (q (w 0x6ec0708933155a 0x7de0dd87ad03ee 0x1fd4224860f14f9 0x3840fb81bb1266) (w 0x24720ddc1bb0f5a 0x7de04b88ab0aae 0x2f821d0c3d717c1 0xe8453f8bd90c02))))) (q (q (q (w 0x22b21dacb15099a 0x2bda20dc9350aae 0x24cc21e856f0cf6 0x6ec2abc97501c2) (w 0x397a307c68d0377 0x19ee549897b172e 0x1a2c4c58bb51665 0x112421e898f181a)) (q (w 0x38425b89330852 0x26342ac8a930376 0x15bc30789951326 0x317c556471d81c2) (w 0x2a4c4998449087a 0x6ec070871d0c1e 0x19ea38ec1bb0d06 0x2a4c66d8a191b1a))) (q (q (w 0x6ec070871d0c1e 0x155e70281bb8aae 0xf9c25a8e3b0c25 0x202c64585e109f6) (w 0x16a462585e70bd2 0x1a4458481290cc2 0x70c1d885850d0e 0x125c22a83871ab6)) (q (w 0x143437086e50e06 0x14b429385290a56 0x3842ab856b0852 0x6ec07087810376) (w 0x94c68d0aae 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14499438098204019736582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,14362820790),(11,8670987648569691422859),(25,95663820357678),(30,7969898747490334834823),(33,954875282531164297),(36,435807790716392134604403884166),(38,132505379938449),(39,139103322202320),(40,114852565094406983399596124),(42,911162559004888583535002779696),(57,66498447057536491931697290),(60,1116998822741934174),(64,122406174417886809864421391),(65,139104932864145),(67,1414189110826254383),(75,1499231),(78,113261375783055),(79,12322934001327489499150),(81,9335106467319728693452),(82,38690127728669758738219034),(83,7379494858986439647366),(93,8670811988390934077609),(96,1139543212648169648),(97,65289816507438526236926088),(104,1053958323832209555),(112,1835103),(118,164713282278461703394526902259402869497866),(119,6752197464743073595422),(144,21270183535851543029125133139899547710),(146,9298276011972355948638),(147,122407096840658888262115334),(148,14698602591),(160,102265051635847),(161,119857237680263),(162,119859250954395),(163,1013426478418354376),(174,1085495617529675945),(176,131956832059503),(177,109411771653779054783848495),(178,1085489020795486384),(197,869291496851210408),(200,156547004622481810268906287430199360503818),(202,247607957310063223079140941863),(204,91819019944070),(205,94018043199622),(206,98416425255046),(207,124804368777350),(208,9335169527061367455956),(209,14905419600110310195234),(210,99515601338502),(214,194621209362531),(217,2454431560583041301546289728946210),(221,1802335),(226,74962293209700666021634215),(228,1035927981531660455),(229,1035927981128999046),(230,1035927981531652230),(232,3947868970543292301326),(237,128104850071694),(247,2170465435547780508135207559380998),(251,14630510646),(253,247605539200129040543652315146),(254,10994736881380184383498),(258,1062978719843836077),(263,837765199746654346),(264,1053944579064430763),(265,76472638732917312979525774),(266,130305752514731),(271,98967926169768),(273,12886147169),(274,136904298856652),(276,9298240006267967250602),(279,130302598029450),(283,4722848419710780194863),(284,123708548259985),(285,5756041755717075517471),(288,36874414466278706613895194),(289,117659959230487),(290,9335169527060629250201),(304,132506252443793),(305,1085495068646301872),(307,23021416409799551443590725019724360780079193112632),(308,8892199938872943820846),(313,123616834470152191827386402),(314,121510599155912),(315,1080969473349263407),(332,7084346957107501006992),(333,2596450523211174918477959016202296),(342,126458467762271),(344,128657491050591),(346,102266796662930),(347,1089973376620331187),(348,1089971177462849682),(353,139102583734417),(354,15532680958410100195348),(363,131957100691567),(364,138554170359931),(369,12416393279),(371,138554707230843),(382,16309026880),(386,7969817691493336531089),(394,139104060407989),(396,1116994424628682904),(400,9298276025712023183453),(401,1085494517682217105),(402,5350195369497797992497),(403,1414197357163462698),(404,1414197357163462682),(405,1414197357163397146),(406,11585104749883086422042),(428,37782990570027480871485482),(431,532543),(432,117570471175457090184601610),(433,6369275849254661976053983750774815),(434,516155),(447,1058460275534078091),(455,1837511533753065478),(456,1468229558448218118),(459,138553095848031),(464,8670983143871089336523),(466,69521130771167260804972683),(473,7416487435122425118868),(474,614091105937163543278098448591),(475,128658297176175),(481,1049431081818857606),(484,1058466873409495179),(485,9335038907826820432014),(487,8929066404872709161106),(488,8486479672687237652682),(489,1058459725644046478),(490,8892375600151817486536),(501,130305953980587),(505,5111781311225973615914001228234959),(506,109412288176132714901774413),(507,1058460275534569670),(511,614091105900292572028834799814),(517,114910240563337),(525,119859250454586),(526,123709890977992),(533,9335137988668561154249),(538,1080977169931051089),(539,138554707361915),(540,28413151371721600143802394),(552,133604488110110),(554,132506252378321),(561,1080987069898670224),(562,932325396946477086),(567,932341341542989959),(568,1522266157712302098),(577,995415378779332754),(582,7545972485668694533214476156960818),(590,983142),(604,131955220668523),(605,76171255823703907029196923),(608,684613670324084766),(617,136903762043084),(622,136903761952921),(626,136902151110809),(627,123709756219537),(629,4059228375605383596624255433863513543893737548),(631,126457662529583),(632,1053965466496622688),(634,2596450519885927888721682251628570),(650,8043645193034236928064),(654,4103505916690493054526937070523963172245274690),(657,2028478672963555933725056765018140),(658,4612208496463812714558),(676,108203325463027739284398121),(677,1135028616763613340),(678,129207784038539),(679,32341053336696339367772174),(680,1427417854162601737379724709659090767651135550),(681,422000317131996489931496581726536313651222),(682,12765628834750780792858),(684,14362075190),(686,1080987064529297504),(690,11437526291494759424041),(691,132505379938511),(701,194620672491619),(702,1121528812259319953),(703,34156139369260888311283782),(704,316949526095008244352936173582),(705,614092012594657280801826586802),(706,1859799),(707,16242262243),(708,788225053955334286),(711,1693423836756484184),(714,8929215044004330766538),(721,1049465718582927530),(722,842269349196734606),(728,1139543212648243404),(730,2535600816102142132265419658395682),(731,13282160193960348811304),(732,15503982688),(733,9335174030110903369933),(740,1116992773347090489),(749,1116998270905163831),(750,1008911881324986431),(761,70730683825120790760251596),(762,517249969382001811664715306640063750012962),(764,15200693613227263066160),(765,8929282601297611768013),(766,13429788193594314162220),(771,1139539913509134509),(772,76473708765686172778922184),(777,10470228112),(804,886402246914341514360197537830),(807,940873120095352197866945404979),(810,98967590625448),(813,8043591158639566749851),(819,1135043453391888414),(820,133056612221051),(821,174244845044907583000300691366315278336047),(824,316949526353262663584027328538),(825,130568711402837257109594174),(826,131955220668463),(828,1103505066894467201),(831,16443654365),(832,16645005533),(845,70730204196260227071967433),(847,132506252443860),(851,37387133839401610336081865524019658808),(853,76473745654662473696542925),(872,6125797789631598845798234097795110),(885,15643415502335595233342),(896,14351864145614343323654),(898,14315123789751604543522),(899,16711942240),(900,3416435),(901,122407096840672632358789126),(902,15089733908562725388294),(903,15089887040847405711394),(904,1135026959375114270),(905,15532964688485360787494),(906,1139513521606033543),(907,3514655),(908,3547451),(909,13466420430076284846086),(911,1085497268072095913),(912,1094477525197996179),(913,8892375592454631850127),(914,842272097908883610),(915,1035951073422860384),(916,9150593972441799458873),(917,3547423),(918,14499591248083033849922),(919,15938563407514948059198),(920,3187043),(921,12550848575),(922,2596450521700091462463364203692094),(923,9298244507118010490975),(925,9298217479472999424154),(928,11179303436497883742270),(930,21269940117222110271070761202089246734),(931,131956025983071),(932,3219811),(933,3481963),(935,109416530981314513498554442),(936,123159665180801),(937,138553096355963),(938,3547447),(939,1094495670428213395),(940,2744635),(943,139103322112200),(944,14020592919508079820916),(945,80273610948675),(947,3547457),(948,2596450519885927753594450164989974),(949,131951865561200),(950,3252597),(951,14647165200672710262850),(952,810742502202146832),(953,14942313105852063088706),(954,15052993570294320398402),(955,2039922),(957,37783396492990289057087513),(958,9335169527061703000269),(959,1094495670428688586),(960,1013431426891784399),(961,34714232176002165848896478907955065038720685555746),(962,2596428236361126785952045410631750),(963,128452869835063674763034666),(965,3481935),(966,3514703),(967,3187027),(968,995414277253963912),(969,7674750854955567030412),(970,8080633257327412322444),(973,9150639005139001606187),(974,3416411),(975,130306356682952),(976,32342381650910976496230442),(977,3514715),(978,119858445148206),(979,80273610948638),(980,487302628425351566927432808165945480118343),(981,70730278001255868154872008),(983,9298240006267967332527),(984,1035908187906162790),(985,1089951383434608754),(986,1080944184179867760),(987,132506252443801),(988,272363433217689461274695614478),(989,3383655),(991,3449191),(992,3416427),(995,38690238409134200995594282),(997,139104932864208),(998,2973999),(1000,64987548258139110620332170),(1006,7674552679528794251400),(1007,702641815480746012),(1009,4612194984015327526960),(1011,3481969),(1012,1116971880478400537),(1013,13577312604388730871887),(1014,810742502202212376),(1015,10470228065),(1016,95207409795660822098821162),(1017,2474741208495294084009736333312074),(1021,76171477310752275358351477),(1022,38689869474252726804602906),(1024,1053941280395296874),(1026,1116976278525452319),(1027,37783396492986990253768733),(1028,68010231737543660301041803),(1031,114363102478407),(1032,136904298914000),(1034,2596457951153752797660602337820734),(1035,139103322177736),(1037,133055537627231),(1039,38689574245281106435366974),(1040,3383667),(1041,15200693646216638922860),(1042,15495841549745918820414),(1043,41875712501564385193233498910488133839),(1044,15790989454925271646270),(1045,11585118278274758623261),(1050,309521886523477858789484118078),(1051,626472622171585121259710243024),(1070,6789163011584847675537),(1089,995412625906122888),(1090,2974031),(1107,37783101309060161110409278),(1108,1089956881932107807),(1124,132506721984685),(1125,62478746394127924395127306217507848288),(1126,101716571013289),(1128,837749804301860922),(1130,864771402066083904),(1131,132506252443863),(1132,927821796849270862),(1133,131955757539431),(1134,117659825176744),(1135,981883686357368922),(1137,284758853980834193189330411567),(1138,37783101309054662612598832),(1140,76473450457220447221768399),(1141,76473708761179823231574216),(1142,15237587128865694400571),(1144,102815612772382),(1145,1135006073687965820),(1146,1058448728716075162),(1150,1711436585461702748),(1154,810742502202245148),(1155,12766061180315008196639),(1156,123709890822301),(1157,1058459725644292241),(1159,113811668475958),(1160,123157516566545),(1169,747786514375139103323181146126),(1176,927843786075037774),(1209,139099496489018),(1210,14631419999),(1218,138548935098393),(1220,7969952807728763314326),(1245,557138306461838821665126088838),(1249,14020088512500852285469),(1258,12322934001327489499206),(1259,15975362285431414972430),(1260,1612349146718330947),(1261,1612349146718330915),(1262,14832836817),(1263,113813011112078),(1264,131956831797359),(1265,747749031476021552104815714321),(1266,131954281152609),(1267,131956428636225),(1268,126456722931809),(1269,2231218577591130044095430696157206),(1270,9150621011627119288416),(1271,9150621011629736509529),(1272,1080962878159519856),(1273,136347495702593),(1274,123157517303862),(1275,932357836364963985),(1276,3449209),(1277,819754099772031030),(1278,119311441690777),(1279,3383599),(1280,106115154387089),(1281,15237587132713985097790),(1282,2941243),(1283,38690127728669758738284570),(1284,2596450523211285630467598665105464),(1285,936828446481719311),(1286,1080943081916342302),(1287,3481959),(1288,316947410622438425180156444710),(1289,105565331259446),(1290,302093943871829718097587798078),(1291,1116993321492553822),(1292,1058466873409683663),(1293,65289669010057027776749704),(1294,119311240405195),(1295,977397681265098894),(1296,1013431426220679325),(1297,1135039612953886896),(1298,116562259992721),(1299,9298212975316300472413),(1300,1058448728514674830),(1301,747749032988717620942231429162),(1302,3023151),(1303,1058439924568932382),(1304,98967590600734),(1305,623988277804297955955510034580),(1306,9150670554525783662760),(1307,11142315338119512449038),(1308,15033958544),(1309,11437526296992653131814),(1310,4505254168279410255556399132841752717999538210),(1311,12886179937),(1312,8154325639884241059904),(1313,1139543212648366288),(1314,123709823869082),(1315,86319984803898),(1316,117570471193471488694116358),(1317,2535603292889062664220176085123152),(1318,132506252411087),(1320,864793391291850816),(1321,86319984803870),(1322,3514721),(1323,132504104665257),(1324,132506252411081),(1325,1906744597028558015456429025345550),(1326,3449143),(1327,12483739711),(1328,11745468558),(1329,6789108968389319221384),(1330,3416379),(1331,302085781519298699787243798542),(1332,1008911882130563130),(1333,8265069139324829949967),(1334,1008926176184377434),(1335,707150362641645626),(1336,3121499),(1337,124806650757288),(1338,1008886590141939808),(1339,9298028310144627409052),(1340,153825742750172195952898288667683769876514),(1341,1013431426891841743),(1342,139103322177743),(1343,1040449725382910154),(1344,139103322103961),(1345,139103322218696),(1346,8486322025257252274310),(1347,4888595568657767060404891605606545),(1348,864793943195304033),(1349,886399828804411835974293053487),(1350,3481903),(1351,133056611958907),(1352,12953493680),(1353,14362984543),(1354,3383607),(1355,8929151952371149299727),(1356,626472622208433566263493066932),(1357,1139539913509036205),(1358,963870386218524806),(1359,819735405792378934),(1360,102265051160634),(1361,3547439),(1362,8633945489401927565418),(1363,139103053766856),(1364,3416445),(1365,990912328974688403),(1366,123709286916303),(1367,15101296729),(1368,810742502202245272),(1369,792729753027223687),(1370,14315123807345938333762),(1371,131955220668446),(1372,128653330301025),(1373,1058448728581857446),(1374,1062978718233223343),(1375,128655343706142),(1376,869293696008462448),(1377,36874414461772357402050582),(1378,1044962122311188519),(1379,1080943078694838302),(1380,3383631),(1381,138552827453561),(1382,138555109851265),(1383,138547123134494),(1384,136352327803005),(1385,136353804197953),(1386,9298172437973059895374),(1387,136352327802993),(1388,6369300612288459218998474782474287),(1389,138555109933185),(1390,136354475286558),(1391,136355549806721),(1392,136354475802753),(1393,1117015865105063990),(1394,106114147655819),(1395,14832279698),(1396,7674777888649368436870),(1397,8301989710653403234502),(1398,869294794916208694),(1399,121510733349021),(1400,76473708761179823164465352),(1401,102266259095598),(1402,100062068219958),(1403,14631485535),(1404,990912328639307915),(1405,131957099716638),(1406,126457662529566),(1407,128656685785118),(1408,927847088032440384),(1409,1135030266030686301),(1410,136354072559711),(1411,108203325476542386792874022),(1413,126458200178799),(1414,8117553796213143863435),(1415,132505110683753),(1416,1089999759597133854),(1417,123709756735695),(1418,1085491220020134095),(1419,8080597228530393317516),(1420,1117019166458519654),(1421,842269899086766219),(1422,9150670557827942449320),(1423,837748702038147103),(1424,8117553796212875042955),(1425,8597119583838369095820),(1426,1053965469784858720),(1427,1135030815786868892),(1428,15772237997),(1429,138554573168849),(1430,1116994424628641944),(1431,3383659),(1432,309521584070648513799190675530),(1434,1085463728873414798),(1435,15503720512),(1436,972895730300797011),(1437,3449203),(1438,138554572284001),(1439,936862532081139847),(1440,9298244509318241452204),(1441,1139543212648317098),(1442,8634058125027579117706),(1443,792727552393306248),(1444,1116998273120780456),(1445,76473487328187847724949713),(1447,1085463729074946190),(1448,8707908161061572706400),(1449,138553498763388),(1450,76171219020309195453202601),(1451,123709555335325),(1452,747749033136291575730863915022),(1453,1135009373095297180),(1454,8634062630277010899082),(1455,8560226104488653357120),(1456,132504104665233),(1457,66196621656182437952249999),(1459,8855491099955487432747),(1460,2596450523211064242517116386263096),(1461,123154966773785),(1462,138554169581598),(1463,100062068129821),(1465,933990),(1466,1053944579265749130),(1467,136355549028417),(1468,133053390217246),(1470,13825409102),(1471,10470162529),(1472,968387732895285383),(1473,14429241374),(1474,927843781712404495),(1476,111230473072524620821037086),(1478,8855274904080005603375),(1479,1414189110826188826),(1480,15033663632),(1482,136351723815006),(1483,120960977551507),(1484,71032730812578761746538634),(1485,14020520861914041892980),(1486,1008889885857407005),(1487,108202919603130169624551471),(1488,16242229475),(1489,3121467),(1490,129207784136843),(1491,129207783759915),(1492,15033319520),(1493,1058466322848465038),(1494,1008924522420543584),(1495,8855364976073895190575),(1496,1089994267609227360),(1497,1139544862318485724),(1499,1094495120404332698),(1500,119859250683934),(1501,864757652734271518),(1502,123709823770769),(1503,123153356161078),(1504,2039862),(1505,1040449725315760270),(1506,111830139837875022511693879),(1507,2040035),(1508,1859767),(1509,1139531116342493384),(1510,986406529451647123),(1511,106114684625049),(1512,106114214731921),(1513,1008892084880662553),(1514,121510599164104),(1515,1058469622188753101),(1516,9150670557827942711496),(1517,15101264077),(1518,7933045819780329840787),(1519,1053965470590263392),(1520,123709622509772),(1521,76473450479738993033724076),(1522,136904298930380),(1523,995414828620832910),(1524,123709488234700),(1525,119857236893723),(1526,12953518253),(1527,15101296841),(1528,139104060383445),(1529,138554706968699),(1530,10200989720),(1531,1139539913039519898),(1532,1058466322915647686),(1533,123709823754385),(1534,309521584070634995852476137528),(1535,73148720008360226878767308),(1537,8634067138824709456076),(1538,1135037413930541228),(1539,1085497268139204777),(1540,13356005721448725102666),(1541,1121528813870252208),(1542,123709622419609),(1543,104576031414278396255133725),(1544,9298244509318241820880),(1545,1049465169229701254),(1546,1040428282691272873),(1548,1058442681200550027),(1549,114363102093451),(1550,100062068129817),(1551,1139539913509396685),(1552,61057026490673648194666635),(1553,106115221495953),(1554,132506990543021),(1555,15348267597156242407486),(1556,102264782725178),(1557,123709823844433),(1558,9334759650561036001417),(1559,9298244509318174744777),(1560,1116998823010697336),(1561,114363102478471),(1562,12953452601),(1563,128106058088617),(1564,132505111371945),(1566,869296444452053046),(1567,6641602569793717756041),(1568,15975159621249294188566),(1569,8486466158589753508040),(1572,13208413754460270772294),(1573,2535603292889062664220725840937040),(1574,123155772080193),(1575,67707852753721205614714937),(1576,968388282986668167),(1577,1139531116342476954),(1578,96768768688143),(1579,133053390217307),(1580,73752592536779443454320793),(1581,1139544312226996437),(1582,8707921672962785788108),(1584,1139544312227045589),(1585,109416530981314513498554410),(1586,15101239504),(1587,132506990280809),(1588,864774697848930335),(1589,105563317608479),(1590,123709555384477),(1591,9150670557827942441133),(1593,133055538217083),(1594,123708816728209),(1596,1058470171944280203),(1600,309521584070648513799190470694),(1601,544759813427198308464242081834),(1602,986403230916870298),(1603,12952477745),(1604,579425459663930110651060027592),(1605,9298240006267967611082),(1606,579425458483194356600140841094),(1607,10201342017),(1608,792729753094414482),(1609,1089990966792642584),(1610,1085496717980852429),(1611,12322906976431257542726),(1612,114852675792889672658411565),(1613,8929066404873044705419),(1614,788210208669253766),(1615,8892389116998885998797),(1616,1089999765570019392),(1617,8265010634319237193824),(1618,109412398870107956040917039),(1621,8634085135073625366571),(1622,7969822188495894134931),(1623,3039579),(1624,9335137998015349399721),(1625,139103053611165),(1626,9335137998015416770772),(1628,73147133372170714242826386),(1629,8634085101539662078048),(1630,1139531116342124698),(1631,122406174359336165880971270),(1632,129359785583222627934887998),(1633,114363101438023),(1634,9335169527061367455961),(1635,599234011486632664189098901639),(1636,37783396492997436017180734),(1637,623994928667413969166757707983),(1638,13208765033581938229286),(1639,1711436585998639196),(1640,986402131404865678),(1641,1013428676367556761),(1642,132506990485703),(1643,132506990485680),(1644,1058470171944542378),(1646,1058466323519676623),(1647,11437499272096421175318),(1648,136902151053457),(1650,864771402066083937),(1651,30226244894692669781499910),(1652,7674750842310646415500),(1653,7545972485668694533214476157222994),(1654,1103511116020621519),(1655,986399382491603098),(1656,11437499272096421175334),(1657,10201727073),(1658,114363102224523),(1659,2974055),(1660,64383048328715367900954771),(1661,14056995511447220715576),(1662,40213893525851410879625655606084878374),(1663,1139531115805253786),(1665,13577348635934797389872),(1666,8486511180284925698087),(1667,123708950847630),(1668,1139516820946034718),(1670,1121528814205788361),(1671,129207784546474),(1672,113259361722383),(1673,864776896872185881),(1674,123159128309838),(1675,76473708761179823500034248),(1676,7121262966551994310710),(1677,1135030261869674527),(1678,133055269781627),(1679,1080966175620202523),(1680,67707520608741791831752735),(1681,108203104102101054196080678),(1682,132504104657065),(1683,927847080649941007),(1684,8929021365024385925136),(1685,1089970077414260850),(1686,9335137998015013798062),(1687,810744701695393960),(1688,8855450582408893153424),(1689,837768498281513018),(1690,864790096045736000),(1691,1139543212648366256),(1692,837753101829955608),(1693,1008906383766847551),(1694,1139543211708735664),(1695,53199082445646305766228104),(1696,623994626140594960057253593254),(1697,6125881977415719326687508350492710),(1698,1058470170803527855),(1699,614092012926716688527107997874),(1700,7121285487298843369642),(1701,1990686),(1702,1053911039865626654),(1703,136902151110825),(1704,1892382),(1705,56523923687580200839815198),(1706,8301728456237631389725),(1707,788210208870621214),(1708,136904298954905),(1709,123709286916241),(1711,990912328102027403),(1712,1058466873409249419),(1713,111225898279992691584794671),(1714,1013431425616011294),(1715,1085484072322023622),(1716,1053944579802652841),(1717,1089973374606598168),(1718,111225640025577860217970735),(1719,1085466478122246174),(1720,7969898747490334834833),(1721,133055537700894),(1722,85771571175454),(1723,2039838),(1724,9298023790046486437952),(1725,136905372737737),(1726,128658296397854),(1727,126035018195834416413818922),(1728,981843547941068830),(1729,1085487920612253835),(1730,8929093420972781052018),(1731,990912328639144093),(1732,9298280541963685331113),(1733,71032730817082911062605962),(1736,1058466322915647630),(1737,1013423729169260689),(1738,138550948356126),(1741,1053944577587634200),(1742,106115154436265),(1743,1080981022584717456),(1744,9298244509318174482601),(1745,96768768655499),(1746,941344690761965702),(1747,106114147655710),(1748,7969961814928823361671),(1749,132506252288153),(1750,1085473625149415454),(1751,1085491219280551951),(1752,8634058125027780444298),(1753,1058466322848104590),(1754,123709756252314),(1755,123709823836367),(1756,7969822201690302128264),(1757,9298212957725321977899),(1759,1013429227130282184),(1760,9298276032309361516649),(1761,1139516820140916766),(1762,594281947880267333963476230187),(1763,8707921672960638042284),(1764,8265069165717538734161),(1765,9298240006267967209642),(1767,9150639029324163661929),(1768,54408119017795615619891334),(1770,1116991675178483832),(1771,8671005660219421343883),(1772,1135040161366614133),(1773,896305464738879200475201789994),(1774,8117540284313809715264),(1775,16107626608),(1776,1013431426757615773),(1777,106115221545129),(1778,13872496542763753201720),(1779,990912328102273181),(1780,1491007),(1783,123158255853598),(1784,516126),(1785,111225787599529898527817745),(1786,85766269288473),(1787,1499256),(1788,8080516174183870578843),(1789,1089977225246474354),(1791,100065759191064),(1792,121506236194840),(1793,1013431426891833552),(1797,927840490828922958),(1798,8486430115490425069607),(1799,128658296397871),(1801,139104932995265),(1804,136905372475561),(1805,96768768655403),(1806,96768767647783),(1807,123705326968925),(1808,128655343706227),(1810,8633913996085943459883),(1811,1008905284121591904),(1812,85768014356507),(1814,106115020030049),(1815,1035926881885814886),(1816,9150620988537844391975),(1817,1085495067438088337),(1818,511844165398355823125555162688826544422950),(1819,123155503644737),(1820,9297861642867312123931),(1821,968367938397724810),(1822,516143),(1823,511836190030376160359003292279129674022967),(1824,1085491220087267537),(1825,1013431426757140633),(1826,1013431426757107740),(1827,122408351372412926619615298),(1828,9335137998013805895825),(1830,7121217923957308653584),(1831,123315045737123898500644930),(1833,222109000056931),(1834,1010195646232350740450671951938),(1835,123617129618052973334986786),(1837,1013429227197423769),(1838,1085497267669303441),(1840,1058466322915647623),(1842,7121217923956435853343),(1843,123709018439833),(1844,1080949679992872991),(1846,1085496716705767594),(1847,123709555335313),(1848,21270122658905520157445735751597940763),(1849,1013428677441200273),(1850,123709554925713),(1851,123705595469969),(1853,1753280),(1855,117660697559197),(1860,96768768688167),(1863,1049465169229701263),(1864,119856969154650),(1866,136905372737756),(1867,123709823328401),(1869,76473450290565817780527273),(1870,41875712504037242514240571760926507070),(1871,14362542109),(1872,1134992876326084625),(1876,132506252345520),(1877,132506252083345),(1878,72846488431829688402452620)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a45498a7b0375 0xbcc70041c381c2 0x1b6c25b8c0d0d4a 0x20644fc8b1301c2) (w 0x30bc4c785e90d8e 0x37641ca8bf9131a 0x1b8436d89930d2e 0x26542ac850d012e)) (q (w 0xe1c54987810a56 0x3840dd85270a52 0x333420f40978252 0x302432983c705aa) (w 0x204c3dd8b2f1042 0x1b8437286db0d8e 0x2c4a16ac5e90af2 0x14a4549809717ca))) (q (q (w 0x25e09480e10376 0xbcc0e18c0d1c01 0x15640dd80e10a52 0x14ac39b41c38252) (w 0x4a407081bb1526 0x1a9a1cac0970d16 0x38437286db096e 0x26341ca898f1626)) (q (w 0x2a4c0dd852b132a 0x262c4c981c301c2 0x70e09480970d16 0x70c1f083d11625) (w 0x2a4c0dd87810d16 0x89404b80e10252 0x14a40948a930f02 0x17ca04bc1bb01c2)))) (q (q (q (w 0x11244138a7f07fa 0x25d457b81bb01c2 0xe4c5414129812e 0x384224812907fe) (w 0x2bdc34889750376 0xb5467d4129812e 0x143436d866100a2 0x25c0fb89750376)) (q (w 0x14f434d40518b52 0x38402883971506 0xac44ba8af70376 0x19845254051812e) (w 0x10a421e80a3072e 0x4a43a385a900a2 0x38437086e50562 0x2c144ba81bb0a1a))) (q (q (w 0x2bdc34882ad1036 0x2f845264051812e 0x16144ba80e1192a 0x15ca051c09715ee) (w 0x3845418c8b04ea 0x13342b941298376 0x28c2c280e10252 0x4a604b8af700a2)) (q (w 0x106c0dc82090f49 0x20343aa8cdf05be 0x38ec70082f30d46 0x179c25a85e101ca) (w 0x198462583e50832 0x29f424a83971916 0x4a4214856b155a 0x14405187470b52))))) (q (q (q (q (w 0x206c2c28691055a 0x1b8437286e90db6 0x2bdc0dd850d01c2 0x25c58281f712ea) (w 0x1a1c04b8af70d1a 0x20b2028c09715ee 0x215a04bc17f0306 0x25e04b882f0312)) (q (w 0x18245f0847b17ad 0x11dc60140a3898e 0x10742b840e1870a 0xe84253841e8253) (w 0x70e1cd84b48377 0x2a120fbc9090add 0xc645ad4225840e 0x17fc62e42ad86ea))) (q (q (w 0xb5619785e08563 0x24521cac0511405 0x1bb44e643978bb6 0x38e44d143a18dea) (w 0x12e430c89c08833 0x1bb437789ca8837 0x5dc0b6882e88ef 0x125e52c890888f7)) (q (w 0x12e66798b6b10dd 0x254a293ce651c4d 0x252a2abc9a902f6 0x5ec4ad455982f6) (w 0x22da2f9c9b1118e 0x155c45f45598ab2 0x183e40988fc8aaf 0x10e233dc17b1159)))) (q (q (q (w 0x1a5e02883cd1c52 0x222c4328169115d 0x1a9e0b988568d37 0x10e602881230871) (w 0x7d434b46db879a 0xe041c185468d2f 0x6e43a0824c8a8f 0x8c1d146e180a2)) (q (w 0x1ba62ac89968dcb 0x19042e286031461 0x188c4a847038c86 0x101c5ec471d928e) (w 0x30dc31f47378802 0x1d1e14b8a908e83 0x1e9670c83491945 0xb7a3d6c4570ae5))) (q (q (w 0x223a3fac2f1036a 0x29c42aa480b82da 0x1024591481991fa 0x353446044098802) (w 0x209e1d089d29037 0xd245e8834511e5 0x1a9e0b686a6905f 0x256447bc9f3135d)) (q (w 0x23fe65d89aa91f3 0x24061118e371299 0x210248ec30b1bc5 0x24ce4a388b302ee) (w 0x24d656b8b7712a9 0x25d651f8c4d1299 0x25ee4bb861f1351 0x4424c6c28904b5)))))) (q (q (q (q (q (w 0x335a4e5c0d701e2 0x9bc1b849cd8bfe 0x280e0458ce493e7 0x292e37d86ff12a9) (w 0x293e4c086f512f9 0x29c64e286f51381 0x26764d086f51339 0x29ee4bb86f71301)) (q (w 0x2a4e71386f71ba9 0x211256bc16f1c4d 0x1bd44604af782d6 0x1bdc4d44b05918a) (w 0xc6c57981f50f36 0x2bdc4494b0980a2 0x26f437a89b895ef 0x22545ce88b89627))) (q (q (w 0x2f444824b238fde 0xca2597c3470696 0x2a0a599c6c11c52 0x5fc4a64b4d899a) (w 0x1be44ad4b65912a 0x216237ccad113a6 0x1a6e34d86a71bea 0x1a9e451816d12b5)) (q (w 0x231a23bc477104d 0x260c45189c7181e 0x4cc0cd8c90904f 0x13442b949d3826e) (w 0x25dc378898295a3 0x23fe47f89b096d7 0x2dc620383fd1579 0x269a5bbc9e712a9)))) (q (q (q (w 0x2bd448f4b7b93d2 0x2e1e0288e7095eb 0x24925c5cd110491 0x26c25c9c9b90372) (w 0x24da2aecb3d0aba 0x211233dc92d0cf6 0x5b44564b3d82ee 0x13d602884f4973b)) (q (w 0x28e25dacd81117d 0x11ec6ba4bd7815a 0x2f962b9845b08f7 0x20ae4e18ba31055) (w 0x270e1948ba3199d 0x13da0b3c05102cd 0x14427944f780a2 0x15a6028856889e7))) (q (q (w 0x104a27cc05109f1 0x14420a441380a2 0x10460288410882b 0x2ff220bc051082d) (w 0x1443b44ba380a2 0x1e1602887848ed3 0x20d2504c0511411 0x144397483580a2)) (q (w 0x209602888248e5f 0x20a25fec051184d 0x144375482980a2 0x19c602886708dd7) (w 0x23b2600c0511981 0x14401948ed80a2 0xd6602883588067 0x2842453c051114d))))) (q (q (q (q (w 0x14439a4a1180a2 0x28560288a148e6b 0x205252dc05114b5 0x144579481580a2) (w 0x30260288cc895e7 0x8da503c051140d 0x144472423780a2 0x1f1e02887c691cb)) (q (w 0x19ca533c05114cd 0x1442c0467380a2 0x29602880a48b03 0x99a3fec0510ff9) (w 0x14414d426780a2 0x48602881208537 0x3a722a8c0510aa1 0x1441344c0f80a2))) (q (q (w 0x2da60288b6884d3 0x49203cc05100f1 0x14450b412580a2 0x305e0288cfc942f) (w 0x19aa5cac0511729 0x1bcc4ca405180a2 0x6e43dc466b9292 0x309e0b8883c8f73)) (q (w 0x1912335c6870cd5 0x30de0d381dd180a 0x72a61dcd7b0839 0x34ba622c259004e) (w 0x962623c30d0612 0x1c92625c2571d1e 0x1bbc479465b8cb6 0xc34184872593e2)))) (q (q (q (w 0x317e0358156989b 0x16ea638ce77113d 0x183461245bb889e 0x31de0bd88c2984b) (w 0x34aa63dc2911b09 0xdd463ec30b060e 0x55c4ee811898ff 0xd2463d8c7e9923)) (q (w 0x5bc43c8851113e 0x255c461817502f2 0x277405b4c7798ee 0x1cac3974c7b8222) (w 0x2f844c8472b82ce 0x31dc4d68c751cea 0x21440b888c29323 0x5924c8c8791322))) (q (q (w 0x1a2403c4c7f8526 0x2dce2c88b72992b 0x1bbc4e7808313a1 0x20e63b89ad0dea) (w 0x22a64c888a91185 0x29455181950495 0x2a5c313872f140e 0x25b64b689b512fe)) (q (w 0x21444c8c16b1185 0x101c44f8641052e 0x15cc2b88c0d1212 0x22a463b89ad1b56) (w 0x24244c8889e936b 0x115442884db0ade 0x26b46d589b508b6 0x29a4c8c8a918ee))))))) (q (q (q (q (q (q (w 0x34ac167810f003a 0x25b4096899e814f 0x249c21e8a1d0a0a 0x24fc5f98571090a) (w 0x5540a580d700f2 0x227c37a8337069a 0x43c0b589cf06d6 0x138c60684db121a)) (q (w 0x9fc0ef885109a2 0x2724454829119a6 0xdd412f88c31322 0x1eca242cc77135a) (w 0x29406981eb1012 0x14a430d8481028a 0x29c74b8035121a 0x138426d88511a52))) (q (q (w 0x5ac37784d1181a 0x2fcc089810f023a 0xb3c49f889f13a2 0x37ec1a283470592) (w 0xdd411384851a56 0x22a463b89ad06da 0x29e46189911392 0x5ac4288c7b1d2d)) (q (w 0xdcc1158349113e 0x31dc4d6810b021a 0x22a40538c7d1186 0x1e8c48380688217) (w 0x20a420580350f66 0x51430c811101a6 0x25fc2508495133e 0x115c7378d5b083a)))) (q (q (q (w 0x2fcc44f816b10a2 0xd2c1a4893f056e 0x230c19a822b0442 0x42c2b785730a1a) (w 0xc1c63e89cf0dea 0xb8c180830b061e 0x22a463b89ad014e 0x1caa053c9911392)) (q (w 0x2b44bf80770c32 0x4740b588511cde 0xd2449f8bf3113e 0xdcc19a822b0696) (w 0x42408389cf0dea 0x26b4171830f18fa 0x26444e488a918ee 0x42605380e51186))) (q (q (w 0x25fc73783d31819 0x59c1b180770112 0x274408e87170e32 0x24fc5f988290e5e) (w 0x37ec1b5861b068e 0x20c148890d1a56 0x227c0b588511a52 0x26444e488a906da)) (q (w 0x89c05380e51186 0x31dc4d6810906ea 0x324408d896c8107 0x249c2b8843d080a) (w 0x41448680790a7e 0x77c37784e3181a 0x27441b28cd304fe 0xd3449f8bf31a56))))) (q (q (q (q (w 0x20c73b8337068a 0x4241ba825f044e 0x22a463b89ad014e 0x1e0a041c9911392) (w 0x1cbc1ca87671026 0x230a053c6f306ca 0x2144041895702ee 0x42604687dc820b)) (q (w 0x26b4461816d18e1 0x414041895718ee 0x42e5548bfc820b 0x230a0a2c3950bf1) (w 0x255c082887902e6 0x7d433840838106 0xb8e34883a2820b 0x278a1b1c4fb1915))) (q (q (w 0xdae71e861b04e2 0x20f2205c17110c9 0x32bc27c443d82d6 0x1a5439944818cae) (w 0x12161b2892d1292 0x113c64f85bf1a2d 0x32d2270c381070a 0x8ac05b415d82ba)) (q (w 0x1b5c3f945f9844e 0x1c6c2fe46578db2 0x93e12782988de7 0x374214cc3fd07d1) (w 0x1be21f4c00d0012 0x16c117466b8cd6 0x389a37cc4230162 0x253238dcd350dfe)))) (q (q (q (w 0x1e0e52589ab0dfa 0x19ac19e83410e35 0x273412785e08f67 0x10941ff85ff02ba) (w 0x14e429e8a830726 0x11244748b150a56 0x1a443438ae1126a 0x1eca127c66b0b0a)) (q (w 0x1bfc4a843ff8b8a 0x1bf44c747b3934e 0x1bfc4a946fd9292 0x311412b47dd9352) (w 0x202612787508fe7 0x21462e281dd0c85 0x190c30585c31911 0x227e06086411816))) (q (q (w 0x19ac61282cb0e35 0x23a652688089153 0x19ac18a8c250e35 0x1e0c53e866a920f) (w 0x1bfc4ab48e991d2 0x137c3c1490d935a 0xee42b844df926a 0xee6474866b0a56)) (q (w 0x214657088511151 0x137c21583b91471 0x1d7a1dcc8e90cd6 0xee43358ae10892) (w 0x310c2dd838689bf 0x137c3a8844909b2 0x19ac12788e90772 0x1f2c0a38782849f)))))) (q (q (q (q (q (w 0x93c49a878309b2 0x93e1dc88e90cd6 0x136449a844918c9 0x51a26fc80911d2) (w 0x36fc26f88090772 0x23a41dc824f1012 0x182c2698750828f 0x15f43358907049f)) (q (w 0x15c457081470f06 0x1be401184248773 0xe9423c81a50122 0xe1c621889f0946) (w 0x1ab42e186370d0e 0xd3c16786850772 0x182c38d867910a2 0x1e0c2be89070c1a))) (q (q (w 0x19ac0a3857115c2 0x11342258782859f 0x1b4c68643b9828e 0x1e0c570866b154e) (w 0x128e369866a88f3 0x2e841f6820f1685 0x310c34183a507fa 0x1a142518d0d067a)) (q (w 0x227c14782890e36 0xee4167866b08f2 0x2b840a387830afa 0x25220a3cae10d0e) (w 0x10ac52c420f95a6 0xb3c0a3852b1506 0x24d2167c66b0772 0x19ac0a382cf0f96)))) (q (q (q (w 0x1e8c2aa41478772 0x251c37f8976859f 0x10c442343a5828e 0x122c2b1837b0ede) (w 0x123418e855509f2 0x9f43b6871b0576 0x17f401987d90512 0x325c6ed81f103ea)) (q (w 0x1e343d187c10e12 0x1b5c2cc87c30f7a 0x19ac36186dd0db2 0x1e0c3148ae10d32) (w 0x16342bc83a5079a 0x1c2c23684f8863b 0x17f43eb87db0e02 0x376c0c981f903e2))) (q (q (w 0x1f0c3de87a30f82 0xaac24043b9879a 0x1bca155c6d708da 0x2e3a0f8c1f903e2) (w 0x7c46ed87d50e32 0x1b0c36c86d70556 0x124432843fd879a 0x11ac3e787a11676)) (q (w 0x1c040f88ab51bb6 0x276c1fe8131025e 0xddc1c5838d0772 0x1b6436b858d063a) (w 0x1e0c314866b0d86 0x195a0f8c579074a 0x2cec2768ceb0922 0x1b6436b85d30f9e))))) (q (q (q (q (w 0x269437f894e863b 0x4c40fc8b8e871b 0x4be09782aa8263 0x11ac27c831d09e5) (w 0x4bc38687ff0eea 0x166400d838b0262 0x1e8c4ec89db0b36 0x1f3c3e987190f7e)) (q (w 0x17140f885d30faa 0x182c320863d0b4e 0x15e43a884d307e2 0x19ac36186d90dae) (w 0xe3457086990f06 0x243200dc3a5079a 0x2b84536801b0d06 0x1e0c127863c8037))) (q (q (w 0x1eaa097c66b15c2 0x4ba098caa70d56 0x1f7400d8131077e 0x1e0c57081470cd6) (w 0x1aa4521401b8f66 0x1e0c570866b0036 0x2b841ff863c8037 0x6c534824f0f06)) (q (w 0x1a143c18ae10cd6 0x13243a8401b95c2 0x6c3c18ae1009a 0x2f84107401b9472) (w 0x131c26c820e825f 0x115400d41318036 0x2f246a341318262 0x17241cb41478cba)))) (q (q (q (w 0x4be097801a83e3 0x19ac097853d0ef9 0x1f2c335412f8036 0x4be00d812f0262) (w 0x4c600d81310ae1 0x1ddc0988b4d041d 0x6c335812f0c8e 0x24d426786fc825f)) (q (w 0x1bf200dc01b025e 0xb82097c9350d0e 0x1eb440b4131854e 0x83e52c881683f3) (w 0x4bc00d866b15c2 0x19ac1078750849f 0x93c343812f0036 0x2f402981908037))) (q (q (w 0x6461c48ac4825f 0x93e295853712e9 0x42155c4290825 0x1604489431d82ee) (w 0x39ea1c6c9231272 0xb2c35643978d0e 0x11342248a38874b 0xd7e1af84848773)) (q (w 0xff62ef83fb18b9 0x31721ffc7e70dd5 0x80c2c444318702 0x11b622686408407) (w 0x8241438d4906e9 0x42e08588fc88f3 0xd405a44818dde 0x1bb4092448d811e)))))))) (q (q (q (q (q (q (q (w 0x26541ba83031326 0x39ec00a82c3052e 0x98463f8572824b 0x21ac0c0898708b6) (w 0xcdc46e88910616 0xa5c19a8a9106ea 0x1e2092ce7b024a 0xb4c4ca86ef1782)) (q (w 0x4944c780150586 0x2242130c333024b 0xdd419b830b1d3e 0xcd413088dd0522) (w 0x1baa092ce7b024a 0xcdc00a42618f0e 0x261c0bc88b4802b 0x52161c1251086))) (q (q (w 0x1a7c4c786f500f2 0x138c26d8e451326 0x39fa00ac1490586 0x5dc4a4801519a6) (w 0xb0c0928843116a 0x22440b588b4802b 0x560928843002a 0x5443581711169)) (q (w 0x1eda00ac1251086 0x442092cdab1212 0x16fc3214149804a 0x1c422980b68587) (w 0x114e06b81568607 0x1baa071c4a101c5 0xe5441144918e96 0x128e35885e90dde)))) (q (q (q (w 0x154a264c1c104b5 0x2a0a269caa30eaa 0x137e74b84d98472 0x13b630283db1579) (w 0x2fec0708bef070d 0x8245a140e1977a 0x1af41e682608aa7 0x189451542618c3e)) (q (w 0x15f61e384128ac7 0x244a2c4cacf1189 0x2e322ddc3650e66 0x170e125824d1b8a) (w 0x17264ab86b91295 0x15c22fec6910029 0x3024494465782ca 0x15c420281568cbb))) (q (q (w 0x17fc0d0407380e6 0x1abc33088148cd7 0x1aa65f6801a8cf3 0xcc2051c4cd0145) (w 0x32541af42e585ca 0x5dc4aa46ab8dba 0x368a379c8c1109e 0xd7c5fe46f983ba)) (q (w 0x5b444e46fd8036 0x124624885d88dff 0x176644d816d12a5 0x39bc380c4d10029) (w 0x196e199865a8e17 0x5238dcc6b1299 0x1a04283475181e2 0x301232cc6830cb2))))) (q (q (q (q (w 0x1cba340c22d0da6 0x1fc4043475f9882 0x1fcc153890303ea 0x1adc34c8689177e) (w 0x1db64d385790c3a 0x7d42cd8e890065 0x27b441284910f7e 0x1db458e89ab15be)) (q (w 0x1adc4d3861d0af2 0xd2c56d476d86ca 0x32542ee476f8036 0xd622eec6dd1a76) (w 0x4bc195478383d6 0x95c48181f5046e 0x2994507859b035e 0x26ac5fe86eb13da))) (q (q (w 0x2c743b6861d0af2 0x69c3b785b9134e 0x26a44d28963042e 0x8841168365044e) (w 0x15746338a8a825f 0x6c3ae834b141e 0x240c5928237010e 0x2efc3f989a7054e)) (q (w 0x4bc34c86890d0a 0x26a40d3822d0442 0x8b45a84087844e 0x187454585a70b52) (w 0x26ac47f8d6c825f 0x69c1168341163a 0x25344d389af044e 0x283c097891f00f2)))) (q (q (q (w 0x240c2ee86eb0fce 0x24dc383876f135e 0x269c30e8227010e 0x3204607412f9352) (w 0x7144d88ddf1bf2 0xcfc1a081af05ca 0x4bc12b87f3045a 0x191c0d389a70c3a)) (q (w 0x21c49b8707135e 0x8842dc89a9044e 0x1adc5d440879752 0x19c2043c9a9010e) (w 0xbcc429412f854e 0x5cc41841c5905a 0x23d40a34217905a 0x51e09e847f0cb2))) (q (q (w 0xde41be85d312d1 0x11fe5d08d2c85cb 0x159c5538ced1765 0xda46f845b9888a) (w 0x15e02b807486d3 0x15c22eec0b5016e 0x5a155c78b0556 0x3445ae401787c2)) (q (w 0x1652068c00b027a 0xe141ed8c1f0b0a 0x331c14080ac8b2b 0x15bc2338091006e) (w 0x29bc0a689731866 0x33b466e85091766 0x14dc2ca838707c2 0x31b45f08d1c829b)))))) (q (q (q (q (q (w 0x16541c38bb308ba 0x31cc547814d0a6e 0x5ec5d8414d98ae 0x1b0c523856f0cb3) (w 0xe1c0a68b790936 0x31cc29b8a8f0b2a 0x1176636845c829b 0x126e06081e11485)) (q (w 0x291c5bc8c650cb1 0x16541c3814d0d86 0x1aec6398537151e 0x974019414d8106) (w 0x19665f786588ce3 0x291a383c6871a39 0x31cc29b86c30cb2 0x2de404186bb029a))) (q (q (w 0x9640ea8a28829b 0x17041e246598412 0x1db626f89968b83 0x1dbe173833918e5) (w 0x43c08983c117a9 0x324c3b688448783 0xb9c0b981770ab2 0xbfc17d88de85cf)) (q (w 0xbfe044841685f7 0x1dbc2e482e71ae5 0x38d2173c0830d72 0x1b7c36b87c5101a) (w 0x17264ee81648ab3 0x23543d3817b14e9 0xd7c13b8b8a8d73 0x269c0ba88728edb)))) (q (q (q (w 0x1abc43c476f917a 0xd0c34d478790fa 0xd761ae84848f43 0x22e23d5c3df0bc5) (w 0x4dc62f47118e22 0x26aa3d9c9751472 0x178221ac4351b92 0x15e46bf47cb8412)) (q (w 0xa141ba47cf97fa 0x1f5614583748fa7 0x12e23ebcbd310dd 0x1bdc49b47478e8e) (w 0x2daa3ecc79b1612 0x1caa3eeca7b1c26 0x2f0c00a472b86d2 0x1aae3558de88fe3))) (q (q (w 0x1ffe21383fb0849 0xd2c4f886f51ba9 0x2804406c3471013 0x5f4450481588ee) (w 0x263c37a8df6902f 0x228a421cc950d2a 0x1bb4479485182fa 0xd1443ccdd510d7)) (q (w 0x59413a828d164e 0x29342b883d107e6 0x1a4c64a8adb0892 0x59642186950d12) (w 0x5921e8cadb00f1 0x2a4a0b2c8431a4a 0x227e1a583f3868e 0x22a603c8e131a4a))))) (q (q (q (q (w 0x237642181651c26 0x13c2b8842b1505 0x2374215c44914fa 0x11fa0b2c84302ca) (w 0x382a46ec6930d1e 0x210c692834b068e 0x1bb44c0484382ca 0x260c344807911d3)) (q (w 0xdd20b2c1651086 0x21ac6184843850e 0x5b43ef486b8666 0x24361978df8920f) (w 0x248e1c1847318a5 0x226c19c817f1941 0x1adc21b8a8f0686 0x9144d449278106))) (q (q (w 0xce46508669030e 0x2a3c21b83431136 0x20c35b892710ea 0xce40c38ca0848b) (w 0x10dc54783431136 0x356249ac0830d6e 0x91449a89a90a56 0x249c43a84370cd2)) (q (w 0x1e82122c0830d6e 0x32f44ba44378672 0x1e8634680148cd3 0x10f44574927848a) (w 0x106a21ec47b1116 0xe1464f441b881e 0x3be07980ee88f7 0x6a079c7dd0035)))) (q (q (q (w 0x313400d47dd902a 0x158e1b38562902b 0x153a17fc62705fd 0x185c583454f86ca) (w 0x12ee36184ba926b 0x376a49fcaf91619 0x146436d46bd8d7a 0x1be60eb86f88db7)) (q (w 0x305a435c33910d5 0x11241da496d890a 0x25ce35d89c2876b 0x1cda370c6250dc1) (w 0x79461b47378702 0x260600d8a1692ff 0x51a4c3c61d1515 0x384c1cb41478d1a))) (q (q (w 0x1db633a876c872f 0x142090c6ef0241 0xd7436840518dea 0x1b461c18a8686bb) (w 0x11723a2c61b0e89 0x1bec2a8445d8706 0x1260d380488aa3 0x29a133c3a104cd)) (q (w 0x82412c40a78d6a 0x205640a84768743 0x6a35ec61f0d79 0x1bd414d486b90d6) (w 0x25b600d896c8537 0x1ee2370c3670dc1 0x1bb433c47b98c4a 0x128e30a84a28cf3))))))) (q (q (q (q (q (q (w 0x4820a3c2b3028d 0x186c02841218c2a 0xace30d835c80a3 0x28a1aec4590da1) (w 0xe1422e40a3899e 0x117630c855088b3 0x2d2a024c27b0091 0x1a6413345518ad6)) (q (w 0xc2c183800884cf 0x1b4604480328ad7 0x24ba278c4f11361 0x29ca35fc9690d7e) (w 0x22aa4c7c341067a 0x289462849919776 0x277c3cf8422932f 0x175c3e6824c8f3f))) (q (q (w 0x2b7c45483d08f9b 0x171c32243d180f2 0x14ac34a8aca8b8f 0x22a66fb83d100f2) (w 0x11dc45488d71325 0x26524cfc3d100f2 0x267c37688a911ae 0x26561e8807908ee)) (q (w 0x1bd4450811d1281 0x1bd4427499f9a3e 0x16c460149ad90a6 0x13c34f844f0926) (w 0x367c3478a988927 0xd1c5f784930fba 0x594207804f0ade 0x22a41e8899500f2)))) (q (q (q (w 0x268437689a2809f 0x215437688528d1f 0x26b41a582689153 0x298413449959152) (w 0x1f401989950fba 0x1b7403b81650112 0x2a441158a30932b 0x280422d82970166)) (q (w 0x1dc23eec3d10fba 0x9a403f88a9068e 0x1dc4ca87dd02ca 0x2d3c01949a19a4a) (w 0xd2c454807f0442 0x1f7436e81651342 0x20224d0c077132a 0x1fc1a380331b3a))) (q (q (w 0x1f744d089ad08ee 0x1dc0b286dd132a 0x1a5c40047dd80f2 0x14342a08d3311ba) (w 0x1e42b8886b10f2 0xf4422d8d2502ca 0xa5c1ba82fb1522 0xbee1348231009e)) (q (w 0xbec115822d1d59 0x116c14b83750602 0x8b4320422b87a2 0x1bb44a142fb851a) (w 0x205c43d46979282 0x1bb4428887c9013 0x6ac53b83011012 0xcd403c822b1152))))) (q (q (q (q (w 0x22820d5c3490696 0x1a3c09184190dda 0x1e434a8acc8457 0x1d7428682aa8603) (w 0xf340fa832b0872 0x2f8c36081231002 0x29cc48283391a66 0xf44180834711be)) (q (w 0x8c469287dd009e 0x5940d582690c4e 0x1e41a68878809f 0x6ac692804f068a) (w 0x228437a889c809f 0x24140b5877082cb 0x1bd44a041ab9462 0x1a544c94269927a))) (q (q (w 0x13c6ef80790dea 0x133c00a404f8d12 0x26c435a893680f3 0xc063f787d68557) (w 0x268a1e8c7ef1171 0x7941894419904e 0x1f5e03780b68873 0x4823eec06107dd)) (q (w 0x27b446548098a26 0x209e56f89ab135e 0x297a465c9911189 0x104a46ec35f009e) (w 0x3c45314885910a 0x26464fe89ca91bf 0x23124c9ca6b1171 0x3c40694805900a)))) (q (q (q (w 0x22dc35988c681a7 0x26861a28b90932b 0x94612885a10c85 0x35840148b9711a9) (w 0x252c5fc83e11b22 0x1b0c28685131af2 0x1d263a487c88b43 0xcc0f580770dc1)) (q (w 0x177c6a285e50f3e 0x25423cfc3d7070a 0x6c4ab86910f9e 0x13342b647c9890a) (w 0x188408247cf97b2 0x255430b8950820b 0x6bc0dc86709347 0x26d634380148ce3))) (q (q (w 0x16520a6c14d17e5 0x9141738bf30a66 0x24b435d89568b2b 0x11602280c29387) (w 0xf5624c89dd07a9 0x272643e86b510c5 0x27364aa8433128d 0x21524e7c91d1471)) (q (w 0x1c1a4e8c83b0d6a 0x273c25c47078d06 0x9ec1408a30939f 0x2acc3ab87a693b3) (w 0x14dc55f8b791832 0x27644ba8d951772 0x24741a687ee8eaf 0x1d5e6ca88b90eae)))))) (q (q (q (q (q (w 0x14ac2b780a31169 0x2ee455f8d950eae 0x354c34181468eaf 0x231c4ca86af1186) (w 0x1c820a3c9d9086e 0x28bc4618d531bf2 0x231c4ca8b6d0d5e 0x265618d89d90462)) (q (w 0x278e1a184df12e9 0x51c3ab89950672 0x4ec6da41478eae 0xce44f184368eaf) (w 0x22d646f88b493c7 0x15841398e5516d1 0x1d9447e83710a3e 0xe54337866d1552))) (q (q (w 0x22fc57d84a30dfa 0x22ec45288b11be2 0xdc646088af0036 0x35041b88a2f04ad) (w 0xc440eb81e5118a 0xc6c0d3823105d2 0x22e401f88b5118e 0x278c6a9891d12ea)) (q (w 0xd5a0a3c9d9028e 0x51c48e81a71cee 0xcdc3f7414793c6 0x22da1abc8b91202) (w 0x23f4286851901c2 0x2ff43338aa91186 0x37c445f8afb0946 0x3864608589118e)))) (q (q (q (w 0x35040708a2f1199 0x28c418681d703ca 0xa143e9899510fe 0x8c41998337066a) (w 0x1c4c41240e18636 0x2bf40d782ed11ea 0x305412b88ab13a6 0x28bc05d808f0126)) (q (w 0xc6c6f882310742 0x116c40d85d48177 0x94c34680b51622 0x231c4e9833103d6) (w 0x7640df89d9117e 0x22f46be8bfd0f82 0xcec4ca88f10382 0x90c6f880e10036))) (q (q (w 0x297416d82df053a 0x22ac6be82ed104a 0x37c40d781bd0382 0xcec4ec89950176) (w 0x38400d88af11e2 0xfe429141bd90b2 0x175435e84c3097a 0x230c5888ba3199e)) (q (w 0x22fc45d88b11be2 0x7ac42c82f91a96 0x206c13088b6837f 0x6fc4628d890eae) (w 0x1f045548d51117a 0x24c4598aff17fa 0x6f412b825b03d6 0x27644ca80bb117e))))) (q (q (q (q (w 0x1a6c0bf833b11e2 0x156c070801b115e 0x37c421b88c706ae 0xcd451840bb90b2) (w 0x3a5a070c91d0666 0x303440c88bf16e2 0x31445b81130a32 0x231c08d813d0192)) (q (w 0x24c46088b31aa6 0x2312062ca310b4a 0x31c604811309c6 0x1c8419888c30196) (w 0x37c455b80c51aaa 0x24c6a988c703fe 0x15ca062ca310b4a 0xcc2086c5f9021a))) (q (q (w 0x3bc0788a9d0196 0x2a426d80db0222 0x3974062810d1ab6 0x2c6c6a985a5000e) (w 0x28c41a0822d03fe 0x2ec070897510fe 0x9444868b988153 0xe8447a845b04ae)) (q (w 0x2bfc55b8afd145e 0x31658d831b0462 0x39bc74b823904e9 0x2af440d40ef9b26) (w 0x2aa436685e71cba 0x107414c8d6517fa 0x37c474b82390a1a 0x3bc46380c51636)))) (q (q (q (w 0xb2419e80e10036 0x2ec07089750152 0x2ec0d481468153 0x3be11c8128818b) (w 0xcbc6f88d550215 0x42e19e88c70036 0x206421480ef116d 0xcc408d8e1f0fc6)) (q (w 0x230412f80e10216 0xb2438588b3156e 0xcf44638b6d117e 0x512077c28913b2) (w 0x8e474b88cb1aca 0x22bc00d8df11792 0x3bc5178dcb178e 0x27643858ab7067a))) (q (q (w 0x2a412f828904f6 0xc6c118887f12ea 0x23c406280bb01c2 0x2f8473940a9818a) (w 0x20aa062cc7517d2 0xccc6d640e1854e 0x3be17488cb06ea 0x230c6f886171811)) (q (w 0x12dc5268afc8217 0x230407788071812 0x22ac07088ad0216 0x107445b850d1be2) (w 0x22f4484887f118e 0x230c54188c50bfa 0x1cdc6068be481df 0x302430b88c10d36))))))))) (q (q (q (q (q (q (q (q (w 0x2314077804f115e 0x2a0c463850d1be2 0x17f445e88c31212 0x42e6a580ef9aee) (w 0x262a086c68d01dd 0x24c212839311b6 0x584541844313c2 0xac43468ba08253)) (q (w 0x188c43441459616 0x14f40a283b6828f 0x184a0a2c42b0a56 0x5140b081291502) (w 0x2fa400a41298a82 0x14f429c8d5b028b 0x6ae1a381aa837b 0xc2c60680451505))) (q (q (w 0x14f429c85410352 0xd2c0d5843c808b 0x1504309843d008a 0x6ae027891a8353) (w 0x6fe1dd863b0b99 0x25544a8805512b1 0x29e44e240558036 0x16b42d588ef12de)) (q (w 0x18cc318858b0b52 0x9461e6841283ff 0x94e08b82cd0221 0x986426816b1135) (w 0x177202bc0570169 0xb0a021c2910086 0x31840ae42998526 0x2cf44a5415d8bfe)))) (q (q (q (w 0xd5e4058946859b 0x2262166c2cd116d 0xdc644e88a1142a 0x1cca1dbc6ff1181) (w 0x1ea42cc43bb809e 0x11c428984ea87f3 0x2fc3c787db0b52 0x194c55a877307f2)) (q (w 0x1f0438487bf07ea 0x15e439a8bfd104a 0x1bdc30e86ab0d6e 0x221c027888a817f) (w 0x37ca17cc2f305f2 0xfd64aa883d04ee 0x13ca17cc2f910ad 0x634689443788d2))) (q (q (w 0x21bc0c3886488e3 0x11c45b244bd90ae 0x7d42b14471897a 0x2904051856c897b) (w 0x130e4a684e912b6 0x133c4ac86611429 0x136e3578485096e 0x136c25a83630ad9)) (q (w 0x10cc4a684c30d86 0x16445d086290852 0x290c4aa436392ae 0x136e2c285e48867) (w 0x13ae07880f511a9 0x49c096873903f9 0x160439582190256 0x10ca093c6250dc2))))) (q (q (q (q (w 0x22ba0fec5a70b52 0x36ac20e412b8256 0x4ec34d897511ae 0x16a40688955079e) (w 0x7d44c3894b125a 0xf1c2f28953079a 0xb4c24286eb141e 0x25642c88ba112ae)) (q (w 0x7ac17e89490d0e 0x8c4580801b0dc2 0x16a45af40d1928e 0x2fa44a644338b4e) (w 0x3772279c429139a 0x143435084b70abe 0x2d0c4ad86790cc2 0x178468785e709e6))) (q (q (w 0x10a4219898712a6 0x1a1c4ac80d10826 0x97c4ab8ba11292 0x1b842c082fd03d6) (w 0x1bac507878b128e 0x8c458083951006 0x3462c8801b090a 0x14342d083b51299)) (q (w 0x1a344ac89570cf2 0x9da17ec4850d0e 0x2602279c44b0892 0x1dc37089150d12) (w 0x6c2f2842703d6 0xb7a28fc951129a 0x339c05f80190d3a 0x255c0dc8987075a)))) (q (q (q (w 0x1a543468959122a 0x253c4a989490d0e 0x1bac507840f128a 0x1444287872f0eaa) (w 0x12144148a550ad2 0x25444a684290036 0x25541a18d2c817f 0x10a44a2894f0a3a)) (q (w 0xeb64ac85d112b6 0x7c427589fd1311 0x16bc1c38b6905d2 0xf5c1f283ad074e) (w 0x1a542c289590a3e 0x254405f89490d0e 0x144c37587e70462 0x15a427485150a1e))) (q (q (w 0x20a452a84f3129a 0xe24214801b090a 0xee402a40bf966e 0x1f9c3438429017e) (w 0x1a444a886250dd6 0x1a3417384850036 0x4ac65f405589d2 0xb8427c81a30032)) (q (w 0x1934325866505e2 0x10cc2cd86a116d2 0x1b842c0821904be 0x107c21283c700ee) (w 0x234c4a2894f00aa 0x255c34389590712 0x283c34a89150372 0x200c41487a30dd6)))))) (q (q (q (q (q (w 0x18943978755072a 0x121400d869112a2 0x66274868d05ce 0x1a444a88d2701a1) (w 0x195202ac695122a 0x181c5a1849b067a 0x1efc32486a0817f 0x2e9c3f5412b93f2)) (q (w 0x4ac39f87e50566 0x256c0fe80bf12aa 0xb9c35789c30986 0x161400d8055048a) (w 0x1a344ab868712b2 0x1a444a881b90c4a 0x1564a38695122a 0x179c2f081eb0565))) (q (q (w 0x18942c2801b0c5a 0x245434889510372 0x2fe34682450d2a 0x2d0c0f58d270499) (w 0x1cfc3f280bf12aa 0x1614242801b0256 0x6e4312868712b2 0x1a5448a869112a2)) (q (w 0x256c12280550852 0x2fe34689570d5e 0x97c1e38d2714b5 0x17fc69b81eb0bbe) (w 0x169c2d489551686 0x914357895b017e 0x1a1c4ac8585090a 0x1a344ab869112a2)))) (q (q (q (w 0x15602a8429128e 0x2d8c14e85db05b5 0x1d540f583cf0662 0x121400d872f0dc2) (w 0x6e4312868d0d0e 0x1a5448a869112a2 0x93c28440bf80ee 0x2fc12283e10e76)) (q (w 0x1e7c4a940bf8d1a 0xbac08981ef13fa 0xb6c07582e903e2 0x674063856505c2) (w 0x2e600580b9053a 0x7ac1e78331000e 0xb9c33986e10eaa 0x121400d80bf1296))) (q (q (w 0x25642c28945129e 0x189434689570d0e 0x245434889510372 0x2fe03b88af0d2a) (w 0x33c42b280ed05c1 0x16043aa821903e6 0x270c153872f0dc2 0x253c242801b125a)) (q (w 0x18944ab88d3128a 0x45c0f840ed8372 0x2552095c4b705d2 0x15642d481fd009a) (w 0x7ac1268aa30256 0x1c012801d079e 0x15344ad80a11246 0x91417386af00aa))))) (q (q (q (q (w 0x121405f80d1013a 0x189411889570b0a 0x22bc03b80ed0372 0x1a444a88695122a) (w 0x76346868712b2 0xd8c1598a2d0c59 0x25542f381eb0b52 0x140433581a10bca)) (q (w 0x12dc25a847309fa 0x154014802512b6 0x28412282e70d5e 0x161400d894701a2) (w 0x1a344ab868712b2 0x25440dc86250462 0x1dc34a89150d22 0x10f2014c01d00ba))) (q (q (w 0x4f409d88d50122 0x1dc07682e7017f 0x254434a8915115e 0x1a3434389590d22) (w 0x4ae014801d00ba 0x9da05fc05d017d 0x2440a18a39024a 0x6762688e6e8287)) (q (w 0x50c5448099129a 0x1cac0738865017e 0x174014812b0b02 0x1dc076801d0236) (w 0x1a1c4ac868d0036 0x18941188695122a 0x76457869112a2 0x21944a684f315a1)))) (q (q (q (w 0x160439580e71512 0x22bc34a891501da 0x2564346801b05ce 0x1a444a886250d0e) (w 0x6740f840298236 0x57c54482df129a 0x1a5448a8687090a 0x1a5448a81b9115e)) (q (w 0x18944a586730eaa 0x6c242869112a2 0x1ec41e868d12ae 0x24b2014c8af0052) (w 0x245408d80290ffa 0x1a444a886250d2a 0xa634689570036 0x291a04cc12d0ff9))) (q (q (w 0x222c226895305fa 0x8740b789550f92 0x6740d1894d04ca 0xaa40f882350102) (w 0xb7c3fa84d30542 0x264496815f05c2 0x25144a7807b107a 0x1a5448a81b911a6)) (q (w 0x252c339875505ce 0x121434889510c4a 0x256434689570036 0x2e419840998d0e) (w 0x3b437081eb079e 0x25144a780290132 0x1a5448a81b90b0a 0x19cc3aa82e7115e))))))) (q (q (q (q (q (q (w 0x1a444a886251296 0x1a344ab801b090a 0x13e2014c68712b2 0x219408d89fd1672) (w 0x7ac07280e7079e 0x251407686e1024e 0x1e8c34a891511a6 0x1a344ab801b1802)) (q (w 0x2544312868712b2 0x12d204cc4850d22 0x3d44fe8511086e 0x31a400c83ab19ce) (w 0x12244aa894d126a 0x20f44cb844d0896 0xf1c2e8809900f6 0x1ffc213842507da))) (q (q (w 0x140038013073e 0x1bac3d18a0f0052 0x6c4a582e71802 0x1a1c4ac894f090a) (w 0x6e4312868d12ae 0x1a5448a869112a2 0x4e207801d115e 0x254c4aa85a9130d)) (q (w 0xe7c6288bab089a 0x109422689548033 0x28444c383890b52 0x1a1c4ac84850036) (w 0x25440dc868d12ae 0xa634a89150d22 0x2e946c5813d11a9 0x6401489531b66)))) (q (q (q (w 0x254434389590b0a 0x255c34a89150d22 0x256a00cc2310d1a 0x1abc1f08bab0426) (w 0xa63468957048a 0x109c31f83c70e9d 0x15e44c383890b4e 0x9dc66c895312da)) (q (w 0x1b842c081eb04be 0x1d2c00c883d00f6 0x4c01486eb141e 0x255c2c284850036) (w 0x25440dc86250d1a 0x22bc34a89150d22 0x10a42614013803a 0x6c31687eb0033))) (q (q (w 0x27c00c8412803b 0x16a400e87e11592 0x17845a185e712aa 0x254434389590b0a) (w 0xc5200cc95b0d22 0x126c25a865509f6 0x130c63489cd1c76 0x105c20983890852)) (q (w 0xfac12687430f1a 0xf1c1f3801903d6 0x251c0dc8625090a 0xd0402a84b705ce) (w 0x3b44ab86af12b6 0x9143438959115e 0x1a444a88d2701a2 0x1a340098695122a))))) (q (q (q (q (w 0x16a43f0801c8033 0x17fc126895513fe 0x17942ef81eb0bce 0xb9c357895b0032) (w 0x251c69380d1048a 0x25642c284850026 0x189434689570d0e 0x245434889510372)) (q (w 0x79c1e140138d2a 0x20f4092840a8033 0x5dc092882c803b 0x13e200ec01d02e6) (w 0xffc6b14029825a 0xefc52640558c36 0x230204cc5cb0b9e 0x27b205cc84f00f6))) (q (q (w 0x9bc02a805113d2 0x1564f388f70036 0x2cfa05fc6950029 0x1bc455240d1804a) (w 0x892076c01b0dee 0x1912093c005012a 0x1a2095c401080e 0x306c1ec806d19ea)) (q (w 0x241c46a406d811a 0x50e3488898827b 0xbdc2fa419d8c2e 0xaf451e41e785ea) (w 0x1b242f485f70b6a 0x1a840e985b31c8e 0x22344408897142a 0x204c401851b0cc2)))) (q (q (q (w 0x1bd44128b3b072a 0x395c44341d38d5e 0x1b2444585f7009e 0x74c25f8e4f03ce) (w 0x220444b83951026 0x198435786f5111a 0x1a4444841d38a36 0x74c0f3c6171132)) (q (w 0x15dc3488cca83a7 0x208450c84690ca2 0x1854401888f1136 0xdc45d186a50c32) (w 0x191c36186f50c52 0x158445086610d5e 0x1b0c2868b0303a6 0x30220e9c8951142))) (q (q (w 0x6764508891033a 0x145c2da41d383a6 0x1a842fd82f51126 0x12dc60684d11746) (w 0x128c364889b0ade 0x1434323888d1102 0x1bd41ca88131006 0x1abc33081d3033a)) (q (w 0x17ec44941ef9142 0x17a42da889b0a2e 0xbac364888d1102 0x30342688ba30d42) (w 0x1434323856f096e 0x1bd41ca88131006 0x13c44386af0cc2 0x6740e981ef1116)))))) (q (q (q (q (q (w 0x2abc5d141ef9142 0x74c45081ef05f2 0x6760f3819d0a1a 0x79e2b88e5b0add) (w 0x28dc2b180811ca5 0x1b840d641ef83ea 0x1c140d187310102 0x32940f7826504d6)) (q (w 0x229c460408183ea 0x7ac19641a3918e 0x7be0bc89a6835b 0x7f61a28349001d) (w 0x1fca109c429161d 0x1af447342198d0a 0x2d020cbc193032e 0x794697421d866a))) (q (q (w 0x8741ba8a91066a 0x2a440f28dd4843b 0x39045f4422586ea 0x10743db423591ae) (w 0x30ec74a424f9b56 0x5e00b8d8a84ef 0x28a2150c6571499 0x2eca015c02b004a)) (q (w 0x8843f942b39a7a 0x109c0338b44857b 0x9c609872285e3 0x9e55d83a11a8a) (w 0x312a17ac5c9092d 0xe0447542f78c6e 0xbf6296856e85f3 0x59a198cc27115d)))) (q (q (q (w 0x6ec4344167825a 0x283c4078c488377 0x2ab435586f50dd6 0x133c43d84c710d2) (w 0x179c33088348683 0x18745788bd910fa 0xca1b1c87310f6 0x7fc12f823304ae)) (q (w 0x7ac10d81af0752 0x12442cd8c490ba6 0x1f84507874b07f2 0x1bac3328663078e) (w 0x16a450a8341072a 0x15e41b188770dea 0x18743468083048a 0x133425b887110e6))) (q (q (w 0x2f841f884cf10f6 0x131c4348aad0d56 0x133457541ff90ea 0x131c55681ff073a) (w 0x21a455681bb10d2 0x5dc41641bb898e 0xd063558a1483ff 0x182443e87870cc2)) (q (w 0x12dc346887b0106 0x133c43984c7099a 0x1cdc30087ce86c7 0x133c1b1887708aa) (w 0xd8e34884c717c2 0x21921b8c6610945 0xd94431835b0776 0x15c21cfcbf5073b))))) (q (q (q (q (w 0x198443e8a830aa2 0x133425b839f142a 0x914267887b10ee 0x1a44439868d0106) (w 0x122c36543a986c6 0x326432982a30366 0x200c4098b3b0d42 0x19841ca88250e6a)) (q (w 0x15e417c887d0dda 0xfc4433885b0106 0x1a341b2887b10e6 0x131c22a88631b36) (w 0x6ec30f86910752 0x133c5f0836310ea 0x1a4441b42f9896e 0x131c1d48455099e))) (q (q (w 0x7c41ad8a08875b 0x187c432869510c2 0x21f437688750d62 0x1fc2c043b990f6) (w 0x218412f828710be 0x1d8432243bf809e 0x2d842d3882d077e 0x200c40982e90d42)) (q (w 0xee41dd83951412 0x21cc0dd861f096e 0x131c1d484550d22 0xd8c43a86b105f2) (w 0x21ec1d6887d0dda 0x1a3404141bb899e 0x6ec1b1c66105f3 0x133c43d83ad10fa)))) (q (q (q (w 0xea61b1887a8377 0x2e6a1d6ca4d10d1 0x204c2b7887d0dda 0xea435881bb072a) (w 0x1bb443988750c3a 0xe7e1cf887d10f6 0x19841ca85e71045 0x161404187870f96)) (q (w 0xe7443e86ed0d1a 0x136a1d4c69510c2 0x1b8420981eb078e 0x10a422d882d00fe) (w 0x6ec1da856d10d2 0xed61ce86eb0f16 0x1904720844907f9 0x17840f5856304be))) (q (q (w 0xed428686c70bce 0x1cbc1ca8aa31026 0x1bb434685850f0e 0xed61ce887b10fa) (w 0xea442f869510c2 0x21ec43e836310f6 0xea431183ac8753 0xe7e43981bb073e)) (q (w 0x1a8a1d4c1bb1499 0x21940f88a3b0b2e 0x38fa0f8c86110f6 0x194c0f88287186a) (w 0x1d544018b3b0066 0x1cbc1ca8825076a 0xa9c1d488690c46 0x21f4376868d0106)))))))) (q (q (q (q (q (q (w 0x21cc430836510f6 0x7c61cf88631392 0xe544098b9b0add 0x6ec0f888750c3a) (w 0x21cc43d887d0dda 0xe7c43183651392 0x1a5443d887d06c6 0x6ec10786910d0e)) (q (w 0xe7434a886083e3 0x219406281fe86c7 0x18ca0ffc69b10b2 0x20a1cec6a306de) (w 0x1a3443e86191812 0x39bc2868a8310d2 0xd8c0dd87ad0ade 0x1421cfc1f110ee))) (q (q (w 0x2e843d7885f04e2 0x48443a869110e6 0x21dc04187870cc2 0xd8c0f8868d10fa) (w 0x15cc214856f0a1a 0x6ec43d839f105a 0x14634381ff0672 0x2a0c43680e110f9)) (q (w 0x31b442b856f083a 0x13c43081bb0706 0x21ec028886303fe 0x386c019439f8d0e) (w 0xc5c138832703ae 0x356c1ba8a91105a 0x1cbc38c82a7073e 0x13c43083631ad6)))) (q (q (q (w 0x1f84319825f03fe 0x218c346808311da 0x185c21485a900a2 0x21ec37a869110e6) (w 0x15cc0f888770d0e 0x387419341f18376 0xa9c3aa871919e2 0xe7e1a7854686c7)) (q (w 0x1f1a1d4cc8f10dd 0x2021d6c62103ea 0x1d2c153829f054a 0x1cbc37583ad1546) (w 0x384c43b40818c42 0xa9637b86fb10f6 0x2f0a1dacce10fd9 0x21cc434809307c2))) (q (q (w 0x185c30c885f10ea 0x1ff21dcc61b0c2a 0x21ca1ddc2a7170e 0x21dc3488e33028e) (w 0xeec17c41478772 0x37fc17481e5028e 0xa4419b886310b2 0x21841a283490fda)) (q (w 0x1fb41488375009e 0xcdc1a483451392 0x21941a6887d0de2 0x1fbc25c886f0752) (w 0xa9443e414790de 0x26ba152c86f0de2 0xea6462885302f2 0x384c5b386fb1955))))) (q (q (q (q (w 0x3b21dccaf30fb2 0x2d3446b40ed8df6 0xefe00a83bb841e 0x83a1e1c0ed1352) (w 0xfb6295842b0926 0x1e6c37683c31b75 0xfc64e08231136a 0x20021e1c3c31381)) (q (w 0x271470c83350666 0xfc41e189c70dda 0x29c21e1c01b1382 0xf0e1e18629136a) (w 0xee449b86f11b75 0xf0c0fa82310036 0xfc60b488888773 0xf0c0fa83bf04d1))) (q (q (w 0xfe600d8339136a 0x22a442886ed102d 0x14fc2038641052e 0x11dc5f0845511ae) (w 0x133c26881bb098e 0x6ee00a83f90036 0x15ca1fec8e91305 0xdd433f86ad037e)) (q (w 0xcd443541bf8036 0xa4c3a044078036 0x2f6c3088687080e 0xfe400d8335002a) (w 0x26d423b41bb8376 0x24ac3778924880f 0x101a205c01b009e 0x1a5a0ddc3f90376)))) (q (q (q (w 0x7d41fc81bb136a 0x1bc447941bb8786 0x38641e1c3331c4e 0xfe600d83351c26) (w 0x6c1fc833915b5 0xfe419c855c87f3 0x6ee00d81bb0772 0xee646386ef1181)) (q (w 0x14612180e700a1 0x13c49286f51251 0x1bc44df42438036 0x1bb443d43f9934e) (w 0x1a1c56d441f90fa 0xecc01180468857 0xf0a08ac4b5022a 0x6a1d9c01b066a))) (q (q (w 0x3b44d442a5854a 0x247c378892a81db 0x27aa1e1c01b009e 0x184a219c6dd0db2) (w 0x1bb449444379cce 0x33dc2eb44699256 0x14f4021448b8b3a 0x124e00d8d5b0ae2)) (q (w 0x13c19c87a1056d 0x130e164801b092f 0xadc19a881506e9 0xb2400d804f0d06) (w 0x26e2263c4c308ee 0xada269c9bf0dde 0x6c02784e98d06 0x1a0c23b44eb8592)))))) (q (q (q (q (q (w 0xee4028843289e7 0x31c269810f0372 0x13cc15c86850196 0x102c39281df09d6) (w 0xdcc11384c308ee 0x6c02784c704be 0xee6164829d0376 0xcd470c84e51561)) (q (w 0x1ddc32382b7066e 0xee4164801b009e 0x184c6068110856f 0x39743208019089e) (w 0x1c06580c71446 0xcd41168349056a 0xb2400d804f10f2 0x1ca00cc2b70772))) (q (q (w 0x31c61c82f508b6 0xad41aa800b019a 0x6c0d382c9009e 0x6c027846880e7) (w 0x22640b48872819b 0xff404480510f72 0x13c1ba81e504c6 0x162400d8bcf019a)) (q (w 0xa740dd8073066e 0xee400d80191b42 0x26d443c4019856e 0x6c00c82270526) (w 0x141a00cc3b90592 0x125c00c40518a56 0x250200cc2c90036 0x2172039c9370dee)))) (q (q (q (w 0x31c1808b910616 0xad45498add0196 0xce41a6834b1c26 0x64164801b009e) (w 0x24dc3788942818f 0x6421580148197 0xce427440c7818e 0x6c0278adf0aba)) (q (w 0x6600c80c70592 0x31e00d8e1915b5 0x29742b18c8719e1 0xc9c3ae875b151a) (w 0x6e400d86d7054e 0x2b6c0dd8777053b 0x31c1d980cb0786 0x31c34283f8818f))) (q (q (w 0x28d443c40c795b6 0x6c5e784e51522 0xc645aa40cb8b22 0x26d400d804f062e) (w 0x6c1ba80cb0596 0xad62e48e948197 0xade4df86ed1379 0x6c19a886b1b42)) (q (w 0x38643428e2e8633 0x6c19a83330632 0xece548801a8633 0x38ba15ac2b51499) (w 0x10a41a486450b8a 0x58c12888990bce 0xad44bc807f0db6 0x1d743c5874b0766))))) (q (q (q (w 0x9dc1538999064e 0x212c49c8921136e 0x1b5c3bb8685137e 0x6ec00d804f0db2) (w 0x58e06380cb0632 0xab2112c2250035 0x228436d868f049e 0x13c1fe82250692)) (q (w 0x6c18c86970376 0x27140658a23018e 0xa82112c1630dda 0x89606382250892) (w 0xcac03f87590825 0x8ac2148ad5079a 0x21e412782fb0d1e 0x1b6436b8a91055a))) (q (q (w 0x1a5c314801b009e 0xd141a4887884a3 0x368411289c704a2 0xc640b188a9056e) (w 0x31c0dd801b0196 0x58e46b80148197 0x52112c0c712fe 0x31c22d88791022)) (w 0x4a3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14499438098204019736582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,118210385412143),(10,214),(11,8670987648569691291822),(12,128654873993263),(13,1572993),(14,8892344059007815778335),(19,4888642615820090189410923829395631),(20,104576584812092059776671775),(21,1058448728514551943),(25,11677450286),(30,7969898747490334834823),(33,524949448326762068645235622033),(34,9335065932722179743897),(36,6457139632106493821062),(38,132505379938449),(39,1581239),(40,1139534415481421978),(42,41210936217157393462192319340214730799),(43,515044718053547159299254493320),(54,936862535705043083),(57,1117015865373499450),(60,16711950553),(64,11693407061298704082899692299103376447745749696543),(65,1982578),(67,128657894252640),(75,85772108693569),(76,9150634525732053311656),(78,113261375783055),(79,12322934001327489499150),(81,9335110970919221928151),(82,4722915982501283708954),(83,170161290326090140832086530934941390692386),(84,102816082436126),(92,1080943082922696719),(93,842269347787448350),(95,183),(96,1139543212648169648),(97,65289816507438526236926088),(98,123709487816849),(99,9298244509317704196143),(101,76171219020304245503041583),(102,138555109154870),(104,114363102060679),(105,64987511238522682488291475),(112,37783396492986988307603485),(113,995394484165582994),(118,128657893892202),(119,1089994819714482206),(121,1085490669324083278),(130,38690127715139717798682650),(132,7674777866107433869448),(133,123709890822174),(134,1013431426623275038),(138,4381532852081048213366829793575056),(144,37783433390990833203511358),(146,132506251927705),(147,8486434621845811880075),(148,1139537164663234671),(149,1085495068377850032),(151,316949526537802161915496316954),(152,93695994050526330417889302),(158,7084252366119948566559),(160,102265051635847),(161,118207969804316),(162,15101198540),(163,1008926727483883544),(164,7969682571958972121223),(166,133053390495867),(174,76473524293741836055969961),(176,131956832059503),(177,16175079644),(178,1117024659453255708),(179,86441553689123015700430862),(197,869291496851210408),(200,1044962122310148135),(202,247607957310063223079140941863),(203,1630431714076123171),(204,91819019944070),(205,94018043199622),(206,74959156763271189135605788),(207,124804368777350),(208,9335169527061367455956),(209,76171181554819358693769246),(210,99515601338502),(212,139103322218640),(213,14362878006),(214,11585325460900047896602),(217,2454431560583041301546289728946210),(221,128651517878315),(222,139103322218641),(223,5050919223809816717704540844261505),(225,7969961829224621981831),(226,9150269686871960772624),(228,1035927981531660455),(229,1035927981128999046),(230,1035927981531652230),(232,3947868970543292301326),(233,614085965087394199764052983836),(237,128104850071694),(243,123709823770777),(247,1035951066442883089),(248,123709487775768),(251,123709555277981),(252,139103322177681),(253,247605539200129040543652315146),(254,106114147655827),(255,1013428126544494616),(257,1058442131310518414),(258,1062978719843836077),(263,139104395993304),(264,1053944579064430763),(265,132498466873425),(266,130305752514731),(267,83572547919888),(268,9187298300608306823336),(270,76171219020313594237943983),(271,98967926169768),(273,12886147169),(274,623994626214476516891665899567),(276,9298240006267967250602),(277,76171477202652687275352091),(279,130302598029450),(282,1085491219953017036),(283,576519580135342127),(284,123708548259985),(285,5756041755717075517471),(288,36874414466278706613895194),(289,136355549028406),(290,16242262139),(295,132506252435609),(296,5111763977947958550161055477145647),(297,972877035583225992),(304,1053928084376207391),(305,1085495068646301872),(307,41875590804629670293873440781855342648),(308,1117024661466521658),(313,123616834470152191827386402),(314,121510599155912),(332,1085494517749522601),(333,36876702119275416187813944),(334,38992100897611944984698922),(338,123155503915032),(341,1135030263882932320),(342,623996740321928747607938793624),(344,76473450479738995181469900),(345,9335151512113035042992),(347,1135043460975304806),(348,1089971177462849682),(350,8486322025807343886504),(353,1085494517749383337),(354,15532680958410100195348),(358,119859653509210),(359,15827788350986566361114),(362,1062978719843836059),(363,131957100691567),(364,138554170359931),(369,968387183005720710),(370,13356496618756112220227),(371,16242131067),(376,8634058125027579355278),(378,1085491220086915229),(379,72846525437937515333279914),(380,1761394),(382,123709756735645),(383,12322780866295170981919),(384,123155772538911),(385,8892253978219175354504),(386,7969817691493336531089),(394,139104060407989),(398,5387097863744825860127),(400,9298276025712023183453),(401,1085494517682217105),(402,5350195369497797992497),(403,1414197357163462698),(404,1414197357163462682),(406,11585104749883086422042),(408,105562780467225),(416,4501550553319300980824),(427,927847086824210463),(428,4612181450124486393898),(430,72845750544066088493457553),(431,1572927),(432,117570471175457090184601610),(433,1072109273214112289925089394743),(434,516155),(436,516151),(437,11142342353119804121105),(440,4612231017211802509374),(447,1058460275534078091),(454,50183103494236468530076297548616032270),(455,1837511533753065478),(456,1468229558448218118),(458,1860057023036375102),(459,16980582641),(462,62481180045574414184449229666988458049),(463,8265136760399785795741),(464,1058448728581857422),(466,1121530463204868277),(468,136354475409528),(470,4722929491650898444335),(473,12148146305),(474,75262753524965619140796440),(475,131951865233473),(477,139104395993303),(479,16980517089),(480,8154379716068944035988),(484,1058466873409495179),(485,9335038907826820432014),(487,8929066404872709161106),(488,123155772538910),(489,1058459725644046478),(490,1085495068377948360),(500,810744151738220686),(501,130305953980587),(502,139104395993307),(504,837755296490446873),(505,76473708684598286184939649),(506,7464521003396424265348751385165871),(507,1058460275534569670),(510,1135043459364692046),(511,1661898639432073278),(515,16913399937),(516,8597178146578054185105),(520,12322920481182758551622),(521,12322920481182758551566),(522,12322920481182758518798),(523,12322920480632667160590),(524,856730678146176996343205036124),(525,131957099716687),(526,123709890977992),(527,1135043455740813336),(536,8707921672962785788105),(538,1080987069696835665),(539,1013424279059136656),(540,9150634504838647824564),(542,12886179984),(552,133604488110110),(553,8117274542246364078220),(554,132506252378321),(556,8855410050012112601245),(558,2535603294400219907207766529925182),(561,1080987069898670224),(562,932325396946477086),(566,1085497266461343889),(567,932341341542989959),(568,123158188490904),(571,138555110064257),(572,1085496715766096047),(573,1085496718383653069),(575,76473487400253688972263598),(576,37783433377478385053958206),(577,995415378779332754),(578,12885426239),(581,20272958268203759834233201355385028646),(582,7674638264415126954119),(584,316949526353321231821270663210),(585,626465669777949941297994408065),(589,1139543212648169641),(590,983142),(593,563013732679901246),(604,15033630864),(605,8929187982269022707835),(606,91277847448039477437923375),(608,684613670324084766),(612,1040428282691264654),(620,1139534415615172753),(621,129207046324394),(622,136903761952921),(623,139103321661585),(624,76473708761182573151494313),(626,136902151110809),(627,123709756219537),(630,9335110967619747274927),(631,126457662529583),(632,1135035763991208032),(634,316949526353253673979106279450),(635,12765696388745191309338),(658,4612208496463812714558),(659,67706967152374187872616479),(676,108203325463027739284398121),(677,1135028616763613340),(678,129207784038539),(679,3947868971642804027406),(681,9335137998015013806255),(682,12765628834750780792858),(683,128657894408298),(684,1069617372876151744336341958694),(686,138554573062273),(689,11142297321521979711530),(691,132505379938511),(693,869296444452053127),(701,194620672491619),(702,12323339332440845574158),(703,34156139369260888311283782),(704,38690127697123120131727374),(705,614092012594657280801826586802),(706,1859799),(707,16242262243),(708,138555109154846),(711,1693423836756484184),(714,133054665801851),(721,1049465718582927530),(728,1139543212648243404),(731,13282160193960348811304),(732,9335137998014544224463),(733,12214329398),(736,69823436013043914066174088),(737,50183225198597609352348236050682134542),(739,8892393607402762928297),(748,1053947876390813727),(761,138553499058300),(766,231),(771,1139539913509134509),(775,1855551773537558620),(777,10470228112),(807,940873120095352197866945404979),(810,98967590625448),(812,1058448728514699406),(813,8043649713681328308380),(814,614073270222545074841264308278),(819,1135043453391888414),(820,9335061428024181784730),(824,6272532552837344190503),(826,131955220668463),(828,37783396492997436956704830),(829,123158188736570),(832,15906717917),(839,1135043460169998426),(843,1135043458022514746),(845,12886179992),(847,132506252443860),(851,1135012669683630111),(852,12349448321),(853,63),(860,1008911879446282374),(862,13355924648408021327914),(863,128655343706179),(872,783669770032766991),(880,38690127697123120064577550),(882,1035941177416278153),(884,123159933616218),(885,1909596618937450558),(889,131954281414768),(892,101716571005067),(894,228711304478830),(896,15101272217),(897,75264524660114467851730974),(898,14315123789751604543522),(899,16711630971),(900,3416435),(901,123708950913169),(902,15089733908562725388294),(903,15089887040847405711394),(904,1135030266030170142),(906,1139513521606033543),(907,3514655),(908,3547451),(909,1008911879848329247),(910,1035941176878686272),(911,1085497268072095913),(915,1035951073422860384),(916,9150593972441799458873),(917,316949526353087007803786313742),(918,14499591248083033849922),(919,1945625415956414526),(922,316949526574718196101484789822),(923,1117025214175879373),(930,2596428235151315378489095767769102),(931,1085490668452094104),(932,2957667),(933,3481963),(936,10268893331),(937,138553096355963),(938,3547447),(939,123709756498077),(943,316949526353118546196928184342),(945,80273610948675),(947,3547457),(948,316949526353118546747019640854),(949,131951865561200),(950,91282754745906969293742122),(951,126458870825062),(952,810742502202146832),(954,15052993570294320398402),(955,2039922),(957,37783396492990289057087513),(958,9335169527061703000269),(959,1094495670428688586),(960,1013431426891784399),(961,6309349483639590051890),(962,316946806196426601916638249030),(963,1135040157205880856),(965,3481935),(966,3514703),(968,995414277253963912),(969,7674750854955567030412),(970,8080633257327412322444),(974,3416411),(976,243),(977,3514715),(978,9187564039375808602208),(979,80273610948638),(981,1062978718434410635),(982,123709555286161),(983,9298240006267967332527),(984,1035908187906162790),(985,8265132242505567469707),(986,1080944184179867760),(987,132506252443801),(989,3383655),(991,3449191),(992,3416427),(997,1062978719843836079),(998,20272958268203758727243894502803685390),(1000,64987548258139110620332170),(1001,106115221545105),(1002,106115221528721),(1003,7674638263315883761800),(1006,1053962173398212751),(1007,702641815480746012),(1012,1116971880478400537),(1013,13577312604388730871887),(1015,10470228065),(1016,127007486197902),(1017,8486322025807343861928),(1021,76171477310752275358351477),(1022,4722884457303892221978),(1023,113813212414094),(1024,1053941280395296874),(1026,136349643374689),(1028,309521886338996905603500826686),(1030,9335169525958969720961),(1034,1135039059909247105),(1039,38689574245281106435366974),(1042,1891582220427968574),(1043,7626800101776549316084055187292256),(1044,1927611017446932542),(1047,9298028294199628144764),(1050,37783433413510480809263166),(1057,132504104665263),(1077,1116995523469181057),(1084,9298276004824792498305),(1089,995412625906122888),(1090,13392831637457912545294),(1103,9335169517162876698753),(1108,1135043455203942416),(1124,132506721984685),(1125,1116998272918429726),(1128,837749804301860922),(1130,864771402066083904),(1131,132506252443863),(1132,927821796849270862),(1134,1523775),(1135,7932928700348475007112),(1137,284758853980834193189330411567),(1138,4612194984014522073136),(1142,1860057022566613051),(1145,1135006073687965820),(1146,1058448728716075162),(1148,136354475802744),(1151,9298240005718076661856),(1152,15033958552),(1154,810742502202245148),(1156,123709890822301),(1157,1058459725644292241),(1159,113811668475958),(1160,123157516566545),(1166,106114617516185),(1171,1917051),(1176,927843786075037774),(1177,113262583742542),(1178,13208413754460270542886),(1183,990912328639283339),(1209,37783396492987538063376410),(1210,15033958556),(1213,1053965471932342368),(1218,138548935098393),(1219,108203104088588605979025455),(1222,1085463728604979342),(1223,139103456157864),(1224,7933018772341022417032),(1225,1008919572671488015),(1230,1117024663614005338),(1231,74962256091017690671734811),(1232,123158255804560),(1233,1080990367291924544),(1238,1117024658647949328),(1242,249),(1245,557138306461838821665126088838),(1253,7969961800084342595720),(1255,123157047746704),(1256,1135009370343432208),(1258,12322934001327489499206),(1259,15975362285431414972430),(1261,1612349146718330915),(1262,14832836817),(1263,113813011112078),(1266,131954281152609),(1270,9150621011627119288416),(1271,9150621011629736509529),(1273,96718788444595699803684911),(1274,123157517303862),(1275,932357836364963985),(1276,3449209),(1277,819754099772031030),(1278,119311441690777),(1281,58034896359533268515733601),(1282,2941243),(1283,4722915982501283774490),(1285,936828446481719311),(1286,1080943081916342302),(1287,3481959),(1288,38689869460746876463071270),(1289,105565331259446),(1293,65289669010057027776749704),(1294,119311240405195),(1295,977397681265098894),(1296,1013431426220679325),(1298,116562259992721),(1299,9298212975316300472413),(1300,1058448728514674830),(1302,3023151),(1304,98967590600734),(1305,623988277804297955955510034580),(1308,15033958544),(1309,11437526296992653131814),(1311,12886179937),(1313,1139543212648366288),(1314,123709823869082),(1316,117570471193471488694116358),(1318,132506252411087),(1319,1117024662808698958),(1320,864793391291850816),(1321,86319984803870),(1323,132504104665257),(1324,132506252411081),(1326,3449143),(1331,36874414403215116080431118),(1337,124806650757288),(1338,1008886590141939808),(1343,1040449725382910154),(1345,139103322218696),(1346,8486322025257252274310),(1350,3481903),(1352,12953493680),(1353,9150593965844059193473),(1354,3383607),(1357,1139539913509036205),(1359,819735405792378934),(1360,102265051160634),(1361,3547439),(1363,139103053766856),(1364,3416445),(1365,990912328974688403),(1366,123709286916303),(1369,792729753027223687),(1371,131955220668446),(1372,128653330301025),(1375,128655343706142),(1376,869293696008462448),(1377,36874414461772357402050582),(1379,1080943078694838302),(1384,123709488234649),(1387,8264952087524080345117),(1388,6369300612288459218998474782474287),(1389,138555109933185),(1390,136354475286558),(1391,136355549806721),(1393,1117015865105063990),(1394,106114147655819),(1395,14832279698),(1396,7674777888649368436870),(1398,869294794916208694),(1399,121510733349021),(1402,123157516656694),(1403,981870490338148383),(1406,126457662529566),(1408,927847088032440384),(1410,136355549028382),(1417,1117024664419311718),(1419,8080597228530393317516),(1420,1117019166458519654),(1423,837748702038147103),(1424,8117553796212875042955),(1425,15033663640),(1428,15772237997),(1429,138554573168849),(1430,1116994424628641944),(1431,9334921781797291434012),(1432,309521584070648513799190675530),(1433,1414216051008692274),(1434,1085463728873414798),(1437,3449203),(1441,1139543212648317098),(1442,8634058125027579117706),(1443,792727552393306248),(1444,1116998273120780456),(1446,1139534415615697111),(1449,138553498763388),(1451,123709555335325),(1452,747749033136291575730863915022),(1453,1135009373095297180),(1456,132504104665233),(1457,66196621656182437952249999),(1460,316949526759163115541237317688),(1463,100062068129821),(1465,1892466),(1466,1053944579265749130),(1467,131956429291632),(1468,133053390217246),(1469,126458871152742),(1470,13825409102),(1471,10470162529),(1472,968387732895285383),(1473,14429241374),(1474,927843781712404495),(1476,111230473072524620821037086),(1478,8855274904080005603375),(1480,15033663632),(1481,8855473083357954695207),(1482,16644497536),(1483,120960977551507),(1486,102258943934493),(1487,108202919603130169624551471),(1488,16242229475),(1489,37783396492997435614281784),(1493,1058466322848465038),(1494,1008924522420543584),(1495,8855364976073895190575),(1496,1089994267609227360),(1498,1053962164874338334),(1499,1094495120404332698),(1505,1040449725315760270),(1506,111830139837875022511693879),(1507,2040035),(1509,1139531116342493384),(1510,986406529451647123),(1511,106114684625049),(1512,106114214731921),(1515,8265006132916888109192),(1516,9150670557827942711496),(1517,15101264077),(1518,7933045819780329840787),(1519,1053965470590263392),(1520,123709622509772),(1521,76473450479738993033724076),(1522,1085491219751206977),(1523,995414828620832910),(1524,123709488234700),(1525,119857236893723),(1528,139104060383445),(1529,138554706968699),(1531,1139539913039519898),(1533,123709823754385),(1534,1873567821918486590),(1535,73148720008360226878767308),(1539,1085497268139204777),(1540,4612231017211601059902),(1541,1121528813870252208),(1542,123709622419609),(1544,9298244509318241820880),(1550,100062068129817),(1551,1139539913509396685),(1552,61057026490673648194666635),(1553,106115221495953),(1556,102264782725178),(1557,123709823844433),(1558,9334759650561036001417),(1559,9298244509318174744777),(1566,869296444452053046),(1567,6641602569793717756041),(1571,9187347845152077373612),(1572,13208413754460270772294),(1573,8597218666330316988586),(1575,67707852753721205614714937),(1577,1139531116342476954),(1578,96768768688143),(1580,73752592536779443454320793),(1581,1139544312226996437),(1582,8707921672962785788108),(1585,109416530981314513498554410),(1591,9150670557827942441133),(1596,1058470171944280203),(1597,547222695745580433061920735368),(1601,544759813427198308464242081834),(1602,986403230916870298),(1606,579425458483194356600140841094),(1613,8929066404873044705419),(1614,788210208669253766),(1617,8265010634319237193824),(1622,7969822188495894134931),(1624,9335137998015349399721),(1625,139103053611165),(1628,73147133372170714242826386),(1633,114363101438023),(1634,9335169527061367455961),(1639,1711436585998639196),(1640,986402131404865678),(1641,1013428676367556761),(1642,132506990485703),(1647,11437499272096421175318),(1648,136902151053457),(1650,864771402066083937),(1652,7674750842310646415500),(1655,986399382491603098),(1656,11437499272096421175334),(1658,114363102224523),(1660,64383048328715367900954771),(1663,1139531115805253786),(1665,13577348635934797389872),(1666,8486511180284925698087),(1667,123708950847630),(1668,1139516820946034718),(1671,129207784546474),(1672,113259361722383),(1674,123159128309838),(1676,7121262966551994310710),(1677,1135030261869674527),(1680,67707520608741791831752735),(1681,108203104102101054196080678),(1683,927847080649941007),(1686,9335137998015013798062),(1687,810744701695393960),(1688,8855450582408893153424),(1689,837768498281513018),(1690,864790096045736000),(1692,837753101829955608),(1695,53199082445646305766228104),(1696,623994626140594960057253593254),(1697,6125881977415719326687508350492710),(1698,1058470170803527855),(1703,136902151110825),(1707,788210208870621214),(1709,123709286916241),(1711,990912328102027403),(1712,1058466873409249419),(1713,111225898279992691584794671),(1715,1085484072322023622),(1716,1053944579802652841),(1719,1085466478122246174),(1720,7969898747490334834833),(1726,128658296397854),(1729,1085487920612253835),(1731,990912328639144093),(1736,1058466322915647630),(1738,138550948356126),(1743,1080981022584717456),(1745,96768768655499),(1746,941344690761965702),(1747,106114147655710),(1748,7969961814928823361671),(1749,132506252288153),(1751,1085491219280551951),(1752,8634058125027780444298),(1754,123709756252314),(1755,123709823836367),(1756,7969822201690302128264),(1760,9298276032309361516649),(1761,1139516820140916766),(1763,8707921672960638042284),(1767,9150639029324163661929),(1771,8671005660219421343883),(1776,1013431426757615773),(1778,13872496542763753201720),(1779,990912328102273181),(1783,123158255853598),(1793,1013431426891833552),(1798,8486430115490425069607),(1799,128658296397871),(1801,139104932995265),(1808,128655343706227),(1810,8633913996085943459883),(1811,1008905284121591904),(1814,106115020030049),(1815,1035926881885814886),(1816,9150620988537844391975),(1821,968367938397724810),(1824,1085491220087267537),(1825,1013431426757140633),(1828,9335137998013805895825),(1830,7121217923957308653584),(1838,1085497267669303441),(1840,1058466322915647623),(1842,7121217923956435853343),(1843,123709018439833),(1844,1080949679992872991),(1846,1085496716705767594),(1847,123709555335313),(1850,123709554925713),(1851,123705595469969),(1864,119856969154650),(1867,123709823328401),(1869,76473450290565817780527273),(1872,1134992876326084625),(1876,132506252345520),(1877,132506252083345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xecc128822d1cb9 0xdd2128c0c70196 0x32c22d801b044a 0x108a065c251018e) (w 0x1bb44e242258892 0xa4c4354251938e 0x26d400d80cb051a 0x264608857084ef)) (q (w 0x1e8404142a18892 0xbee35e8579056b 0x58c72085290289 0xa841fe82fb0d1e) (w 0xadc2b1873d0f82 0x6ec063825f0526 0x94400d80cb019a 0x8ac2aa40cd936a))) (q (q (w 0x143420e89090d1e 0x92439e879d02c6 0x97c36e86d900fe 0x32c14b88a90376) (w 0x9dc34b82510036 0x31c0668c2f136a 0x8ac03b81d0828b 0x15c420e890917ce)) (q (w 0x5141fe8449149a 0x9dc34b80cd185e 0x32c12f89b504a2 0x32e1df80c7818e) (w 0x6c709860d07e5 0xc541138a92819b 0x33400d8e130c82 0xfca066c01b0532)))) (q (q (q (w 0x6c7098293051a 0x167466187cc828b 0x190c32085a70bce 0x93439f87bf028a) (w 0x1b5c0668b190372 0x3b40dd86dd0db2 0x13c0638e1315c6 0x33606580f30036)) (q (w 0x10941e383890915 0x6e406680770846 0xa642d385e71632 0x1b6436b86430c82) (w 0x384c57180ed0376 0x32c079804f018e 0xc9a066c01b0526 0x1b5c1538d23140a))) (q (q (w 0x19dc36a41458db2 0x341403981450106 0x16fc31a83391632 0x13c7098ae30b4e) (w 0x238c15a41638036 0x2b8c076833900e6 0x6c02780c71c26 0xbcc58c85e70196)) (q (w 0x13c5718bcf054a 0xe1c37b81630c7e 0x334222843f1c26 0x3cc0dd80c701da) (w 0x17f400d82930196 0x58e2c8849c819b 0x1d7431f874b18c5 0xa9c0a283270b4e))))) (q (q (q (q (w 0xa4c36c86d70af2 0x2b8c07682b50036 0x74600d8e13009e 0x38c40e8833900e5) (w 0x13c06681631632 0x31c70980cb0376 0x227c00d40cd8036 0x384c06580cd02c7)) (q (w 0x58a066c01b018e 0x31c00d8e130196 0x127c24a858283a3 0x1a2c34086410ace) (w 0xa4c709804f0d1a 0x514039422b8036 0x169c58c83390372 0x13c5718c070e3e))) (q (q (w 0x3b4340801b1c26 0x3340e8822b0106 0x6406380cb01e6 0xa7457140198376) (w 0x2c6415a801b009e 0x6ec19c80730e3e 0x32e00d80c71c26 0x1b6436b88850bad)) (q (w 0x153c0c88414819b 0x3cc0448adc81e7 0x2c642df82c30852 0x1e2c3a585d50af2) (w 0x1cc15383270eba 0x2b8c36c86d70672 0x6c149804f1c26 0x179c3d080830b0e)))) (q (q (q (w 0x3b400c81bb0196 0x6c7098163018e 0x11542e34073818e 0x1cc29c86811506) (w 0x6c06381d10526 0x3b613088be8197 0x3341e68af71769 0x15c4214845b01da)) (q (w 0x3346d78570819b 0xd3403980190376 0x32c36a85e70036 0x32c34f4019818e) (w 0x2fc410740cb80e6 0x1cc00c86cf0196 0x31c03983ed018e 0xa9c0dc854e8033))) (q (q (w 0x34cc4fd88011c5e 0x26742958a4480e7 0x31e56f811b0246 0x9340dc85fd1625) (w 0x90c0dd86dd0db2 0x293a065c019136a 0x32c03b80891a0e 0x1d74546816b135a)) (q (w 0x6ec36b899f065a 0xad413482a715be 0x644da81650486 0x26d400d8339160a) (w 0x32e00d834d0032 0x11da066c80d0035 0x101a076c55d00f2 0x6fa00cc0190196)))))) (q (q (q (q (q (w 0x7c400a40cb8d0a 0x48e151832881e7 0x1124346863917fd 0x235c39b823517d2) (w 0x6400a869108ee 0x5164da801b1522 0x6a0c8c6f510ed 0x16220a2c145068e)) (q (w 0xa5c72e41bb82e2 0x26d406641bf8036 0x29cc19c8be283a3 0x83e00c82310036) (w 0x51400d81d10696 0x8ac35488788457 0x6c0278145062e 0x6ec20f4145936a))) (q (q (w 0x6c1498eab1152 0x8ae4da8477028a 0x26b20c8c19110f5 0xd340b2819102fa) (w 0x5141158cb1136a 0x5211ac01b0032 0x14e42b7825197c2 0xd3411a8493070a)) (q (w 0x8ac0a281a70036 0x8d61a6801a834f 0x1b5c56182a70569 0x90c0d38b130372) (w 0x6c19c8269018e 0x8ac4da823502ca 0x31c0738b04818f 0x11fa063c9b50486)))) (q (q (q (w 0x576270815d0672 0x69c0ae80c70321 0x6c4da81450456 0x15ba063c0190462) (w 0x6c02281458e02 0x11da022c0c708ee 0x21e2022c045019a 0x399c66986391522)) (q (w 0x2f3a066cc0d0036 0x7c4dd415d8526 0x21e418381130232 0xe1c0df84a10036) (w 0x57406687b7181a 0x83a066c01b1b56 0x11ec46480cd068e 0x17f400c8dab0b9e))) (q (q (w 0x6c063804502ba 0x7c5738112808b 0x2ac1de8047000e 0x334c2b785730f22) (w 0x11418784e309ca 0x59a00fc01b018e 0x32c40b140458112 0x2b7c00c8adb0036)) (q (w 0x34b2063c01f136a 0x64118801b0672 0x7c4da8adb15be 0x643d08ba08033) (w 0xce474d4019818e 0xcc1a3834b1a5e 0x7e00d86dd0032 0x5940c881691609))))) (q (q (q (q (w 0x34bc1a68bcf003e 0x1b7400c80330696 0x34ba00fc01b068e 0xd2c00f83471a9e) (w 0x6c36e80190066 0xa1c13f81d0803f 0x1b7400c8033003e 0x210c23b401f8036)) (q (w 0x6c36e80190066 0x6ec45440c7803e 0x31c0f2864308b6 0xa1c56d8bcf083e) (w 0xcc00f84770036 0x21e2063c6dd0032 0x336063801f045a 0x88446485a318dd))) (q (q (w 0xa1c5488879019a 0xcc00f84770036 0x31e06386dd0032 0x31c34180cb0add) (w 0x1e603c855c8197 0x2054065801f01d9 0xa1c2ae827f04f2 0x6c36e80190066)) (q (w 0x353c10c40cd803e 0x1b7400c8033009e 0x33606680c70036 0x20541ba827f0195) (w 0x1b7400c80330442 0x7c2ae80cd0036 0xdd41108c468197 0x6c14380cd018e)))) (q (q (q (w 0x6636e80190066 0x6403c401b8196 0x6600d80c7003e 0x174c40f86c50e69) (w 0xf3435586eb0e96 0x2f3c43d401b8032 0x23140bb817112b2 0x1c2c21e401f90a6)) (q (w 0x252434a891480f3 0x1e44a340c78ffa 0x1e64ba869b0c32 0x302c48a80e112b1) (w 0x1c7458082890d26 0x116c26f895b0e16 0x13d4409864e8197 0x6435a8395140e))) (q (q (w 0x93c4a585190196 0x256c457811d06be 0x25d434d843d09be 0x1e406340cb9116) (w 0x47404180cb12aa 0x1e8400c888b115e 0x31e47a803280f3 0x32e38d83490601)) (q (w 0x28c205dc0bb0971 0x1e449640cd9cca 0x3b600c89f280f3 0x18ca0b1c17310ed) (w 0x59600c861907fe 0x85c0c4817710b1 0x6460458c208313 0x69e1f18aef1641))))))) (q (q (q (q (q (q (w 0x4bc153823d0ebd 0x23120ddc01906ce 0x191c33e41bf8982 0x83e32382b883a3) (w 0x1a9210bc647090d 0x6435042198032 0x8d600c86a28457 0x18b211ec0190c61)) (q (w 0x6431742438032 0x9a600c86c8849f 0x18ca13bc0190d95 0x2edc04142998032) (w 0xa863238ba0853b 0x682152c0190ed1 0x643c241a18c8e 0xae600c8394856f))) (q (q (w 0x2092161c0190e5d 0x645fe42fb8032 0xca600c88288633 0x20a195c0190dd5) (w 0x191c662435f98b6 0xece323877c872b 0x326a1dcc6471971 0x646b143bf8c8e)) (q (w 0xfb600c8a108787 0x1fea1f9c0190e69 0x6450343f98c8e 0x8de00c823687fb) (w 0x163a1ffc4510105 0x642c044078032 0x29600c80a48817 0x99a20fc0190ff9)))) (q (q (q (w 0x191c5f942678c8e 0x10ce00c8b688857 0x2ec221fc6470975 0x645ca444f8c8e) (w 0x11a63238b7888a3 0x20a23bc0190dc1 0x643a240838efe 0xe3600c838c88f7)) (q (w 0x1242097c019025d 0x64476447f8032 0x122e00c872a890f 0xb9a1e7c647079d) (w 0x191c12242e78c8e 0x12463238786848b 0x412249c6470b29 0x191c0a641058032))) (q (q (w 0x3be32380ee829b 0xeb21cec0190739 0x6404043ad8032 0x20668885c28033) (w 0x121224bcd31042d 0x15e435e435b86b6 0x876143821c890b 0x1aac28c82cf0651)) (q (w 0x9ec00642cf8c3e 0x1884019449d8502 0xfb449c449f8dce 0x261c48944bb9276) (w 0xa92260c93b1272 0xa9c08244c3854e 0x131e0c08886820b 0x247a269cb6f123d))))) (q (q (q (q (w 0x148460444c7898e 0x138e26f883889c3 0x30f2274c4d50029 0xd3444344eb8692) (w 0x2bd40b784f3922a 0x6a227ac8ab123e 0x131a27ac4f509be 0x13ca263ccb31506)) (q (w 0x6aa279c18d0302 0x245441c87ad169a 0x1504443817f02fa 0x218426384f3123e) (w 0xdd41a38d1882ff 0x247a0d5c34b187a 0x60e0c3818309c6 0x24520bfc4f502fd))) (q (q (w 0x137c57a8187869a 0x60c0d58914898f 0x9420c1c4c7110e 0x60448f81f917f6) (w 0x60c430817f110e 0x22ac0b981868303 0x6060c188610302 0x60e0c0834d1425)) (q (w 0x21840a2c145123d 0x60c443817d030a 0x5fe0bf81811072 0x218448f8e971071) (w 0x22ac0b4816f02d6 0x134c4434181910e 0x2ac61e81188307 0xc3c32e40ab8516)))) (q (q (q (w 0x2494055861906ea 0x356c22d89190942 0x134417c85731cde 0x14340bf892b0b76) (w 0x5ac41c8181002a 0x221c0c1816910c2 0x5b445540ab9156 0x2ae44380ab122a)) (q (w 0x6061c284a10781 0x2bd448a8bd115d9 0xd4a0c1c0ab1cee 0x5e40a24187844e) (w 0x5160c188391156 0x4620d5c1831425 0x11841a9c3bd09d6 0x27740c181ab0156))) (q (q (w 0x117a263c1450802 0x2ac263812506a6 0x10044ee81ab0306 0x28844fa41ab828a) (w 0x5140c180ab0356 0x244429f8e668357 0x20e405581450356 0x5542b741458306)) (q (w 0x22ac0bc891f028a 0x1c040c188390156 0x20e44558179123e 0x31400a41458306) (w 0x5c445540ab8156 0x2ac0a288611072 0x2ac60e891e8157 0x2fa2055c14510c2)))))) (q (q (q (q (q (w 0x36dc484853f0886 0x6ae1ed8de68307 0x25d21a9c65f0469 0x541dd834b06a2) (w 0x117e03d840a8887 0x32cc02089910029 0x131e2a289011472 0x3a269c28f0fad)) (q (w 0xf061e083070616 0xe1a263c34d098d 0x138e14b804d0f26 0xa5c30584010c81) (w 0x36c3a883c089d7 0x1d418080db89c6 0x110c0058b9109d6 0x1fba1e0c4c712ea))) (q (q (w 0x1d41e088b901b6 0x25d45c8844309d6 0x46206dc00b098e 0x321e0c56b006a) (w 0x30fa263c3070616 0x1e9c2638119068e 0xf0624c84a10782 0xe1c271804100ad)) (q (w 0x22e43f783c1009a 0x2e44275829701b6 0xdd202bc9750886 0x5bc3ef43c1898e) (w 0x9469f449994ea 0x126401a84e31106 0x15c18083c100ea 0x2e4414b84eb0886)))) (q (q (q (w 0x4202bc0db12ea 0x15a1e0ca7502f2 0x13544a44443869a 0x1ac67280251ae2) (w 0x36c69080b502a6 0x28e4480804100ae 0x13a4480449982f6 0xa541a78d3489c7)) (q (w 0x104269817b0932 0x126602b8a391202 0xa5471382cb1b71 0x134e02b804109a6) (w 0x1ac088802514e9 0x134c69080b502a6 0x13424c89010082 0x151406d83871472))) (q (q (w 0x13a422180570a86 0x150c2218901070e 0xe1a221c0570a8a 0x15c2a1854509c6) (w 0x355c0a480a08933 0x2d40a9806b08ca 0xd3c6b740a1816e 0x13402084990142)) (q (w 0xe1c06d8a391202 0x15c2a185450886 0x28c202bc057069a 0x6ec24540a1923a) (w 0x6f418040b58c36 0xd3448040db8c26 0x36e06d81498a82 0x1eb20ddc6950155))))) (q (q (q (q (w 0x2a0c0be883d04a2 0x11c429e888b10ca 0x9440fc44438292 0x11c429e8443012e) (w 0x3fc15240978292 0x9461b282a70536 0x71442983391076 0x1a1c42781291096)) (q (w 0x5f400a83bb0d22 0xb9c04b804f02fe 0x944444417d8a56 0x4a4450833905e6) (w 0x1a44343889d1132 0x25c027817f0776 0x5f40a4852b05ce 0xf4407981bd002a))) (q (q (w 0x2e4204bc0db0292 0x136404b40db8352 0xd1c71340f381b6 0x5261a5891d0253) (w 0x1c140d8826b0495 0x5f630d815f06c2 0x524481861b083d 0x5bc4d58937023a)) (q (w 0x2cbc19c804f02fe 0xd2c48e8dc28293 0x30c50e80428353 0xfc29785330bc6) (w 0x22dc0f588bf0616 0x2ccc19382371462 0x11a41a586d3068e 0xb0c38c8339115a)))) (q (q (q (w 0xa9c0d480330c36 0x52423488c1115a 0x13c0bf83690672 0x25c079805712ea) (w 0x1e2c195404381b6 0x30e0288668812f 0x43a06dcb3b05f5 0xe7c023403b8076)) (q (w 0x3406e8db902ae 0x26ba023c0590402 0x185424041498642 0x6a6138845e82ff) (w 0x6f651c808d0d71 0x7160468a250841 0x1ec211bc31d11a9 0x9463128e0f07ca))) (q (q (w 0x55a135c5731201 0x2132032c05b00ca 0x9c641c884b130e 0x23040d1843b1171) (w 0x2e320d1c8bf1062 0x1e9a0b3cac702ce 0x67c2f242a58782 0x12c400a419f8336)) (q (w 0x1ec40d48010863b 0x463d38a9f0f6a 0xc8642781791355 0x25d20f7c1ef1095) (w 0x6442a406580ca 0x20fc4248833109a 0x33a41c340199076 0x2340e283d900b6)))))))) (q (q (q (q (q (q (q (w 0x4c4712405b944a 0x22ac0dc84bb048e 0x21320e2cac7117a 0x2ac0dc81a907da) (w 0x29740e281ef0642 0x6a61618aa305f6 0x3443ff8db108cd 0x46008802d004a)) (q (w 0x8f46e785e91b81 0x97c1c680b90786 0xd341a484c706ea 0x2ba4214868705ae) (w 0xcdc07c81a90712 0x1f840728011000a 0xb5c1618aa30572 0x8c4355869105ce))) (q (q (w 0xb40128b448023 0xa9c0554025854a 0x368c0d784bb064e 0x131c1c4804704fe) (w 0x32340f5820105e2 0x25419b80f9150a 0x440198025000a 0x1aac16b82c30e32)) (q (w 0x2b92008c69105ce 0xa146d180ad03b2 0x2474023402580b2 0x18c10084c7004a) (w 0x140278691150a 0x287a012c0950306 0x92023c4a90996 0x2a1403389df034e)))) (q (q (q (w 0x13c04a80470d22 0x142a012c31d000a 0x295a023c3e30272 0x441a48073098e) (w 0x1dc2a6808d066e 0xbe41a28585084e 0x940198183009e 0xc7434880470d56)) (q (w 0x1660f788bc8023 0xb841538b1f126d 0x29740f780ab0372 0x4c2033c2e705f6) (w 0x22f445588ad0372 0xb9c17d8a5d00ce 0x3e4259801080cf 0x46027800501f6))) (q (q (w 0xbe40338bd115c9 0x11c0c180e5066e 0x3e4012803304a2 0xc7434880110d56) (w 0x12ac027800501f6 0x46027800501f6 0x13c00284ab01f5 0x11e0ef8374804b)) (q (w 0x41c02340678232 0x1ce027800501f2 0x2b9205cc21705f1 0xd24263407380e6) (w 0x3e4039811901a3 0x1ce012804f000a 0x2a8c20a8e0d0495 0x41e19482c30f1a))))) (q (q (q (q (w 0x12bc08385070ea5 0x97c0f083c50712 0x35843a94107809e 0x8cc1b54131924e) (w 0xe340d182711726 0x34446b082f90102 0xb0c55182fb0f7e 0x350a040c8dd0cea)) (q (w 0x16420581b902ce 0x1c5c55180810156 0x7a42d383290586 0x39402781cd020e) (w 0x19d4572834d000a 0xcdc46e80331a22 0x2062b7843508c6 0x2b9404083990b81))) (q (q (w 0x1a2040c56f08c6 0x41e6b083dd0422 0x1c5c55180451a85 0xb0c5638b8d175e) (w 0x16420581b90652 0xe1c08380ab0d22 0x34442b781310102 0x13c019809d0cea)) (q (w 0x23741a4834d01ca 0x4407d891d066e 0x37c0808103004a 0x2b94027800501f2) (w 0x308c039815102aa 0x3e4039810315ca 0x19a008c04f000a 0xd24572814b098e)))) (q (q (q (w 0x1407c80250022 0x5745724011809e 0x13c00280f90022 0x960a684c28023) (w 0x4a2022c0871c4d 0x1661a5837504fe 0xd241ba827f1945 0xc340658e2680cf)) (q (w 0x1ce1b68309061e 0x24dc040c11d083d 0x225471383330eee 0xdd4033827f04f2) (w 0x22e4027891f00e6 0x1ce4d489ab0c2a 0x546f2869113dd 0x269a043c6611746))) (q (q (w 0x26ac12f8d0316e6 0x23fc0438a91135e 0x27e43f083471362 0xc1c49382fb0572) (w 0x26ac30a891f06d2 0x1cc4d7804f1352 0xc02043c04505d2 0x21c18588b9066e)) (q (w 0x340a043c0871ad2 0x2dcc1ba89a704be 0xae43f088ff135e 0x1cc043805909e2) (w 0x1854027891f06d2 0x26c41b889a91356 0x1cc4d7808700b2 0x247c1b489a91356)))))) (q (q (q (q (q (w 0xce410e4059809e 0x1cc6b4804480e7 0x1641438a9106ea 0xd241a280a0808b) (w 0x21e16883a480b3 0x105a04ec69112bd 0x11fc3c681eb18aa 0xde41bb86bf0652)) (q (w 0x28630f85d106fa 0xdec1be86bb1789 0xdec1bc80288197 0xbe44af40298d82) (w 0x219c08d8b6281f3 0x7ac073832d12be 0x39843b185e51162 0x3ee63c83e11b22))) (q (q (w 0x2584014c0291161 0x337c311895d01f6 0x1d5438c87a30632 0x32c3fc87f70e12) (w 0xa844b386bb054e 0x22c207dc09d01f2 0x20fc143894502ee 0x1f2c17b86430512)) (q (w 0x82404e80f90542 0x3ee16980fb125e 0x257431180970821 0x18e44b880270d5e) (w 0xde41bb87cb0aa6 0x9e21482a112ce 0x32142f2811b0359 0x1114014896107c2)))) (q (q (q (w 0x1e8c18c862312ba 0x1fe43fb87090e32 0x24bc35d82a70196 0x3e415080fb004e) (w 0xa604e896705a6 0x18fc15985a706a5 0x258412385ff04be 0x1b0418f896f12e2)) (q (w 0x25e49787070d6a 0x113441f807b1161 0xddc214841112ba 0xbfc45840fb86f2) (w 0x3ec6c8895d0207 0x41e1bc837700ee 0xf842f282a101f1 0x105c126895d03d6))) (q (q (w 0x1f0c3c68379020e 0xdf42cf87c51546 0x23ec31281b906ee 0x41e04e89670052) (w 0x29344b1817b1161 0xce44a28e6d0b62 0x41c4b086b312e2 0x200c507832b012e)) (q (w 0x1d5416d8aa30f76 0xdf4312859f0f8a 0xa447d81b906ee 0x263a094c09d12ce) (w 0x257420884290936 0x1e341bc8b430252 0x1d5416d80970f86 0x1f1455187bb1006))))) (q (q (q (q (w 0x41c4b086b312e2 0x6e42cf8a0f0656 0x23ec312837706fa 0x4a604e89670052) (w 0x2574136846d107d 0x10a419c8411128a 0x7ac123825f0182 0x1acc4b885ff0252)) (q (w 0xb6c04b810712c2 0x1d543c688030656 0x1f0c3dd8a0f1546 0x18940dc859f0f8a) (w 0xde41bb802911f6 0xa604e896706fa 0x11b44a2826d107d 0x25e12f85ff0672))) (q (q (w 0x1acc4b080fb1b21 0x158c03b809712e2 0x2a8c3c6832b049a 0x167c3e287c3141e) (w 0xdf41bb86250372 0x273a04bc09d12ce 0x312c3f9809304c6 0x82404e82d30742)) (q (w 0x41e343895e81f7 0x4c6177812992de 0x3ee07d8287128a 0x25e014809711f6) (w 0x3c32f843f07e5 0x21c35687770012 0x25bc43384dd0d0e 0x18044a282ef05da)))) (q (q (q (w 0x25c413e82870506 0xdf452186430c7a 0x21e01482e906f6 0x25141778bc712dd) (w 0x312c17b82870f96 0x52e104809d05a6 0x21c4af802705f1 0x188c01482d30296)) (q (w 0x25ba013c09d12ce 0x251435782ef0eee 0x10a4060837512e2 0xcac2b1841104be) (w 0x1f0c5078aa30f1a 0x23ec0dc859f0f8a 0x25c4ae8623004e 0x259c1be837906ee))) (q (q (w 0x21e01482e9013a 0xba41778b611289 0x1e341bc8102812f 0x18940dc859f0f86) (w 0x259c1bb837d11f6 0x1abc4b840c1813a 0x2e42081c3970eee 0x25144338e67066e)) (q (w 0x25bc17782f3012e 0x7ac4ae8e6d0206 0x283c19580c1010e 0xddc1be81b90b3e) (w 0x2744b388fb0c4a 0x61444640878052 0x25bc1778945066e 0x1124081883f12c6))))))) (q (q (q (q (q (q (w 0x3044ae8087089a 0x6e42cf8a0f0656 0x23ec312837706fa 0x21e014809d12ce) (w 0x21c01380fb12b9 0x210c4a240278052 0xba4083896f05de 0x392441f40878052)) (q (w 0x104420b842900fe 0x2f6203fc37906ee 0x16e41f08d6719aa 0x17fc1af807f12ba) (w 0x1b044a2897112c2 0x4c406587070d6a 0x283c3c687090656 0x6e42cf87c30f7a))) (q (q (w 0x24bc04388fb0c4a 0xdf41bb8029004e 0x23ea013c09d12ce 0xd9c1ad892f08f2) (w 0x1cc013c02706ca 0x24bc1b280a08053 0x9c4b482870052 0x104410985d28053)) (q (w 0x1efc3c5874b0b32 0xde41bb82fb0656 0x3e2039c61d06fa 0xa41ad8073048a) (w 0x9c4b4809d12ce 0x1ce01389268053 0x9f414182bb001d 0x11bc12b81fb0ec6)))) (q (q (q (w 0x174c0d781b50436 0x1efc3a581eb0b3e 0x1cc17d832b08fe 0xde41bb831b024e) (w 0xb4c000896506fa 0x259c01389690c3a 0x25743558231013a 0x63c41f40018052)) (q (w 0x18f42248963089a 0xbec3df85990b4e 0x1d2c2e985e706ee 0x1afc1be86ab0656) (w 0x9c4b4861d0002 0x25741bc809d12ce 0xa1c4a240298052 0x169c2f3863f0052))) (q (q (w 0x1efc3a585990ba6 0x435f82fb0656 0xdf41bc83770d56 0x259c01389690c3a) (w 0x249c1954001813a 0xd9c0dc859f141e 0x25a430e800111f6 0xddc04e8967004e)) (q (w 0xddc5cf400186fa 0x44b5861b06fa 0x258c26f8866804f 0x5dc0bd8173107e) (w 0x9c04e89668053 0x1abc014897080e7 0x9c34889668053 0xbec3df8072804f))))) (q (q (q (q (w 0x186c1b388b10052 0x2514000896b11f6 0x3b2039c7770053 0xddc62487c50ece) (w 0x44b5836706fa 0x2dcc4b3407f85de 0x1cc47d896f00fe 0xbe2014c029128a)) (q (w 0x1efc01340738d5e 0x25ac30d836705f6 0xce44b880730002 0x9e01488fb12be) (w 0xa606586bb01b5 0x23ec30d836705f2 0x9c497800112d6 0xf846a2402792be))) (q (q (w 0x4a2039c24505ce 0x1cc17d87bf1892 0x185c013837d06ee 0x1ce355800112d6) (w 0xa840398029125d 0x259c30b86ab01f2 0xa2039c00112d6 0x185c49780f906ca)) (q (w 0xa6000896b12ce 0x1dc3158a2905c9 0x167c20b8411035e 0x1efc3c5874b0b32) (w 0xde41bb82fb0656 0x259c30b802706fa 0x1cc4ae800112d6 0x16a415b407f8052)))) (q (q (q (w 0x1a1c2b6896f0852 0x13b429585e717c2 0x91417387af0f96 0xde41bb82f90542) (w 0x25744b3800112d6 0x1a1c4b74027804e 0x27543c487bf1892 0xda403f802712c6)) (q (w 0x259c1be837906ee 0x1cc4ae800112d6 0x604e895f0052 0x257c0008695122d) (w 0x9e19b895a8003 0x215417387571d41 0x26c2014c42b0d5e 0x1abc42a802902f2))) (q (q (w 0x5ec0138d1a8053 0x9e357842b0ab6 0x139c24887571309 0x10ac01480271362) (w 0x1abc46386af05ce 0xe0c1d184b4804f 0x12d2014c1a1072a 0xa455389dd0762)) (q (w 0x23440ec847d0162 0x1aec1408ab304b6 0x2a6c03a86910e0e 0x177c1f08493029a) (w 0x91417380270b0a 0xfa402183148053 0x24c403e883b0052 0x1dc17385df07c2)))))) (q (q (q (q (q (w 0x9c2c28a9b029a 0xa635d88ad048a 0x72c0a080430a11 0xb9c12c825b042a) (w 0x2942039c14d004e 0x22b4039828502da 0x1ce35d814d1112 0x2e5a03fc3e10795)) (q (w 0x96446882150086 0x20ec03982811566 0xa403f893100fa 0x9c17386950d22) (w 0x22b4122814d00ee 0x2f0c15040298d76 0xcc5c283e1002e 0x1aec12282e70dc6))) (q (q (w 0xa6014807380ee 0x23643d38c9d0da1 0x14041e7407f80ee 0xe6c0d084b507d6) (w 0x9141f080270706 0x90a043c2e71556 0x1eec3f0824f064a 0x25f470685a9126a)) (q (w 0x22e204bcb7d12f2 0x16a42bf82b71856 0x22445e88c1118a 0x1dc2f385ff012e) (w 0x28a401982d51a22 0x1d41c4802f0046 0x1f446298d87096a 0xf1c03b86df010e)))) (q (q (q (w 0x181c343869507b6 0x1fc01386910542 0xb9c1f080291556 0x2b2011c6e3048a) (w 0x21e01881c903aa 0x344404380370e29 0xde03b86e30066 0xdc32c833d07d1)) (q (w 0x129c2528d8700ea 0x1b8c555807f0046 0xb9c1f083db00ee 0x1a4415086070d2a) (w 0x8e01382450052 0x8c01bc5370085 0xa82011c2e7004e 0x28a464e8d45038e))) (q (q (w 0xd0c11780868087 0x9c15085df0d2a 0x10c0198b811a22 0xa401182e7179a) (w 0xbc371824500ee 0x2f2a010c6910042 0x2f2a017c4ad0736 0xc401c838708e6)) (q (w 0x1a441508c1f005e 0x2e0468880270042 0xb9c5e680430066 0x91403b80290046) (w 0x8c5e6819f0dc6 0x8612282e70052 0x1b42011cbcd033d 0x1e9c0cc88d91452))))) (q (q (q (q (w 0xdc555402980ee 0x1b8c01183e10052 0x8e013824505ce 0x22b469c8175089d) (w 0x11f406480f100a2 0x9c35d82e711a2 0x15ba011c0210046 0x1fbc4c940298146)) (q (w 0xcc03b802d1756 0x4ec37182450056 0x8401180f505ce 0xb9c12280270052) (w 0xa427f84da8053 0xa619782e7048a 0xb9c01484b10a0d 0x9c17380370042))) (q (q (w 0x22b40a683f08053 0xa407a8d390d76 0x136a010c0210046 0x841f380730416) (w 0x178a011c24505ce 0x8c10683c90da6 0x914173802107ce 0x3140c44021804e)) (q (w 0x33e2011c9010d36 0xcc4432402988ea 0x1984404402b8312 0x25644a5895b12a6) (w 0x17f416b402d85b2 0x4844cd85250c52 0xbe33086ab05b2 0x1aac0178371144d)))) (q (q (q (w 0x5240bf89c4805f 0x1aac2ad82d9005e 0xbc0bd88c6805f 0x2f82016c6ab005a) (w 0xc62b7802f97f6 0x5c44d880c510a9 0xde463898502ea 0x230201cca2506fd)) (q (w 0x39dc4d5404382f2 0x255446086f302f6 0x272c0f1811280a3 0x213a039c0d709a2) (w 0x5bc0b589ab09ce 0x1d644e88c10ed6 0x1aac20d8627018d 0x146028816280ff))) (q (q (w 0x79a043c41f05f1 0x92a044cb571c86 0x1aac12440978d56 0x28635582dc813b) (w 0xb82051c6ab05bd 0x1aac5d140b18d56 0x31e35582b88183 0xb0a064c6ab1069)) (q (w 0x1aac17d40cb8d56 0x3b6355831881b7 0x1c3207cc6ab0651 0x43ba40fb8002) (w 0x41e000872c8207 0xca001c0010005 0x40d940338d56 0x49e35583ec8243))))))))) (q (q (q (q (q (q (q (q (w 0x2392094c6ab1811 0x41b041318d56 0x5260008a488283 0x14920a5c0010329) (w 0x1aac13341518d56 0x58e355829a82ab 0x10ca0b3c6ab08b9 0x1aac23d41738d56)) (q (w 0x29e00080a682ff 0x19e20c2c6ab0b85 0x1aac25141898d56 0x6563558670831f) (w 0x67202ac6ab00a9 0x1aac0e941998d56 0x5963558164833b 0x13820cfc6ab06e1))) (q (q (w 0x1aac01241a38d56 0x69e3558b58804b 0x600086ab02f9 0x4200cc6ab0031) (w 0x2e424140118016 0x5f602783b88173 0xab200dc61f0035 0x107c48a41a9809e)) (q (w 0x18c54241ad925a 0x141f18bc3017e 0x2541f18cd1012a 0x644184095802a) (w 0x28345c44019909e 0x5e446088bf158e 0x6d61f18cd08367 0x1e042968529086d)))) (q (q (q (w 0x36540bc82aa838b 0x3441ba41c993a2 0x32c551838d04be 0x1a4415080171c1e) (w 0x12e45c8817d029a 0xcc0058005037a 0x17c0468077012a 0xf8c00a829d036a)) (q (w 0x11cc5564017817e 0x5c0e285050ae2 0x6d404683e3002a 0xf8c26d8dd6802f) (w 0x18e00b805d00c6 0xf8c6c182251721 0x23600b805d0272 0x3ec2d5838f024d))) (q (q (w 0x24e446784c10372 0x3467108105127a 0x22b455f81050569 0x2c207dc8ab117e) (w 0x2140dc80d10552 0x2d424589391276 0x36c3df80cb0eaa 0x2042ce0f1c42)) (q (w 0x26cc49d82650246 0x57c068838d11ce 0x1efc04280e901d6 0x32c06d8aa30e32) (w 0x2ac03a82b51c42 0x18c707808d01f6 0xcc05f804b081e 0x4fc09c811b012a))))) (q (q (q (q (w 0x5c02e87f1002e 0x13445ed400187c6 0x5ec417895a802f 0x5e442a817510fa) (w 0x12e46389b116a6 0x12c01b801710f9 0x12e4178b52802f 0x220c34886e50969)) (q (w 0x15bc1c38e6f092a 0x5c4fe804b0f5a 0x5ec73a89b08097 0x231c025895b0d4e) (w 0x5c01b887d13fa 0x272c10b84b48097 0x242429d83bd0762 0x26c42b78e670a5a))) (q (q (w 0x21540b581791146 0xdc43e89fd0096 0x5e46382f9002e 0xeda025c2e7018d) (w 0x1464aa88c100a2 0x2a4432181e5062d 0x320a02ec28706ea 0x199c2868711042a)) (q (w 0xba4462877b0e3e 0x1a140fe834d14a6 0x2adc57e82a716c2 0x355c04981eb07fe) (w 0xa142ad825b04ae 0x2bf40e08da680c7 0x704024818a810b 0x21404980fd038e)))) (q (q (q (w 0x1c0c02e4049850a 0x185c460844d1522 0x214024876f1afa 0x13c14280ab00c6) (w 0x2ec25c8b231852 0x63407e855b1202 0x1d1c518404982ea 0xa5c23683230c06)) (q (w 0x22fc45988c10ede 0x127c07e89010972 0xcc312861b0c4e 0x1262ad81750092) (w 0xd241a2815d0199 0x213a02ec55b0972 0x24743b840438086 0x12e40bc83450692))) (q (q (w 0x10c30d80330ab6 0x186c019805900ba 0x156c25c805d0086 0x1661a48e4c8087) (w 0x33c4193823f0065 0x18e3aa871906c6 0x156c51c804316fd 0x2160478a028087)) (q (w 0x23618884dd0231 0x2cc246806b19c9 0x28e40428a3f0446 0x156c51c804d0ab6) (w 0x252c096892c810b 0x2d62898188812b 0x2ee13d82791471 0x2fe07a803504a5)))))) (q (q (q (q (q (w 0x294a042c2890109 0x5d4024836d0182 0x13c05582f30fde 0x5d440281bf05f2) (w 0xc6c01240498d0e 0x12e471683b4819b 0x122a068c55b0092 0xd2406840e981ca)) (q (w 0x144c4b940d18fde 0x218c43e812d054e 0x21ec17c8337069a 0x2ac3f7885901a2) (w 0x1240a3886d009e 0x7c443740498ab6 0x3ae34889a681a3 0xbe0fc8b4d005d))) (q (q (w 0x26207dc0cd05f1 0xf5413a829314fe 0x235c75484cd099e 0x6a204cc449149a) (w 0x41606282850d0e 0x35043b5819905f1 0x241467081e503ae 0x414054833502d2)) (q (w 0xa1402480d1006e 0xbc06287d30596 0x4b46da8844805f 0x7ac03b8a670236) (w 0x274441d825704b6 0xdd40eb8337069a 0x5c4073805904fe 0x124068804f0156)))) (q (q (q (w 0x9202cc02f0c26 0x235a054c0c101fe 0xbe207fcab705ea 0x7c17480ff0152) (w 0x22b413f8d4f06ea 0x16419b8a531b4e 0xdb401786130306 0x124068804f0156)) (q (w 0x269c04984c8803f 0xbe30c861712ee 0x15ec1d787490b6d 0x8d410c802f0b26) (w 0x2a5438488030ca6 0x941538cdf0e9a 0x26c417c80270cc2 0x33844d7834d05e6))) (q (q (w 0x24dc2e880d1039e 0xbe0228285066e 0x13c3d28b2d16c1 0x33430b80ea808b) (w 0xba403340599356 0xbc02282f900b2 0x22e40738337126e 0x2ac00f84b91646)) (q (w 0x7e02480d1009e 0x3ec017c62501d5 0x11419b8936808b 0x22e4073837505d2) (w 0x124068804f0156 0x116062801f0066 0xa4414580c51945 0xbe2022c049008a))))) (q (q (q (q (w 0x28c3aa80cb0ab2 0x1a4444c81b90b52 0x2ac0b480e71142 0x11402480d1009e) (w 0x16600f80330c36 0x13345f0810b17f5 0x15bc3d6810c80cf 0x2c8c02c806780ce)) (q (w 0x1a1c45082f3008a 0x19c0b4804f0156 0x12406880451646 0x2fa4204812a80b3) (w 0x1643b5829708b6 0xc60228b230062 0xcdc0c281291c61 0x1a1c5518b2b18ba))) (q (q (w 0x296427780370196 0x14b4150802717d2 0x14fc6f086910a82 0x13c28682f91212) (w 0x12406881831a22 0xcc01884b90c26 0x1fa44624045803e 0x14c001877880b3)) (q (w 0x58c2d981b70722 0x28c05e84150826 0x20cc420884f0142 0x5cc0b880e70916) (w 0x1d5407c878d05e6 0x2e0a001c6750196 0x344400188c102c6 0x20c748400385e6)))) (q (q (q (w 0xd3401b80270d66 0x10a41fd80590006 0x235c25b84cf17c2 0x60c022856f0ae2) (w 0xcc01886130972 0x2ac02480d1003e 0x6543d84003809e 0x44051809b0336)) (q (w 0x1d5425a80e501ea 0x1e44065849705d2 0xef401381611396 0x242417c86910762) (w 0x15042b98183024a 0x7e268856f0a5a 0xc645181991139 0x98416b80c70c1d))) (q (q (w 0xdc102865a806f 0x42c2868cd31656 0x15cc2b780f30a96 0x2154070883b0542) (w 0x5ac4278853108a 0x42c34386910062 0x13442b780f30a96 0x13c0558003003e)) (q (w 0x215430c8128806f 0x1160b5884110a6 0x2adc4628129118d 0x1d43438031008a) (w 0x3cc2868037038a 0xc00f84d10ade 0x26ea01bc04f0156 0x8ea002c005098e))))))) (q (q (q (q (q (q (w 0x452022c3a317ba 0x14022856b01ea 0x334c34885cf1192 0x1a1c6d5810b17b6) (w 0x115425084950132 0x13c055801f006e 0xc268856f0ae6 0x7c17c80f3004e)) (q (w 0x13442b7804f0156 0x4a456c40058006 0x1e8c20c80cb0e32 0x2d6a00fc16101f2) (w 0xcc3e98285057a 0x7e737804f003e 0x317400f83350cb5 0x1a1c2c28bd11656))) (q (q (w 0x14345ed84e70d22 0x15cc22d8e6f0ade 0x3cc26882f9004e 0x134400282f90ade) (w 0xc0028e770006 0x7e0a0848a800b 0x23ca01bcbd10005 0x2002022c3450692)) (q (w 0xa5c5608229031e 0x56406640498caa 0xcc0dc86250482 0x1241ba8d2f05d2) (w 0x53469983f9054e 0x2ac19b834d008a 0x38bc5188349009e 0xd142c2834917a2)))) (q (q (q (w 0xc34882f90d0e 0x241456b8a30808b 0x26a404982028093 0x186430a803312ee) (w 0x18c40e40538c36 0xbe40d182a7199e 0x2d4c6ca8aa10a42 0x124462834b066a)) (q (w 0xba4185830f06e6 0x22e4001804f0156 0x166022887f000a 0x34241aa40638faa) (w 0x18c02280051bde 0xdc024405980b2 0x26a201bc005008a 0x6bc05840499572))) (q (q (w 0xcc0ac875504ae 0x187c1d683fd0196 0x5bc550888f054e 0x202031c04f0156) (w 0x18c44a893712f6 0x12602780ab0092 0x47420f86910e4d 0x50a031c895126e)) (q (w 0x15f459440678c46 0x107c07c815b0f1a 0x5bc550888f00ce 0x124320842900c6) (w 0x13c055805908da 0x8b411083350516 0x9c022800516a6 0xc2024c0370696))))) (q (q (q (q (w 0x114001816f09ca 0xdc1a5828b00b2 0x14c20f40638092 0x22544d58937023a) (w 0xdc19a804900c6 0x114002804f0156 0x2d8201bc2f900b2 0x1260018037060e)) (q (w 0xda029ce691181 0x14c4d540599522 0x1a1c0ce82f880a7 0x14c01b834716a6) (w 0x1140b780050092 0x24dc08e808680c7 0x13c0558063112a 0x11402480530c36))) (q (q (w 0x1641428033000a 0x23140d182f880c7 0x1445c86870c36 0x19c6848b5280cf) (w 0xa14019806310fe 0xc01b830700b2 0x14022804900a6 0x7a01bc0370666)) (q (w 0x6c40db87050292 0x27404b81f303da 0x268200fc0cb1546 0x22022c005006e) (w 0xee07a856b0076 0xc07880110549 0x4600280371722 0xd2418585271b4d)))) (q (q (q (w 0x10c01740499722 0x7f41858046805f 0xc00280371722 0x2b9426380468087) (w 0xd2401d8043054a 0x11400280371722 0x12408740438006 0xd2401d80110086)) (q (w 0x1401b8b910006 0x3d401e403b808a 0x174713403d89aa 0x10e1498b91051a) (w 0x11e004800d0549 0xec06b8043179e 0x1401b8b910006 0xdc5c88349008a))) (q (q (w 0x5e44634043800a 0x42029c9b110aa 0x33ba008c00301ea 0x77c572405987ba) (w 0xec06b82a506ea 0x45c00280371722 0x11a008c0030022 0x446d480478692)) (q (w 0xc01d80d7008a 0x4600280371722 0xa7c02ec66f0589 0x186c00f80db05d6) (w 0x269445c89ab126e 0x35c023406391c2 0xdc5c880450076 0x18a023c003000a)))))) (q (q (q (q (q (w 0x6cc00c406380f6 0x22e403188468033 0xf5c253842680c7 0x172033c0771a22) (w 0x20ec00f814b05d6 0x64c04b80db1062 0x1760658aa3013a 0x102c02e81791705)) (q (w 0x101c031801900ce 0xbc06387e11006 0x72425b83a904be 0x2ac4fe83750d86) (w 0x3543438011009e 0xdc5c883370076 0x11c48e8033000a 0x122008c0430006))) (q (q (w 0x440028037008a 0x275c06540038006 0x464d48bdf126e 0xc029834d1721) (w 0x10e2001c005006e 0x2fc08b83c50d0e 0xd426a86950736 0x25d451c80f515de)) (q (w 0x1670180031202 0x343c1c640198ae2 0x7ac34886950b0a 0x5340658aa3013a) (w 0x97c03b82b50276 0x23c0198627016e 0x1c405780911a2a 0x240401a897513fa)))) (q (q (q (w 0xbe00c80031472 0x2ddc2ab819f002d 0x3d44ba81ab0686 0x279201bc0031202) (w 0x33bc00883c7013e 0x61c07c8bf70f1a 0x2414a8037029a 0xbc58b80dd044e)) (q (w 0x97c0198d150c4e 0x2dc03b808f0122 0x27f447c8071015e 0x1415a84d709aa) (w 0x240451c803512ea 0x286a002c0030032 0x1bc1c380090736 0x1a54189400980e2))) (q (q (w 0x4605b868703ba 0x44408b80df0012 0x3d401a8005017e 0x6448089751472) (w 0x4408b40058006 0x3d40018035017e 0x442b98a388023 0x46001826b0006)) (q (w 0xf200cc00304d5 0xbe2ba890902a6 0x45c08880df0011 0xbc51c8035017e) (w 0xc008801901ea 0x242b989748013 0xb9c20540098006 0x1a5417c8b7b0156))))) (q (q (q (q (w 0x23c12f80330d22 0x1c405780b700ee 0x27f44ba8a39006a 0x24002800309a2) (w 0x26062802a800b 0x6648080118d36 0x7da002c003000a 0xac51c843d09a2)) (q (w 0xbe00283bd0006 0xde48080c50d35 0xbe001802f006a 0x70a01ac0030021) (w 0x15bc29689090172 0x3d4088800701be 0xee017803509a2 0x44401d80e30add))) (q (q (w 0xd407a84d104a6 0x5fa003c02f000e 0x6e402a826f0042 0x77455980330026) (w 0x2ac47c83130b52 0x10a434a82f90d0e 0x1a445bd8117017e 0x3d408880df009a)) (q (w 0x28e44ba8901005e 0x1440028003000e 0x3d408880df009a 0x28e44ba8901005e) (w 0x860028003000e 0x5c0168bad0681 0x140c5bd814d0bbe 0x1a4417c85850daa)))) (q (q (q (w 0x277425b80f512ea 0x100c50e84d711f2 0x132c026805113fa 0x1c51c89010042) (w 0x2532016c003000a 0x59c0b1816506de 0x1294016402f8b52 0x74417c402d8042)) (q (w 0x132c26b802d05a2 0xc00389010042 0xd63488b7a805b 0x5c37486b3005e) (w 0x10a40168de70686 0x277425b80f512ea 0x345450e84d711f2 0x132c0268051144a))) (q (q (w 0x1c51c89010042 0x155a002c003000a 0x1e4ba8d61033e 0x8623e81350a09) (w 0x140108d5f0d71 0xca010c00312ea 0x644160836f003e 0x5640f58277004a)) (q (w 0xff41ac881302b6 0xf1200fc2a7090e 0x26ac2de8399009a 0x253400f86190e4e) (w 0x25d447089a51172 0x28e448080410cf6 0xca00fc0031a2a 0x186431389e5010a)))))))) (q (q (q (q (q (w 0xbe2058034805b 0x2dc019807704be 0x1ac0268085015e 0x1044ba80050d72) (w 0xee0018a391202 0x4a017c003005d 0x1e0c034401384de 0x4c01780771a4e)) (q (w 0xc51c897500d6 0x6440f583268027 0xec4f280130066 0x7c01680cb0e32) (w 0x1435c867b054e 0xc68a8a3912ea 0x27f4298850d0376 0xbe44808aef0a6a))) (q (q (w 0x1ae409c80210002 0x60018975000a 0x35c57789fd1ae1 0x14d4000801381e2) (w 0x28e44ba89010042 0x30c00b40018006 0x2404078847d026a 0x17ca00bc00312ea)) (q (w 0x5c35c813919fe 0xc4ba80050002 0x77425881168003 0xe1c0068041015a) (w 0x37406f835113fa 0x19403083dd127e 0x17cc35c853700d6 0x25d44808005002e)))) (q (q (q (w 0x5e00080031472 0x13412f813100a1 0x10405780ad0852 0xf743ca8557070e) (w 0x240403583e700c2 0x7e0018a3912ea 0x28ca009c5350025 0x11f406980130592)) (q (w 0x1400f86b901ae 0xc51c89751202 0x4d435c40138d86 0x400b80130272) (w 0x6002800312ea 0x2400084d105f9 0x10f2004c0010006 0x24001869b09ce))) (q (q (w 0xfc5a440018002 0x107a004c1130222 0x2e74444401397d6 0x2adc30c8356802f) (w 0xedc05580170026 0x31415a80790d2a 0x4e22d80010006 0x3c44e580731b49)) (q (w 0x1e9a00fc4d1000a 0x4b40434021846e 0x416681771076 0x10f409286f30c32) (w 0xc00989330056 0x231c05388c4805b 0x14342a08687074e 0x22b45ed856f08c2))))) (q (q (q (q (w 0x134401688bb114a 0x10f409286f30c32 0xc00989330056 0xec407484b4805b) (w 0x2f6c2b784610172 0x25441e807d1b3e 0x1344000802d115e 0x7c09286f30c32)) (q (w 0x4c499802b087a 0x85a009c1bb0006 0xe14200840508a6 0xbe61689ca805b) (w 0xee1d8800505c5 0xb601680cf042d 0x55201ec61916ed 0xbe405581a105de))) (q (q (w 0x23e425b86950d22 0x28e402689dd09ae 0x24044fe84030996 0x13401e80130006) (w 0x24042658d151472 0xd201ec0030026 0xc0098d150c46 0xcc045898c806b)) (q (w 0x23e451d81af0372 0x1d54348868716f6 0x2ac17c82a70196 0x10e0018a390d2a) (w 0xbbc25a80e50049 0x1a1c22c88f9042e 0x2ac4ba800105f2 0x1ae401a80430d2a)))) (q (q (q (w 0x19ec01d803d000a 0xe1a012c0130006 0x10417c8475005a 0x9407889cb096a) (w 0x2404000803b007a 0xc0098a3912ea 0x9634a81ac8027 0x22bc00080950e3a)) (q (w 0x4c17c86910006 0x268c01282f88027 0x113400088af012a 0xc0098a390d22) (w 0x316418e8008804b 0x29c32f85f31966 0x200c2b084bf1bca 0x232c2d480c702e6))) (w 0x37c51c88f908a2 0x229445d89751202 0x2dec4f2861702f6 0x2600186910d0e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,120410953171066),(1,1761473),(2,1761415),(3,4543804511031032541979467488059505),(4,39881383668153778754591503469723000891),(6,98967590600843),(7,98967590600851),(8,123709488103576),(9,968388832675709050),(10,214),(11,102265050898490),(12,14429978776),(13,309521886302076390910112448591),(14,8892344059007815778335),(15,68010010394613230236491920),(16,864771402468769926),(17,118210386133057),(18,8265109733853212131392),(19,16912441459),(20,64987621918987124745617555),(21,12886147216),(23,76472528052425379642761361),(24,9298276037809067155484),(25,1425454),(27,118210386133137),(28,1058462474557333643),(37,227063781810286),(40,16107700336),(42,5030631862445970881615273356959791),(43,139104395985117),(44,8080597252170094690443),(45,7822351841237635571851),(54,936862535705043083),(63,8855279426377773604943),(68,123708950945945),(70,9187397375950341701768),(82,549499631638495258),(85,1490998),(90,37783396492997436956745819),(93,123157182013613),(96,4612231017211601027128),(98,123709487816849),(99,27716960366),(100,4612235524110166114412),(101,28992028782),(105,64987511238522682488291475),(109,28186722414),(118,27918286958),(119,1013431425615945758),(124,28723593326),(129,1837523629186318408),(131,1769969634775760968),(132,7674777866107433869448),(144,299613227610234533879222730786),(146,132506251927705),(148,563016481593213020),(151,36876480744811541320515610),(152,563012083009585200),(158,7084252366119948566559),(162,12215066678),(166,102265118482547),(168,563013732478492763),(176,131956832059503),(177,4501550551669362327608),(185,4501550550020161994808),(192,995412627986522262),(203,1630431714076123171),(205,94018043199622),(207,563016481593237611),(208,9335169523761758765171),(210,99515601338502),(211,91277958146518317667762190),(222,8265073695707660148870),(237,128104850071694),(255,1013428126544494616),(263,819754100241612915),(266,130305752514731),(271,98967926169768),(277,1693419988130267224),(282,1693419988130267192),(284,123708548259985),(289,13577312605488510992464),(308,1711436586065756268),(313,123616834470152191827386402),(332,13577312605488242360368),(336,15436898419),(344,76473450479738995181469900),(346,114),(359,37783433350446340049707034),(380,1761394),(385,8892253978219175354504),(386,7969817691493336531089),(416,4501550553319300980824),(430,72845750544066088493457553),(447,1058460275534078091),(462,7627097171416228316221363402178625),(473,9335169526510537777267),(479,6899902034917157068915),(487,6899902032168378056819),(489,1058459725644046478),(506,7464521003396424265348751385165871),(507,1058460275534569670),(510,549499631638560794),(517,4501469454986541129742),(526,123709890977992),(536,8707921672962785788105),(542,12886179984),(571,4501469454986473979918),(578,109412029908202684592807978),(590,810745251450986635),(606,91277847448039477437923375),(621,129207046324394),(623,139103321661585),(635,12765696388745191309338),(676,108203325463027739284398121),(683,128657894408298),(748,1053947876390813727),(761,138553499058300),(829,123158188736570),(860,1008911879446282374),(884,123159933616218),(892,101716571005067),(894,228711304478830),(900,3416435),(903,15089887040847405711394),(916,9150593972441799458873),(938,3547447),(950,91282754745906969293742122),(977,3514715),(981,1062978718434410635),(985,8265132242505567469707),(991,3449191),(992,3416427),(1006,1053962173398212751),(1013,13577312604388730871887),(1043,7626800101776549316084055187292256),(1089,995412625906122888),(1135,7932928700348475007112),(1148,136354475802744),(1152,15033958552),(1157,1058459725644292241),(1159,113811668475958),(1177,113262583742542),(1178,13208413754460270542886),(1210,15033958556),(1224,7933018772341022417032),(1261,1612349146718330915),(1270,9150621011627119288416),(1275,932357836364963985),(1278,119311441690777),(1285,936828446481719311),(1298,116562259992721),(1302,3023151),(1308,15033958544),(1320,864793391291850816),(1361,3547439),(1364,3416445),(1384,123709488234649),(1395,14832279698),(1432,309521584070648513799190675530),(1434,1085463728873414798),(1443,792727552393306248),(1451,123709555335325),(1466,1053944579265749130),(1467,131956429291632),(1469,126458871152742),(1515,8265006132916888109192),(1516,9150670557827942711496),(1522,1085491219751206977),(1572,13208413754460270772294),(1575,67707852753721205614714937),(1582,8707921672962785788108),(1597,547222695745580433061920735368),(1622,7969822188495894134931),(1625,139103053611165),(1656,11437499272096421175334),(1658,114363102224523),(1665,13577348635934797389872),(1671,129207784546474),(1674,123159128309838),(1709,123709286916241),(1720,7969898747490334834833),(1763,8707921672960638042284),(1778,13872496542763753201720),(1821,968367938397724810),(1847,123709555335313),(1867,123709823328401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2242575 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x6bc26283ab1269 0x7ac13982550f32 0xff40528173057e 0xe74049825f06de) (w 0x1544f680330532 0x200c3df868711f2 0x185c06380db0fc2 0x269445c89ab025a)) (q (w 0x2dec012800911c2 0x28944fe84890d22 0x3f4220844d088e 0x240451c867b0dd2) (w 0x4c21480010006 0xac044843c8013 0xc00980090896 0xac5688a388013))) (q (q (w 0x242b940138006 0xae34a8728804b 0x24c32181db0b9d 0x189402880330512) (w 0x85459a402d8c2e 0x4ba01ac09317b2 0x243c16380d30236 0xbe4089869508ea)) (q (w 0x1ae448580dd070e 0x33d471d8b75043e 0x96c12e828103d6 0xc33d8975000a) (w 0x6bc00480130126 0xe2401a8051126a 0x1efc0498423084a 0x24009802d01b6)))) (q (q (q (w 0xc0128b7b11f2 0x6e467882f8806b 0x44c17486950156 0x6f401dc0f101ae) (w 0x32c3aa8975000a 0xc5bd8013005a 0xec019403d8066 0x12f434a81448077)) (q (w 0xdfc059855704be 0xf401d86b900d6 0x2a8c3aa80350066 0x4c002802d0196) (w 0x2dec33d89750012 0x1ae2016c003004a 0xe0402081091322 0xc0128975005a))) (q (q (w 0x960048013000a 0x167c0f585771a1d 0xfdc03b838908ee 0x189406d87bf07a6) (w 0x282c0d3402d8372 0x6e40168557097a 0x32c55186950156 0x2dec33d80330c4a)) (q (w 0x1354265838700e2 0xc4ba80090026 0x142016c02509a2 0xd3c17c85f31662) (w 0xfc14480bb001e 0x2bc0598557078e 0xb4049890b13ee 0x12dc002806d0d72))))) (q (q (q (q (w 0xe1c03888f916f6 0x2400984d50996 0xc01284d112ea 0x240018013006e) (w 0x6600180188027 0x9600c800915a1 0x32b2016c6610191 0x17841ef86b91c76)) (q (w 0xb42f385df18ba 0x640028de505d2 0x12c40189750542 0x34545bd86230002) (w 0x9447c86610026 0x10c45ec402d8006 0xde3308268806b 0x24016803500a1))) (q (q (w 0x17cc01b85e70542 0x2dec311804b1026 0x447c80131a2a 0x8d2016c003004a) (w 0xa8c09081510056 0x17c400d865308d6 0x155c0cb85790bde 0x188c37e87090f82)) (q (w 0x6e00188f90cc2 0x1914144828f1b8d 0x8ac1a085a700a2 0xa84004802d096e) (w 0x6c2f386611472 0x17cc47c8813006e 0x2dec311804b1006 0x437480131a2a)))) (q (q (q (w 0x6e01280030cf6 0x1994331870f0205 0x2ac15385490ca6 0x17b4624838b0d2a) (w 0x16a44ed85790bd6 0x163431180db0f7e 0xf7c01786b88057 0x25d400285df18ba)) (q (w 0x174a016c0031472 0x188c2bc83cd0056 0x131408387968057 0x10bc0b18235091e) (w 0x26944a6836f085a 0x179c3f58d030486 0x16a40158557005a 0x23e437482a101fa))) (q (q (w 0x1f0402588030fc2 0x2dec31186fd0e12 0xc33d801b1a2a 0x40098019004a) (w 0xae012800316ee 0x179c0d0838317b1 0x155c2bc83cd0ba6 0xa8402b83b30562)) (q (w 0x188c37e87c10dd2 0x2ca016cd1516f6 0xd3c3ee83ef093a 0x7d42f38033081a) (w 0x15e41e684850ba6 0x188c374867b0aae 0x25d451c80711a2a 0xbc30281a0805f)))))) (q (q (q (q (q (w 0x132c26a89fd1966 0x1f0400d802d0056 0x34545bd86230dfa 0x4001802512ea) (w 0x600c80130012 0x127403b840b0065 0x40405b80af04be 0xad2004c06b01ba)) (q (w 0x45a000c6870002 0x4e01f80b703ba 0x2942000c6910001 0xad40a686bb002e) (w 0xcfc000c0030002 0xc0a00bc00312ea 0x313c4a64019852a 0x1fc25b80b50182))) (q (q (w 0x1eac68a86e90bce 0x67c2ab803900b2 0x1a54107801916ee 0x135426b89fd11f2) (w 0x4dc00582f90996 0x240400b800d007e 0x41a185f31472 0x3b200dc00312ea)) (q (w 0x179c03f82691552 0x155c01c87ab1a2a 0x4dc51c8661033e 0x23e2012c38512ea) (w 0x83c012802b8d0e 0x645bb800b05f2 0x5c0068901007e 0x400189751472)))) (q (q (q (w 0x9607b83048033 0xbe401380190be5 0x28e400b800d004a 0x345200cc0031202) (w 0xcc5eb8627037a 0x23e437c81dd0252 0x1ecc04681190a1a 0x28e4480803f0016)) (q (w 0xbe1c9805a805b 0xe64009800916f5 0xe1c05580270762 0x17cc012802d01be) (w 0xd0c00d8019000a 0x28e417c8017001a 0x448089750676 0x144c41340098006))) (q (q (w 0x1c09486e90d22 0x2ddc17c86990cc2 0x31c401802b0006 0x3454004835d00fe) (w 0x37c5738387005e 0x941078019005a 0xd0c2f980270036 0x2c17c8a39000a)) (q (w 0x25d409b833b001a 0x5c00080031202 0xd0c09885f2800f 0x97c14a842916ee) (w 0x17c5a38557015e 0x3401f8007041a 0x25d448080010676 0x1e00b80031472))))) (q (q (q (q (w 0xfc46f81dd18f5 0x35c19d8157001e 0x1c35c813301e2 0x25d44808001000a) (w 0x1e00b80031472 0xe1c00782af0051 0x3c406b8d71007e 0x1ae44fe89910266)) (q (w 0x5c003806b00e2 0xc48089751472 0x44a003c001000a 0x69407880d90596) (w 0x2600384d1000a 0x66c1e7814f0279 0x3c40c08d5a801b 0x15cc18980ef001a))) (q (q (w 0xbe434382390ade 0x400280030d2a 0x26004800709a2 0x3407888831ab5) (w 0x8e42b7857301de 0x4002800305f2 0x13440048025007e 0x7c2b94009800e)) (q (w 0x1344004843d0042 0x4400380050006 0x42002c0070006 0x26001800701fa) (w 0x7fa006c0c5000d 0xc003800915a2 0xf1c10684da801f 0x1e8c16784f70bb2)))) (q (q (q (w 0x18644a580f9023e 0x115c4a38051083a 0x1434007844b08b6 0x9c445895b0002) (w 0xad4457800509be 0x1c00481ff001a 0x240ff8e970006 0xfd2006c0070006)) (q (w 0xcc4a9876d145a 0x3e0f58207041a 0x3c17c8695079d 0x22bc00e800b1266) (w 0x10f41a1895b026e 0x40028007001a 0x3421e8b570006 0xc00481ff09a2))) (q (q (w 0x39bc21e4009800e 0xc011808909a2 0x10f2006c009000e 0xc011834309be) (w 0x3e00480070002 0x3bc0b686870061 0xbe421e8be50472 0x2401184d10ade)) (q (w 0x4600780070006 0x2a8c0f5876d0065 0x58406583cf077e 0x49406286910d2a) (w 0xbe40138011026e 0x1c00080030046 0x3400480050016 0x15001e))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h16 h43 h79 h94 h95 h97 h111 h114 h123 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3854,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1052,(R u98 Z1942 98),Z2782⟩,⟨⟨Z314,Z3941,Z314,Z314⟩,Z1214,(R Z2111 u97 97),(R Z3017 u114 114)⟩,⟨⟨Z593,Z4024,Z593,Z593⟩,Z1426,Z2320,Z3317⟩,⟨⟨(R u16 Z790 16),Z4112,(R u16 Z790 16),(R u16 Z790 16)⟩,(R u98 Z1735 98),Z2525,Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u94 (R u82 Z1107 82) 94),(R Z2006 u111 111),(R u63 Z2821 63)⟩,⟨⟨(R Z352 u79 79),Z3959,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1239,(R u98 Z2161 98),(R Z3092 u59 59)⟩,⟨⟨Z624,Z4044,Z624,Z624⟩,Z1466,Z2345,Z3403⟩,⟨⟨(R u18 Z890 18),Z4131,(R u18 Z890 18),(R u18 Z890 18)⟩,Z1791,Z2624,Z3738⟩⟩,⟨⟨⟨Z185,Z3906,Z185,Z185⟩,Z1145,Z2041,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z429,(R Z3977 u79 79),Z429,Z429⟩,(R u18 Z1303 18),Z2242,(R u63 Z3140 63)⟩,⟨⟨(R Z665 u79 79),Z4063,(R Z665 u79 79),(R Z665 u79 79)⟩,(R u94 Z1535 94),Z2371,Z3540⟩,⟨⟨Z950,Z4158,Z950,Z950⟩,(R u98 Z1840 98),Z2683,Z3789⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3923,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1184,Z2060,Z2966⟩,⟨⟨(R Z506 u66 66),Z3999,(R Z506 u66 66),(R Z506 u66 66)⟩,(R Z1367 u59 59),Z2267,(R u63 Z3239 63)⟩,⟨⟨Z735,Z4083,Z735,Z735⟩,(R u63 Z1566 63),(R u16 Z2448 16),Z3596⟩,⟨(R u82 Z1009 82),Z1892,(R (R Z2748 u119 119) u125 125),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1064,(R u98 Z1949 98),Z2789⟩,⟨⟨Z320,Z3945,Z320,Z320⟩,Z1218,Z2117,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z601,Z4029,Z601,Z601⟩,Z1433,(R (R Z2326 u111 111) u125 125),Z3324⟩,⟨⟨(R u16 Z794 16),(R Z4116 u43 43),(R u16 Z794 16),(R u16 Z794 16)⟩,Z1746,(R u34 (R u18 Z2551 18) 34),Z3683⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1115 82),Z2011,Z2859⟩,⟨⟨Z386,(R Z3963 u79 79),Z386,Z386⟩,Z1251,Z2205,(R u123 Z3105 123)⟩,⟨⟨Z632,Z4048,Z632,Z632⟩,(R Z1470 u30 30),Z2357,Z3465⟩,⟨⟨(R u82 Z907 82),Z4136,(R u82 Z907 82),(R u82 Z907 82)⟩,(R u34 Z1800 34),Z2652,Z3758⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3910,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1153,Z2045,Z2917⟩,⟨⟨(R u65 Z443 65),Z3981,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u94 (R u82 Z1319 82) 94),Z2252,(R Z3199 u30 30)⟩,⟨⟨Z671,(R Z4068 u43 43),Z671,Z671⟩,(R u94 Z1540 94),Z2377,Z3566⟩,⟨⟨Z965,Z4162,Z965,Z965⟩,Z1855,Z2693,Z3794⟩⟩,⟨⟨⟨Z244,Z3928,Z244,Z244⟩,Z1188,Z2064,Z2972⟩,⟨⟨Z524,Z4008,Z524,Z524⟩,Z1394,Z2276,(R u63 Z3246 63)⟩,⟨⟨(R u16 Z778 16),Z4093,(R u16 Z778 16),(R u16 Z778 16)⟩,(R u63 Z1572 63),Z2456,Z3620⟩,⟨Z1021,(R Z1900 u97 97),Z2755,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3868,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1071,Z1979,(R Z2804 u114 114)⟩,⟨⟨Z333,(R Z3950 u43 43),Z333,Z333⟩,Z1225,(R u34 Z2134 34),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R Z613 u80 80),Z4033,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1440,Z2331,Z3331⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R Z4121 u43 43),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R Z1770 u43 43),Z2594,Z3703⟩⟩,⟨⟨⟨Z139,(R Z3897 u79 79),Z139,Z139⟩,Z1129,Z2018,Z2883⟩,⟨⟨Z402,(R Z3967 u79 79),Z402,Z402⟩,Z1273,(R u123 Z2212 123),(R u63 Z3126 63)⟩,⟨⟨Z638,Z4053,Z638,Z638⟩,(R (R Z1499 u95 95) u125 125),Z2362,Z3495⟩,⟨⟨Z922,Z4140,Z922,Z922⟩,(R u98 Z1826 98),Z2656,Z3765⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3915,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1161,Z2052,(R Z2933 u59 59)⟩,⟨⟨(R u65 Z452 65),Z3986,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u94 (R u82 Z1332 82) 94),Z2256,(R u94 Z3222 94)⟩,⟨⟨(R u94 Z714 94),Z4073,(R u94 Z714 94),(R u94 Z714 94)⟩,(R u94 Z1546 94),(R u63 Z2390 63),Z3577⟩,⟨⟨(R u18 Z972 18),Z4166,(R u18 Z972 18),(R u18 Z972 18)⟩,Z1874,Z2700,Z3806⟩⟩,⟨⟨⟨Z288,Z3932,Z288,Z288⟩,Z1192,(R Z2086 u43 43),Z2990⟩,⟨⟨Z542,Z4014,Z542,Z542⟩,Z1403,Z2289,(R u63 Z3267 63)⟩,⟨⟨(R u16 Z782 16),Z4101,(R u16 Z782 16),(R u16 Z782 16)⟩,(R Z1628 u30 30),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3637⟩,⟨Z1032,Z1905,Z2762,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3876,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1077 18),Z1985,(R u63 Z2814 63)⟩,⟨⟨(R Z347 u79 79),Z3955,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1229,(R u98 Z2154 98),Z3071⟩,⟨⟨(R Z617 u80 80),Z4038,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1445,Z2339,Z3339⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4127,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1780,(R Z2615 u59 59),Z3732⟩⟩,⟨⟨⟨Z174,Z3901,Z174,Z174⟩,Z1136,Z2028,Z2901⟩,⟨⟨Z406,(R Z3972 u79 79),Z406,Z406⟩,Z1285,Z2235,(R u63 Z3136 63)⟩,⟨⟨Z653,Z4059,Z653,Z653⟩,(R u94 Z1530 94),Z2367,Z3524⟩,⟨⟨Z935,Z4154,Z935,Z935⟩,(R u98 Z1836 98),Z2673,Z3774⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3919 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1179 u95 95) u119 119),Z2056,(R u123 Z2941 123)⟩,⟨⟨Z488,Z3994,Z488,Z488⟩,Z1349,Z2261,(R u63 Z3234 63)⟩,⟨⟨(R u16 Z725 16),Z4077,(R u16 Z725 16),(R u16 Z725 16)⟩,(R u63 Z1557 63),(R u63 Z2402 63),Z3591⟩,⟨(R u82 Z999 82),Z1882,Z2726,Z3813⟩⟩,⟨⟨⟨Z303,Z3937,Z303,Z303⟩,Z1210,Z2097,Z3004⟩,⟨⟨(R Z559 u79 79),Z4019,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1413,Z2302,(R u63 Z3271 63)⟩,⟨⟨(R u16 Z786 16),Z4108,(R u16 Z786 16),(R u16 Z786 16)⟩,(R u34 (R u1 Z1666 1) 34),Z2499,Z3644⟩,⟨Z1043,(R u34 Z1922 34),Z2776,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3858,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1053,(R u98 Z1943 98),Z2783⟩,⟨⟨Z316,Z3942,Z316,Z316⟩,Z1215,(R Z2112 u97 97),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z594,Z4025,Z594,Z594⟩,Z1427,(R (R Z2323 u111 111) u125 125),Z3318⟩,⟨⟨(R u16 Z791 16),Z4113,(R u16 Z791 16),(R u16 Z791 16)⟩,(R u98 Z1736 98),(R (R Z2537 u97 97) u114 114),Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1108 82),(R (R Z2008 u111 111) u119 119),(R u63 Z2823 63)⟩,⟨⟨Z353,Z3960,Z353,Z353⟩,Z1242,Z2166,(R Z3093 u59 59)⟩,⟨⟨Z628,Z4045,Z628,Z628⟩,Z1467,Z2351,Z3427⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4132,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R Z1795 u97 97),(R u123 Z2629 123),Z3739⟩⟩,⟨⟨⟨Z186,(R Z3907 u43 43),Z186,Z186⟩,Z1148,Z2042,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z3978 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1308 18),Z2243,Z3177⟩,⟨⟨(R Z666 u79 79),Z4064,(R Z666 u79 79),(R Z666 u79 79)⟩,(R u94 Z1536 94),Z2374,Z3542⟩,⟨⟨Z960,Z4159,Z960,Z960⟩,(R u98 Z1841 98),Z2690,Z3791⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3924,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1185,Z2061,Z2968⟩,⟨⟨(R Z510 u66 66),Z4000,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u123 Z1376 123),Z2268,(R u63 Z3240 63)⟩,⟨⟨Z739,Z4085,Z739,Z739⟩,(R u63 Z1568 63),Z2449,Z3613⟩,⟨(R u82 Z1010 82),Z1893,(R (R Z2750 u119 119) u125 125),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1065,(R u98 Z1950 98),Z2793⟩,⟨⟨Z329,Z3946,Z329,Z329⟩,Z1222,(R u34 Z2122 34),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z607,Z4030,Z607,Z607⟩,Z1437,(R (R Z2328 u111 111) u125 125),Z3325⟩,⟨⟨(R u16 Z795 16),(R Z4118 u43 43),(R u16 Z795 16),(R u16 Z795 16)⟩,Z1752,(R u34 (R u18 Z2557 18) 34),Z3684⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u94 (R u82 Z1119 82) 94),Z2013,Z2871⟩,⟨⟨Z398,(R Z3964 u79 79),Z398,Z398⟩,Z1254,(R u123 Z2206 123),Z3111⟩,⟨⟨Z633,Z4049,Z633,Z633⟩,(R Z1471 u30 30),Z2358,Z3467⟩,⟨⟨(R u82 Z910 82),Z4137,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u34 Z1801 34),Z2653,Z3760⟩⟩,⟨⟨⟨Z194,Z3912,Z194,Z194⟩,Z1154,Z2046,Z2920⟩,⟨⟨(R u65 Z446 65),Z3982,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u94 (R u82 Z1325 82) 94),Z2253,(R Z3200 u30 30)⟩,⟨⟨(R u94 Z703 94),Z4069,(R u94 Z703 94),(R u94 Z703 94)⟩,(R u94 Z1541 94),Z2380,Z3572⟩,⟨⟨Z967,Z4163,Z967,Z967⟩,Z1862,(R Z2695 u114 114),Z3801⟩⟩,⟨⟨⟨Z275,(R Z3929 u43 43),Z275,Z275⟩,Z1189,Z2070,Z2975⟩,⟨⟨Z529,Z4010,Z529,Z529⟩,Z1398,Z2281,(R u63 (R Z3247 u59 59) 63)⟩,⟨⟨(R u16 Z779 16),Z4095,(R u16 Z779 16),(R u16 Z779 16)⟩,(R u63 Z1573 63),Z2472,Z3632⟩,⟨Z1023,(R Z1901 u97 97),Z2756,Z3831⟩⟩⟩,⟨⟨⟨⟨Z88,Z3873,Z88,Z88⟩,Z1072,Z1982,(R Z2805 u114 114)⟩,⟨⟨Z336,Z3951,Z336,Z336⟩,Z1226,(R u98 Z2145 98),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R Z614 u80 80),Z4034,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1442,Z2332,Z3333⟩,⟨⟨(R u18 (R u1 Z836 1) 18),(R Z4122 u43 43),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1777,Z2595,Z3704⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3898,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1130,Z2019,Z2884⟩,⟨⟨(R Z403 u80 80),(R Z3969 u79 79),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1280,(R u123 Z2216 123),(R u63 Z3127 63)⟩,⟨⟨Z650,(R Z4054 u43 43),Z650,Z650⟩,(R u94 Z1527 94),Z2363,Z3496⟩,⟨⟨Z924,Z4143,Z924,Z924⟩,(R u98 Z1827 98),Z2664,Z3767⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3916,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1167,Z2053,(R Z2934 u59 59)⟩,⟨⟨Z455,Z3987,Z455,Z455⟩,Z1341,Z2257,(R u94 Z3223 94)⟩,⟨⟨Z715,Z4074,Z715,Z715⟩,(R u94 Z1548 94),(R u63 Z2392 63),Z3578⟩,⟨⟨(R u18 Z985 18),Z4167,(R u18 Z985 18),(R u18 Z985 18)⟩,Z1877,Z2721,Z3808⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3934,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1197,Z2091,Z2991⟩,⟨⟨Z546,Z4016,Z546,Z546⟩,Z1404,Z2297,(R u63 Z3268 63)⟩,⟨⟨(R u16 Z783 16),(R Z4103 u43 43),(R u16 Z783 16),(R u16 Z783 16)⟩,(R u94 Z1643 94),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3639⟩,⟨Z1037,(R u34 Z1906 34),Z2763,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3877,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1083 18),Z1988,(R u63 Z2815 63)⟩,⟨⟨(R Z348 u79 79),Z3956,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1231,(R u98 Z2157 98),Z3085⟩,⟨⟨Z618,(R Z4039 u43 43),Z618,Z618⟩,Z1447,Z2341,Z3341⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4128,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,Z1781,(R Z2616 u59 59),Z3733⟩⟩,⟨⟨⟨Z175,Z3902,Z175,Z175⟩,Z1140,Z2031,Z2904⟩,⟨⟨(R u1 Z417 1),(R Z3973 u79 79),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1288,Z2236,(R u63 Z3137 63)⟩,⟨⟨Z654,Z4060,Z654,Z654⟩,(R u94 Z1532 94),Z2368,Z3536⟩,⟨⟨Z936,Z4155,Z936,Z936⟩,(R u98 Z1837 98),Z2678,Z3784⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3920,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1180 u95 95) u119 119),Z2057,Z2946⟩,⟨⟨Z489,(R Z3995 u43 43),Z489,Z489⟩,(R Z1363 u59 59),Z2262,(R u63 Z3235 63)⟩,⟨⟨(R u16 Z726 16),Z4078,(R u16 Z726 16),(R u16 Z726 16)⟩,(R u63 Z1560 63),Z2435,Z3593⟩,⟨(R u82 Z1000 82),Z1886,Z2732,Z3816⟩⟩,⟨⟨⟨Z308,Z3938,Z308,Z308⟩,Z1211,Z2102,Z3010⟩,⟨⟨(R Z564 u79 79),Z4020,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1421,Z2307,(R u63 Z3272 63)⟩,⟨⟨(R u16 Z787 16),Z4109,(R u16 Z787 16),(R u16 Z787 16)⟩,(R u34 (R u1 Z1668 1) 34),Z2511,Z3647⟩,⟨Z1044,(R u98 Z1932 98),Z2778,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1058,(R u98 Z1944 98),Z2787⟩,⟨⟨Z317,Z3943,Z317,Z317⟩,Z1216,(R Z2114 u97 97),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z595,Z4026,Z595,Z595⟩,Z1428,(R Z2324 u111 111),Z3319⟩,⟨⟨(R u16 Z792 16),(R Z4114 u43 43),(R u16 Z792 16),(R u16 Z792 16)⟩,(R u98 Z1739 98),(R (R Z2538 u97 97) u114 114),Z3680⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1109 82),(R (R Z2009 u111 111) u119 119),(R u63 Z2824 63)⟩,⟨⟨Z376,(R Z3961 u79 79),Z376,Z376⟩,Z1247,(R u123 Z2199 123),(R Z3094 u59 59)⟩,⟨⟨Z630,Z4046,Z630,Z630⟩,(R Z1468 u30 30),Z2354,Z3428⟩,⟨⟨(R u82 Z903 82),Z4133,(R u82 Z903 82),(R u82 Z903 82)⟩,(R Z1796 u97 97),(R Z2643 u119 119),Z3745⟩⟩,⟨⟨⟨Z187,Z3908,Z187,Z187⟩,Z1150,Z2043,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z437 65),(R Z3979 u79 79),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1311 u30 30),(R Z2245 u43 43),Z3194⟩,⟨⟨(R Z667 u79 79),Z4065,(R Z667 u79 79),(R Z667 u79 79)⟩,(R u94 Z1538 94),Z2375,Z3543⟩,⟨⟨Z961,Z4160,Z961,Z961⟩,Z1850,Z2691,Z3792⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3925,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1186,Z2062,Z2969⟩,⟨⟨Z512,Z4006,Z512,Z512⟩,(R u123 Z1382 123),Z2269,(R u63 Z3244 63)⟩,⟨⟨Z742,Z4087,Z742,Z742⟩,(R u63 Z1569 63),(R u16 Z2450 16),Z3614⟩,⟨(R u82 Z1011 82),Z1894,(R (R Z2752 u119 119) u125 125),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3864,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1069,Z1955,Z2794⟩,⟨⟨Z330,Z3947,Z330,Z330⟩,Z1223,(R u34 Z2125 34),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z611,Z4031,Z611,Z611⟩,Z1438,Z2329,Z3327⟩,⟨⟨(R u16 Z796 16),(R Z4119 u43 43),(R u16 Z796 16),(R u16 Z796 16)⟩,Z1765,(R u34 (R u18 Z2560 18) 34),Z3686⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3895,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u94 (R u82 Z1120 82) 94),Z2014,Z2880⟩,⟨⟨(R Z400 u80 80),(R Z3965 u79 79),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1256,(R u123 Z2210 123),(R Z3123 u128 128)⟩,⟨⟨Z634,Z4050,Z634,Z634⟩,Z1473,Z2359,Z3488⟩,⟨⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z4138,(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,(R u34 Z1802 34),Z2654,Z3762⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3913,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1155,Z2047,Z2921⟩,⟨⟨(R u65 Z449 65),Z3984,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1328 82),Z2254,(R Z3201 u30 30)⟩,⟨⟨(R u94 Z705 94),Z4070,(R u94 Z705 94),(R u94 Z705 94)⟩,(R u94 Z1542 94),Z2381,Z3574⟩,⟨⟨Z969,Z4164,Z969,Z969⟩,Z1866,(R Z2696 u114 114),Z3803⟩⟩,⟨⟨⟨Z277,Z3930,Z277,Z277⟩,Z1190,Z2083,Z2977⟩,⟨⟨(R Z534 u43 43),Z4012,(R Z534 u43 43),(R Z534 u43 43)⟩,Z1400,Z2283,(R u63 Z3265 63)⟩,⟨⟨(R u16 Z780 16),Z4097,(R u16 Z780 16),(R u16 Z780 16)⟩,Z1606,(R (R Z2482 u111 111) u128 128),Z3633⟩,⟨Z1025,(R Z1903 u97 97),Z2757,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3874,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1074,Z1983,(R u63 Z2808 63)⟩,⟨⟨Z342,Z3952,Z342,Z342⟩,Z1227,(R u98 Z2148 98),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z615,Z4035,Z615,Z615⟩,Z1443,Z2333,Z3335⟩,⟨⟨(R u18 (R u1 Z838 1) 18),(R Z4123 u43 43),(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1778,Z2597,Z3706⟩⟩,⟨⟨⟨Z172,Z3899,Z172,Z172⟩,Z1132,Z2020,Z2897⟩,⟨⟨(R Z404 u80 80),(R (R Z3970 u43 43) u79 79),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1282,(R Z2218 u111 111),(R u63 Z3128 63)⟩,⟨⟨Z651,Z4055,Z651,Z651⟩,(R u94 Z1528 94),Z2364,Z3517⟩,⟨⟨Z926,Z4147,Z926,Z926⟩,(R u98 Z1828 98),Z2665,Z3771⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3917,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1176 u95 95),Z2054,(R Z2935 u59 59)⟩,⟨⟨Z459,Z3988,Z459,Z459⟩,Z1343,Z2258,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u94 Z716 94),Z4075,(R u94 Z716 94),(R u94 Z716 94)⟩,(R u94 Z1551 94),(R u63 Z2396 63),Z3579⟩,⟨(R u82 Z997 82),Z1880,Z2722,Z3809⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3935,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1200,Z2094,Z2992⟩,⟨⟨Z547,Z4017,Z547,Z547⟩,Z1407,Z2299,(R u63 Z3269 63)⟩,⟨⟨(R u16 Z784 16),Z4104,(R u16 Z784 16),(R u16 Z784 16)⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2487 u80 80) u128 128),Z3641⟩,⟨Z1038,(R u34 Z1910 34),Z2767,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1089 18),Z1997,(R u63 Z2817 63)⟩,⟨⟨(R Z350 u79 79),Z3957,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1235,(R u98 Z2158 98),Z3086⟩,⟨⟨Z621,Z4040,Z621,Z621⟩,Z1464,Z2342,Z3359⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4129,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,Z1789,(R Z2619 u59 59),Z3735⟩⟩,⟨⟨⟨Z176,Z3903,Z176,Z176⟩,Z1141,Z2039,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),(R Z3975 u79 79),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1290 18),Z2239,(R u63 Z3138 63)⟩,⟨⟨Z663,Z4061,Z663,Z663⟩,(R u94 Z1533 94),Z2369,Z3538⟩,⟨⟨Z948,Z4156,Z948,Z948⟩,(R u98 Z1838 98),Z2679,Z3786⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3921,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1181 u95 95) u119 119),Z2058,(R Z2963 u125 125)⟩,⟨⟨Z497,(R Z3996 u43 43),Z497,Z497⟩,(R Z1364 u59 59),Z2265,(R u63 Z3236 63)⟩,⟨⟨(R u16 Z728 16),Z4079,(R u16 Z728 16),(R u16 Z728 16)⟩,(R u63 Z1562 63),(R u16 Z2439 16),Z3594⟩,⟨(R u82 Z1007 82),Z1887,Z2736,Z3817⟩⟩,⟨⟨⟨Z309,Z3939,Z309,Z309⟩,Z1212,Z2103,(R Z3015 u114 114)⟩,⟨⟨Z565,Z4022,Z565,Z565⟩,Z1423,Z2309,(R u63 Z3273 63)⟩,⟨⟨(R u16 Z788 16),Z4110,(R u16 Z788 16),(R u16 Z788 16)⟩,(R u34 (R u1 Z1669 1) 34),Z2512,Z3649⟩,⟨Z1048,(R u98 Z1936 98),Z2779,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1063,(R u98 Z1948 98),Z2788⟩,⟨⟨Z319,Z3944,Z319,Z319⟩,Z1217,(R Z2115 u97 97),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z599,Z4028,Z599,Z599⟩,Z1432,(R (R Z2325 u111 111) u125 125),Z3320⟩,⟨⟨(R u16 Z793 16),(R Z4115 u43 43),(R u16 Z793 16),(R u16 Z793 16)⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2539 u97 97) u114 114),Z3682⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u94 (R u82 Z1113 82) 94),(R (R Z2010 u111 111) u119 119),(R u63 Z2826 63)⟩,⟨⟨Z385,(R Z3962 u79 79),Z385,Z385⟩,Z1248,(R u123 Z2204 123),(R Z3096 u59 59)⟩,⟨⟨Z631,Z4047,Z631,Z631⟩,(R Z1469 u30 30),Z2356,Z3462⟩,⟨⟨(R u82 Z906 82),Z4135,(R u82 Z906 82),(R u82 Z906 82)⟩,Z1799,Z2647,Z3756⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3909,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1151,Z2044,Z2912⟩,⟨⟨(R u65 Z440 65),(R Z3980 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1316 82),Z2250,Z3198⟩,⟨⟨(R Z668 u79 79),Z4067,(R Z668 u79 79),(R Z668 u79 79)⟩,(R u94 Z1539 94),Z2376,Z3560⟩,⟨⟨Z962,Z4161,Z962,Z962⟩,Z1852,Z2692,Z3793⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3926,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1187,Z2063,Z2971⟩,⟨⟨Z518,Z4007,Z518,Z518⟩,(R Z1388 u95 95),Z2273,(R u63 Z3245 63)⟩,⟨⟨Z750,Z4091,Z750,Z750⟩,(R u63 Z1571 63),(R u16 Z2453 16),Z3619⟩,⟨(R u82 Z1012 82),Z1898,Z2753,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1070,Z1958,(R Z2802 u114 114)⟩,⟨⟨Z332,Z3949,Z332,Z332⟩,Z1224,(R u34 Z2131 34),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R Z612 u80 80),Z4032,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1439,Z2330,Z3328⟩,⟨⟨(R u16 Z797 16),(R Z4120 u43 43),(R u16 Z797 16),(R u16 Z797 16)⟩,(R Z1768 u43 43),(R u34 (R u18 Z2561 18) 34),Z3697⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3896,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1121 82),Z2017,Z2881⟩,⟨⟨(R Z401 u80 80),(R Z3966 u79 79),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1267,Z2211,(R u63 Z3125 63)⟩,⟨⟨Z637,Z4051,Z637,Z637⟩,(R u94 Z1481 94),Z2361,Z3489⟩,⟨⟨Z917,Z4139,Z917,Z917⟩,(R u34 Z1813 34),Z2655,Z3763⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3914,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1158,Z2051,Z2922⟩,⟨⟨(R u65 Z450 65),Z3985,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u94 (R u82 Z1331 82) 94),Z2255,(R u94 Z3221 94)⟩,⟨⟨(R u94 Z707 94),Z4071,(R u94 Z707 94),(R u94 Z707 94)⟩,(R u94 Z1545 94),(R u63 Z2385 63),Z3575⟩,⟨⟨Z970,Z4165,Z970,Z970⟩,Z1868,(R Z2697 u114 114),Z3805⟩⟩,⟨⟨⟨Z287,Z3931,Z287,Z287⟩,Z1191,(R Z2085 u43 43),Z2978⟩,⟨⟨Z541,Z4013,Z541,Z541⟩,Z1401,Z2287,(R u63 Z3266 63)⟩,⟨⟨(R u16 Z781 16),Z4099,(R u16 Z781 16),(R u16 Z781 16)⟩,(R u16 Z1623 16),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3635⟩,⟨Z1027,(R Z1904 u97 97),Z2761,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1076,Z1984,(R u63 Z2811 63)⟩,⟨⟨Z345,Z3953,Z345,Z345⟩,Z1228,(R u98 Z2151 98),(R u123 Z3068 123)⟩,⟨⟨(R Z616 u80 80),Z4036,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1444,Z2335,Z3337⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4124,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1779,Z2598,Z3726⟩⟩,⟨⟨⟨Z173,Z3900,Z173,Z173⟩,Z1133,Z2021,Z2898⟩,⟨⟨(R Z405 u80 80),(R Z3971 u79 79),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1283,Z2223,(R u63 Z3135 63)⟩,⟨⟨Z652,Z4056,Z652,Z652⟩,(R u94 Z1529 94),Z2365,Z3522⟩,⟨⟨Z934,Z4153,Z934,Z934⟩,(R u98 Z1829 98),Z2670,Z3773⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3918,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1177 u95 95) u119 119),Z2055,(R Z2938 u59 59)⟩,⟨⟨Z486,Z3991,Z486,Z486⟩,Z1344,Z2259,(R u63 Z3232 63)⟩,⟨⟨(R Z719 u80 80),Z4076,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u94 Z1552 94),(R u63 Z2398 63),Z3589⟩,⟨(R u82 Z998 82),Z1881,Z2724,Z3810⟩⟩,⟨⟨⟨Z300,Z3936,Z300,Z300⟩,Z1202,Z2096,Z2997⟩,⟨⟨Z548,Z4018,Z548,Z548⟩,Z1412,Z2300,(R u63 Z3270 63)⟩,⟨⟨(R u16 Z785 16),Z4105,(R u16 Z785 16),(R u16 Z785 16)⟩,(R u34 (R u1 Z1663 1) 34),Z2488,Z3642⟩,⟨Z1039,(R u34 Z1912 34),Z2768,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1103 82),(R (R Z2005 u111 111) u119 119),(R u63 Z2820 63)⟩,⟨⟨(R Z351 u79 79),Z3958,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1236,(R u98 Z2160 98),Z3087⟩,⟨⟨Z622,Z4041,Z622,Z622⟩,Z1465,Z2343,Z3392⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4130,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,Z1790,(R Z2620 u59 59),Z3737⟩⟩,⟨⟨⟨Z184,Z3904,Z184,Z184⟩,Z1142,Z2040,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z426 1),(R Z3976 u79 79),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1297 18),Z2240,(R u63 Z3139 63)⟩,⟨⟨Z664,Z4062,Z664,Z664⟩,(R u94 Z1534 94),Z2370,Z3539⟩,⟨⟨Z949,Z4157,Z949,Z949⟩,(R u98 Z1839 98),Z2680,Z3787⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3922,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1182,Z2059,Z2965⟩,⟨⟨Z498,Z3998,Z498,Z498⟩,(R Z1366 u59 59),Z2266,(R u63 Z3238 63)⟩,⟨⟨(R u16 Z729 16),(R Z4081 u43 43),(R u16 Z729 16),(R u16 Z729 16)⟩,(R u63 Z1563 63),Z2446,Z3595⟩,⟨(R u82 Z1008 82),Z1888,(R (R Z2747 u119 119) u125 125),Z3823⟩⟩,⟨⟨⟨Z310,(R Z3940 u79 79),Z310,Z310⟩,Z1213,Z2109,(R Z3016 u114 114)⟩,⟨⟨(R u16 Z572 16),(R Z4023 u43 43),(R u16 Z572 16),(R u16 Z572 16)⟩,Z1425,Z2311,(R u63 Z3274 63)⟩,⟨⟨(R u16 Z789 16),Z4111,(R u16 Z789 16),(R u16 Z789 16)⟩,(R u34 (R Z1729 u2 2) 34),Z2513,Z3651⟩,⟨Z1051,(R u98 Z1937 98),Z2781,Z3849⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
