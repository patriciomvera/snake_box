import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14362787894) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831894059) (lf 16175079633) (lf 3326211)) (node (node (lf 87420906365063) (lf 14630559834) (lf 87420906365063) (lf 87420906365063)) (lf 92487031301390908245950482) (lf 6510338139) (lf 3440975)) (node (lf 101715094462613) (lf 33539064487979) (lf 13355992207901063725098) (lf 3539325)) (node (lf 4362330141) (lf 127008023109831) (lf 112434676557187076642734132) (lf 138548935098396))) (node (node (node (lf 10134610055) (lf 126456320278586) (lf 10134610055) (lf 10134610055)) (lf 4094042157) (lf 133055538421906) (lf 3227941)) (node (node (lf 792713258540826760) (lf 16241279077) (lf 792713258540826760) (lf 792713258540826760)) (lf 7852204085) (lf 1859683) (lf 3440993)) (node (lf 50031738707987) (lf 35738222026797) (lf 68727060930637) (lf 9664225296)) (node (lf 6510092313) (lf 58829979639883) (lf 16712106216) (lf 133051511095326))) (node (node (node (lf 2885804043) (lf 16643981376) (lf 2885804043) (lf 2885804043)) (lf 1360113478899384334) (lf 51133398278219) (lf 3473719)) (node (node (lf 14161207443) (lf 138555109113976) (lf 14161207443) (lf 14161207443)) (lf 1396146674501730326) (lf 1612345848116297766) (lf 3441003)) (node (lf 120409073901723) (lf 139100905971869) (lf 13577380161132188794928) (lf 100065759117336)) (node (lf 1482925) (lf 7315628109) (lf 68727329366077) (lf 14631067738))) (node (node (node (lf 95117487743115) (lf 126457662455886) (lf 95117487743115) (lf 95117487743115)) (lf 62126769446929) (lf 53332555817045) (lf 3522881)) (node (lf 100615985504407) (lf 66524816023607) (lf 136905372803303) (lf 3391859)) (node (lf 846763051944411276) (lf 581699) (lf 134706483716307) (lf 10469269532)) (node (lf 8486285992611741450374) (lf 114363102445710) (lf 210015311839326) (lf 11677491246)))) (node (node (node (node (lf 1204363) (lf 128655075131446) (lf 1204363) (lf 1204363)) (lf 102815948431499) (lf 1728595) (lf 3514795)) (node (node (lf 96217938911371) (lf 133055537627226) (lf 96217938911371) (lf 96217938911371)) (lf 133602810945683) (lf 6376087583) (lf 3162451)) (node (lf 828746454143238280) (lf 67624059232299) (lf 130307900137643) (lf 3441023)) (node (lf 6509813785) (lf 1035945575865442438) (lf 139104933028021) (lf 100066161770526))) (node (node (node (lf 13355901063) (lf 136351925076026) (lf 13355901063) (lf 13355901063)) (lf 11611234445) (lf 14430126278) (lf 3162411)) (node (node (lf 936845489248256136) (lf 133056342933606) (lf 936845489248256136) (lf 936845489248256136)) (lf 12148170901) (lf 106994141370980030466244642) (lf 3162467)) (node (lf 87421711769747) (lf 68723570860077) (lf 110016824881924623227781164) (lf 123154966773776)) (node (lf 352291) (lf 99740291233316286277107722) (lf 136905574121656) (lf 11678277678))) (node (node (node (lf 9597722763) (lf 14630469699) (lf 9597722763) (lf 9597722763)) (lf 97318524477583) (lf 104576584825608357357961290) (lf 3359035)) (node (lf 86321931657363) (lf 101717107957911) (lf 128108608413863) (lf 3244397)) (node (lf 8043618171440365453450) (lf 1532087) (lf 132506990739664) (lf 113259898847256)) (node (lf 56628003282983) (lf 43435743043599) (lf 114852675792889672121417788) (lf 15436374118))) (node (node (node (lf 43431850270727) (lf 136353267253326) (lf 43431850270727) (lf 43431850270727)) (lf 132503030849681) (lf 68725987057749) (lf 3227973)) (node (lf 118209782161559) (lf 66524816023577) (lf 136904835915945) (lf 3342709)) (node (lf 990895282651824268) (lf 696397) (lf 134156727894226) (lf 102265050841116)) (node (lf 3825606697) (lf 62127843434573) (lf 8658067521) (lf 123156980039726)))) (node (node (node (node (lf 1105927) (lf 138550679928886) (lf 1105927) (lf 1105927)) (lf 129204361715851) (lf 12470512450370236071954) (lf 3277079)) (node (node (lf 113811198697607) (lf 126458870415456) (lf 113811198697607) (lf 113811198697607)) (lf 6863008549520194945170) (lf 6510321745) (lf 3211609)) (node (lf 50029859676187) (lf 11585104750433446281242) (lf 129207784521898) (lf 83572547584016)) (node (lf 1946361873) (lf 1908945) (lf 2039929) (lf 113260301500446))) (node (node (node (lf 10268778631) (lf 1753152) (lf 10268778631) (lf 10268778631)) (lf 15906349229) (lf 14430027926) (lf 3440943)) (node (node (lf 3422740499) (lf 133056611369066) (lf 3422740499) (lf 3422740499)) (lf 16443187381) (lf 133056612294818) (lf 3424615)) (node (lf 120407060603027) (lf 68723839311901) (lf 139104396091565) (lf 133050571571216)) (node (lf 1400995) (lf 129207314768011) (lf 8389615675) (lf 524323))) (node (node (node (lf 10403045515) (lf 16107044931) (lf 10403045515) (lf 10403045515)) (lf 62125695688749) (lf 121510733439179) (lf 3522875)) (node (lf 1237015) (lf 100617327796375) (lf 127558852591782) (lf 3375473)) (node (lf 86322065875085) (lf 1499295) (lf 1085497268139327664) (lf 10201374744)) (node (lf 56628003266567) (lf 12322848423588720623630) (lf 139104127525053) (lf 16107462768))) (node (node (node (lf 25840603750411) (lf 1753189) (lf 25840603750411) (lf 25840603750411)) (lf 1080961229026328744) (lf 139103322218715) (lf 3211591)) (node (lf 118209782210711) (lf 101717107875993) (lf 16175145129) (lf 3449251)) (node (lf 2080563215) (lf 1468216364241534982) (lf 2007157) (lf 14362574876)) (node (lf 15637749927) (lf 62128917192781) (lf 8657969249) (lf 131953073193006)))) (node (node (node (node (lf 2617434119) (lf 14362820666) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 133605361344659) (lf 3490079)) (node (node (lf 7600842271574514024582) (lf 136354475212896) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 3825639475) (lf 15101296848) (lf 3490139)) (node (lf 32437673615379) (lf 12550824091) (lf 62129722712109) (lf 95667175669776)) (node (lf 6509797393) (lf 1663051) (lf 13872528070710125199416) (lf 10604027934))) (node (node (node (lf 11342585993) (lf 15435874368) (lf 11342585993) (lf 11342585993)) (lf 26941189349415) (lf 66526963769369) (lf 3162419)) (node (node (lf 5570453523) (lf 136355548954736) (lf 5570453523) (lf 5570453523)) (lf 1499191) (lf 958565) (lf 3211625)) (node (lf 102815008776339) (lf 139100906021045) (lf 1974385) (lf 86871619387416)) (node (lf 1384611) (lf 128657491845258) (lf 8255266907) (lf 13825761358))) (node (node (node (lf 13624369291) (lf 14362984526) (lf 13624369291) (lf 13624369291)) (lf 62126769446959) (lf 120960977617050) (lf 3375425)) (node (lf 87421443301523) (lf 35737953558581) (lf 66527500754985) (lf 3482023)) (node (lf 121508719730843) (lf 4362575929) (lf 13651140117479000129618) (lf 133051108442136)) (node (lf 127005875364007) (lf 113813078204559) (lf 139104060407996) (lf 16912769148))) (node (node (node (lf 43433863667727) (lf 16242098290) (lf 43433863667727) (lf 43433863667727)) (lf 32439284441139) (lf 138553499295962) (lf 3244363)) (node (lf 7896026205551422750854) (lf 136901614182553) (lf 67627280851043) (lf 3375485)) (node (lf 10671579279) (lf 13893165191) (lf 68727329415221) (lf 128653330300956)) (node (lf 15637881001) (lf 14027448465) (lf 3187075) (lf 102266795671606))))) (node (node (node (node (node (lf 1138823) (lf 119858981978166) (lf 1138823) (lf 1138823)) (lf 90068884478223274941366282) (lf 15101206673) (lf 3350935)) (node (node (lf 96216999387271) (lf 126458467762266) (lf 96216999387271) (lf 96216999387271)) (lf 92487031319405306755432466) (lf 6510338127) (lf 3457359)) (node (lf 828746454143238280) (lf 33539064487963) (lf 13355992207350703931434) (lf 3359103)) (node (lf 6509813789) (lf 118211393151111) (lf 139104933028083) (lf 10603487262))) (node (node (node (lf 11208351879) (lf 128655343566906) (lf 11208351879) (lf 11208351879)) (lf 7315267629) (lf 7852433491) (lf 3309861)) (node (node (lf 936828446616682632) (lf 16643981413) (lf 936828446616682632) (lf 936828446616682632)) (lf 7852236853) (lf 63229100089443) (lf 3473761)) (node (lf 50031738707979) (lf 35738222026781) (lf 68727060930605) (lf 113259361976336)) (node (lf 6510092305) (lf 50033081278475) (lf 136905574121656) (lf 136350046027806))) (node (node (node (lf 5033287691) (lf 16912449600) (lf 5033287691) (lf 5033287691)) (lf 1360112928808026126) (lf 51133398212635) (lf 3522871)) (node (lf 14161240211) (lf 1396146124410372118) (lf 1612345848116068390) (lf 3457387)) (node (lf 120409073868939) (lf 139100905906333) (lf 13577380161131920359472) (lf 102264782405656)) (node (lf 98967590600866) (lf 1695823) (lf 114852675792889672658419804) (lf 15033172003))) (node (node (node (lf 95118293082253) (lf 128656685744206) (lf 95118293082253) (lf 95118293082253)) (lf 97318524526737) (lf 53332555817037) (lf 3547567)) (node (lf 118208171548823) (lf 66524279136297) (lf 16175145191) (lf 3424627)) (node (lf 990878240020267148) (lf 614467) (lf 134706483716275) (lf 10940022812)) (node (lf 3288670247) (lf 113813011087502) (lf 8658067577) (lf 113261375242286)))) (node (node (node (node (lf 1335435) (lf 131953610063926) (lf 1335435) (lf 1335435)) (lf 129205167038635) (lf 63228026200147) (lf 3547567)) (node (node (lf 113810124955787) (lf 136354072559706) (lf 113810124955787) (lf 113810124955787)) (lf 133603213631667) (lf 6375989279) (lf 3277139)) (node (lf 101165338640520) (lf 32439015923739) (lf 129758144512202) (lf 3473791)) (node (lf 4362330129) (lf 1712327) (lf 136355885498548) (lf 102265185058846))) (node (node (node (lf 13356032135) (lf 138550948364346) (lf 13356032135) (lf 13356032135)) (lf 15906218155) (lf 118211594469526) (lf 3244331)) (node (node (lf 936845489248239752) (lf 136354877866086) (lf 936845489248239752) (lf 936845489248239752)) (lf 16443154611) (lf 133606435250403) (lf 3309923)) (node (lf 87421711769739) (lf 68723570860061) (lf 139104396091627) (lf 126453501706256)) (node (lf 417827) (lf 129207314800843) (lf 8389615731) (lf 12215148598))) (node (node (node (lf 10403029131) (lf 15033172035) (lf 10403029131) (lf 10403029131)) (lf 792729753094504590) (lf 104576584825608357357961242) (lf 3391803)) (node (lf 99516339658901) (lf 12416639143) (lf 127558852821190) (lf 3309933)) (node (lf 8043618172539877081226) (lf 1532079) (lf 132506990739632) (lf 14362542104)) (node (lf 56628540153895) (lf 52232104534031) (lf 139104664527069) (lf 15704342563))) (node (node (node (lf 25840603766799) (lf 138552290541646) (lf 25840603766799) (lf 25840603766799)) (lf 132503030833297) (lf 68725987057741) (lf 3260741)) (node (lf 118208171532435) (lf 94298575369917379513745432) (lf 15638257833) (lf 3252619)) (node (lf 1302559) (lf 1459221260487196738) (lf 134156727894194) (lf 10469507100)) (node (lf 7046897705) (lf 62128917192783) (lf 8658034801) (lf 11677769774)))) (node (node (node (node (lf 1543626759) (lf 12482773050) (lf 1543626759) (lf 1543626759)) (lf 129205167022219) (lf 133605361377491) (lf 3293463)) (node (node (lf 113811198828687) (lf 128657893703776) (lf 113811198828687) (lf 113811198828687)) (lf 8929043885775664726162) (lf 6510288977) (lf 3359067)) (node (lf 50029725442067) (lf 11585104750433446215706) (lf 1941613) (lf 85771570872336)) (node (lf 4362313753) (lf 1712265) (lf 66528306077785) (lf 14362591262))) (node (node (node (lf 11342520455) (lf 14630469696) (lf 11342520455) (lf 11342520455)) (lf 15906218125) (lf 118211594469526) (lf 3457327)) (node (node (lf 5570224147) (lf 136355146301546) (lf 5570224147) (lf 5570224147)) (lf 12685058197) (lf 827491) (lf 3457383)) (node (lf 102814874558603) (lf 95507501207548606221221916) (lf 131957302050988) (lf 136349106503696)) (node (lf 1466531) (lf 128657491869899) (lf 8255332459) (lf 1335360))) (node (node (node (lf 11476787339) (lf 16241279043) (lf 11476787339) (lf 11476787339)) (lf 35737416622121) (lf 120410684874907) (lf 3244349)) (node (lf 30238650327059) (lf 12282290327) (lf 127008761233574) (lf 3408241)) (node (lf 103914386186389) (lf 1433759) (lf 1990771) (lf 126454038577176)) (node (lf 56628540137479) (lf 12322848423588720590862) (lf 139104597410012) (lf 16241279011))) (node (node (node (lf 43433863536651) (lf 15436791910) (lf 43433863536651) (lf 43433863536651)) (lf 1080961229026295952) (lf 123709890977949) (lf 3293511)) (node (lf 118209782145159) (lf 136901614297257) (lf 16712016041) (lf 3539321)) (node (lf 17044242358287) (lf 1468229558381068294) (lf 68727597867123) (lf 119857237147676)) (node (lf 12416589993) (lf 62128917192721) (lf 8657969217) (lf 133052584837166)))) (node (node (node (node (lf 4764917767) (lf 119859250413626) (lf 4764917767) (lf 4764917767)) (lf 3288703019) (lf 133055538446547) (lf 3522847)) (node (node (lf 79724190736521) (lf 138553498501216) (lf 79724190736521) (lf 79724190736521)) (lf 4094074931) (lf 1843420) (lf 3244381)) (node (lf 50029859659795) (lf 846779546229620890) (lf 68726792478797) (lf 100065222246416)) (node (lf 6510092317) (lf 50033081294923) (lf 13872528070710125068344) (lf 126454441230366))) (node (node (node (lf 11342651529) (lf 15704342592) (lf 11342651529) (lf 11342651529)) (lf 25841409253391) (lf 1549291054346960920) (lf 3359031)) (node (node (lf 14161191059) (lf 138554572243056) (lf 14161191059) (lf 14161191059)) (lf 31339772796967) (lf 1892455) (lf 3228009)) (node (lf 120407194820755) (lf 103916399599773) (lf 62129722695761) (lf 10200834072)) (node (lf 1417379) (lf 6241755211) (lf 8255266875) (lf 1753123))) (node (node (node (lf 13624500363) (lf 119860592590926) (lf 13624500363) (lf 13624500363)) (lf 62125695688721) (lf 120960977551514) (lf 3408193)) (node (lf 100615582834835) (lf 66524279136309) (lf 66528037642281) (lf 3506545)) (node (lf 121506572181645) (lf 4362575921) (lf 13651140117479000129586) (lf 136349643374616)) (node (lf 127005338427527) (lf 114363102478534) (lf 1056891) (lf 100067235512366))) (node (node (node (lf 87420906365067) (lf 16644751480) (lf 87420906365067) (lf 87420906365067)) (lf 32439284424723) (lf 123160135155868) (lf 3342667)) (node (lf 1253401) (lf 833265998702641304) (lf 67627280851019) (lf 3391869)) (node (lf 10671546511) (lf 15503909063) (lf 68727597867093) (lf 131951865233436)) (node (lf 1400875) (lf 132506252353743) (lf 3227907) (lf 12214337590))))) (node (node (node (node (node (lf 1204359) (lf 123157516910646) (lf 1204359) (lf 1204359)) (lf 90068884532266470469812234) (lf 16174948497) (lf 3449251)) (node (node (lf 113809185431687) (lf 128657491050586) (lf 113809185431687) (lf 113809185431687)) (lf 133602945179827) (lf 6510338079) (lf 3490127)) (node (lf 84122707067016) (lf 67624059232307) (lf 130307900334283) (lf 3383707)) (node (lf 2080579601) (lf 127007486173319) (lf 136905641320629) (lf 10940039198))) (node (node (node (lf 13355835527) (lf 131953878499386) (lf 13355835527) (lf 13355835527)) (lf 11879686315) (lf 7852466261) (lf 3326245)) (node (node (lf 7674638247921714299016) (lf 128658296356966) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12416622771) (lf 106993846205060452603936802) (lf 3490145)) (node (lf 85231410240267290920763402) (lf 68723839311931) (lf 110016382146554406048989228) (lf 14362476560)) (node (lf 1335331) (lf 99739700883462732043010058) (lf 16712106168) (lf 138549069316126))) (node (node (node (lf 2885902347) (lf 13825065027) (lf 2885902347) (lf 2885902347)) (lf 11879702699) (lf 52232909840411) (lf 3211577)) (node (lf 14161436819) (lf 12416639155) (lf 1612345298024710182) (lf 3506539)) (node (lf 8043618172539944263826) (lf 851282596235411612) (lf 132507057856721) (lf 10201071640)) (node (lf 1368103) (lf 44535523139655) (lf 114852675792889672658419772) (lf 15033720928))) (node (node (node (lf 94567664820362) (lf 131955220676686) (lf 94567664820362) (lf 94567664820362)) (lf 132503030849709) (lf 68725987057755) (lf 3178821)) (node (lf 100615582834823) (lf 66524279136281) (lf 132506789404841) (lf 3277173)) (node (lf 990895282651873428) (lf 680003) (lf 134706483585203) (lf 95667980976156)) (node (lf 3825541159) (lf 1712209) (lf 8658067569) (lf 14362722350)))) (node (node (node (node (lf 1335443) (lf 133053121708086) (lf 1335443) (lf 1335443)) (lf 129204227498123) (lf 63228026183699) (lf 3383707)) (node (node (lf 113811198697611) (lf 138553095848026) (lf 113811198697611) (lf 113811198697611)) (lf 133602945163411) (lf 1843297) (lf 3293523)) (node (lf 101165338624136) (lf 67623924949035) (lf 129758144512170) (lf 3506559)) (node (lf 6509813777) (lf 1908935) (lf 138554908754100) (lf 10603724830))) (node (node (node (lf 7305658333200028598407) (lf 548928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 14430126230) (lf 3359023)) (node (node (lf 1204243) (lf 138553901154406) (lf 1204243) (lf 1204243)) (lf 12685090997) (lf 128658297348258) (lf 3342691)) (node (lf 120407194837147) (lf 68723839311925) (lf 132507057873069) (lf 128652524994576)) (node (lf 811043) (lf 120410416439435) (lf 8389615723) (lf 12482723875))) (node (node (node (lf 11476770955) (lf 15435874371) (lf 11476770955) (lf 11476770955)) (lf 1450033) (lf 104576584825608357357895706) (lf 3440955)) (node (lf 98966248267922) (lf 12416639127) (lf 127558852821158) (lf 3342701)) (node (lf 1286173) (lf 1532063) (lf 132506990543024) (lf 119856968712216)) (node (lf 30239724199943) (lf 52232104501263) (lf 139104664527037) (lf 15704809578))) (node (node (node (lf 43432789811215) (lf 14631485530) (lf 43432789811215) (lf 43432789811215)) (lf 132503030800529) (lf 68725987057693) (lf 3293509)) (node (lf 118209782145171) (lf 101717107974297) (lf 16712081641) (lf 3375481)) (node (lf 2080595991) (lf 1630279) (lf 134156727763122) (lf 10469531676)) (node (lf 11879653543) (lf 53331750412305) (lf 8658034785) (lf 126455514972206)))) (node (node (node (node (lf 2617368583) (lf 12482797626) (lf 2617368583) (lf 2617368583)) (lf 6862972516324592599178) (lf 120410953375891) (lf 3162395)) (node (node (lf 6420178585566483398790) (lf 131956428636256) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8929061900174174208146) (lf 106390194929471084095537232) (lf 3391835)) (node (lf 50029725442059) (lf 11585104749883086422042) (lf 68727060930667) (lf 86871082516496)) (node (lf 6509797401) (lf 1908873) (lf 66528305946681) (lf 119857371365406))) (node (node (node (lf 92919001391241) (lf 15033172032) (lf 92919001391241) (lf 92919001391241)) (lf 8707709976289488486540) (lf 66526963769429) (lf 3506479)) (node (node (lf 3422773267) (lf 138554169589866) (lf 3422773267) (lf 3422773267)) (lf 16443220149) (lf 860261) (lf 3506535)) (node (lf 120407060603019) (lf 95509714830349899516968988) (lf 138554371817644) (lf 138548129792016)) (node (lf 1859747) (lf 119860593516682) (lf 8255332443) (lf 1335363))) (node (node (node (lf 13624270987) (lf 16643981379) (lf 13624270987) (lf 13624270987)) (lf 62125695688745) (lf 120960977617098) (lf 3309885)) (node (lf 30238650327047) (lf 828762948696850582) (lf 1908841) (lf 3441009)) (node (lf 121506572230805) (lf 102266796621982) (lf 64329148555347) (lf 128653061865496)) (node (lf 88858040197222780681601030) (lf 12322848423038629232654) (lf 139104597409980) (lf 16241680498))) (node (node (node (lf 43432789794823) (lf 15705227370) (lf 43432789794823) (lf 43432789794823)) (lf 1080961228892078224) (lf 139103053766813) (lf 3342663)) (node (lf 6715326495144419672198) (lf 136901614297241) (lf 1117024664621465768) (lf 3187075)) (node (lf 10551960965571011592206) (lf 14430101703) (lf 66528306159701) (lf 123155772080156)) (node (lf 11879653513) (lf 15101206735) (lf 8657838145) (lf 136351119769646)))) (node (node (node (node (lf 10134560903) (lf 123157785346106) (lf 10134560903) (lf 10134560903)) (lf 4094009387) (lf 119861130453138) (lf 3178789)) (node (node (lf 114908697059469) (lf 15704342629) (lf 114908697059469) (lf 114908697059469)) (lf 7852171315) (lf 15101296848) (lf 3318163)) (node (lf 32437673615371) (lf 1548349) (lf 68726792478765) (lf 102264245534736)) (node (lf 4362280977) (lf 58829174317131) (lf 13872528070709319761976) (lf 128653464518686))) (node (node (node (lf 1138699) (lf 16107044928) (lf 1138699) (lf 1138699)) (lf 1360113478899417126) (lf 1549304248486494232) (lf 3408183)) (node (node (lf 10403111059) (lf 136355683172466) (lf 10403111059) (lf 10403111059)) (lf 1396146674501828646) (lf 57731273482311) (lf 3359083)) (node (lf 102815008776331) (lf 139100906021037) (lf 13577380161132188991568) (lf 10939990040)) (node (lf 1482915) (lf 7315497035) (lf 8255135803) (lf 1753251))) (node (node (node (lf 7453250302387237781643) (lf 123159127523406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446957) (lf 120410617757850) (lf 3440961)) (node (lf 118207768879251) (lf 35737953558569) (lf 13282160193960349040680) (lf 3539313)) (node (lf 121508719730837) (lf 4362543153) (lf 13651140117478999998514) (lf 138548666662936)) (node (lf 127005875298439) (lf 936862535504150670) (lf 1056863) (lf 102266258800686))) (node (node (node (lf 96216999387275) (lf 16913186940) (lf 96216999387275) (lf 96216999387275)) (lf 63225878470707) (lf 138553297944732) (lf 3359055)) (node (lf 3825410071) (lf 1116994424628740264) (lf 13355992207901063921738) (lf 3416479)) (node (lf 87421510402190) (lf 14430036103) (lf 68727597867061) (lf 133051376877596)) (node (lf 32438747504683) (lf 123709085573265) (lf 3260675) (lf 12214362166))))) (node (node (node (node (node (lf 1335431) (lf 126456051843126) (lf 1335431) (lf 1335431)) (lf 129204361732267) (lf 132506252353681) (lf 3482023)) (node (node (lf 113810124972175) (lf 131956025983066) (lf 113810124972175) (lf 113810124972175)) (lf 133603213615283) (lf 6376087631) (lf 3539279)) (node (lf 101165338640532) (lf 33539064422427) (lf 130307900334251) (lf 3408255)) (node (lf 4362330137) (lf 127008023044231) (lf 139104664576181) (lf 95668115193886))) (node (node (node (lf 11208417415) (lf 133053390143546) (lf 11208417415) (lf 11208417415)) (lf 12684992683) (lf 118211661586583) (lf 3211559)) (node (node (lf 936845489248256140) (lf 131956831289446) (lf 936845489248256140) (lf 936845489248256140)) (lf 12685058227) (lf 106994141352965631956762658) (lf 3514795)) (node (lf 85232590831888008332066826) (lf 68723570860085) (lf 110016824868412175078228012) (lf 119856431841296)) (node (lf 319523) (lf 99740291179273090748661770) (lf 16712007864) (lf 11677319203))) (node (node (node (lf 5033385995) (lf 1753155) (lf 5033385995) (lf 5033385995)) (lf 11879702695) (lf 50033349713947) (lf 3277113)) (node (lf 7748434236364146507923) (lf 101717107957927) (lf 128108608643271) (lf 3539307)) (node (lf 8043618172539944263818) (lf 1135011022429913260) (lf 132507057856689) (lf 10201096216)) (node (lf 30239724216359) (lf 44535523106831) (lf 114852675792889672658288700) (lf 15435874339))) (node (node (node (lf 1171471) (lf 133054732320846) (lf 1171471) (lf 1171471)) (lf 97318524493969) (lf 53332555816989) (lf 3195205)) (node (lf 118207768879239) (lf 66524816023593) (lf 16712016103) (lf 3309941)) (node (lf 990895282651873420) (lf 811075) (lf 133605898215603) (lf 100066027552796)) (node (lf 7046766631) (lf 53331750412365) (lf 8658067553) (lf 119858445107246)))) (node (node (node (node (lf 89070240874630) (lf 136351656640566) (lf 89070240874630) (lf 89070240874630)) (lf 102816082649227) (lf 12470404363979179180050) (lf 3162391)) (node (node (lf 113810124955783) (lf 15033213024) (lf 113810124955783) (lf 113810124955783)) (lf 133603213598867) (lf 6510321753) (lf 3342675)) (node (lf 1269787) (lf 11585104750433446281258) (lf 129758144315562) (lf 3539327)) (node (lf 6510092319) (lf 1630345) (lf 138555110105268) (lf 10603749406))) (node (node (node (lf 84122371432583) (lf 13825065024) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 118211594469526) (lf 3408175)) (node (node (lf 1812127763) (lf 131957099724906) (lf 1812127763) (lf 1812127763)) (lf 12416622741) (lf 133056343859362) (lf 3359079)) (node (lf 102814874558611) (lf 68723839311917) (lf 139104127639725) (lf 131951059927056)) (node (lf 1368227) (lf 129206509461643) (lf 8389615707) (lf 12483584058))) (node (node (node (lf 13624254603) (lf 15704342595) (lf 13624254603) (lf 13624254603)) (lf 35737416622125) (lf 104576584825607806998102042) (lf 3473723)) (node (lf 98966516703378) (lf 12282388631) (lf 1044962122311188646) (lf 3285391)) (node (lf 4093878299) (lf 1499311) (lf 132506722107568) (lf 123155503644696)) (node (lf 56628540203047) (lf 12322848423588720623686) (lf 139104664395965) (lf 16107044899))) (node (node (node (lf 43433863553039) (lf 15034138720) (lf 43433863553039) (lf 43433863553039)) (lf 797232803100295312) (lf 105181121517887267174711324) (lf 3342661)) (node (lf 118208171532423) (lf 136901614297269) (lf 136905372803241) (lf 3424633)) (node (lf 2080595983) (lf 56630151012359) (lf 133605831098546) (lf 113260167282716)) (node (lf 12416524455) (lf 62127843434513) (lf 8658034753) (lf 128654538260526)))) (node (node (node (node (lf 4764852231) (lf 113262180548666) (lf 4764852231) (lf 4764852231)) (lf 8633859947400709554314) (lf 133605092909203) (lf 3244315)) (node (node (lf 7600842263877932630150) (lf 133055940280416) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1482805) (lf 15101296848) (lf 3473755)) (node (lf 50031738724379) (lf 12685107379) (lf 62129722712141) (lf 10939924496)) (node (lf 4362313745) (lf 127557309087880) (lf 13872528070710125199448) (lf 123155906297886))) (node (node (node (lf 10268844169) (lf 827456) (lf 10268844169) (lf 10268844169)) (lf 1433647) (lf 66526426865689) (lf 3522863)) (node (node (lf 5570256915) (lf 133057014022256) (lf 5570256915) (lf 5570256915)) (lf 16443154581) (lf 893029) (lf 3539303)) (node (lf 120409073885339) (lf 103916399665309) (lf 138554573168812) (lf 85772107743256)) (node (lf 10773348927599370633250) (lf 128656686538890) (lf 8255332411) (lf 13825064995))) (node (node (node (lf 11476885643) (lf 16912449603) (lf 11476885643) (lf 11476885643)) (lf 35737416622097) (lf 990912328639266970) (lf 3350935)) (node (lf 10256524826167014998022) (lf 1515577) (lf 66528037642343) (lf 3457393)) (node (lf 121506572230797) (lf 35738222010417) (lf 64329148555315) (lf 131951596797976)) (node (lf 127005875314855) (lf 114912858300559) (lf 139104597278908) (lf 16643981347))) (node (node (node (lf 43433863536647) (lf 16107880560) (lf 43433863536647) (lf 43433863536647)) (lf 1466419) (lf 139103322218653) (lf 3162443)) (node (lf 7896026202252887867526) (lf 136901614280857) (lf 1925227) (lf 3219847)) (node (lf 10671579287) (lf 15503843527) (lf 66528306159669) (lf 10469810204)) (node (lf 15637815465) (lf 16174948559) (lf 3162371) (lf 138550143057966)))) (node (node (node (node (lf 11208302727) (lf 12483076154) (lf 11208302727) (lf 11208302727)) (lf 7315234859) (lf 133055269986450) (lf 3195173)) (node (node (lf 114910844559497) (lf 16107044965) (lf 114910844559497) (lf 114910844559497)) (lf 4094107701) (lf 1843408) (lf 3375457)) (node (lf 50031738740763) (lf 35738222026805) (lf 59930564993069) (lf 9664200720)) (node (lf 6509764625) (lf 58829979623499) (lf 136905641238713) (lf 131951999451166))) (node (node (node (lf 1812062219) (lf 16241279040) (lf 1812062219) (lf 1812062219)) (lf 1360113478899417102) (lf 1794139) (lf 3424567)) (node (node (lf 12013723795) (lf 138554706460786) (lf 12013723795) (lf 12013723795)) (lf 1396146674501828630) (lf 1612345848116297798) (lf 3391851)) (node (lf 120407194820747) (lf 139100906021021) (lf 13577380161132188991536) (lf 95667712540696)) (node (lf 1417385) (lf 7315529805) (lf 2072701) (lf 14630469667))) (node (node (node (lf 86321394720907) (lf 13825253454) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446953) (lf 1810525) (lf 3473729)) (node (lf 87421443301511) (lf 35737953558553) (lf 13282196226605860028456) (lf 3359091)) (node (lf 121508719730829) (lf 11806492703664571351088) (lf 13651140116928103333938) (lf 86871887822876)) (node (lf 6715398561535624495238) (lf 114363102478478) (lf 1007711) (lf 11677466670))) (node (node (node (lf 113809185431691) (lf 123159932829786) (lf 113809185431691) (lf 113809185431691)) (lf 63225610002451) (lf 138553499295900) (lf 3408207)) (node (lf 84122774184073) (lf 1531963) (lf 13355992207901063921706) (lf 3441021)) (node (lf 2080612369) (lf 15503777927) (lf 112434676543674628493180980) (lf 136349911810076)) (node (lf 32438747488267) (lf 132505178595473) (lf 3293443) (lf 113261912113206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fa2461c4130851 0x149a462c72904b6 0x9843ef48c7896e 0x96438f48c984b6) (w 0xf3a464c8c90e32 0x12fa465c3eb0906 0x1302466c36106ce 0xf7a467c1a7035a)) (q (w 0x10a2468c3e30716 0x23242a148d386da 0x235e38286ae91ab 0x225446cc18f0f3d) (w 0x23760c7879a91b7 0x226246fc6f10c61 0x1962470c89109ae 0x63c3d148e38e0a))) (q (q (w 0x256029809491cb 0x1bba330c60b0cc1 0x239e32e86ef8de2 0x18b2474c4ab0995) (w 0x135c2cb48eb8e0a 0x183438185e091db 0x23c6382870291df 0x1c52324c7050c91)) (q (w 0x1aca479c79f07e6 0x23de26288f58c0e 0x1784478c8f10dd9 0x18b247dc8ed11f3) (w 0x6843aa462d91c6 0x23f601083e091c7 0x1cb247fc7050da1 0x182c30d49018346)))) (q (q (q (w 0x19a437586c88c37 0x142a293c36b0a4e 0x23ac36849038ac2 0x1c3638685e0920b) (w 0x206a483c0e70861 0x21b2484c5b90b76 0x8d2485c86f0902 0x23403f804904e6)) (q (w 0x12600581c300a6 0x1e5211ac4d711a9 0x1e5a139c481090a 0x9ce139887f0912) (w 0x1ca246ac201047d 0x3a486c18f0316 0x18e2487c1b3051e 0xa0430e86398dea))) (q (q (w 0xb8415e4281836e 0x244e192835e9223 0x245612c823d0c5a 0x178c2be83270b89) (w 0x95426d853e922f 0x246e1c584309233 0xa42357c8ff0d5d 0x8ac2ea491d854a)) (q (w 0x11c4421491f844e 0x1522490c833106a 0xcfc40949238a56 0xfec24f49259086) (w 0x24a63de800e924f 0x1be2495c0e30209 0x1a9c352492d8c1a 0x1a0e36c8682925f))))) (q (q (q (q (w 0x100424f49318e16 0x24d62fa878c9267 0x17d43a749378f2e 0x1a9c34249398e8a) (w 0x18fa31ac6350d0b 0x4d400746058c0a 0x1c14349493b8262 0x206c2d7882a927b)) (q (w 0x192e37e864a927f 0x250640985f51039 0x20ca4a1c5e91135 0x206a4a2c87f0bea) (w 0x3a49dc7af1276 0x4bc09987c18f82 0x3a49dc93b026e 0x1ecc00749478fb2))) (q (q (w 0x252e3e2800e9293 0x19ba3d7c7af001d 0x2536312836b0c06 0xf6a4a7c3f5093d) (w 0x1c242f049518702 0x254e1d6882e8e13 0x216a4aac48710d9 0x126a4abc7c10116)) (q (w 0x181c319495988e2 0x257632f824112b7 0x257e4a5808b10b9 0x1ef442c808b001d) (w 0x258e241886e92c3 0x258606c80e312c2 0x5124b2c2d70581 0x1e4a0a2c1470012)))) (q (q (q (w 0x18ea0a3c8590916 0x182c36e463b8e0a 0x18c412049678a86 0x1eae3d5800e92d3) (w 0x18cc4b5c6d90e15 0x25b612086338bc2 0x21ea4b7c60b0c6d 0x25c6418880105c2)) (q (w 0x18624b9c6fd0df5 0xb8444c46098c12 0x171a30cc805106a 0x1ef40e149758b56) (w 0x25de332836a8f7b 0x18923ecc7d90385 0x1692301c1b70c06 0x109c1f146258b06))) (q (q (w 0x25ee20a842c92f3 0x15aa4bec64b0c79 0x12ac286497f8b06 0x1a5637e86949303) (w 0x21024c1c4010f3d 0x169a4c2c5e90bc6 0x160c2d0498789da 0x17ac2f988409313)) (q (w 0x21dc27088729317 0x17ac2f88898931b 0x20d42f68840931f 0x17d42f788989323) (w 0x237c31f49919322 0xacc0ae80ce8c7f 0x208c2de888491bf 0x1bc434049099212)))))) (q (q (q (q (q (w 0x1e4c244886c9327 0x265e1d68454932b 0xcc63b283310fed 0x21a24ccc4d70985) (w 0x3a4cdc7a30916 0x1ee4007499d8f52 0x21bc24287928f73 0x2244242879a933f)) (q (w 0x268e251879c9343 0x128c44949a58f42 0x269e4d28485112e 0x1f163e284850f09) (w 0x7824d4c38b0a9d 0x7c42a741e1835e 0xe442a549ab83da 0x17b445c49ad8a9a))) (q (q (w 0x1b5a4c7c98f112a 0x8c428749af8c0e 0x1c1435e49b1844e 0xe161c283e08d7b) (w 0x1b8a482c9050a7d 0x14c05049b38de2 0x1c1436f404d809a 0x26d629a854a8e0b)) (q (w 0x26de0df81c105f9 0x9ba4dcc19b0ee1 0x68c392426f83e6 0x1c9c0d188329377) (w 0x26fe38286d0937b 0x270637086fd0c79 0x1b7e2e3892d0dbd 0x3a0fcc1f9072d)))) (q (q (q (w 0x21fa496c0ef01d6 0x17da4e1c85d090e 0x430e89c58dea 0x13542cc49c7836e) (w 0x272e0bf87289393 0x166a4e6c5750b35 0x15cc3d149cf8872 0x274e37e86e093a3)) (q (w 0x24e8c9d10f49 0x1b4a2fbc5f90bee 0xa41f045f992e6 0x275e2b885c493ab) (w 0x18ba4ecc13b1295 0xb843ad49db8dfa 0xb843ef49dd85be 0x66c3b749df8fb6))) (q (q (w 0x219a4f1c82f13c3 0x1ffa4f2c8970906 0x226a4f3c8050906 0x11624f4c86b0906) (w 0x120c42d49eb8282 0x19424e1c9c30902 0xb944e7460b8c16 0x273e0e784c48ca3)) (q (w 0x20ba257c1b5095d 0x192437c49ed864a 0x181c32049ef8622 0x27be4f7897493e3) (w 0x14424f9c3ab07c5 0x150a4fac05300aa 0x14324fbc3f304b6 0x23fc33e49f98a56))))) (q (q (q (q (w 0x181e303865e8cfb 0x23fe24184850f21 0x23fc42e848b0f2d 0x27ee13983ab11ff) (w 0x1b5a4fec5710ba5 0x14ac2e946078c0e 0x1ce4242874e93ff 0x280e170878c9403)) (q (w 0x281640284850f11 0x2162503c27d0abd 0x1f14007496392c6 0x282606e842a8f8b) (w 0x1c52505c4d5072d 0x1ca2506c75f0332 0x276c3704a0f830a 0x276e0d1878c8dc3))) (q (q (w 0x1e1a508ca0f0f2d 0x1e72509c7e9090a 0xc3a50ac893090a 0x1b64361497d92fa) (w 0x176415a85d2942f 0x27c64f886b29433 0x140250dc27d0621 0x1bf435f4a1d8402)) (q (w 0x252c24187b88d7f 0x28861fb83e0943f 0x1b02511c5130bb1 0x13f4360c6e30de2) (w 0x182c18746e38ab2 0x289e0cf8724944b 0x255a267c1c5099d 0xf0c047895f0902)))) (q (q (q (w 0x144c2a449579386 0x224424188609453 0x1a2637a86889457 0x1bd433b4a2d8cca) (w 0x28be1fd84968cef 0x1cba518c3ab08b9 0x964519c7f104ae 0x23245194a35846e)) (q (w 0x28de28a85c89467 0xf8251cc2e51081 0xdd42184a3b86ee 0x28fe209845c947b) (w 0x1ac2520c5150a81 0x241412046f18de2 0x290e1c083e2920b 0xf7a522c3f5105d))) (q (q (w 0x3b42164a4780a2 0x292e1ba83da9493 0x2102526c82f148a 0x293e2b885730b42) (w 0x120424189531065 0x2946218883092a7 0x8f2529c3830865 0x2956160863f8c7e)) (q (w 0x16842d382b10b19 0x2966061842c94af 0x294452dc38b093d 0x120c1ba882e94bb) (w 0x29744188a51106a 0x254c045897894a3 0x12143c687b3125a 0x294441a8483105e))))))) (q (q (q (q (q (q (w 0x24b44a9813f08ba 0x1ecc41a84850f1a 0x114452647b394a2 0x1ecc1e183750852) (w 0xcac36f855c92a7 0x1b7e2ef85dd04fa 0x127c36f8391149d 0x104c41f834d1026)) (q (w 0x10fc490845f0812 0x1ecc239876b091a 0x122c3c680f10ff6 0x24865288953105e) (w 0x24844a9ca5b0851 0x7cc17d49218f66 0x248424d87b292f3 0x248631d86d08f67))) (q (q (w 0x1682526c9f10581 0xa9417d4a4f8ae2 0x120424f883494a3 0x20d452287b31066) (w 0x1ecc41984870902 0x259c31b47b39062 0x1cf639e800e8c6f 0x183630686f90b91)) (q (w 0xdac00089c50cc9 0x9e413d89c692cf 0x6e60dc800e938b 0x29763a484870e99) (w 0x216252fc4a10ad5 0x25340db495592aa 0x29861c8849e929b 0x298e43681170ee1)))) (q (q (q (w 0x29960e7863f0585 0x299e3ed82df0e7d 0x2254402825914c9 0x120c4494a658fd2) (w 0x17d44214a6990c6 0x1a9c36d4a6b8bce 0x29b6209842c8db7 0x1162537c3ab07b5)) (q (w 0x11c42eb4a7188e6 0x29d627985a094e7 0x15ba53bc5d70fed 0x23c42cd4a798516) (w 0x23c62b9859b8bc2 0x112453dc6950e0d 0x179c2328a7d8bc2 0xe8c4b34a7f8902))) (q (q (w 0xe2c26843a38736 0x12ac2b44a818722 0x115402c83b69507 0x18343494a8588b2) (w 0x145427e46938892 0x13842a74a878b5a 0xe84088844c9513 0x8bc29a4a8b8b72)) (q (w 0x1a5a546c54f0a92 0x140c22486c30db2 0x119422646c38742 0x1645234a8f8b5e) (w 0x2a4604383e0948f 0x14fa36dc6db0d49 0x1f9a549c4db04be 0x16ac2d787f30826))))) (q (q (q (q (w 0x2a5e0c787de952b 0x14f254cc18d0e31 0x17c02e4a9b87d6 0x2a7e0c18764953b) (w 0x1d92550c7070bc1 0x119c3fb8aa3867e 0x117c2328a7708ca 0x1bec37e870694ef)) (q (w 0x170c37ec5e10df7 0x19be337836a8e0f 0x1e1a552c6f90b89 0x126c3f44aa78312) (w 0x2a9e553873e9553 0x12fc2f0896b0d65 0x1cfa359c7f109ae 0xf9424b496b81d2))) (q (q (w 0x2ab60d087de9557 0x15142d04aaf8e7e 0x1f7c19287dc8a8b 0x14f435784be9563) (w 0x1832357c4d707d6 0x1f7c3ee8703064a 0x18363c3834d0bc2 0x1bee2f086fb0b91)) (q (w 0xc54381c60b0e1d 0x198c32143158bc2 0x178415f870f0c87 0x10a4014842c8cc7) (w 0xf7c01283da9567 0x1e1c1a68ab0956b 0x14f436d84949563 0x2ade07187868db7)))) (q (q (q (w 0x1e1a55cc6430585 0x178255dc719010e 0x1b6636c870b8e16 0x169a55eca970f0d) (w 0xfac2a04abf85e6 0x2b0e08f83149583 0x1b5a562c18f0f0d 0x1bd433246d78db2)) (q (w 0x12fa332c36b0d52 0x7bc2d346d989ae 0x1332563c4e9099a 0xdaa564c4e903ae) (w 0x13842d046698cd2 0x2b362c185d29597 0x3c49680dd154d 0x68c3ef47a98f52))) (q (q (w 0x1a9c386492d8e32 0x28a352c4950d4a 0x128425f4acf805e 0x2b4e08f844c95a3) (w 0x15a2336c66d06d5 0xaac2c74ad58942 0x167256bc5690ade 0x88c29348f991f2)) (q (w 0x13140f384de95b3 0x68c55d44df897e 0x37439f4abb831e 0x1f7256dc439085a) (w 0x44608f81111546 0x1f7a516ca2d06d5 0x1a9c34c4add8336 0x1a9e38185e08d33)))))) (q (q (q (q (q (w 0x1fb2381cadd0ec9 0x16c1da46b38d66 0xc4256fc50d0a16 0x1b643f846a78d4e) (w 0xba44b54ae18fda 0x1ac24b5c7df13be 0x1fc457088cb1326 0x264e2e987f68d63)) (q (w 0x112a570c45f08ca 0x10a253dc5e114f6 0x13842a44ae38702 0x24c649885e095cb) (w 0xa52256c1b50959 0x6bc0ef42958366 0x12c60da84b083bf 0x852149c1b30525))) (q (q (w 0x6c410b42158362 0xa460d98290842f 0x9ca48ec1b31239 0x6a4101495792ae) (w 0x23b62f588ec8407 0x15fa26ec4b509b9 0x16c448b457f8972 0xdce1b08372922f)) (q (w 0xe9a1d4c3630751 0xd8c1d243a786c6 0x8160d48204874b 0xa0a2c0c4b90b01) (w 0x69c0ea42838356 0x14a625b852883ab 0x103a292c4b70a49 0xd94208440f86ca)))) (q (q (q (w 0xdc61b083708823 0x1292253c1ad094d 0x6b425444a5835a 0x19462f686508953) (w 0x2462547c481151d 0x6ac14049198bd6 0x29fe2d78a7e8503 0xe8a48ac5f31229)) (q (w 0x16bc34943a386c6 0x1abe2f886ae8d27 0x236dc5f10db5 0x180400045ff8bfe) (w 0x17ee2fd80008c03 0x6da000c5fd0001 0x187c0db45fd8c3a 0x187e31081b68c3b))) (q (q (w 0xdaa0dbc623036d 0x19ac1b546218cce 0x178638785e086d7 0x183a311c6f50d51) (w 0x1bd430a460f8dea 0x18a637a86288c2b 0x188230ec6f70c39 0x1bac35d46218dee)) (q (w 0x17ee37585fa8ccf 0x19a230fc6eb0c3d 0x1b3c00046698dd6 0xdae367836a8003) (w 0x19ca309c69d0c25 0x1a74346466b8d3a 0x17fe34e85fe8ce7 0x1802336c69d0cd9))))) (q (q (q (q (w 0x6bc00746018cae 0x6f60de800e835f 0x3a0dac1b5001d 0x6c400741a5834a) (w 0x6ce0d9800e8363 0x3a0ddc1bb001d 0x1e1400746578f6a 0x1a763e4800e8d1b)) (q (w 0x3a354c7d5001d 0x1d8c00746bb8fa2 0x1bae3e6800e8d9f 0x70a007c717001d) (w 0x2c0e14007800e 0x3600681c28017 0x12920e1c367094d 0xd9c25444a586ce))) (q (q (w 0x70e25981c2894f 0x129a252c4b30949 0x17a448944a78966 0x8d62f582348953) (w 0x24720eec1dd0521 0x1c0d944b38592 0x45c3b246f58016 0x1c3e47786588def)) (q (w 0x1e1a38bc6d70a81 0x1541dc476386a2 0x14ca3c2c3e107b6 0x180a3dac5d70462) (w 0xf9424f47c9865e 0x1f4634a8aa08f9b 0x10723eac40915a9 0x18043474913818a)))) (q (q (q (w 0x34003899c8d1f 0x10242b64ad58016 0x2ba6068817c95cf 0x1bea52fc27714bd) (w 0x1bee3f787f10a2a 0x10b238bc5150e2d 0x102422c4aeb81d2 0x26cc3404aed821e)) (q (w 0x1a41b783d28d03 0x2bbe37e85c680d3 0x1a4a578c1970fbd 0xf3a349c5150742) (w 0x14da579c53d0cfa 0x142c57ac5110456 0x136c110894c95ef 0x14f42a085c5122e))) (q (q (w 0x1b2a48bc6d10df2 0x2672365c5250cda 0x2be62168ab3017a 0xbc3ed80e50209) (w 0x4d43ee899d04fa 0x1644ce4afb826e 0x2acc22a8459017a 0x39c4ce4afd885a)) (q (w 0x14844a64a099412 0x4ec4ce4aff8a46 0x145429e4b01827e 0x1ed63da85d29607) (w 0x1692582c4090859 0x15cc4c94b078ae2 0xad42c549938ae2 0x10a2584c5d30bb2)))))))) (q (q (q (q (q (q (q (w 0x2c361b68b0b8812 0x2c464658b0f8892 0x140c27e821f0a51 0x2c3e58783ce9627) (w 0x112258aca2d0821 0xe8453e4b178742 0xdce00b837294fb 0x2c661f583d11196)) (q (w 0x1f7418e821b0625 0x15dc53b85d7036e 0x16d43d387eb0ae2 0x11042ac421b88be) (w 0xe8422184a50436 0x19b433886ab1632 0x150426b84db0c42 0x118c3f087eb0a7a))) (q (q (w 0x178430583eb08c2 0x1c3434287091366 0x86e2da88ef0da2 0x1372220c3eb0d49) (w 0x110e2cd859703d6 0x1c2437784a30aaa 0x19a435c86c91626 0xe8453e840b0c42)) (q (w 0x13762da8aa10d7e 0xd443ee827d0fb5 0xe8425184fc8aab 0x1a96289852b0fde) (w 0x29de00b86010ce9 0xf4458c840d008a 0x29f4280844d1196 0x2a8435f86950742)))) (q (q (q (w 0xfac2da870d0d0a 0x103401f8a76808b 0x113446583d11632 0x29de1f585b50892) (w 0x5d2589c0e30859 0x1e1c03a83d30036 0x103422383a31626 0x1aac25285590812)) (q (w 0x11453b839b0cda 0x1fac29e859309ae 0x1cfc21a87a70fc2 0x26cc2f0861b0872) (w 0x1a1455086950e12 0x16d447786d10e1a 0x16d4352404587d6 0x2c4c0b7878680eb))) (q (q (w 0x102422683d1081b 0x1c3453e86950d0a 0x1122223c3a11542 0x16d438646a58812) (w 0x1d941a085d494ef 0x1f7c2cb819b0ae2 0x9b413584d515aa 0xfb438c854d0a92)) (q (w 0x24bc377849507ca 0x16d43fb8a770e12 0x12541f384dc9633 0x150c0f4859889bb) (w 0x135c2524b1b89b6 0xa6c14f855b0b32 0x19b43558b1b036e 0x170c4ba85230a42))))) (q (q (q (q (w 0x1bbc4b989af086a 0x2a8438584411366 0xa6e1f585730e12 0xa6c58ec5150b85) (w 0x2a844b984650ae6 0xdec5858558963f 0x135c2c987ed094a 0x1aac46382230a86)) (q (w 0x1fac334866d0d92 0xe6c5884b0b8fc2 0x1f9421a83eb1616 0x1a6434284470fea) (w 0x1e9c58f87091366 0xfac53b87eb0fc2 0x1f9402284390e7e 0x1fd438589af0882))) (q (q (w 0x2c24289821a808b 0x1fdc022845f0aa6 0x1f843d387f5163e 0x30421040458fd6) (w 0xdec10dc4310852 0x2c4656f84af1617 0x2c7e3f287f70a56 0x25d4590ca971561)) (q (w 0x25cc2a98b1f0ae6 0x1fc41e187f51542 0x1b242924b1f8fde 0xdec27184ca8a4b) (w 0x2c7c24984469647 0x10fc3f284390e7e 0x2c6258fc7f5008a 0x28a258cc7f70a56)))) (q (q (q (w 0x15cc2cb85c309aa 0x25cc38486ef1632 0x24bc24a83e51542 0x14740db4a2994ee) (w 0x170c4ba829f03d6 0x15cc478866d0b2e 0x1fbc53e84dd0816 0x2c7c24a83e71452)) (q (w 0x2a8449786ef12e6 0x1f843f58a770e12 0x1143f887f50f4e 0x137607481de8817) (w 0x1d42588b230fd9 0x1d63fb85530a56 0x154c03a8b090fed 0x117c55086bf0fca))) (q (q (w 0x1143f8840b08ca 0x1d61bd84ca808b 0x135c3f6840b8956 0x26bc3f7853d09aa) (w 0x28a61f5870b088e 0x28a253bc0e90861 0x2c6621c873f0a26 0x112c2ea81110f0d)) (q (w 0x10c4204856101c6 0x12ac359836d0852 0x2a8434a87f70942 0x1fc41f584470fde) (w 0xf0c22387ef15be 0xfac21c873f087e 0x1fcc3f287f11632 0x10c2088c7f5008a)))))) (q (q (q (q (q (w 0xb6c2cc4b1986f6 0x78c0ea81b70afa 0x135c1b784c10a86 0x1e9c3f587ed0d66) (w 0x26bc38486ef0de2 0x2b7a0eac7f10e16 0x129c0ea81e38956 0x188433686270d56)) (q (w 0x28a428985230a42 0x1f843f584470fde 0x1f9421a843f0786 0x10e439f80450fe6) (w 0x4443f883eb0fea 0x7561d087ee8223 0x1e1c08d868b0821 0xf9c589844d06d6))) (q (q (w 0x2a8422384090d2a 0x1f843f583a114fa 0x111e2558b228237 0x1042313ca970c19) (w 0x144c3134411816e 0x46c3f7852b0fee 0x46e21a84390e7e 0x189e1c6838b0a91)) (q (w 0x1e1c359c0e30861 0x2c7e3138a29952e 0x44408d84390e7e 0x4463fa80450fca) (w 0x46e54784110891 0xdce1e88373079d 0x1f7a208c1110881 0x12fc26c81b7065e)))) (q (q (q (w 0x1aac08d84a7078a 0xf9c1b5866d0d16 0x172424a857d0af6 0x1a544b9892f0b86) (w 0x1c24550870d0de2 0x14ac22387f70fda 0x1e9c3f087eb09ee 0xf5208dc5130fe6)) (q (w 0x2ab425e873f081a 0x108c2cb8b230fda 0x2dc25083e7162a 0x24bc22684fd092a) (w 0x1bbc34a86bf0d0a 0x1c24550870d0812 0x46c3f783a114fa 0x46e3f087eb0a26))) (q (q (w 0x167458f835114cd 0x2a5c26a87870fbe 0x12541f287f50a92 0x1c2438686ef125e) (w 0x44420887f10236 0x2b5a088c7f5008a 0x4443f2411b8956 0xf16255850a8223)) (q (w 0x1fba1f3c48f0221 0x19c41b983a10816 0x144c29e84d50c42 0x102e3f687e10fd6) (w 0xdcc0ea83c303c5 0xfac21f87ed0816 0x1fac31086710fe2 0xa842bf41d58fc2))))) (q (q (q (q (w 0x135c476840b8b3a 0x26bc1b586e503aa 0x1c3438586ef0d0a 0x1f843f587f10e12) (w 0x119423084630fea 0xf9c02287f30222 0x13f42508b2283ab 0x144c22387ef0742)) (q (w 0xdec0eb84d0881b 0x2b542cd84e513be 0x2b841a183410ae2 0x2a8435f840d0bb2) (w 0x1fdc233876508be 0x1143f987f508ca 0x103608881d507ce 0x42a205c40b0b2d))) (q (q (w 0x25ac174873f006e 0xf3a208c2d70fbe 0x1b9420584bd0922 0x1fbc1d084fd06d6) (w 0x1f843f585130a56 0x11943fb846108c6 0x2a8435f87090dde 0x19c63f6870d0d0a)) (q (w 0x1fd40d184110e31 0x2b842b8859b0fbe 0x1fd40ea840d0ce2 0x1f941f380450222) (w 0x4461bd84d0808b 0x75614285870ad5 0xf9e38486ef0885 0xf9a206c12d08b5)))) (q (q (q (w 0x26721f3c6210d72 0x8842e244118182 0xa640db85230a82 0x19b435584a50ab6) (w 0x26cc2b988f11636 0x2a844b987090dde 0xcca221c70b135e 0x245c1ae829f0442)) (q (w 0xcce2b988f10b8a 0x11be334869b08dd 0x156c2ac80b9081d 0x11641d88af88ce3) (w 0x15cc1f3468b88aa 0x12ec29c87e10fd6 0x1ae607384328d37 0x1fcc20984471509))) (q (q (w 0x117c3fa83c30d36 0x11ac02287e70fca 0x10c1d4469b88d2 0x12f425183d3079e) (w 0x19e434484910ce2 0x15cc2cb866912ee 0x1bbc4d987e10fd6 0x11ac38686850e12)) (q (w 0x1ae439f43a988d2 0x12441e7818906da 0x1640988787133a 0x115422c8399025a) (w 0x11b43b2845f0826 0xfac1d483e68d13 0x11a423587e10fd6 0xea43f643e78ae6))))))) (q (q (q (q (q (q (w 0x1a243f987f50d36 0x1f9c3f2870d0d0a 0xccc2a043a9808a 0x110c33485150ca6) (w 0xf9c1d487f111da 0x11a434487f30ae6 0x1f843f5846d08d6 0x1143f387f50f4e)) (q (w 0x1c2437788ef0fca 0x1c343428aa112e6 0x11ba199c70b135e 0x13f42ba839d15ba) (w 0x2c8c3f684a30ab2 0x1fbc2588a850812 0x1fac58485130a56 0x117c3fa83c30fc2))) (q (q (w 0x1afc38489b30fca 0x1f9c19987f71542 0x1f7a1d4c553008a 0xf041f3c54106ba) (w 0x1fac2cd8add08de 0x110e38589af0fc2 0x6dc26b866b06e5 0x11bc1dd87df04ba)) (q (w 0x14f42a084db15ba 0x110c2bb89930a26 0x117c3d387e10fd6 0xfac38589af0d0a) (w 0x144c1f343738e1a 0xfac1b989cd1612 0x1fd42a983a90fe2 0x26bc38486ef08be)))) (q (q (q (w 0x11419987f70e16 0x3bc0738aa68667 0xea621983738f52 0x12441e783bb86da) (w 0x115422c839900b2 0x1a1419987f30826 0x1f9c3f2845f0e1a 0x104c57e4333808a)) (q (w 0x26741bd890687cf 0x10544ce44438762 0x11a61d8868b120e 0x14f42a183c115b1) (w 0xdb421843c189ae 0xcce247833288d7 0x1f7a237c6670d91 0x25cc2cd85c706b2))) (q (q (w 0x1d8c4ef46539542 0x10a2333c59b152e 0x104c2238a8d098e 0x28fc09a847e898f) (w 0xdcc1d8868b0cd3 0x131c256866b885a 0x15cc3f984130ad2 0x12342df86530ae2)) (q (w 0x1c34497849507ca 0x194e2718922898f 0x194e32984b11645 0x42c344c183156d) (w 0x2a1423a80370eca 0x1fbc25185590812 0x165c16b84d51246 0x1bbc4d987f50b36))))) (q (q (q (q (w 0x1fb4556873f0e12 0x1c0a2cdc5530ca6 0x1a6e4ff868b88ea 0x1d9422d815315f5) (w 0x13f456e855f0732 0x175c2898409082a 0x2ab439f8b09150a 0x128c34587ef0aa6)) (q (w 0x166c2b8869b0fde 0x26cc2a986530fda 0x166e55086bf0e12 0x12b4329c37b0851) (w 0x15c434d85690d73 0x166c3f984130cce 0xfb438c84c70fee 0x1c34497849507ca))) (q (q (w 0x1fd41e184410fe2 0x1143f387e50666 0xcac13e89ee898f 0x4d40a187650fba) (w 0xec43ed845d021e 0x10b4559899d01d2 0x15cc21c873f15b6 0x1e1c2028a988657)) (q (w 0x77c01d80e3072e 0x241c21884d101d2 0x10e439f837b09c6 0x26741be84688077) (w 0x1cfc195841508a2 0x144c28583b10872 0x19c2195c5730b86 0x1fbc251851b145a)))) (q (q (q (w 0x26cc4b985c30656 0x1fb425787091542 0x1fac3f985730076 0xee21a87e70fc2) (w 0x2af2195c3b10cd1 0x11a621c873f1626 0x1f94199803b0826 0x1fd426380450fce)) (q (w 0x13440f684dc8077 0x138c4d689070862 0x10aa26ec52b06f6 0x2c2228dc6271412) (w 0x142c1d8851b08a2 0x137629584dd095e 0x156c33880b90d1d 0xf42c981d30ab2))) (q (q (w 0x26743ed84bf098a 0x10a455980e906da 0x1e9c3f08adb085a 0x2e621c873f086a) (w 0x17f41ce851f09f9 0xf430085f70cde 0x1f6c4ce827f0396 0xdbc21880e901ce)) (q (w 0x15dc25f84c106da 0x10542ac855f0b26 0x1f843f580b90812 0x1cfc3f384350f4e) (w 0x2e63f684a30872 0x1bc44d986bf1646 0x1fbc25887091542 0x1cfc3f287f309ba)))))) (q (q (q (q (q (w 0x1f9c3fa84c70872 0x9fe01d87f7008a 0x2c4c23a8a9f0f0d 0x1fdc13f841307ce) (w 0x1143f387e50076 0x1fd426384390e7e 0x14f426a80748077 0x10c203ac50b0a26)) (q (w 0x11d41bd87650d12 0x164c29e85131612 0x110c03a84a10ab2 0x1cfc3298409082a) (w 0x1f943f987f50872 0x232c1b9846a80eb 0x144c28583990762 0x1fb425784d70a7a))) (q (q (w 0x13dc14d87f700ea 0x1f943d387e10fd6 0x1fd426380450fce 0x26bc34287091366) (w 0xfac199870d0e16 0x1d63f9803b0fe2 0x2af213fc5731639 0xdec514429b81c6)) (q (w 0x131c21c873f0fca 0x1d43f780b90fea 0x131c02287e50fe6 0x1c244d986f10fea) (w 0x28fa03acaa10d7e 0xe643b280b9826a 0xdb43c388cb0306 0x10b42148b1306e6)))) (q (q (q (w 0x1c3434280750826 0x1f9c3f2803b0fe2 0x131c21c873f008a 0x2bd41e2403b8fea) (w 0x2040be40458956 0x1d9438c80df025a 0x2ab40cd81a30e7e 0x133203ac7df0f0e)) (q (w 0x85a199c4d3071a 0x27fa10bc22b00b6 0x2b7a1b9c52b1206 0x14ac4ff839d8ac2) (w 0x1f741a68ac48887 0xec3f987df0b6e 0x131e1c3843088d7 0x11aa26ec37d0861))) (q (q (w 0x10a21f3c7e507ce 0xda4205446b8c4e 0x180c36686e9118e 0x167411181e90542) (w 0x26bc377854311da 0x125436d86a30d42 0x1a2c3fb41e989ae 0x1a2c1f343698b62)) (q (w 0xec3f985ab0fee 0x166e13b82be8a37 0x28fc28286270751 0xcac56b847f026e) (w 0x12343fb85ad0fde 0x14ac23543a98826 0x15a42e5862688d7 0x104c235837b095a))))) (q (q (q (q (w 0xea620983a90852 0x28fc1cc83bb0d61 0x2b5c23f84a1026e 0x16b43f786530656) (w 0x104c24687f50fee 0x13ec27c86b08657 0x1e9c3f581e90db6 0x1fc43f684d707d6)) (q (w 0x2bcc27c87ee8777 0x28fc1cc83b10d62 0xeec56d899d0286 0xdf41bd87ed09ae) (w 0xcac2df842906da 0x104c1d487f107d6 0xda43ee851b0aa6 0xec3fa83e708be))) (q (q (w 0x1bbc20541438fca 0xf0433686d50dce 0x135c0f4846308c2 0x129c1cd86648657) (w 0xfac26b86af15e6 0xfac234832a86d3 0x194c23587ed0fe2 0x1f9c3d387e10fd6)) (q (w 0x15aa1d4c7ef0fee 0x14bc56a8587050e 0xdec4748adf09d6 0xcfc0b343c18956) (w 0x1d9438c813300be 0x16f43ee8add031a 0x38c3c385af0fee 0x105c2188907133a)))) (q (q (q (w 0x1cfc3f385b50fe6 0xe742e943e78872 0xf9c1b683690a26 0xf043f6832b086a) (w 0xea422187f107d6 0xf0c3d387e10fd6 0x16f43ee87e50fea 0x16bc3fb85b50fe6)) (q (w 0x50c3f385b90fde 0x15842ea432b8076 0x11ec56f833f0753 0x1cfa1f3c52b08d6) (w 0x7a421c84310536 0x1e9c3f583c10fda 0xf9c3f8845f0fea 0x12343f987f70fde))) (q (q (w 0x17542b18ade83d3 0xcfc10981330636 0x267420b8ada8537 0x10d41b485130536) (w 0xdf423d87ed0776 0xfac0f4836d0782 0x1f843f583e70fe2 0x1f7424687f50786)) (q (w 0x1fbc2d787f70b7a 0x1f9c2da87f30b72 0x117c3f2803b0286 0x324063403b8656) (w 0x7a61d48ade8287 0x12a214dc4010939 0x1a92195c25f05ce 0x14543f743698732))))))))) (q (q (q (q (q (q (q (q (w 0x23243f6854111d2 0x100c1c8838b046a 0x97c1af423587ca 0x15f42bd8aff05ce) (w 0x14f21d4c5c90b8e 0xf061f483bb8a42 0x25d21f3c03b1551 0x117c23983310dfa)) (q (w 0x1f7c01d87e907ce 0x1fdc3f985730b56 0xe2c10d43318fea 0xec49987e88817) (w 0x11a6205849e8887 0x170c3f785131621 0x1fc4550897304fe 0xcc41f3845f0886))) (q (q (w 0xf0c3f985ab0ae6 0xcc63f287f70fea 0x10a211ac6d70469 0x127c1c58235152a) (w 0xcc43fa89330fe2 0x1fdc01d87e90fca 0xcc62718a8c846b 0x2406183b708b5)) (q (w 0x1c621f3ca85083e 0x11dc3b2840315e2 0xec3f4849f0936 0x37c208403b846a) (w 0xec41e8806702fa 0x4b422c845b0732 0x66c0d087650e7e 0x14340fd830e846b)))) (q (q (q (w 0x1f743ed851304fa 0x2ac41a683510c1a 0x1046550864b0f0e 0x80e30f862b0405) (w 0x295a221c0ef098d 0x1cfc0718431071a 0x1f9401d8787155a 0x7cc2d344c78fd2)) (q (w 0x16241168ad509d7 0x27fc27085d90a96 0x24c411a44f98a56 0x1f7c27c87f107d6) (w 0x85227cc03b0f0e 0xec41138add1546 0x14ac2ec850b0a1a 0xfac11a87de89f7))) (q (q (w 0x1c2c34184fb0fe2 0x1f9c3c384f9095e 0x1f9c3f484c70d16 0x6fc0f689b4846b) (w 0x13341a8802b03be 0x157a263c4e10996 0x1f6c13e831115da 0x2ac41a683510fba)) (q (w 0x26cc32584f98f0e 0x1fb425187091542 0xfac3f884c709f7 0x1fdc3f787870076) (w 0x7141ae82bc8a37 0x17143ef87db0aae 0x2ac41a884f9099a 0x14f42a084d50f0e))))) (q (q (q (q (w 0x26cc3258973135e 0x1c24550870b0c0a 0x131c3f787f10a2a 0x146c3fb87870076) (w 0x1fcc3fb87ef09f6 0x8d425887e90fce 0xae01581de898f 0x132a27cc34d0aa9)) (q (w 0x168a015c4cd0056 0x2b5429984ef05f2 0x175c2e983410462 0x1d94204855d0ae2) (w 0x2c0439f819b08b2 0x1d455684f90fbe 0xec38489b30f0e 0x1f9c3f484c70fe6))) (q (q (w 0x9b438c4075846a 0x13840d1854b0056 0x183437d87df0a26 0xec3c38ab106a2) (w 0xe5a263c7f708be 0xe242768037080a 0x5f439f871901c6 0xc02a8aad0346)) (q (w 0x43c204845d076e 0x1f7c3ee83110abe 0x2ac41a684f90df6 0x117c3c3803b0786) (w 0x192c38489b30946 0x131c3f787ed1542 0x12c403a868b0fee 0x1f9c3f487f3046a)))) (q (q (q (w 0x16dc1a687dc80eb 0x1d63f9878700ea 0x2b1c2d382cb0055 0x2a5c3f44235899a) (w 0x139c265407580ea 0xe260f98ad48597 0x8d2263c13108b1 0x9dc16a423589c2)) (q (w 0xbbc2d144fb85ae 0x14f43f8451b8b12 0x295a2aac4d509da 0x158e24f85578722) (w 0x1f9c4ac803b00ea 0x26cc2ac407580ea 0x1024589460d8e12 0x1284556855f0e7e))) (q (q (w 0x26cc3c3841109f2 0x11943f985b50e12 0x1f943fb87e900ea 0x10fc58587e48823) (w 0x2a5c20844f980ea 0x135426144118fd2 0x199617785a48c57 0x176215ac2b50b19)) (q (w 0x19a629786678686 0x152a336c2f9155d 0x14ac27784eb89d6 0x1a2601a810a8ce3) (w 0x2b52345c52b15bd 0x16842d385890cda 0x144c297853d09aa 0x1a2c3f883eb15be)))))) (q (q (q (q (q (w 0x1b441e1843f095e 0x1fcc03a85b511de 0xec3f4841109f2 0x10fc1c6821a8823) (w 0xec3f28a5700ea 0x1a3e20089228cdb 0x1f9403a843f08d1 0xd0c56a44118822)) (q (w 0x86c3f2469b8682 0x11bc29446a186da 0xefc29d821f09be 0xf3c25f84fd0a06) (w 0x2a8434286f10d7e 0x128c350870d0e12 0x19b42df84f90fda 0x1fac20887ef0742))) (q (q (w 0x16d421f803b0b22 0x1c2203ac7f300ea 0xe34217421f9366 0x11be1f2854c8823) (w 0x199226fc38d0851 0x104c26f44f98b0a 0x1542332c7e50a77 0x144c2ea466d84d6)) (q (w 0x1a6e34d87028d43 0x1f6a351c3eb1605 0x344352c2c90cc6 0xb5c2b6841104ee) (w 0xbdc557441180ea 0x59c37b46af95aa 0x26c410582290fba 0xe64357810f0a1e)))) (q (q (q (w 0x1044204844b0892 0x15543f784790a26 0x10fc3f883eb0d46 0x1b443f287e908ca) (w 0x16bc386869911de 0x29d42d284d50fee 0x104601d84ed0076 0xfac2a1835b0fbd)) (q (w 0x155427687f08aab 0xec20885710b8e 0x1be436887e908ca 0x1fdc26a85af11de) (w 0x15c459085c68823 0x23bc37c84110b42 0x1fdc23285af0076 0x104c33544118fd2))) (q (q (w 0x1fa420887e70aab 0x9dc352466b80ea 0x19ac1bd84ad0ade 0x34429d85a705ae) (w 0xec2098429085a 0x1f9403a84110fce 0x15562aa87e88cd7 0xe22351c0630141)) (q (w 0xe262a4854f0a5a 0x1fbc3f385550fc9 0x104433587f70b5a 0x1a6c350441180ea) (w 0x11ea2aac6d10a7a 0x160c56685d5067e 0x19ac29786ae8cd7 0x16e42de87ef0fba))))) (q (q (q (q (w 0x169453a87e90fce 0x155447786650b06 0x135453a87e907d6 0x104403a85830b42) (w 0x14c42ea45558076 0x1fc4357869b0ccb 0x169453a87e90aaa 0xec03a84110b06)) (q (w 0x15a4489856a8823 0x1a6e53084108aab 0x10a2350c0af0bfd 0x170c28983c3073a) (w 0x1d42b888ef0df2 0x170c28a87ef14b6 0x16842b888ef0df2 0x1fdc01d84110d36))) (q (q (w 0x296c461439d8fca 0x1a9603a87e50d37 0x1f9a1cec411073a 0x1fdc1ce85af0d4a) (w 0xe24546439d8822 0x13b42d085a70b0a 0x1d41ce87f10802 0x126a1c4c03b0822)) (q (w 0xe26208838908be 0xe7625386230bf9 0x160c352ca610b41 0x104401d80750d5f) (w 0x15c42d1403b8712 0xe261c084ca80eb 0x10c2208c22b0429 0x10a2358c38311fa)))) (q (q (q (w 0x1fc1f146c986ea 0x25dc33b83a68db7 0x19de1ba821a874f 0x25d2372c05307bd) (w 0x97c30146e78ae6 0x72c260425d84ba 0xe341ed41cb89b2 0x13661d783de84bf)) (q (w 0x14f237bc4171491 0x23bc2e186d10b26 0x230a37dc5150dfa 0xfdc525470386ea) (w 0x1d8e20b842c8e33 0x1e123b2c1f30a9d 0x14ac4d647a786ea 0x1f6e1ba87e48f53))) (q (q (w 0x131a3eec4e70b41 0x30457144c78832 0x15723f5c3810862 0xbe42d347ed8ae2) (w 0xb2a3fac4e90fdf 0x7b40ef42cb86ee 0x1fde1bc83e083db 0xf82463c12902f9)) (q (w 0x2aec3ef47db8fb6 0xec3f187e90fb6 0x24b401d87e307f2 0x105c21447db8fd2) (w 0x253c3f148fd86ea 0xa0a01dc7db0076 0x11c424e47db8c72 0x240e2c485a4893b))))))) (q (q (q (q (q (q (w 0x244e3f485f50fbd 0x245e200803b093e 0xec3f885f30fbd 0xee01d8913122e) (w 0x2bfa3efc60b0625 0x112a489c57d0af6 0x18642cc4917822e 0x163c0e08536925b)) (q (w 0x9c06081ae925f 0x25ae1c184309263 0x20224bac1290f55 0xf6422e49938a2a) (w 0x203a4cec4150866 0x12ac28842e985d2 0x1c3e38784a89363 0x294c1c1845307c5))) (q (q (w 0x25d6095897488a7 0x28da4e6c5b10ff1 0x94c2fe49df8b5a 0x16f456949ef849e) (w 0x93c12981b69413 0x3400587aa9453 0x28de0c787fa945b 0x7b6011824903d9)) (q (w 0x1e22124c0071459 0x63c3c44a2d8316 0x1e2451b88049493 0x294e04683e2946f) (w 0x28b638d8a2d0ff5 0x28a237c51308dd 0xe540554a5b871e 0x8b411785d894cf)))) (q (q (q (w 0xa1c2c2856a951b 0x1f563ea8a86951f 0x1e5a54ac22d0a99 0x10b254bc7750302) (w 0x246c5374a99817a 0x2a8e0cc875e953f 0x2a9e47f896b133d 0xf7a554c3f911fd)) (q (w 0x2ab655488ff00fe 0xf761c1808507b9 0x105454c845d04e5 0x1f12557c99f04e6) (w 0x267c1ee8aaf155a 0xf821eecaa911fe 0xf82556c383010a 0x267c47f8aa906ea))) (q (q (w 0x2abc1ec8428955f 0x267c55687c5082a 0x9cc1ee83ad1552 0x3cc3e243dd91fe) (w 0x1eca554c99f01da 0x10a44cf4aaf8342 0xe0c54c87c49563 0x280254cc4591562)) (q (w 0xdd45584ab7833e 0x156a558c8ff133e 0x26fc29e4abb84fa 0x1e8c4e884d70ab2) (w 0x1f124dfc5df0bba 0x28124e8c08d0122 0x267a55ec349039e 0x1f12562c8ff06ea))))) (q (q (q (q (w 0x267c1ed83ad0d62 0x2b141fb88ff04e6 0x9cc558841511fe 0x845534ad3933e) (w 0x9cc2098556954f 0xe641ed4ad9933e 0x14f436886bd150e 0x1c541f988ff0bba)) (q (w 0x2b6e28a879707ba 0x741ed83ad0f89 0x2b642188adb1416 0xfcc4df841511fe) (w 0x14543cb83dd0e2a 0x2b4c3cf8a150f4a 0x9cc20987a1134e 0xdd45588409133e))) (q (q (w 0x14da00ec8ff133e 0x142c288822b0e32 0x23fc4cf8413095e 0x7455889fb04e6) (w 0x14c3e2401d8976 0x2b1454f83e30042 0x105420984af0a22 0x23fc4cf89fb0d92)) (q (w 0xaac14946c984e6 0x2a7e23a8aa2937f 0x2a9c3e2805108b6 0x1c543cb88ff07c6) (w 0x267c139841507ba 0x187c33c4aa3803a 0x145c28c83a5053a 0x140c2ac855f0392)))) (q (q (q (w 0x1af4382823d09fe 0x177c36e86d112de 0x19e62898540853b 0x27062ac89c10581) (w 0x16842d3857105ae 0x23fc1ba8aa2958b 0x241c55b4aa3933e 0x2a8c1d687c506ea)) (q (w 0x1e5c47f899f082a 0x2a8e13983dd0e2a 0x23fc4cf89971531 0x9cc54f8aa304e6) (w 0x741ee87150f2e 0x143c3688678803b 0x904258867991d6 0x7143cf838904b6))) (q (q (w 0x2a0438c83911426 0x19c3e28053011a 0x25441f18aa707ca 0xe041ee87150bba) (w 0x105447f801d0f36 0x9cc4cf8ab10826 0x12c4498833287bb 0x10c41ee89fb075a)) (q (w 0xe041398ab10826 0x267c47f801d0f36 0x10a44988430803b 0x19e633c824087bb) (w 0x265e16089f10989 0x116a31bc6370481 0xf8c01087c500a2 0x105447f83750862)))))) (q (q (q (q (q (w 0x27c6139899f1562 0x241c50083f9141d 0x2ac41ba84150f8a 0xeb44cf801d090a) (w 0x1ac447f827313e2 0x23fc4f883ad0f8a 0x267c1398ab1082a 0x114452588fe93e3)) (q (w 0x267c1398ab113e2 0x172c2e7804893f7 0x10c42d082f31552 0x1354470851b0b4e) (w 0x267c47f89f106ea 0x12600e8485112a 0x2a0425881c50cf1 0x146e1c883e50996))) (q (q (w 0x8041208abd1039 0xf0c36e829d12de 0x10243e1888f087e 0x10543e2803d112e) (w 0x268436489a7142a 0x246c01080950a36 0xfe4462872900d6 0xdd41fb88951426)) (q (w 0x27c422889fb11fe 0x267c1398ab10826 0xa762ee801d090a 0x12450281cf1589) (w 0x150c52088e11136 0x1b2450a89a7053a 0x8404a851b1342 0x225c20485df0bba)))) (q (q (q (w 0xdd41f284510826 0x231448d80d10722 0x284c03583f7112a 0x2ac44f883f90e52) (w 0x23fc4fd8273133e 0x11441f1801d090a 0x267c55889f106ea 0xf8a00ec8ff04e6)) (q (w 0x11441ba801d13a2 0x9cc558841513e2 0x1b7a00ec99f11fe 0x3bc4a540498ae6) (w 0x9ce05f81b2812b 0x15bc2b482ab0521 0x1216209856e853b 0x104c2b482ab0add))) (q (q (w 0x146c148856e8a37 0x4ec50f451b8826 0x19e64e1801d027e 0x1f02364c3530039) (w 0x77a36fc0ef01d6 0x1f1626584d303e2 0x1d32462c3810861 0x1ecc35988ff8342)) (q (w 0x30c09587c0933f 0x21c0718b1302fa 0x66c393874d0ee6 0x267c1c181a30342) (w 0x242c4e1801d0f66 0x80411e499f90fe 0x13542a788949343 0x1ca40cb8774934f))))) (q (q (q (q (w 0x41e064810693a3 0x201416b82df0e9e 0x1d3c20b814293e3 0x9dc13e819d112e) (w 0x65c3ba89f1057a 0x201412086310c0a 0x3ac1a6881d06a2 0x95c0bc80671216)) (q (w 0x744e180870e52 0x267c24087e90f66 0x1fac44841798d92 0x1fa44e18179039e) (w 0x12041a888050d92 0x5e6485801d133e 0x3ac0bc8a5902f9 0x252a0bcc01d1216))) (q (q (w 0x246c1f08a470706 0x270c0bc895702fa 0x267c240801d1216 0x27ee0ce872893e3) (w 0x280648583751385 0x2254502c3ff0e51 0x2812507c25904ae 0x1b4c2a18895033a)) (q (w 0x128426a85030d7e 0x73c44887c509a2 0x8045078a55038a 0xf941cc83af1126) (w 0xb7c50083e107c6 0x3bc071894b0e9e 0x5e44ab89f101a2 0xd441a68805103a)))) (q (q (q (w 0x267c24087e90f66 0x177c2ee89c31216 0x27620bcc6c9003a 0x2a0444846d3827e) (w 0x1b243f481c5039e 0x255e1a8801c9217 0x242e4ab890b1009 0x804449837714dd)) (q (w 0x157c250833286ef 0x102420c889704fa 0x140a4cfc1790bbe 0xf6444984d30942) (w 0x267c22e83990756 0x8fc31786bf13a6 0x95c1a6881d06ee 0x21c047872912be))) (q (q (w 0x5e400e85df00ce 0x73c44881c50786 0x1b243f48957100a 0x73c4488a3b1216) (w 0x1b243f48957100a 0x23c1c243779216 0x224448583770da6 0x1fa40bc801d039e)) (q (w 0xdde4ab88050d92 0x130c1268259134d 0x193c4ad88f5047a 0xdb444982010626) (w 0x177c55a83e10756 0x43c1bb86c90fd2 0x207409687750646 0x23c1c288910282)))))))) (q (q (q (q (q (q (q (w 0xe1600e81790da6 0xe140cb83f90e51 0x5e400e812d0eea 0xf661c885a6870b) (w 0x193e4ab82d70c32 0x904160806715d1 0x332485c8eb0c76 0xadc0be894b01be)) (q (w 0x175c1d683d70176 0x11d422c845b02ca 0xc74191889b0eea 0x242c32c835f0952) (w 0x742ee8a0f0c9e 0x201436487e902f2 0xf5e1c2837712ae 0x23c01b826d0151))) (q (q (w 0x33400380650a66 0x2ec15b82331296 0x175c2ec83ab075a 0x116422d816502ce) (w 0xc8c44d877508ea 0x17741af84a9063a 0xf5c1c28179003a 0x3641d6894a8c9f)) (q (w 0x740be83df01be 0x41c3ba499f82f2 0x5ec394895f032e 0x1d3c4cf8087011e) (w 0x7432782d705be 0xe144ab88050786 0x267c3a7410787ae 0x242c12082df00ce)))) (q (q (q (w 0x74083865911d6 0x255c40286c90fd2 0x41e1eb838506ee 0x21c054838f07c1) (w 0x41c12682570e52 0x1b243f4801d07ae 0x41e00e834d103a 0x20403d897b1295)) (q (w 0xdde00e817b12c6 0x279420484a1140d 0x177c51f845d0a22 0xddc4fd438592c6) (w 0x258c012890687af 0x5e408383d70e9e 0xe3452b86188c9f 0x11d44f486b30952))) (q (q (w 0xd444b181970eea 0x95c00e834d103a 0x29a2485c6c90fd2 0x1c1411f83850402) (w 0x116c485865911d6 0x25c02a8053147e 0x95c1eb874f0c9e 0x5e403383770e52)) (q (w 0x279c4b186c90fd2 0xd3440e810706a2 0x14ac4f44377803a 0x7ec1878a65064a) (w 0x224c1d8850b070a 0x12843e28a2b0946 0x18f432589d30abe 0x109c4f2827d057e))))) (q (q (q (q (w 0x1b242ef84090826 0x287c068834d103a 0x1d3c16f80ef01d6 0xd444f3896301c6) (w 0xdec3e24385803a 0x140c251889107af 0x9f415f8641142e 0x258c2ef89e50962)) (q (w 0x29a4100835113ce 0xd3440e86c90fd2 0xc841af463d803a 0x9e42ff8a29036e) (w 0xafc0e381cd04f6 0x1b1c33086430582 0x18f428d84a10a06 0xe641d88a690402))) (q (q (w 0xb7c01e838508ba 0x38c075874f143e 0xddc0be80d101de 0x212c0bc85df0bba) (w 0x1b243f487c3111e 0x41c1a889e712c6 0xdde00e834d103a 0x134a1c2c42d12c5)) (q (w 0x7140e78891070e 0xb5c2d28618870f 0x12842b88387057a 0x18144d9855f0aba) (w 0x279413e83110c9a 0xc8c1c284090826 0x4b433c81770eea 0x279c40e8377021e)))) (q (q (q (w 0x742ef8351069a 0x258c36487e902f2 0x10442854107820e 0x41c41a43778a22) (w 0xe160d1800e820f 0x23c043808b020e 0x6843a44387803a 0x18f60d187228823)) (q (w 0x120c00e87b30102 0x1ec31e464d820e 0x21640bc84150f72 0x41c241801d0f66) (w 0x120c42c842d0c9a 0x67c391463d820e 0x1ee43a4807b0c9b 0x18f401080eb01c6))) (q (q (w 0x41c241801d10b2 0x193e0cf800e8c7b 0x22c0478087020e 0x289a33cc01d0c7a) (w 0x21c083867901d6 0x1cf233cc01d0c7a 0x134a363c74b01d6 0x258436346c98702)) (q (w 0x18f4047808b0cf2 0xe1c3d9408f803a 0x26744dd43878c7a 0x5e41c3813b0f66) (w 0x7431e8087020e 0x66c367408f811e 0xe1c22989e0870f 0x4fc09681070906)))))) (q (q (q (q (q (w 0x23c3d9817902fa 0x4b43d989b9003a 0x41c0bc801d02fa 0x2abc3a54453811e) (w 0x41c00e80df0c7b 0x1b3e1d688d08cf3 0x258c36786791251 0x19e6229808f02f2)) (q (w 0x1b3c0718aaf0d8d 0x2abc3a447e981de 0x114c33c80e30fd2 0x41c2418179003a) (w 0x36431e4453811e 0x114c09d817d01d6 0x41c0bc801d011e 0x23e1c087c4803b))) (q (q (w 0x41e0e881c9138d 0x17f209dc4a30ab1 0x274c2ae41798c52 0x15664b7823c88a7) (w 0x8f2314c27d0579 0xe34218463d8c5a 0x196431d82bc8cf3 0x242e0e784a48fd3)) (q (w 0x134a15ac5cf0569 0x1e9a011c023004a 0x11d422d49299236 0x15024afc12d12af) (w 0x3da4b0c51307ca 0x288207bc0030012 0xc9c187437986f2 0x253c00e496384f2)))) (q (q (q (w 0x267e24d801c933b 0x152209dc5df0275 0xcf42ea49a789da 0x247415286f50a5e) (w 0x15a406285a514ea 0x1c524dcc5830ad6 0x1c8a4ddc06f00f2 0x26ee4dd879100d6)) (q (w 0x20ba4e1c1950ed5 0x276642e8791031e 0x1c7a4f0c3ef0a85 0x279641a878d031a) (w 0x2ac4f2890d0f25 0x2ac48689e493cf 0xd3424b89e693d3 0x31448e855508a2))) (q (q (w 0x22ea4f3c56b0ad2 0x29fc3cb49f18be6 0x127c4f487a50f2a 0x104c1c88395069a) (w 0x8bc1ca839113ce 0x144428683990466 0x247410584091372 0x29d42d282a50dea)) (q (w 0x15ac2b480c50b42 0x28062f88a9a93cf 0xc94502ca250bc1 0x1e43c64a0f8b62) (w 0x1c3544a13905e 0x1c3d74a158016 0x1a3250fc00d0016 0x288600680070016))))) (q (q (q (q (w 0x129a512c1a30f2d 0x344a44a278c46 0x2522514c0070016 0x1c7a09cc139027a) (w 0xbf209ec76b0332 0xb1e0f782a5058e 0x412515c4ab0999 0x14bc28640318062)) (q (w 0x2192523c2071477 0x152a1f6c3ed07e6 0x1ab40e14a4b8a56 0xe841e74a558c06) (w 0x299623e849a94b3 0x2b9a534c5830ba9 0x14543ce4a998ae2 0x14ce29985d49537))) (q (q (w 0x2a7e041807d0d19 0x116a3f4c7e906bd 0x2a9e1d88aa3826a 0x1a32554c7cd0a85) (w 0x14fa042c07f010a 0x2ac612c8aaf89ae 0x1334265838b1355 0x9b45104ab589e2)) (q (w 0xdc0824ab784d6 0x1e842da8794957b 0xcc6200833095a7 0x1e5a56cc4e10a95) (w 0x101438a840113b6 0x1d7c0cb871493b7 0x245e2de891695b7 0x2b762c483390ba9)))) (q (q (q (w 0x153a570c9b30abd 0x6843c64ae789da 0x16242d04ae98e72 0x2b9c2a385a095db) (w 0x15162c48add0a8a 0x153c2e581f30b51 0x14e44c184ef0a92 0x260e0d087388a73)) (q (w 0x13bc2d382f915d1 0x156a56ec5390f2e 0x6843cb421f843e 0xbe43c687390536) (w 0x28842778add0b4e 0x269410f45458a8a 0x13343c4879b04fa 0x169c25881ef05e6))) (q (q (w 0x16dc2b884ef0ce2 0x15143c585830f42 0x29d4246801d126a 0x1e5c29c829a83df) (w 0x14ac2ea41ef83de 0x28842768aec843f 0x67c39c41ef83de 0x14e61d0844c85e7)) (q (w 0x192411f803f0625 0x151610085bb11d6 0x1e5249ac20109fd 0xec43464add88ca) (w 0x16c43854aed8832 0x2bce1bd879295e3 0x2884297891f1301 0x26e42b582851592))))))) (q (q (q (q (q (w 0x112564c4ab0b06 0x15ac57ac58709c6 0x8343e28a21050a 0x7c4001805b0422) (w 0x2bcc47484ab09a6 0x3140ed868c95f3 0x2a3c2b4856b042a 0x76c10a4a8f8b0a)) (q (w 0x15ac06282870d1a 0x288457a8afb8ad2 0x134c0f8822b0a12 0x2be457988e90956) (w 0x7641a482148a13 0x18e44f7823c95eb 0xb0415e80b10506 0x1664379896f0c86))) (q (q (w 0x1e643c1878d05c2 0x154c3c3821505fe 0x7ec0e288e909aa 0x1e942f18571052e) (w 0x161c57a87890f46 0x2be40e08a8f15f6 0x2c62558af309a6 0x1a34141c4170f25)) (q (w 0x161c56b80b103b6 0x134c0e08a8f15f6 0x2c657c8af30956 0x3140eec1dd0d19) (w 0x15ac273858e8c73 0x16fc1058af90c72 0x134c0f880b11442 0x18e657988e90956)))) (q (q (q (w 0x774002828d0f89 0xa0c2b741dd89a6 0x82c57c820703ba 0x134c0f880b11442) (w 0xa0e57988e90956 0x1e5a379c9db0a99 0x27841f98791129e 0x8f447586d10a86)) (q (w 0x8c052871504b6 0x17ac1c883950d1a 0x1e8c379879f0506 0x15bc31c87a50b06) (w 0x82c3c381dd0ad6 0x28841128229040e 0x7ec57c85090162 0x134c0f881c509aa))) (q (q (w 0x2c657988e90956 0x180c21b86e90afd 0x24642ce859904a2 0x18ec4d786ed0a7e) (w 0x1ce417282bd0c82 0x8dc3e280270212 0x134c0e287990f06 0x1c52084c7890bd6)) (q (w 0x14f412683ef014a 0x121c47786d10a7e 0x13c3ca87910b7a 0x1a3457689f5075e) (w 0x1e2c084878703b6 0xa1414382a50552 0x161c2b4856b04ee 0x17ac1c88395052e))))) (q (q (q (w 0x14bc3d1879f1442 0x154c2df8ac90a56 0x23a426981f109aa 0x1434289851115e6) (w 0xa42084c4ab0162 0x7660e081d90696 0x1c544dd825b1209 0x7744fa83af014a)) (q (w 0x134c0e288e909aa 0x1434289851115e6 0x76e3c384ab0162 0x81416d82e302f1) (w 0x8f412082bd0082 0x14fc36e896f0c86 0x8c052871504b6 0xbfc14587890f8a))) (q (q (w 0x9dc0ec878703b6 0xe441ca858f0ad6 0x13dc3cc87830f46 0x23a426981c509aa) (w 0x1e7c2f2851315e6 0x8bc10c81c10f4a 0x143408485370466 0x23a427384ab0162)) (w 0x2bcc47484e315e6 0x47 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(14,1835103),(17,8966176092739471556638),(21,8560329705972183711912),(24,84122707067015),(29,11677712430),(34,9298253519816232853706),(36,2535600816706088474690775241121821),(38,792727552393306248),(52,100949106390483070995275783),(58,136904768422005),(66,7637663695530959691806),(71,69823804979453883109982342),(74,67707778714526292569571424),(88,8966176092740344070174),(92,8966104026352293486731),(123,963870386017198219),(131,17115838850114959986196219847254360074),(136,127558852731046),(141,9298276039463637147858),(156,842260551895662656),(157,111829918476951087208980562),(158,85771571437632),(161,63475173277808086433841299),(162,981886983952629915),(163,117661569892447),(188,11031603344631304355874),(210,80273610948643),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(219,14905419600110310195234),(220,92918531571846),(221,95117554827398),(222,99515601338502),(225,194621209362531),(229,13208413748962376736809),(234,1139544311555612853),(239,819750800968704134),(240,1035923583082487942),(241,8966180598543021719758),(244,626471110829865676385589772476),(246,100067437764751),(247,9335174030106943537182),(252,936857586560737416),(257,2150183021712667094620374800023562),(258,10994736881380184383498),(266,837765199746654346),(267,1067481768171782315),(269,133055538454726),(271,1139544862318485692),(282,1121528813870399662),(292,819754099772031030),(302,123616834470152191827386402),(303,128107064975562),(311,833263249520951440),(313,98416425255046),(319,7707632599821125231960260919255132),(320,282280554095039643588122443794),(328,837769598330101906),(329,1089971177462849682),(330,1089973376486105234),(333,16175079644),(334,8966135548799832473746),(346,134706416558269),(355,136351858450599),(357,136904701657295),(372,9150404751430072582169),(377,711652310518054929),(394,38690127656592922642825242),(405,96718677800186443045756969),(408,1135039612953878753),(409,15503999142),(436,104579868836962329917358171),(437,1805998431794724930),(440,179225630400518),(441,76473524293741835720483018),(443,8670987639222433071242),(444,132505043845255),(450,5387097863744826122305),(451,5756041752418271895617),(452,1044962122311327951),(462,282282369181081190045405478946),(465,247615514018881117781284241414),(466,12175256455500821782538),(467,262473514573395310948597121034),(468,34714232180086052732748380386552287488611864510498),(477,111225898334040836526440525),(480,111225898334040836526432333),(482,1094504467595583690),(491,8523413693779313803398),(492,16711819448),(494,118210788909194),(499,8929278094949205328078),(502,1080977166776803345),(517,133055538454737),(518,990912328102043805),(519,1522266157712302098),(520,927825092632232001),(544,316949526463956658069439184975),(545,127008022716551),(547,1094507216374653143),(553,15385134060407697850418),(564,133056008241367),(565,1139543212648227026),(567,132502963200081),(578,1094498968963571890),(590,139103322202320),(594,194620672491619),(595,194621209395299),(596,11806479192865622130736),(598,15705358563),(599,16242229475),(600,16242262243),(601,837771247530205330),(611,1094495670428213395),(615,1044962122311188519),(620,1058460275534053515),(622,14429634695),(623,15638126802),(629,1121528814205993129),(636,136905506611381),(637,824250001340702771),(653,73450582456316567458594962),(658,14610325769466728251436),(659,307042076882518956593744724012),(660,13429788193594314162220),(665,9335151511563211866284),(668,856691383371008017142481805338),(669,133606300934359),(674,124825538748690652589318155),(682,1099011914909565142),(683,138555177189585),(684,1950085030084952102),(689,138555177189601),(704,13724936103172250435636),(717,1396214294534086678),(752,237503102533726),(763,14351864145614343323654),(764,3121521),(765,14647012050793696149510),(766,14315123789751604543522),(767,14942159955973048975366),(768,15089733908562725388294),(769,15089887040847405711394),(770,3449143),(771,3023169),(772,3514655),(773,3547451),(774,38690127755702903992205394),(775,3186967),(777,3318039),(778,3186971),(780,1117015865104793657),(781,3547423),(782,14499591230488700059682),(783,14647165183078376472610),(784,1769969634775760962),(785,3187043),(786,139104933011640),(787,16175169735),(788,11437499272096421175334),(789,1612416766616059942),(790,2629935),(793,166584602542174),(794,2744623),(795,316946806048744545341571121166),(797,3383607),(798,1445681871819456550),(799,1400645875545751590),(801,3547447),(804,3383611),(805,3416379),(806,927820694585720857),(807,5387097863744826122265),(808,13872496542762679066649),(809,15503909074),(811,80273610948675),(816,3547457),(817,38690127656591273710993430),(818,1139544862318100653),(819,1139540462862180509),(820,1139539913106366621),(821,76473745663678469514150075),(822,8892393620597372199057),(823,1837523629186318402),(824,1139547611097555113),(825,3318099),(827,133055538454735),(828,15638126742),(830,3023183),(832,3039567),(833,3481935),(834,3514703),(836,828755250437603473),(837,9335137998015014060238),(838,711649014735487006),(839,1139543212648366305),(841,21270183513565901537836806884918157372),(842,3416411),(844,3514715),(845,133605764063447),(846,1035908187906162790),(848,122406174359336165880971270),(849,6494033123002691993736),(850,16712106209),(851,38690127656593473002684442),(852,1089951383434608754),(855,139104933011681),(856,118211460325511),(857,118210788843673),(860,128658095923410),(861,1080944184179867760),(862,3383659),(863,3416427),(864,3039595),(865,2474718920436061845925864246206506),(867,5866749245605387747352),(868,1040455773166624934),(869,277331515939669829996165742636),(871,120410415939723),(873,8265127720761850642528),(875,202868486258782),(876,13208413754460270772294),(877,932356186828841099),(879,8043748777478558138458),(880,3039535),(881,302092432677639195864855101514),(882,936862535503929483),(883,114852675792889122835365948),(885,1053922586415644778),(887,3449209),(888,3449191),(890,810746350761476242),(891,133605092679827),(893,21270183535853054186386133480525996112),(894,209465556025438),(897,133605361377487),(898,3383667),(899,38690238463189494440640604),(900,230906032767070),(901,233105056022622),(902,235304079278174),(903,316950433490349235624076574768),(907,316950433490434827109089804336),(908,132505581248714),(926,684627416971264024),(945,133605092409491),(946,1085495067505270953),(962,1053962173532463302),(979,1053962174002233551),(980,139104396075184),(981,819735405792378934),(983,837749804301860922),(985,778304),(986,1139544862251368668),(988,927821796849270862),(990,117659825176744),(992,981864992377716826),(994,8523413684433464967302),(996,1012672734756945604285477224482),(998,1843281),(1000,190773858353246),(1002,896342341883292443312474710090),(1004,1135006073687965820),(1005,14352080331592878678034),(1006,16712106215),(1007,15975429839976319500314),(1012,316932297315487608762469318694),(1013,127008023109779),(1014,13651694063531701452850),(1015,136904768299161),(1018,136904701190297),(1019,114363101986951),(1121,133605361377478),(1122,127008023109782),(1123,716158662482223246),(1124,95667176218673),(1125,12322934001327489499206),(1126,196819561537603),(1127,196819561537571),(1128,13893189774),(1129,14430126151),(1130,11142315338119512449038),(1131,3383655),(1132,1080950779504500801),(1133,1080987066475348033),(1134,1035914782559707201),(1135,121508719665298),(1136,9150621011627119288416),(1137,1053925882802741313),(1138,1116979577060335681),(1139,3088705),(1140,1094503917638443206),(1141,3383599),(1142,13872496542763753201752),(1143,227057742069854),(1144,316950433490470860304155344952),(1145,8855148803293056737310),(1146,3481959),(1147,1914086473058533414),(1148,38690127778214854546620472),(1149,316949526759190142087810760792),(1150,133605092876435),(1151,981868288160776257),(1152,1053921484756230209),(1153,139104932528309),(1155,118210788794503),(1156,128657491705979),(1157,13060772240176380764199),(1158,123154966519839),(1159,1094477525801844870),(1160,11437526296992653131814),(1161,2535600817311215543855833111920674),(1162,309519164374091654748703113254),(1163,104575551798932480008347677),(1164,13577348635934796931113),(1165,14430118038),(1166,837771247731761298),(1167,139104596893867),(1168,3023159),(1169,1139543212648366288),(1170,851266649557827642),(1171,16175079631),(1172,1053962174002225302),(1173,968361341327933576),(1174,7626800096939074717809861051875424),(1175,1135043461982847213),(1176,116009685147786),(1177,1974497),(1178,109412288167125515646754863),(1179,123155906568222),(1180,123155503915032),(1181,707150362641645626),(1182,3383643),(1183,1135026965348048954),(1184,123157785616442),(1185,1135030260057505857),(1186,123159933100122),(1187,1134987379708313724),(1188,80273610948672),(1189,1008886590141939808),(1190,247613398103490327562007412770),(1191,1843407),(1192,1040449725382910154),(1193,15101255890),(1194,119861130412127),(1195,1139531115805253786),(1196,16980386011),(1197,3481903),(1198,1445681871819423758),(1199,1139531115805270173),(1200,13577871106269472759856),(1201,94905289075238411425980458),(1202,1396217593001721878),(1203,247613398103490317664657686534),(1204,1891538234929102862),(1205,118211392749703),(1206,38690127656586875127513102),(1207,3547439),(1208,136353804632121),(1209,3416445),(1210,6715331001493094449206),(1211,1747451636638908482),(1212,833265998702715032),(1213,120410952876179),(1214,11474424285991188971562),(1215,1139547611231699122),(1216,1094504467595583658),(1217,711652310518341662),(1218,16644055165),(1219,16712081592),(1220,139104933011688),(1221,16644055153),(1222,1121524414682103910),(1223,136355549806721),(1224,16644833409),(1225,8633895950355312517174),(1226,119861130018911),(1227,31133455732197912253612054),(1228,13208413754460270542886),(1229,1117005967889727583),(1230,1695839),(1231,1802335),(1232,11142315338119512449062),(1233,8633787858466026315806),(1234,8929278060856559296542),(1235,136905372827856),(1236,132506722033840),(1237,132505111175335),(1238,16175169712),(1239,3481969),(1240,1094503917571096746),(1241,3449203),(1242,9298244509318241452204),(1243,136351858475181),(1244,9335174031210683580598),(1246,119856431898714),(1247,1103514961828012178),(1248,2474741208494851245030336559890454),(1249,85768417050649),(1250,16616688732438838669006218255830958086),(1251,2028404384168011861222355525255174),(1252,13873000952519625441336),(1253,1008885487810895901),(1254,837769594638655542),(1255,13208332681418425950255),(1256,1008892088102420545),(1257,3416435),(1258,936862532081139847),(1259,114856992344515369245704252),(1260,123159128031310),(1262,1116976274834137143),(1263,114852675792884724251983932),(1264,111225898279992691517685777),(1265,113260167438414),(1266,123155906691136),(1267,9187577560622870315190),(1268,67707520536674302189174815),(1269,990912328639144095),(1270,927810247950049339),(1271,117269494144196338226946082),(1272,1135039056150757441),(1273,1058466322848465038),(1274,129207784038539),(1275,111225898279992692725637137),(1276,1139543212648317098),(1277,1008885487811174425),(1278,139104060407925),(1279,1139544862318485724),(1280,13577312604388730871887),(1281,711635265403674654),(1282,38690127656593473002684458),(1283,111830139837875022511693879),(1284,104575551798932479471476767),(1285,114362497957993),(1286,711654512695975966),(1287,38690238337060664039063594),(1288,1008893187614048281),(1289,927828388952268815),(1290,8929034874177625145458),(1291,3481963),(1292,139104060407989),(1293,94905178363249321801343002),(1294,109412288167125514036142127),(1295,837768498281513018),(1296,810742502202261534),(1297,139102986403949),(1298,1008893182311907345),(1299,213862662881379),(1300,98967590600768),(1301,1094503917638443174),(1302,100066162507830),(1303,132506252443855),(1304,1058466323049865370),(1305,1080959577744744497),(1306,1080943079768596527),(1307,123157517418550),(1308,1116927895785627673),(1309,1139539913509019818),(1310,14430101654),(1311,1094495120404332698),(1312,111225898334040836727767088),(1313,1040449725315760270),(1314,123709084516416),(1315,1139539913509036205),(1316,819742000110116918),(1317,1139543212648366256),(1318,1616823056242884630),(1319,16712007797),(1320,833265998635532440),(1321,932356186829086859),(1322,282281160255261575416230772770),(1323,138555177189608),(1324,100949253964441708053258310),(1325,936858133631975564),(1326,981897978665754648),(1327,134156726853683),(1328,1908961),(1329,981902376980406299),(1330,138553566380188),(1331,1049453074198962316),(1332,1139547611231781052),(1333,16912490593),(1334,133605361377430),(1335,1058466322915647686),(1336,1013430326775750810),(1337,1139544861244612796),(1338,16712106153),(1339,118210789040281),(1340,1094498968359362743),(1341,38690127656611067336474650),(1342,316949526242582217286463668303),(1343,563003285842837578),(1344,15503859878),(1345,1099011915513651410),(1346,1053963273782313166),(1347,13356005721448725102666),(1348,1121528813870252208),(1349,856686849419560108616812060701),(1350,139102986313901),(1352,936862535235395729),(1353,111225898316026438285271081),(1354,1085497266528559277),(1355,1008893188419354689),(1356,133602609111123),(1357,8633787863964255625246),(1358,61057026490673648194666635),(1359,6457072074813548388382),(1360,228707009511518),(1361,990912328102027403),(1362,124524082349806706056069180),(1363,1058466873409249419),(1364,13577817018542716682288),(1365,15101296721),(1366,968388282986668167),(1367,111225898316026438285582384),(1368,911162559004888582435491029039),(1369,14430126215),(1370,132506655146153),(1371,8892141388778314014750),(1372,1950088878576943126),(1373,111830139842387969061642295),(1374,84122707067025),(1375,136904768413865),(1376,111225898279994891749154864),(1377,316949525762953342426439565343),(1378,5050894432363975042791408939614230),(1379,136904701657257),(1381,136905574195431),(1382,1139547611231781084),(1383,7674534665130284777607),(1384,1612413468148555846),(1385,1089990967195295774),(1386,810743601982406702),(1387,1135043461848514770),(1388,1121528814205984944),(1389,711654512695713822),(1390,8043492053604476100638),(1391,1062978719844090062),(1392,15532708012446477598770),(1393,127008023134415),(1394,1121528814205984976),(1395,136905372598448),(1396,86871619936286),(1397,118211594346649),(1399,38690238463189493501100092),(1400,1909596619138646075),(1401,127006948966430),(1403,1135039063265132746),(1407,2535581007852255610587576606720034),(1410,14429634643),(1411,16711614581),(1412,1139547061408858332),(1413,133056410894551),(1414,14429085767),(1415,57495885674856323759625285191768596554),(1417,118211594150041),(1419,856691383371008017142481829967),(1420,15503909014),(1425,132506655146199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10657984e311d1 0x288429784e715ad 0x134c0f880c50512 0x2c42868af311d2) (w 0x163a011c0230956 0x14da052ca210a5e 0x139c05281c10b0e 0x143402080230ad6)) (q (w 0x23a426981f10162 0x52a011c4ab15e6 0xb4c218404180b2 0x1e2c2d887a4814b) (w 0x29ac4a188348163 0x128c47b870a8213 0x31414a41d98b66 0x1920edc2ab0aca))) (q (q (w 0x1960b281690096 0x776214838d0b4d 0x81e1a483510f15 0x82e4868a250e29) (w 0x432114c4730935 0xa1601b82838196 0x582144c49b1009 0xa0c08282ad02ee)) (q (w 0x37c3d541778196 0x82c4f2429781b2 0x21604380848417 0x2822070c0e1052d) (w 0x179452042978912 0xb4e00686f48557 0x269a16dc5b112c5 0x178c37342e587ee)))) (q (q (q (w 0x10de2f289de87e7 0x24d2284c4871515 0x17ac558457f8b76 0x9fe2d9827e8b0f) (w 0x27a21d3c363074d 0x17ac47d459d82d6 0x1b9e2f188f08c73 0x1102361c4870d85)) (q (w 0x16e453e44418be2 0x1bd625b8afe8de7 0x41a3c3c4b71225 0x17941e04107834e) (w 0x9fe2f5827e8783 0x1102373c5ab0dcd 0x121c37944418906 0x1bce2f48a0e8907))) (q (q (w 0x13022c7c58f0ad5 0xeac46848f18946 0x23ee35684a691ef 0x187630e864505d5) (w 0x191645684d71181 0x1434285805b0429 0x1ca41f7885c920b 0x244046868c921b)) (q (w 0x244e29b850c8123 0x24d645484d71179 0x113a4a1c3af11a1 0x15cc43e49638742) (w 0xe8428149bb90f2 0x277e2c5866493b7 0x1c005800d0369 0x97e1c8825e93cb))))) (q (q (q (q (w 0x116a4f4c4d70b31 0x10245754a09826e 0x10dc2fc82aa941f 0x17e612d87148557) (w 0x178c2d586fd07e5 0x112c54c85c687e7 0x1c3447786990df2 0x16bc5774a258b5e)) (q (w 0x29ae13e82be9483 0x29f61998ab503bd 0x2a2e02b805b147d 0x1d6a547c49f0039) (w 0x1d043a184090092 0xd441a6842914ae 0xe2c1c888c30eb2 0x1cdc245873908be))) (q (q (w 0x1d743a4874b08e6 0x744ce8a5d08e2 0x3bc3634049951e 0x25764ae835e8eb7) (w 0x1c005800d0e79 0x2c00386ea9533 0x18b41af4ab1801a 0x1c3dc462d847e)) (q (w 0x1ffa55ac00d0016 0x156a564c861039e 0x16dc251857f0d82 0x1b8411e46c184fa) (w 0x160c2d146e18ab6 0x21741d0887e95d7 0x2bbe2dd831295db 0x2bce2db85b31045)))) (q (q (q (w 0x2c00680071295 0x45c08f875e95eb 0x121c244879095f3 0x142634a850895f7) (w 0x2c00680070d39 0x28560068a1495fb 0x18d611f863507a1 0x22aa2acc5590bc1)) (q (w 0x153a57fc80f039e 0xe2c4614b0187fe 0x2bc62f28af09607 0x297a588c63d06bd) (w 0x166448884c10ae2 0x297e37786050de2 0x2c563cb81870e9d 0x2c6e057827b0585))) (q (q (w 0x79458ec2a1036d 0x39c0d84b1f8972 0xbbc07a4b2181ba 0x2c96004800305ee) (w 0x2c9e08485891321 0x1dc4594c4750bad 0x169a595c87d10da 0x232441e4a6194c2)) (q (w 0x27c41af48c9946a 0x17a43874a358952 0x2cb60f982708e1f 0x2cbe2f985ef1171) (w 0x2cc617b82f91569 0x2cce2f283ef0e2d 0xe7259ac45f02cd 0x172411185730afa)))))) (q (q (q (q (q (w 0x2a844b9848f0b8e 0x1f2619687c8873b 0xeea473c8e706bd 0x15f452a43bb87e2) (w 0x17c0b04a558ae6 0x16642e0853e966f 0x21e44dd8aba9673 0x1c5a4ddc87d0b62)) (q (w 0x4742fb47178b5a 0x2cee0c7886e9577 0x1782292c61f0a49 0x14b43de461f8fbe) (w 0x1f7e1fe849e8a5b 0x1c9459ec403093d 0x2cfe0c7886f0316 0x27825a0c8310f26))) (q (q (w 0xd4c5a049e184c2 0x298e53186a69683 0x27225a1c0d50bed 0x119c48b49c98ae2) (w 0x1606211858088cf 0x286a5a2c1230629 0x27f42cc4a1b8b6e 0x27f655784d70a26)) (q (w 0x16825a3c5830bad 0xe8442c4b498b96 0x2d362db88789697 0x169a5a7c4f30b51) (w 0x2cec418498d931a 0x144c4eb4b3b8f26 0xd524ebc98113ce 0x27d44684b519682)))) (q (q (q (w 0x2d4e1d5837711a3 0x90c2628201094d 0x183c06b80130036 0x9e413d89ef0c46) (w 0x73c15e82c10c52 0x26ec1ce86e696ab 0x29fc436439d90f2 0x5f41cc8409025a)) (q (w 0x20406f8377053a 0x12ac53e8003000a 0x26cc27b839d1682 0x1c9412c887704a6) (w 0x66c3b8874b04ae 0x21bc0d08b5510e6 0x190c38486f1064a 0x1c3c2f485e112de))) (q (q (w 0x5ac00e887d0b62 0x21ec4b888710f76 0x2d043f2883116a2 0x2d2a1cec8191002) (w 0x11c2a6812707fe 0x70c2bf85030a26 0x9ec4f786230c2a 0x1bcc16d8aef04fa)) (q (w 0x2d541ce88750402 0x68443b87250336 0x1afc126825904ae 0x25bc321860b0de2) (w 0x17843848aa10e1e 0x20043dd887112e2 0x17a42d88b410fca 0x21f440c8831064a))))) (q (q (q (q (w 0x21bc00e8b5102d6 0x1dc41d5840c824f 0x117c232846d10da 0x10361ae8b54873b) (w 0xf842a4836d0c55 0xb5c2d2446d87fe 0x11b443b82590e1e 0x15c40d18725010e)) (q (w 0xe742e485c70a26 0x1bc447786f9064a 0x11b62f485b10e12 0x190c13d8b1b0d4d) (w 0x1dc4e346158bc2 0xb7416c81ff03fa 0x25bc387823d0482 0xc940e786150bc2))) (q (q (w 0x68420685b10bd2 0x21c4423846d10b2 0x25bc0e7816b0f76 0x1c2437885e10c86) (w 0x10362f485b110e6 0x216426184d51601 0x1c942fb8077002e 0x95c4f7803f10ee)) (q (w 0x2bbc121824d04b2 0x21d4100823d05b6 0x182c3788615081a 0x73c2f0870912de) (w 0x1eec438884710e6 0x5e19285e90b62 0x21dc16b82590951 0x171c2b88acb0b4a)))) (q (q (q (w 0xc942f485b1073a 0x103625d898c873b 0xfac2a184d50b4d 0x1b4438782d7081a) (w 0x10362f485b111de 0x2b6417c82f70a59 0x93412c8877131a 0x19841ce8859081a)) (q (w 0x16c447786f90bc2 0x12ec0d0874b0bd2 0x8f21cec87d002e 0x17844b7870f0576) (w 0x103637985e90b62 0x2b640e185130afd 0x9644f788770c46 0xb6c13e840d049a))) (q (q (w 0xe7443a82010de6 0x1784550860b0d7e 0x17a42d887bb10e2 0x5e43e80170976) (w 0xe7616b84e70b4d 0x744378017024d 0x2d043f288011032 0x72a00bcb511062)) (q (w 0x17fc2fe86ab094e 0x7fc0fe80130bee 0x18ec46b823d0582 0x9f413c827b11d6) (w 0x12a43f4895d0cb2 0x49e0e783250bd2 0x10363928407093d 0x11b612c825710ee))))))) (q (q (q (q (q (q (w 0xddc14e84510535 0x12ac53e8003000a 0x7fc300452d9682 0xc3c0e680af0d5a) (w 0x18a45358a1b094a 0x211c43c89bb04fa 0x18ae43e85b10f76 0x1c3c493852d12a9)) (q (w 0x1924382862b10e6 0x49c25486590c76 0x1eec2d8801708da 0x25c427b884710e2) (w 0x21f4418832510f6 0x20644008b410fca 0x1b9e0e283328a5b 0x1354015498d847a))) (q (q (w 0x244c28981bf0a7e 0x21dc4c681fb1302 0x26bc31584ab0a5a 0x23ac31d86490e0a) (w 0x49c32c865f10e6 0x211c27b846d0952 0x1f9440087bb10e2 0x20c419280170bd2)) (q (w 0x21ec40c8b4110fa 0x18f4254402b92e2 0x49c12b840c824f 0x21f40e7891510ee) (w 0x15fa206c8750402 0x17f4355851d0386 0x9f413d85f70bfe 0x1af42a2830f05b6)))) (q (q (q (w 0x19640e681c70c92 0xc942d884a9024e 0x1034236852d8402 0x211c4b8802b10ea) (w 0x1f9440087bb10e2 0x2d0443e8831002e 0xf341b8402b9032 0x1aac33a84a7098a)) (q (w 0xb0400985ff0c02 0x9f413d863b11ae 0x1fa44ae865903fe 0x16c438784a9024e) (w 0xdc60e783250bd2 0x18bc4b98b070b8d 0x29821e6c5b1047a 0x211c1b8840d85ae))) (q (q (w 0x11b427b887d0f76 0x161427487bc86e3 0x6dc4f384cd0432 0x9ec43c85ff0956) (w 0x7140e681c704fa 0xc3c16d8313007e 0x21c4423862d024e 0x17a42d888010f76)) (q (w 0x12a432c8649064a 0x86625589d6807f 0x6dc25285790ab5 0x2bc30085ff0d5a) (w 0x18a453581cd038e 0x21e450d827d0b62 0x7ec0ff81fd0432 0x19243828973007e))))) (q (q (q (q (w 0x12a432c865b0c76 0x20043dd8871108e 0x13dc19285e90b62 0x11b41b8840d10e6) (w 0xf3201fc87d1002 0x49c16b849b08be 0x14b2093c3250bd2 0x11b409381cf081a)) (q (w 0xac01f88750402 0x21c44238831002e 0x2d043f288010f76 0xaf200bc81910fa) (w 0x12ac199402b92fa 0xb8c0e382bc807f 0x90c0b982c2824f 0x866100887482e7))) (q (q (w 0x17f4171c1191575 0x5cc19481cd038e 0x25bc18a830f05b6 0x16c42f0860b0c86) (w 0xdc614d887682e7 0x27121e6c0d31685 0x7f40ff81cd038e 0x129e1008a04881b)) (q (w 0x271430088fb0395 0x3444b244e984f6 0x6845aa835e8a5b 0x25bc32186f10af3) (w 0x17d42f087090cc2 0x18be0d08b548c57 0x23ac31d88d7047a 0x21bc0c781cf0cb2)))) (q (q (q (w 0x21da31ec8710f76 0xd7c12682590f52 0xc34488465b8bea 0x196c32c863d0c76) (w 0x63c31585bb10ea 0x1eec438887b12e2 0x73c418886f003a 0x17d42bc462b9002)) (q (w 0x21d413b84a68af3 0x128431ec9b912fe 0x160c2d184d50982 0x200438486f1039e) (w 0x19d652588768b47 0x130c126825909aa 0x17fc009801b0482 0x21d40ff81fd036e))) (q (q (w 0x9f4253830f0586 0xb7416c85a310f2 0x190c378857905ae 0x1854325866112de) (w 0x2a840c785e10e12 0x743dd8871108e 0x20040e7886f0bea 0x21dc2768a4a8af3)) (q (w 0x2baa2d1c24d04b2 0x130432d84d505ae 0x18c447586f10cb2 0x21bc18685a3047a) (w 0x26e42508801039e 0x16dc43c85bb10ea 0x5c418862b0af2 0x1ab640c8b410fca)))))) (q (q (q (q (q (w 0x1fa4387c2d70c49 0x21d443c86ad0b46 0x18ac2bc85bb0b6e 0x1f944008819039e) (w 0x20c42fa80171682 0x14ac4c0457990de 0x90c0fd820110ea 0x6dc30980d70026)) (q (w 0x94c127827910ee 0xd7c48882c104b2 0x19844b786430342 0x21c42f0818f0c2a) (w 0x1f9440088190f76 0x17d400e80171682 0x190c2f045a390de 0x20642d188790c52))) (q (q (w 0x21bc2fa801d1002 0x196c28188748b47 0x27bc02386230386 0xc3c1898279138a) (w 0x19841af824f0472 0x2a842f0864b0d7e 0x1eec43888470aa6 0x17d400e80171032)) (q (w 0x20040e381cd10de 0xd7a30acb410fca 0x1984187862b8472 0x9f455085e10c96) (w 0x20642d1861510f2 0x745a087e51002 0x168e439886f0bea 0x27bc009860f01ad)))) (q (q (q (w 0x8f412182c10ca2 0x1974475863b0dde 0x15c40b5865b0cb2 0x9ec186856b1676) (w 0x1eec438827704f2 0x5c5a087e51002 0x16ec43a84ab10de 0x168c2db887910e6)) (q (w 0x20c42bc887b12e2 0x18ec40089111032 0x16ec43a865b0cb2 0x25c42bc887b0b46) (w 0x1f9400b886f1062 0x12ac37388191682 0x16ec2db887510f2 0x206443d89710b46))) (q (q (w 0x5ae2bc88731062 0x93412c8ad910ed 0x80427f823d0a26 0x18f425084ab10ea) (w 0x2a842f086bf12de 0x1c3c30a45a390e6 0x7443785f50b46 0x20645a087e5002e)) (q (w 0x156c2c0855e8b47 0x188c37484a50b03 0xb7416c85fd0c06 0x183c31582bc8c1f) (w 0x1984321830f03fa 0x2a842f0864b13a6 0x168c43c827d094e 0x200440c87bb10e2))))) (q (q (q (q (w 0x5c2df8b410fca 0x164443785f5003a 0x185625589b88b47 0x16ec2db887510f2) (w 0x15e4439816b0b46 0x5ae41880171032 0x94c4e280710c5d 0xc04121823d0026)) (q (w 0x190c37889110582 0x73c2f0870912de 0x8f2038c3210bea 0x15e6488830106b6) (w 0x12ac2b589c90999 0x14a412c88d48b47 0x140c27f83bd0086 0xc044e285a310ea))) (q (q (w 0x180c366884704ee 0xc7c3dd832110e2 0xc5402386a08087 0xfc43a82010a06) (w 0x188c0e180430cc6 0x7340e381b70bfa 0x190c3778579038a 0x178438486bf12de)) (q (w 0xc842fa85531542 0x25c40388873063e 0x21bc418816b10f6 0x1f9400b85bf003a) (w 0x1eec40c88011682 0x2d1201fc84710e2 0x2cc20785ff03fe 0x274c2ad855f0aea)))) (q (q (q (w 0x35a021c6731542 0xc5417180af0342 0x188c02184a50402 0x7340db85fd0c26) (w 0x198c3218629024e 0xfc43c827d0bc2 0x1eec438884700e2 0x745a087e51002)) (q (w 0xc7c190886f0bea 0x21ec418881902d6 0x2484488403f92e2 0x2442021c1cf0b0e) (w 0x12ac19981c50c7e 0x21dc12c804310e6 0x11d42ec85130a56 0xc2443a886d10f2))) (q (q (w 0x16ec2de85b7060a 0x1f94400887b007e 0x1dc418e80171682 0x20c440c816b0646) (w 0x130426a85a0807f 0x2d1c23a85550942 0x18a2038c1cf0b06 0x1bc4038887906b2)) (q (w 0x73c2f087090c86 0xc7443785f5003a 0x1f72038c3230ee2 0x183a059c8730b06) (w 0xc8415e83571342 0x11d4511412784fa 0x48c023886d0a02 0x2dc3f68b2a808f)))))))) (q (q (q (q (q (q (q (w 0xc5402385ff0242 0x1ba42c084a50402 0x6dc2fe86030c46 0x190c09381cd038e) (w 0x178435f89d312de 0x2cc43c827d1542 0x1eec438884700e2 0x21bc2fa801d0b7e)) (q (w 0x1dc418f8321063a 0x21e2023c5910646 0x16f42db8b2b0b06 0xc74191803f008e) (w 0x200440c883102d6 0x5c2df8b410fca 0x135426b8674807f 0x6c12084c3049a))) (q (q (w 0x14fc43b401b8026 0x13344fc851309aa 0x156a023c4ab1302 0x1aac0db84a50aee) (w 0x4e00989c480e3 0x1c94203852b0a99 0x93412c825710ee 0x13a400d82c08167)) (q (w 0x7f4475863b11ae 0xd7c588865903fe 0x21c442388750166 0x6e0e785ef0f76) (w 0x6c100846d1621 0x86200dc1cf0bde 0xae3f4802b0166 0x17bc015827d0035)))) (q (q (q (w 0x9641b8401b839e 0x1b444fe8370824f 0x8f431888eb0dde 0x73c2f78301024e) (w 0x6c191877108ee 0x14ac021887682d7 0x8f2021c5d90a26 0x10c43a8201024e)) (q (w 0x5ac488864112b6 0xc74191877108ee 0x4a00dc1cf0036 0x1664160887709b6) (w 0x15c431d86ef13f2 0x19740fd81ff03fa 0x2574588856b0cb2 0x211c05984ab06be))) (q (q (w 0x9dc2f787bb10e2 0x153a009c27d10f2 0x21dc392840709c6 0x10e126825904ae) (w 0x4c43a82011622 0x25c400d88730bde 0x5c01f887b1062 0x20644008b410fca)) (q (w 0x2cc47385a28027 0xf2c1d241278bde 0x15fc281851f088a 0x1804355867b0386) (w 0x23bc18989c50bfe 0x196432486bd0a8a 0x9ec13e835f0c5a 0x103409388750086))))) (q (q (q (q (w 0x4c0e281cd038e 0x211c13b827d10f2 0x21cc2f787bb10e2 0x21ec41889710036) (w 0x2d043f28017007e 0x21e2009c8191002 0x7f42ff8071008e 0xc3c05781fb03fe)) (q (w 0x1c144d782bf0622 0x196432f863b0c92 0x211c43a80b306be 0x6c43987bb10e2) (w 0xac0e381cd038a 0x10c1af402b8bde 0x80418786490cb2 0x21cc2f780130056))) (q (q (w 0x21ec41889710036 0x2d043f28017007e 0x126a009c8191002 0xc8c3b8801b88ee) (w 0x20c440c80130057 0x51a009c03f002e 0x1abc00b4043929e 0x298a009c013007e)) (q (w 0x11dc23885f312aa 0x253c499849b10ee 0x4c43c827d0056 0x5c40088191062) (w 0x256400b4013807e 0x206400985bd10da 0x5e1a88013807e 0x1e4a015c3510f25)))) (q (q (q (w 0x1a4421e4017802e 0x94c11e403f8c42 0x143a023c281020e 0x2b9a038c225045e) (w 0x80418740af880a 0x41e03180a68167 0x49e15882ad0ba9 0x28720b5c4ab03a9)) (q (w 0x5a0e1c5bd0742 0xaa00bc831167e 0xa0a015c831167e 0x16bc44241d585da) (w 0x16ac44442198b5a 0xa061b684d084f7 0x22c213dc5af04f5 0x279a180c5ad0b56))) (q (q (w 0x2b62182c5650ace 0x1cba184c231045a 0xc461f6872307d6 0x9ec44685b5117d) (w 0xc4e2328a4084f7 0xba64ee82e90e81 0xd5e4ee8a390e89 0x1692140c1c50501)) (q (w 0x22c21b8c58905ee 0x150a1d2c5b50b72 0x73c4b643cb8dae 0x101e2dc889287db) (w 0x219a206c5b50bc1 0x218a207c8630b66 0x2b0221ec85b0b72 0x1bc38f444584b2)))))) (q (q (q (q (q (w 0x2b743d2446d905e 0x2124241884e89d3 0x17d441844ff86ca 0x9dc353451f90de) (w 0x14fe2d8888c8a53 0x2222083c26b020d 0xe961d288850b66 0x20922a2c06302cd)) (q (w 0x219a2aac8bb0b62 0xd0c2a245658b6e 0x15e606581028a8b 0x1606065834102c9) (w 0x1a2229fc5bd0a7d 0xd0c53445a385e2 0x4bc4a546018a5e 0x17c051460f8266))) (q (q (w 0x188e13e86a68c27 0x492315c19b0ee5 0x1e82092c5fb0c2e 0x68c38945fb8b66) (w 0x128426246178336 0xbdc2c285a48c5b 0x22ec2d688ae8c5f 0x22342dc88b48c77)) (q (w 0x16bc44342198432 0x19c121463d9176 0x218c28a88648c7f 0x1ffc17088688c93) (w 0xd0c1a08a1e8c97 0x227c428894c8ca3 0x48c2ff465b8f9e 0x80456141238242)))) (q (q (q (w 0x16e413b828b1026 0x19760c1876a8517 0x204a32fc38f0215 0x4cc4a446738b6e) (w 0x19ee0e788f08ceb 0x1a2650f85bb1561 0x2bcc41385bb1161 0x1ab62d988b48d43)) (q (w 0x208441289e91051 0x1e742dd878a8d9b 0x60c0c687128daf 0x22cc2dc888a8dcf) (w 0x17e62fc879e8dd3 0x20aa387c5b11045 0x218a392c5bb0b5a 0x1e923b8c81711aa))) (q (q (w 0x28323ddc79d0b5a 0x1e43c546e78dce 0x16dc31147bd902e 0x1f3e2db87a08c47) (w 0x1e5229fc53f127d 0x1f623f2c78b0b7a 0x22fa3f4ca1f0b62 0x209a3f6c5b70b62)) (q (w 0x1fb63f6882b0b56 0x1dd2400c0370141 0x1b9e37387971396 0x21b63ab81a11079) (w 0x21be2da85bd104d 0x21c60c781890e89 0x21bc40d85b71111 0x21d60c7898290e7))))) (q (q (q (q (w 0x21ee3a685bd0e85 0x14e22fdc5fb0f39 0xbbc48145398b72 0xbce0c682f29113) (w 0xbcc38a81890e21 0x1936326874885e7 0x227e43586490b91 0x1c3a458c0cd02c1)) (q (w 0xb4c4bf470f8e4a 0x23ae295890491cf 0xc0618086ad117d 0x1ab6392870f1169) (w 0x27da387c4d711f1 0xdac323472589ae 0x23e42bd857d05d6 0x135c1dd86ed11da))) (q (q (w 0xf2a175c8ef0da2 0x324081436b89ae 0x191e5a688188797 0x221a40cc5150e0d) (w 0x15cc31c48b5886e 0x2841c980a691db 0x246049809091f7 0x1d6a049c2371191)) (q (w 0x69c58f423781c6 0x194619f86508eb7 0x2782464c48714b1 0x120423349058be6) (w 0x1b0e2dc86c288cf 0x2aba1ddc5e50775 0x16ec05949158bd6 0x1c962f587248167)))) (q (q (q (w 0x1b2a490c1c113bd 0x6b452a46cb896e 0x129e2dd84a6835b 0x2712292c4b70a49) (w 0x179c18941ab8356 0xea62f983a88627 0x6b229cc4870a71 0x17cc22241ad8972)) (q (w 0x12e62f28716888b 0xc4a057c26b015d 0x16b459943138902 0xa2e244828a8903) (w 0x165a2f3c1170ef1 0x16dc3a144bd897a 0x16ec3a145978eb2 0x16f439347178eaa))) (q (q (w 0x3042b7493f8e3a 0x14d629a89ac929b 0x115234dc69b14c9 0x18e43cd496d8826) (w 0x1e2a4b8c79f0f46 0x16dc50a47cf8f9e 0x16dc410497d943e 0x16dc44b48a99152)) (q (w 0x16dc4124981903a 0x16dc4144983916e 0x16ec449498d917a 0x5fc38e49a1903a) (w 0x244a4ddc78b0ed2 0x3b44bd49138362 0x21c64388ae8938b 0x271e42188ed107d))))))) (q (q (q (q (q (q (w 0x21c24e4c19f0e3d 0x271c41e49cb86a2 0x6843a149c79072 0x16ac4e349d79026) (w 0x23b24e3c843107e 0x1e6c3d087a50b56 0x21343e4866e91db 0x136c29083f30f8e)) (q (w 0x12d449a84d70c8a 0x124c12c85430a82 0xd4447644db891e 0xd443cf47c9831e) (w 0x271c3e488ed831e 0x16640e284fa8f93 0x135c4cc85730aba 0x136c41c8843107e))) (q (q (w 0x274c47786ed0da2 0x1fb438486f11542 0x236441e44db886a 0x10241a884db09f7) (w 0x3a4218842d06da 0x272c01d87c9002e 0x143226dc34f0692 0x130441d81fb0942)) (q (w 0x9542898515047a 0x256c47a89190392 0x16c457882eb135e 0x20e4421881309ae) (w 0x2452175c82d106e 0x233446786390f0e 0x1bc447786d109ae 0xd443cd450d8e12)))) (q (q (q (w 0x1f261a887a48abb 0x157438782e70a1a 0x3ec1758259031e 0x250a173c03b0572) (w 0x16c43e4450d80fe 0xbac173818f040e 0xd2407d82b90076 0x20f2103c34f1396)) (q (w 0x81e10382e791da 0x25dc0e881210bed 0x1a641dd89990896 0x119438689af11ea) (w 0x20cc26b8af1007a 0x20e442188131292 0x14fc41688370f62 0x63c1b5855c85d7))) (q (q (w 0xbac1ddc2590926 0x102437b84350076 0x104c29f843106da 0x81c00b80e9085a) (w 0xbae4e5834909b6 0xbaa2aec465086d 0x72432d42eb869e 0x130c2548223077a)) (q (w 0x164c2ca857d0b92 0xc4c32c86f90de2 0xec53f88ef0e12 0x209419288a7086a) (w 0x22ec443834f08ca 0xdb429f82eb107a 0x10b421884090826 0x136c103801701d2))))) (q (q (q (q (w 0x19d2103c9cb0692 0x1e340c1876b025e 0x1fc26c41398272 0x136601b80a285d7) (w 0x136226dc565102d 0x159602f807f07f2 0xdb441880d10861 0x20bc0ba83eb07a6)) (q (w 0x47c3b585651426 0xd44438878d0306 0x182434287250e3e 0x16f4477870d0da2) (w 0xec41c88131066 0xfac1b5879a8b27 0x1d7c3f285650f22 0x63c1a888710416))) (q (q (w 0x12342c982590336 0x27243a245938076 0x9342dd836a8b2b 0xec440083eb1076) (w 0x159422d882f00aa 0x60c3b5847500be 0xd44438820b0f1a 0x164c24688391026)) (q (w 0xfac36b836a8bef 0x159422d87910762 0x82c3cd875f08ea 0x66c0c7835110e2) (w 0x12342c985f704b2 0x15961a4803b040e 0x34031834302c1 0xdc08182ed05e2)))) (q (q (q (w 0x36c0c1876b0192 0xd44438820b0f1a 0x1594103848d1292 0x1ebc2de87c08207) (w 0x164e1a8868c85e3 0x1d7c06d80370795 0x164c1a888710416 0x135c24688f905ae)) (q (w 0x17de1a887e48797 0xf2e1b584930795 0x17dc3e78475098d 0xf2c3cd449386a2) (w 0x164c1a8875f0926 0x40c12c819b031e 0xd2401d82070aca 0x81e21680168207))) (q (q (w 0xf2e1b583e509b1 0xf2c12a82510c39 0xae447c86390542 0x3ec26b87b1106e) (w 0x23bc36887250e3e 0x112a128c8390076 0x9442478017141e 0x20cc2de870d0d32)) (q (w 0x1e340c1876b026a 0x12c028835110e2 0x1e320c1c813021e 0x30c10342518cba) (w 0x60c4a48207817a 0x82c1e5879a8307 0x964246835110e2 0xd240c1818f0076)))))) (q (q (q (q (q (w 0xf2e08180510096 0x1d7a1ddc3bb0075 0x108c1d34493826a 0x1e521d3c44d0896) (w 0xe9c346875f0262 0x1a6430f81ff0402 0xd6424883eb07e2 0x25c4387836b0e1a)) (q (w 0xd443cd878b0f32 0x96408783bb0796 0x60c0c7819b0076 0x1f921d3c3490206) (w 0x1d7a1ddc3510926 0xd443f2868d0262 0x66c0c783a70776 0xb9c1a481030306))) (q (q (w 0x204c2de88328207 0x66c0c7875e8307 0xd4459b825184a2 0xa5614a82a70552) (w 0x20e2153c47508b1 0x258c41742a991ba 0x1a32173c83b1066 0x4e409783a7831e)) (q (w 0xe9c4a4413984a2 0xeee0c78182874f 0x15ba081c34f0205 0x1e8a1e5c28d0832) (w 0x40c420818f06a2 0xfc602d86e48207 0x1e32211c4210859 0x163a145c83b0516)))) (q (q (q (w 0x6c40de81b313f2 0x89c475444d836a 0xdb4359449393f2 0x13c401c83968acb) (w 0x17de1fb83da8b27 0x1c4230ec5b110d5 0x28a231cc1a30342 0x82c55b865b831e)) (q (w 0x3a4211465d891a 0x2af233ac35110e2 0xac33a80c901d2 0xd44438820b04a2) (w 0x4cc09c4675891a 0xeec3f2413984a2 0x1194582844a8777 0x112c18e8b348dcb))) (q (q (w 0x15bc10084090c3e 0x1a54256828b1076 0x1d7e3c6811f1542 0xdca175c3ff05d5) (w 0x112c227845f0732 0x210c3af842d0812 0x20cc3c6811f0dca 0x17c55086951026)) (q (w 0x129c28e804686e7 0x142a023c3250402 0xe640e8836f0c5a 0x1e4420484490746) (w 0x11c3ce82eb085a 0x4842be857b0a26 0xc9437283130b92 0x1be42a984e90f4a))))) (q (q (q (q (w 0x25bc38486f111de 0xf455086950bc2 0x1e0c3c787990f2a 0xf3c2b884bc808f) (w 0x117c24784910ba6 0x70c24185030a26 0x10b43c884090742 0x1bb43ce82011252)) (q (w 0x1a0c55086bf11de 0x248a0e8c7950e16 0x11c0e8891b0cf2 0x3a41b9818f0f16) (w 0x40c15c83a7002e 0x944246820b10e2 0xbae1a883bb0552 0x3240638417002d))) (q (q (w 0xd24175828d01b6 0xd4401d887104a2 0x102417342eb8cea 0x12b414589290ade) (w 0x14ac287428b9066 0x1b94421828b06df 0xa2e07481031066 0x1e2c023836f03a1)) (q (w 0x5c074828b031e 0xae41d3804100ae 0x82c438810f0206 0xaa45508695091a) (w 0xec10381390776 0x19d417583510272 0xbb4135865c8083 0x78433c82d50a9e)))) (q (q (q (w 0x3a421885a30716 0xa544388103002e 0xd4410583a70692 0x271400b4047891a) (w 0x11e02080470692 0x11d41d884ad15ad 0x5a09cc45908ba 0x4e612881390826)) (q (w 0x106414680db0285 0x11c1a48139074e 0x1041a8825110e2 0x4d409883a6808f) (w 0x1041a88251008e 0x11e30b813c8083 0x2652020c34f0081 0x3cc26e40db86a2))) (q (q (w 0x216a09ec02b0273 0x50e57d87950916 0x3cc4b541d186a2 0x21820f0c02b01e7) (w 0x2192103c79b0916 0x1c9a145c79f0916 0xb3c2b7428d890e 0xa56209842d0826)) (q (w 0xbae346848b0f71 0xdbe3d2848b10d5 0x143c2b681dd125d 0x115423882cf059a) (w 0x10b40da83b11516 0x104c14a84ad0dee 0xa5609e801d0056 0xb3634684890f81))))))))) (q (q (q (q (q (q (q (q (w 0x50a1b9c05507c1 0x36c07883a3933a 0xa5406d8a3d052a 0x1cf206dc29503a2) (w 0x2c3409d41d1830e 0x1be446b87050db2 0x267417542958946 0xbae01589c5027a)) (q (w 0x4f416680ed1479 0x4f601582eb0286 0x72166c34f06ed 0xa5413f42eb92b2) (w 0x10662458866852b 0x1af454389a50946 0x177428a853d0da2 0x1e742458862890f))) (q (q (w 0x106620c87a08913 0x115438284090275 0x121c29e83990da2 0x14542ee84d70ae6) (w 0x266a09dc4190912 0x125c1f2813b0aae 0xdbc1458207003a 0x4ee4ce80db05d6)) (q (w 0x7214ac5730529 0x117c14a899b0ac6 0x122406d84190276 0x81c14582eb06de) (w 0x2bda09dc99d0056 0x12bc175813d0762 0x50a09dc13b01b6 0x36c09d802b0cee)))) (q (q (q (w 0xebc226402b86a2 0xac2008a8e81b7 0x964120402b803a 0xf740da86c88277) (w 0xf8402a83810fd6 0x50e1468722827b 0xa361c880a509a1 0x2a3c015814706f6)) (q (w 0x51e1fa801c8057 0xae1a8899d0055 0xac3c4848b0ffd 0x113626a84ce85d7) (w 0x4a22ac0d1057d 0x11342cc40138056 0x1bfc32186ef0582 0x10c413f80d10e02))) (q (q (w 0x1774198837b0516 0xbac4cf845f003a 0xae1b785730912 0x26ac123801f03bd) (w 0x138c2a784d1072e 0x9fe17087b2848f 0xae20c84b10055 0x2bdc0e284a11381)) (q (w 0xbac2ef802b09a2 0xdbc2b984290812 0x2bdc244402b8832 0xac10384af052a) (w 0x3444cd845104fe 0x117c48d85570852 0x11c41b782eb0832 0xe2c1c884010516))))) (q (q (q (q (w 0x51c547801d133e 0x10c5478b03151e 0x2442015c3a3003a 0x65c3884043839e) (w 0x67439b41478326 0x51e0a382078e26 0x9fe0c9819d0e25 0x10e4058043114d)) (q (w 0x1d5a145c0eb0ec5 0x12214ac72f033a 0x6743d9404984fe 0xbae0dd891284ff) (w 0x10aa198c34d0055 0x6d4175436f86fa 0x10e02187f085d7 0x15aa1d1c37b1185))) (q (q (w 0x10662d28a7514a2 0x1c7440b89051049 0x1c6c482880a8857 0x9fc52e444d8ffe) (w 0x100c1c581430d66 0x2554547802b003a 0xe2c2144143933a 0xe2c359804884ff)) (q (w 0xac00e84730806 0x1ecc4cf8143151e 0xae303835e803b 0x1260ff81fd0355) (w 0x246a0a1c0bb0199 0xabc067448781c6 0x4a244c1050216 0x1da2009c331003a)))) (q (q (q (w 0x1fea00ec7430326 0x178c45d433186ae 0x22d4442448b8bd6 0x940108430891f) (w 0x178c2f288b8804b 0x62c0c08712897b 0x1e44241879c899f 0x47c225451d8f2a)) (q (w 0xc941d445578026 0x224c471883a8ac7 0x1c8c0d1882e8bbb 0x10e447c45df90ba) (w 0xcc44208745106a 0x193442e44398026 0x1cb40cf87548c0f 0x28443a7419f9126))) (q (q (w 0x1e41f642f385e6 0x4c3ce8809114a 0x224c0c7883a8c2f 0x19360c788328c5b) (w 0x21fc32ec8ff1065 0x1af60c788428ceb 0x1e52372c89b0f4a 0x18b43ce464d8c9a)) (q (w 0x1c060c7878a8dff 0x1c163a481930edd 0x1de2389c1810ee5 0x1ece3ce875f8302) (w 0x140429c8307086d 0x23bc50b86990df2 0x14542f28af10e1a 0xc9424744378026)))))) (q (q (q (q (q (w 0x14a4512448f9066 0x1c4c41945018026 0x240444945298f2a 0x1fae20484828f93) (w 0x18e631c89fb0e9d 0x4c0e786330485 0x18ce326887e8487 0x226a3f8c4ef157d)) (q (w 0x24cc23c46bd8d7a 0x20bc192889e914b 0x14e4192883a913f 0x4c55086950a02) (w 0x10de1d08436916b 0x1cb245dc83d1076 0xa54254843704c2 0x12f42f0866105d2))) (q (q (w 0x38c58c42958026 0x22ec1a88b3d052a 0x12f45508973113e 0x117c17f853f114a) (w 0x10dc3ce42958026 0x25cc44f82950f3e 0xbfc29f845f1542 0xa5600988a5097a)) (q (w 0x194a21bc0130d25 0x22d44f646938812 0xa5408f88b58a02 0x12f417f853f08be) (w 0x158c4594295914a 0x22ec3e5889d115e 0x112444f83630742 0x2a84330869512e6)))) (q (q (q (w 0x4c25e845f0bc2 0xa542568ad70812 0xa5645282ff0a7e 0xa54247c6fd091d) (w 0x12f417f853f08be 0x21b214ac013114a 0xea445946fd9626 0x172425b87cb115e)) (q (w 0x1bf43cf48d9897a 0x120c28a8409112a 0x22ec19285c911b2 0x25cc08f889f09fe) (w 0x178455088b50cc2 0x4c25e82ff0a7e 0x117c14a848f08be 0x229425e82ff0a7e))) (q (q (w 0x155c28e42958026 0xfac37d8440891f 0x25cc1d446fb8026 0x117c2f08aa10cc2) (w 0x1edc422885f0dfb 0x20bc4348013064a 0x12f417f853f10ca 0xef41df8b0e913f)) (q (w 0xb8425482230d96 0x15ec3cf83511016 0x14042e485c7023e 0x13dc428883d064a) (w 0x198422f8295113e 0x2a844b986950bc2 0x229425e870d0d0a 0xefe00982ff0a7e))))) (q (q (q (q (w 0x1b2e42687c70de9 0x135c46788cd0751 0x12dc22f832b0d96 0x1b2e51381ca8657) (w 0x1fec41c878712ee 0x78c19587b1105a 0x12dc290857d0af6 0x117c2e485c70a26)) (q (w 0x178433084f70aa6 0x1c243788aa112e6 0xda402246f58026 0x1aca08dc0130236) (w 0xb5c19880e30cbe 0x25dc365860286d3 0x1c3c2cc84250cde 0x20e426b83c106d2))) (q (q (w 0x1ec441687fb0236 0xc941938329106e 0x13dc2a9845f0dea 0x2a8434a8295113e) (w 0x1bc447786ed0da2 0x14fc45284bd0e12 0xd4400983bf05fe 0x1e34011832a864f)) (q (w 0x171c08f857d0af6 0x198422f85010b92 0x1bc455089730bc2 0x1b62011c0130e12) (w 0x10a456b836d0942 0x46c2ab88390812 0xc9c01183250f1a 0x1a5414a845f077e)))) (q (q (q (w 0x12f438486f11542 0x4c17f853f114a 0x7ac0918b1c8047 0xfbc4828069146a) (w 0x22ac59e873304c2 0x17242e3811b0a46 0x22e442083250a02 0x8c3eb88551146)) (q (w 0x1a544b986850da2 0x2a8438688ef0cc2 0xbfc29f845f0bc2 0x229414a889f097a) (w 0xb442c740238026 0x14dc19984310382 0x1a60f184ab06f6 0x1bf2011c02308f1))) (q (q (w 0xc943df88811092 0x12f417f853f0026 0x2294419888b110e 0x1ec37540238046) (w 0x112c18186628247 0x3c419284090ff6 0x171c16b842901a2 0x15c41ec838b1236)) (q (w 0x25cc34a86a5093e 0x1a920f5c0131542 0x25cc2e382958ae2 0x254a168c0131542) (w 0x1e342ab83038812 0x117c0f582d1064a 0xbfc29f8aa10d2a 0x7ae01184790026))))))) (q (q (q (q (q (q (w 0x139c1bd85610995 0x12ca168c7dd0ca6 0x10b40ee856f017e 0x17942f4883c864f) (w 0x7ae45281eb0653 0x155a195ca9b0f3d 0x9456743698fa2 0x22142898ade877f)) (q (w 0x10a42b088190e0e 0x1a942b8849f0716 0x179417f853f08be 0x8c45281eb110e) (w 0x1d72011c4790026 0xe2c39a86b3033a 0x8c421849f0806 0x100c0c5873483d7))) (q (q (w 0x210c0f587a5093e 0x2302011c4790046 0x239444c41eb8916 0x20d2280c8410917) (w 0x2c5c3ce4523962a 0x148e43885228afb 0x20ba32fc3a1150d 0x245c3bc46a58e0a)) (q (w 0xa72365c0130906 0x1bd6145842d01e2 0x4c55086950d95 0x1bf60cb87268d97) (w 0x242436588330ee6 0x1024352870585fe 0x127c201838b0852 0x1e1e243849e8d4b)))) (q (q (q (w 0x8c23b845f0d4a 0x134405282468d4b 0x1c8a052c4e306f6 0x1c1441787910316) (w 0x127c1c584290812 0x11dc22f86a5167a 0x17bc43442478046 0x2cbc41e46a5905e)) (q (w 0xdf448347059316 0x91c49987048f7f 0x1dcc0cd887e848f 0x101430347c79066) (w 0x181e1bd80a50d66 0x18e410086c31065 0x1acc2508405033e 0x181c1bd8b23014a))) (q (q (w 0xec22f86530812 0x296009824706a6 0x26a4033824d0ee1 0x38c359867902fa) (w 0x112c087841105fe 0x2a842f0869512de 0x117c42e885b105e 0x4c4c882ff1212)) (q (w 0x19d424185dc833f 0x48a303c99108be 0x43c3e4817d06fa 0x117c241844b1076) (w 0x93c0d541238026 0xaf403b807304a6 0xb840e782430ab2 0x221444188030402))))) (q (q (q (q (w 0x48c440888b1066 0x2a842f086950c86 0x38c218835109fe 0x1bd4204819f0c0e) (w 0xd4c01d80a5095a 0x264417f890908be 0x1ce009828b048e 0x1dd203bc9e310b9)) (q (w 0x45c1b6877b1196 0x1a1420485390852 0x2a8438686cb0d2a 0x1772052c0130742) (w 0x1b2c05284091626 0xbfc48480770f8e 0x1cc123845f1322 0xdec359841080e7))) (q (q (w 0x1772052c85d105e 0x117c241837b0d66 0x29432984091322 0xdec359865c814b) (w 0x29612380a510fe 0x5f41be807b0f71 0x6843a480e30d66 0x1a54225810f0bbe)) (q (w 0x117c42e882f1542 0x48a0cfc0131322 0x10c40098aa10d2a 0x24240cf860701c6) (w 0x102414582471322 0xbfc05284ad0dea 0x56c03d80a2814b 0xdf449587c1137a)))) (q (q (q (w 0x1acc071891b071e 0x1cc052887f0cea 0x20d2039c2470516 0x1e5a052c251152e) (w 0x48e4498aed052e 0x10b414e80bf0add 0x102421680e90487 0xbfc484848e853b)) (q (w 0x4c2ab857c8823 0x117c32984090fa2 0x21c2247c0131322 0x1a540918411053a) (w 0x4c17f89091542 0x117c4ec848f095a 0x91c4c882ff1212 0x91c039863300e6))) (q (q (w 0x32406e810480e7 0xd4c1a883d68247 0x2662123c4ab0886 0x245c0e7840911a6) (w 0x21043b5883d0ff6 0xda214ec0131072 0x78c2e58a830812 0x4c2de802308be)) (q (w 0x26dc59680aa87af 0x1e7a208c10b02b6 0x155a247c79107d6 0x24cc23d44ff8b7a) (w 0xe441c588e88aaf 0xa722bec47b093e 0x1a643788917040e 0x3c401d870d0e12)))))) (q (q (q (q (q (w 0x100c2de878706a6 0xe2c21484091236 0x29ea103c013093e 0x10a4204820715f2) (w 0x15f423d849f0716 0x16f4039845f0aae 0xf5c3cb42078026 0x3c430c429d848e)) (q (w 0xc7427f835f0f2e 0x7a4204824d0862 0x14ac23587a90c4e 0xf1c4cc43d7906a) (w 0x9641f681cf06d6 0xd4c1a8803b100a 0xf1e00987090de2 0x3a41b68ad10485))) (q (q (w 0x10243a7842d0852 0xf1c3cb84ff030e 0x1bc41eb889511c2 0x1c3438486590d32) (w 0x20d414e889111de 0x81c23b885d1132 0x1cc01182ff08be 0x155a103c0130b7a)) (q (w 0xa764c8870508ee 0x127c3b984030df9 0x81c419887f08ee 0x20ca103c023053a) (w 0x123423d43c78c56 0x18e42ca43d7840e 0x7cc0fa826d021a 0xd040ae834313ca)))) (q (q (q (w 0x2b7c23587a903d2 0xb4a0aec48d0a56 0x23a40f882c7050a 0x172c2b5820b10e2) (w 0x91c1bd84d30a5e 0x78e24681e30956 0x18e40f8c05f14b5 0x2c4c363817b0716)) (q (w 0x7d621684291566 0xba4123c25906bd 0x14c0be80e310da 0xd0c1cc850f042a) (w 0x7a4224831d02b2 0x123422f81f50812 0xbfc1a9803b0b7a 0x5f20acc0130342))) (q (q (w 0x38c0e7830b0c7e 0x229c436880b0086 0x112c222810f1172 0x5642048513033e) (w 0x123422f81a103ea 0x23bc36886590516 0x190c4b7870d0d32 0xa742de83510bc2)) (q (w 0x81c1eb815d03c6 0x1cc1a9803b0046 0x159426140438026 0x1fec26b81cf0872) (w 0x10c41c8841107a 0x1bc424683530076 0xa742de83510e12 0x81c1eb815d03c6))))) (q (q (q (q (w 0x10e009802300e6 0x940acc07d074d 0x15c42ea815f0142 0xd7412c85990076) (w 0x28042a18513049a 0x23bc26b86d10dda 0x63c3d1879f091e 0xaa4246820b13b2)) (q (w 0x67e00988710246 0xa5c111839b0a4d 0x1a6421a8a010a86 0xfac22084d70da2) (w 0x210441e88ef0e1a 0x16f441b882d0f1a 0xaa401b819f0026 0x10c4ec820b10e2))) (q (q (w 0x13dc2df845f0b7a 0x5740f1848d053a 0x8c039820707ae 0x246c20881048087) (w 0x38c01b835306a2 0x10c32e89bd0c9a 0x8c10383d702ba 0x105c259404380e6)) (q (w 0x19e425684df0ad6 0x168431282ff09ce 0x1ce01180430b06 0x20f20cfc6af08f5) (w 0x20d20fac5f10bea 0x17c103c6390b2a 0xd04157812b02c2 0x3bc4dc82fb036a)))) (q (q (q (w 0x88e20b86b301e2 0x1e5c2de85f306d1 0x4c43f8835112a 0x26e430089e4852f) (w 0xa5c43882f705ea 0x13b41c686790446 0x137c204819f08ee 0x29d4312845f00e6)) (q (w 0x8c02185830b42 0x10e35c82428047 0xccc21880270f89 0x67e255807386f6) (w 0x7a629581e908d5 0x235c28986d11401 0x12842b084c10baa 0x90e126835e8447))) (q (q (w 0xa5e3ba81931069 0x261446085ef1085 0xb1e2848aa0853b 0x20bc41d876b0f1a) (w 0x15c43ea43698026 0x2a8440c84830d7e 0x7aa1ebc0130742 0x17a441941eb897a)) (q (w 0xd4c3c54411911a 0x10d6409881d031e 0x10e6135826d143d 0x492220c8d307a9) (w 0xb0401e83d5002a 0x34406e83a706da 0x21c42168ab30852 0x2dc00987830f1e)))))))) (q (q (q (q (q (q (w 0x181434184090a72 0x1c2438584830d2a 0x1e241d082e11542 0x4c0c7879d0f46) (w 0x1a0c2048440802b 0x2de1d0870b0906 0x206c43f834d0c99 0x205c2418822824b)) (q (w 0x170c54981ac8883 0x26bc50b86f90cbe 0x11241978697127a 0x4c28a83a1086e) (w 0x204c41288290d26 0x117c40b88231056 0x12e20d6c29d0976 0x219421bc2590f9a))) (q (q (w 0x4c435882f10c6 0xc740fd831a8967 0x5d41af823f021e 0x96432c895b0c12) (w 0x1c2c386807905c2 0x1e7440488af11de 0x12cc24188b31076 0xa7422f803b069a)) (q (w 0xd2400985670812 0x194c1bd843101a2 0xd2c03944b38696 0x2252039c3490966) (w 0x12ce44d889307ae 0x210c41d83d71079 0x12cc00a83d7853a 0x53422f834d13b2)))) (q (q (q (w 0x22940d68073053a 0xd24011847d0432 0x8c10c88a5035a 0x4c21b401585a2) (w 0x20cc446834b0fce 0x222a039c887110a 0x117c039887f0df6 0x221440d888d0432)) (q (w 0x216c1688411110e 0x564528023002a 0x1ce0f5845f0881 0x12b456b84090696) (w 0x6b601188a5002a 0x1924432858710c1 0xa76435882f10d2 0x104630b8259115d))) (q (q (w 0x1b4414e848307ae 0x6b41a4803b11de 0x1cc1a681eb08be 0x542568ad70812) (w 0x4c0118219114a 0x9641f6880280e7 0x1e543f3834900f2 0x864419834d0696)) (q (w 0x4c441888703d6 0x8c039885b1036 0x19e2039c015114a 0x16942d0891d0592) (w 0x1be42e185710ad6 0x102420b8449127a 0x1794009845f064e 0x20ac41283a10a2a))))) (q (q (q (q (w 0x6b625688171046 0x9dc16b84550cf1 0x18142b585a50b42 0x1ffc38387090ae2) (w 0x192419483490026 0x20ea14ec4ad10d6 0x1f341e843278822 0x112403c86970d06)) (q (w 0xe8418180130a3a 0xd2c01d834d064e 0x1cc01181ad053a 0x117c10c88a5002a) (w 0x27c4421429d8026 0xd2414e83038652 0x8c10c8073035a 0x5623c88a5002a))) (q (q (w 0x86422f82951031 0x229444385e5110a 0x4c0398015111a 0x8c21a401588f2) (w 0xf0433740739266 0x170426b891504ba 0x1b3441082a30af6 0x1b44376811b0752)) (q (w 0x23bc34a89730cb2 0x1eb43fc82e11542 0x20a42f18815103e 0x46e00988251056) (w 0x5429f845f069e 0x8c409881700e6 0x117c499811a80e7 0x1a400a411b9026)))) (q (q (q (w 0x8140e4817880d3 0x8fc120832f065a 0x25cc32c895b0752 0x2a84477870b0f7a) (w 0x964034882106a2 0x1ebc01e8933104a 0x117c08d81390dee 0x207c3d6801509ee)) (q (w 0x20a42f1853f102a 0x204c40b803b1056 0x1a600980730046 0x11e2039c4a106ed) (w 0x275c40e406980d2 0x5e646d883c8237 0x2ce20d6c34b00d1 0x192c1d4825909ae))) (q (q (w 0x1edc435886510c2 0x2a844b9885f108a 0x23bc37686d10cb2 0x24a0e4c01303d6) (w 0x1e4102c3ed167a 0x4c453880b0f3e 0x1cac0c5879a84bb 0x127c1f2840306d6)) (q (w 0x7ac0e4825d04b2 0x1e409d41c98026 0x21a43d188b915fe 0x7ac385895b0392) (w 0x284c102413b8026 0xd3409d88390ff6 0x1a422f801303d6 0xec00a8933033e)))))) (q (q (q (q (w 0x297a09dc013035a 0xd343d241c985c2 0x18c41208079040b 0x191412c81cf0392) (w 0x210c45688111182 0x4ec2d7863d10d6 0x67c0f580690076 0x4c00a81ad1266)) (q (w 0x1a623c80690692 0x201209dc2a91121 0x62c38e41ad9492 0x1e2c0f5c49f0806) (w 0x2cf438e425d86a6 0x209412c83ed00de 0x17a412e803b1266 0x4c3fc88171026))) (q (q (w 0x8c415853f1042 0xcec18d425d85a2 0xed429b822b0266 0x10a42b08af715be) (w 0x127c1c8838b0b42 0x11f400a825d1266 0x8ac18289528457 0x204a00ac01500d2)) (q (w 0x541a8878b03d6 0x11e400a83490046 0x204c380881c802b 0x100c0c5872680d3) (w 0x206c1a68795093e 0x49400a88330046 0x120a00ac0150046 0x204c35788290bde)))) (q (q (q (w 0x1024411881b08be 0x6043c540438086 0x10aa0f5c353024b 0x135c0e486d5167a) (w 0x20840e78933104a 0x17bc0f5803b033e 0x204c3b487f91052 0x10c23b86af0026)) (q (w 0x10e0118015102e 0x1c020f5c19b1039 0x120c08d84091626 0x205c411881d08be) (w 0x1da2115c9411026 0xa5640e825d8336 0x8ac40d429d9026 0xa52115c0230086))) (q (w 0xa5601188130086 0x520f1c1e30029 0x72436a42d182ba 0xc1626b82590a86) (w 0x73c168882507d6 0x17b440b83530076 0x78c41088131052 0xf1c0130046)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,95),(10,9298253509369731408078),(11,1753274),(13,16980385949),(14,837755302798958650),(17,8966113035201688485947),(18,14429577351),(21,13614273622888107409456),(24,84122707067015),(29,11677712430),(31,36271464338120168576663576),(32,614087779472288341232139903070),(33,601706869324490920001766113462),(34,9298253519816232853706),(35,10470162529),(36,2028404386284037923464322595749894),(38,792727552393306248),(50,8117414163730685657232),(52,123157785854010),(56,129206173704365),(57,8670879544034477555811),(58,136904768422005),(59,123159128014926),(66,932325396946477086),(71,69823804979453883109982342),(72,932341339932188702),(73,131951059410991),(74,67707778714526292569571424),(82,15033680028),(87,136905372311697),(88,1135009371282956318),(89,11585037196439035723823),(91,4361035014311351723365945490137102),(92,8966104026352293486731),(109,614091710621479308325842731142),(112,716156463526002742),(121,118211393020039),(123,963870386017198219),(129,614090803521052000414520320094),(131,8892267487368790024334),(132,16913268865),(136,127558852731046),(141,123157785804858),(145,968360241816297608),(146,837756396472057885),(147,139104060121269),(156,14429905031),(157,126458870874214),(158,69823399119559065517736070),(161,116010557571221),(162,981886983952629915),(163,85772108693569),(172,52896334436872588398477409),(174,42041764588989783318394352938534543457),(181,9335147005214604058805),(185,1427417850506677007530128195947216313386287135),(187,6678437513345541177480),(188,131956429013104),(193,119859250683968),(207,8966176092743297056942),(210,80273610948643),(213,2028404386284037923462673126735878),(214,1008906382692851766),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(219,14905419600110310195234),(220,92918531571846),(221,95117554827398),(222,99515601338502),(225,109411771653779054783848495),(228,8539496120686536751460355525763110),(229,13208413748962376736809),(232,5608467799828595220511),(234,824258248148459656),(236,38689869460746878073749542),(237,134704335896755),(238,136903627784376),(239,819750800968704134),(240,13893034119),(241,2765623198128999750248070743766246738608529463),(244,626471111014333117122953724092),(245,1008908575474925597),(246,100067437764751),(247,9335174030106943537182),(248,7674741837310414930059),(250,16107184225),(252,936857586560737416),(257,2150183021712667094620374800023562),(258,138551015473182),(259,15033630864),(261,15033680016),(266,837765199746654346),(267,1067481768171782315),(268,138554170359931),(269,133055538454726),(271,1139544862318485692),(273,344406135228991139393765127051661093232678),(276,15101288605),(277,601709589407585052917409202358),(282,1121528813870399662),(283,968361341193633816),(289,11806713414681264357432),(291,96718788444595699669467183),(292,819754099772031030),(296,10604478561),(302,837755299107971130),(303,15638061258),(311,833263249520951440),(313,98416425255046),(317,138554707230843),(319,14430126289),(320,127558851551271),(321,828761847775830152),(322,828761847775830161),(324,120958493655094),(325,133605092483219),(326,1040449725449945271),(328,837769598330101906),(329,1089971177462849682),(330,601705660287977325182307451036),(331,123155772080153),(333,16175079644),(334,123157785837626),(339,1139531116342124698),(340,126454441230433),(341,37783101309053563100954672),(346,134706416558269),(355,2596450518979233524010710169018397),(357,136904701657295),(358,8670987639222433144970),(361,98968060395688),(365,11585118260682304167978),(369,117570471193471488694116358),(370,136905372827855),(371,7018293144695921301700897181007898),(372,1116992773347090489),(373,9298240006262598221958),(376,8043618165941666365563),(377,123155906756752),(384,138554707361915),(385,16913399937),(386,40377896820011732515123147396130136102),(388,1121528813870096557),(392,1080977169931051089),(393,563013731606028348),(394,38690127656592922642825242),(405,8855491084563197567006),(408,1116992773347082297),(409,15503999142),(427,136349642858551),(436,4746593926309002291333593708585024),(437,316949526759176625790766415920),(439,118211594076295),(440,139104932503705),(441,936862535571259531),(443,8670987639222433071242),(444,132505043845255),(450,5387097863744826122305),(451,5756041752418271895617),(452,1044962122311327951),(462,16711999545),(465,133606166716631),(466,133056612221051),(467,711649014735487073),(477,981886983952359521),(479,7933036784539971715207),(482,1094504467595583690),(483,119857237205082),(485,1094498968963309715),(486,117570471175457090184601610),(492,16711819448),(494,118210788909194),(499,8929278094949205328078),(502,316949526095008244352936173582),(504,114363102224523),(505,4612231017210527318076),(515,1053965466362183771),(517,133055538454737),(518,1945625415486521435),(519,1089999766509543502),(524,9187577560622265974936),(529,1089990971020722322),(540,8892168412026620747834),(542,1053962173397557326),(545,127008022716551),(546,111225344855148633803726895),(547,1094507216374653143),(550,911196412064095052748571549750),(553,15385134060407697850418),(563,12765583798204147130397),(564,133056008241367),(565,1139543212648227026),(566,927820692370874383),(567,132502963200081),(576,37783101309054662545375249),(577,4722848418613416312911),(578,1094498968963571890),(579,118211527041177),(580,702645664576848008),(581,1117015863494377537),(583,8855364983771751915550),(585,76473450479738993235148974),(590,139103322202320),(594,194620672491619),(595,38689574254271261716135983),(596,11806479192865622130736),(598,15705358563),(599,16242229475),(600,16242262243),(604,4612194984015461744688),(611,1094495670428213395),(615,85771571175455),(620,936832844864536716),(621,1089984372004577358),(622,14429634695),(623,15638126802),(628,9298140884736309698590),(629,1121528814205993129),(636,136905506611381),(637,131951999451233),(639,12765561280206010277919),(640,136354475524216),(646,129206508986507),(653,73450582456316567458594962),(654,579421832443497163427190292510),(655,15034138753),(657,15033680024),(658,277331515939561726010775109666),(660,119857371906138),(662,1396217599444312102),(665,9335151511563211866284),(666,1135039612953428140),(669,133606300934359),(671,138553096355963),(674,9335043388333347782801),(682,1135039059975954544),(684,38690127656586875127545894),(686,114852565058373787260248124),(689,4237577169922139385851620960443730226632417314),(690,118208171548743),(700,6789217056979600720008),(703,13355929156955920621615),(704,9335043392731394293913),(711,9298276039463032750258),(713,1085481872694517905),(715,1089973374606598168),(717,1396214294534086678),(718,8265078190510791786527),(721,824251650810232977),(751,123159127916622),(752,237503102533726),(755,8633778846318163615771),(763,132505044336838),(764,8855148803289835233310),(765,1089999763288317982),(766,14315123789751604543522),(767,14942159955973048975366),(768,9335174031210683146397),(769,15089887040847405711394),(770,3449143),(772,3514655),(773,3547451),(774,38690127755702903992205394),(775,8264983604474263158880),(777,7674552679528794251400),(778,9335174031210683621558),(781,3547423),(782,1135020364050055227),(783,38690127656593473002618906),(784,1769969634775760962),(785,38689869402176441069002778),(786,139104933011640),(787,16175169735),(788,11437499272096421175334),(790,128657893703711),(791,136905506594969),(793,123159933337690),(794,232756908816962640674497576974),(795,316946806048744545341571121166),(796,123155504037953),(797,1135039063197180016),(801,3547447),(803,133055269781627),(805,9150512902143969075257),(806,119857371422810),(807,5387097863744826122265),(808,1139514620849135674),(809,15503909074),(811,80273610948675),(813,810742502201761823),(816,3547457),(817,38690127656591273710993430),(818,1139544862318100653),(819,1139540462862180509),(820,1139539913106366621),(821,76473745663678469514150075),(822,8892393620597372199057),(823,1837523629186318402),(824,1139547611097555113),(825,102262836715584),(827,133055538454735),(828,15638126742),(829,108203104088588605979025455),(830,3023183),(832,3039567),(833,3481935),(834,3514703),(836,8633913994994351669371),(837,9335137998015014060238),(838,711649014735487006),(839,1139543212648366305),(841,15503908947),(842,3416411),(844,3514715),(845,1135040711861395612),(846,1035908187906162790),(848,133056611958907),(849,6494033123002691993736),(850,136353267327054),(851,38690127656593473002684442),(852,1089951383434608754),(854,138554170097787),(855,139104933011681),(856,118211460325511),(857,118210788843673),(861,1080944184179867760),(862,138553498501151),(863,3416427),(864,287236849716500806075570118703),(867,5866749245605387747352),(868,1040455773166624934),(871,120410415939723),(873,8265127720761850642528),(875,1053944577990287390),(876,13208413754460270772294),(877,932356186828841099),(879,8043748777478558138458),(880,2474741208494851100910749900685350),(881,302092432677639195864855101514),(882,138553498779772),(883,123155906789520),(884,1117021365079072888),(885,1053922586415644778),(887,3449209),(888,3449191),(889,4612109392530448465962),(891,133605092679827),(895,128657894129770),(896,837756398619598906),(897,133605361377487),(898,16644964481),(899,38690238463189494440640604),(900,230906032767070),(901,233105056022622),(902,235304079278174),(903,316949526759176625790766481464),(905,981870486714064927),(907,1053944577587634200),(908,132505581248714),(914,111225640025575111036100625),(926,684627416971264024),(941,1819518574713471015),(943,1053928081825734687),(945,133605092409491),(946,1085495067505270953),(962,1053962173532463302),(963,123709487833241),(979,1053962174002233551),(980,139104396075184),(981,819735405792378934),(983,837749804301860922),(985,1053929184693141569),(986,1139544862251368668),(988,927821796849270862),(989,1135035759562022942),(990,7600896314764337471503),(991,14429659271),(992,981864992377716826),(999,1089973375009251358),(1004,1135006073687965820),(1005,14352080331592878678034),(1007,15101190289),(1010,981886983952359454),(1012,9297996781647895527547),(1013,7785102518687781052495),(1014,138554706968699),(1015,136904768299161),(1016,136905372393641),(1018,136904701190297),(1019,114363101986951),(1024,792717656788680844),(1036,316950433490448341207379329116),(1079,133053390217307),(1080,10604445793),(1081,133055538217083),(1082,86871619936321),(1085,981886983549706264),(1092,139104932520117),(1108,1089997566144110694),(1112,56826155056903920744022156),(1121,133605361377478),(1122,127008023109782),(1123,716158662482223246),(1124,12322906976431257542726),(1125,12322934001327489499206),(1126,196819561537603),(1127,196819561537571),(1128,1058470171139195019),(1130,11142315338119512449038),(1131,3383655),(1135,121508719665298),(1136,9150621011627119288416),(1139,76473745663672969002844328),(1140,1094503917638443206),(1143,227057742069854),(1144,13208386729564038815782),(1145,8855148803293056737310),(1146,3481959),(1147,129207314800782),(1149,96766755192972),(1150,133605092876435),(1153,139104932528309),(1156,128657491705979),(1157,13060772240176380764199),(1158,8265069165717538734161),(1159,1094477525801844870),(1160,11437526296992653131814),(1162,13577348635934797389872),(1165,14430118038),(1166,837771247731761298),(1167,139104596893867),(1168,9335169527061702738093),(1169,1139543212648366288),(1170,851266649557827642),(1171,16175079631),(1174,7626800096939074717809861051875424),(1176,116009685147786),(1177,1974497),(1179,123155906568222),(1180,123155503915032),(1181,707150362641645626),(1183,981886983012835344),(1184,123157785616442),(1186,123159933100122),(1187,1134987379708313724),(1188,80273610948672),(1189,1008886590141939808),(1190,1094498966211584147),(1191,1843407),(1192,1040449725382910154),(1195,1139531115805253786),(1196,16980386011),(1197,3481903),(1198,316932297315487604913977212942),(1199,1139531115805270173),(1200,13577871106269472759856),(1202,1396217593001721878),(1203,247613398103490317664657686534),(1204,1891538234929102862),(1206,1094495670428688586),(1207,3547439),(1209,3416445),(1210,6715331001493094449206),(1211,1747451636638908482),(1212,833265998702715032),(1213,120410952876179),(1214,8929061900173704495227),(1215,1139547611231699122),(1216,1089994267609227360),(1217,1090003063702249584),(1219,16712081592),(1220,139104933011688),(1222,1117025760978100344),(1223,136355549806721),(1224,16644833409),(1225,8633895950355312517174),(1227,31133455732197912253612054),(1232,1053965470590263392),(1233,8633787858466026315806),(1235,136905372827856),(1236,132506722033840),(1238,16175169712),(1239,3481969),(1240,1094503917571096746),(1241,3449203),(1242,9298244509318241452204),(1243,136351858475181),(1244,9335174031210683580598),(1245,837756402579669050),(1247,1103514961828012178),(1249,85768417050649),(1250,120410953146515),(1252,79171347283993),(1254,837769594638655542),(1255,13208332681418425950255),(1256,1008892088102420545),(1257,3416435),(1258,936862532081139847),(1259,102264782725178),(1260,123159128031310),(1261,109412288162616967747461162),(1266,124806650757288),(1268,113643749955257346237980728),(1269,990912328639144095),(1273,1058466322848465038),(1274,129207784038539),(1276,1139543212648317098),(1279,1139544862318485724),(1280,13577312604388730871887),(1281,711635265403674654),(1283,111830139837875022511693879),(1284,990912328102273181),(1285,114362497957993),(1289,927828388952268815),(1290,1089970077414260850),(1291,3481963),(1292,139104060407989),(1295,837768498281513018),(1296,810742502202261534),(1300,98967590600768),(1301,1094503917638443174),(1302,100066162507830),(1303,132506252443855),(1304,1058466323049865370),(1305,1080959577744744497),(1307,123157517418550),(1309,1139539913509019818),(1310,14430101654),(1311,1094495120404332698),(1313,1040449725315760270),(1314,123709084516416),(1315,1139539913509036205),(1318,1616823056242884630),(1319,16712007797),(1321,932356186829086859),(1323,138555177189608),(1325,936858133631975564),(1331,1049453074198962316),(1332,1139547611231781052),(1333,11437499272096421175318),(1334,133605361377430),(1335,1058466322915647686),(1336,1013430326775750810),(1337,1139544861244612796),(1338,16712106153),(1339,118210789040281),(1340,1094498968359362743),(1341,38690127656611067336474650),(1343,563003285842837578),(1344,15503859878),(1346,1053963273782313166),(1348,1121528813870252208),(1350,139102986313901),(1352,936862535235395729),(1354,1085497266528559277),(1356,810742502202212376),(1358,61057026490673648194666635),(1359,6457072074813548388382),(1360,228707009511518),(1361,990912328102027403),(1362,124524082349806706056069180),(1363,1058466873409249419),(1364,13577817018542716682288),(1365,15101296721),(1366,968388282986668167),(1368,1053941280395296874),(1369,14430126215),(1370,927840490828922958),(1371,8892141388778314014750),(1372,1950088878576943126),(1374,84122707067025),(1378,5050894432363975042791408939614230),(1379,136904701657257),(1380,8486430115490425069607),(1381,136905574195431),(1382,1139547611231781084),(1385,1089990967195295774),(1386,810743601982406702),(1388,1121528814205984944),(1389,711654512695713822),(1391,1062978719844090062),(1392,15532708012446477598770),(1393,127008023134415),(1394,1121528814205984976),(1395,136905372598448),(1397,1139547611231748280),(1400,1909594969065898043),(1402,1008905284121591904),(1406,1035926881885814886),(1409,133605361377489),(1410,14429634643),(1412,1139547061408858332),(1413,133056410894551),(1417,118211594150041),(1420,15503909014),(1424,968367938397724810),(1425,132506655146199),(1426,9187311814154826997899),(1427,134705208270977),(1428,1139544860841705629),(1430,1080965627274182828),(1432,9187406391946964574286),(1438,1843345),(1439,14361829407),(1443,1139547611231649980),(1444,1139547610829095133),(1447,136905573728425),(1449,8670987648569691291822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe40f187011025 0x10c40e822b052a 0xbdc4eb41e38046 0x180453a89e50c4a) (w 0x26e42c1881d053a 0x8c021822b03c6 0x53c1af4043802a 0xec20482590896)) (q (w 0x53e009834b0ca6 0x454089839f12cd 0x15a4204844b0892 0x16640e98571084a) (w 0x218438784d70392 0x1bbc34a814f095a 0x17843848aa10cc2 0x192c3ff893310ca))) (q (q (w 0x21a43b788630d4a 0x21143db885b105e 0x10c22f843d10be 0x16e41b441138026) (w 0x53e41981159076 0x14743af84830e25 0x1024382834d029e 0x24cc089845f0ca6)) (q (w 0x3442cd414f8086 0x1784216856f0c86 0x117c24185b90812 0xb843d981d38026) (w 0xb1c3d141e3895a 0x4c3bf88b30dd2 0x8ac0f181148457 0xd34294845f0e0a)))) (q (q (q (w 0x53c08989330086 0x26bc59e844c8227 0x202c2dc84d70e16 0x203c40488070ff6) (w 0x24cc38281131006 0x292089c013029e 0x53e0218115869a 0xd2c0cf41138226)) (q (w 0x13c44f241e38086 0x2b7c19c833d0d1e 0x8ae00a852b03d2 0x2b240e486d51551) (w 0x219443084d704b2 0x1c1441788690ffe 0x72626b81c8852b 0x24c1f7806f0c6d))) (q (q (w 0x2b6a163c83d0e3e 0x127c20184cf069a 0x1fec0e782c685a3 0x20f426b849f0806) (w 0xa5416888391082 0x78c11587050076 0x4c02181130696 0x74c4494113829e)) (q (w 0x1a4c24141e390fe 0x8ae22f887f1126 0x8ac0c786930a39 0xd344c889d908be) (w 0x5408984770086 0x19340e9879c8457 0x8ac25681e3031e 0x6b417089d91322))))) (q (q (q (q (w 0x11dc021834d0916 0x25a20e9c0150226 0x73c12c80790392 0x72644888950f2e) (w 0x123c3cf81cf0609 0x67c0e4818f0552 0x74c0f4834b0076 0xd344ec848b035a)) (q (w 0x11dc4c88043067e 0x72600980150226 0x67c32987eb1075 0x4c2dc80b6833f) (w 0xe2c1118428816f 0x934050859d13ea 0x20f41f584d70c6e 0x73c05b883b02ba))) (q (q (w 0x284c02f819f1072 0xd2c091803b1292 0x1e3443887bf006e 0x1fec41a834d0416) (w 0x724419882f1082 0x2644021833f08be 0x4c00a811308ee 0x44e0098a7a816f)) (q (w 0x2da0aec9e511cd 0x15220cfc0150d5e 0x67c0a741c989de 0x6cc0998160829f) (w 0xa3c33c87bf0202 0x12b4119897f0832 0x139c27686250a66 0x67e2c1833f0b42)))) (q (q (q (w 0xd340ab8a670415 0xd2c1438b2d0636 0x26e4297850713ca 0xe443128a75033e) (w 0x160c2d084ed08ee 0x53c23b866b067e 0x10e00a8043016e 0x7459e87871375)) (q (w 0x204c3b481eb1026 0x29dc4eb40b78046 0x17bc09c804106f6 0x207400988291026) (w 0x5401180b708ee 0xd24021414f8086 0x974409414f829e 0x12b4164897e82af))) (q (q (w 0x18942d084e70cf2 0x540a785830086 0x29d427c8a1e833f 0x67c05b85830c02) (w 0x540a780430046 0x2b6a00ac0430692 0x4c0ba4023899e 0x2de00984488087)) (q (w 0x113a0a7c0130929 0x4c1e841758026 0x6ce00983d2833f 0xf520e9c013079d) (w 0x4c33141e38026 0x7ae00988ee83d3 0x1c22111c0130bc1 0x4c550422b8026)))))) (q (q (q (q (q (w 0x976009870c8467 0xc52147c0130e15 0x4c01d42958026 0xb1e00986f28077) (w 0x18320ecc01303b1 0x4c31a42c98026 0xc16009870685a3 0x1a9a18ac01307e5)) (q (w 0x4c24043278026 0xcb60098af08653 0x12e2197c013094d 0x4c0b943398026) (w 0xda6009855882e7 0xfb21cfc0130819 0x4c30f43a98026 0xf3e00986228783))) (q (q (w 0x20621e8c0130e1d 0x4c02043d38026 0xb9e00982e68083 0xdaa081c0130205) (w 0x13b45a440138026 0xb16162891c86d7 0x15421eac1850e3d 0x13b42d043d792f2)) (q (w 0xea1f9c58307db 0x17c0b1440d8496 0x10ae59e87308823 0xbea21ac4731615) (w 0x80416842fb8562 0x1fc1f044378742 0xb541a481da887b 0x8c40b341db8b4a)))) (q (q (q (w 0x11062988a9485ab 0x1126572822f1511 0x6dc16c831f06bd 0x7340fe81ff0bfe) (w 0x25bc120823f038e 0x32455e41b78cc2 0x1df40d1873105b3 0xc7e0d087590336)) (q (w 0x112e040807b0d51 0x28a0aac1550209 0x11360828151080a 0x54c05189610bb1) (w 0x54e0aa810502a2 0xf0419382dd0091 0x54c45f83250952 0x88c0f586610da2))) (q (q (w 0x21cc22688b704b2 0x4b43548011005e 0x112c0be810f0256 0xd4c41387f3063e) (w 0x17d442988a1069a 0x68c3988351101a 0x6843ac819b0efa 0x1362008c18f0f42)) (q (w 0x38c43c4049880a 0x6843d087590022 0x88a008c83f031e 0x225a0a9c0430c36) (w 0x10aa0aac0110936 0x225c23b877d032e 0x158a16ec83f0022 0x209c45e86610df2))))) (q (q (q (q (w 0xd3452b822303d6 0x17a43e988531142 0x1cc40c587a1117e 0x127c1c888b7107e) (w 0xb74239827b08be 0x225c0cb877d1266 0xb76398883f0022 0x225a18fc07f0c25)) (q (w 0x4616e8011167a 0x55216ec9730465 0xd4c01d40118022 0x17c095816282ab) (w 0xd244df85d68783 0x9ec19f82130636 0x2455388730266 0x10ae100829484f7))) (q (q (w 0xf8a225c14108b5 0x5fc38f43b98772 0x113e33e819e889b 0x115607780eb1291) (w 0x42223ec5db0dc5 0x2bd2084c3031266 0x1e12181ca290bea 0x23f438c837501b6)) (q (w 0x28bc35884710cee 0x36e084899107f6 0x28bc23883f30ced 0x168459383028903) (w 0x42417284ed0a62 0x261c084848103e6 0x36c1fb8ae701b6 0x22542f9883481b7)))) (q (q (q (w 0x1abc10d41f583ea 0x1c141fa849708e2 0x36c1ba810903ea 0xb964a781f481b7) (w 0x120644885f51071 0x122e41885f310ed 0x123e44985f51075 0x1d9206dc0db0a3d)) (q (w 0x249c06d449589de 0x20142fa87fa81b7 0x36e06d82e4894f 0xb9659382f70b51) (w 0x12ce44b85f5107d 0x2ce44280b30bcd 0x36c41785f510b9 0x160c2e583e68973))) (q (q (w 0x73c13e86e087cf 0x17d439444bb8bb6 0x12e406d806f08da 0x12f6135830288db) (w 0x12bc287824515b1 0xba419842458962 0x20bc2f9886485d3 0x54234433181b6)) (q (w 0x130e24d81f488d3 0x134e2c482ad14e5 0x25e0be8353012d 0x130c23884690915) (w 0x7d606d810903ea 0x265a1ebc5cb07ad 0x120416f84a3039e 0x17d43a784a7091e))))))) (q (q (q (q (q (q (w 0x131416b8a4c88d3 0x20e40e784a303ba 0x154c41d84b1046a 0x344214836d0076) (w 0x137c2d0448b885a 0x13e649989908987 0x167c1eb450783ea 0x16244c384010536)) (q (w 0x24cc28f43d78212 0x11a4245450983ea 0xd4c01d846b1616 0x10a41b685530212) (w 0x130c1eb84a701a2 0xf5e21680f11626 0x10240fa85070a12 0x241da4469887e))) (q (q (w 0x247c1a682c50a1e 0x12b415282d30a56 0x15a427784e10ada 0x12cc31289890b06) (w 0xb1606d81091266 0x7d421f846909f2 0x24cc0fa44698812 0x122e11689ac88d7)) (q (w 0x42450c85d9068a 0xd142958a84868b 0x36c22c89eb025a 0x49c2d443458212) (w 0x147a261c109164e 0x12ea270c1f303ba 0x8d410084810946 0xec25984b1091e)))) (q (q (q (w 0x156c340819e846b 0x143c25083990977 0x11b42b8823513f2 0x8b4112803b0baa) (w 0x9f4270830304ca 0x129c1f28405049a 0x25041a889a7135a 0x130c4c484b30bb6)) (q (w 0x13e4235810909da 0x2d241a681f50812 0x11ac4a2834509da 0x424204846909f2) (w 0xdac4c8446983ea 0x15c411a436b8212 0xc0c11682650baa 0x26b4253824d09c2))) (q (q (w 0x26241b584c306a2 0x26440fa834509da 0xdae0a089410212 0x143c03882450429) (w 0xdac29587a90a16 0x262422e8141027e 0x4244c881f509da 0x11b425084ba8283)) (q (w 0xec4fc857104fa 0x99411285d51282 0x1384181822d069a 0xd441f28405094e) (w 0x14ac49187a90986 0x13b44c484b30bb6 0xe64084899103ea 0x11b416842158282))))) (q (q (q (q (w 0x26b41f28405049a 0x26444a08201134e 0x123c0a0839903ea 0x2d241a68155042a) (w 0x7d4084834509da 0x128c23e41419322 0x2c8c2d084810ae2 0x12cc2478513083e)) (q (w 0xe644c889890962 0x42429583b70012 0x16844c8421581b6 0x129c360803a848b) (w 0x1fc44a083530902 0xf9c181844b1646 0x9142b885890b96 0x262425984b1042a))) (q (q (w 0x14c4289899101b6 0x13b4084852b091e 0x5044c8846903ea 0x856276899081b7) (w 0x4242ec822d0a95 0xd162e785a0848b 0x93413280710469 0x15c41a889ad094e)) (q (w 0x91422883450baa 0x250408489911312 0x8d42758302846b 0x36c10a89910986) (w 0x36e1a681f50282 0x262420d86270435 0x36c0fa81091322 0x5064c881f509da)))) (q (q (q (w 0x8564c884ed03e9 0xe842518a4f08f9 0x4244c889890966 0x132c1bd841a846b) (w 0x262425882350902 0x144c295848f042a 0x11a40fa81090282 0x42606d89451322)) (q (w 0x42416283d70a3d 0x24cc0fa80db1322 0x100457240db83ea 0x50629886668213) (w 0x24e443881871069 0x13bc3f74215926e 0x2b1c33884b0846b 0x852122c4ef1312))) (q (q (w 0x141c06d81f5046a 0x153a11ac1f51266 0x13b420282e5097a 0x82c11a850703ea) (w 0x36e06d846b042a 0x36c25c89330661 0x2bc08485de81b7 0x16241228ab50a62)) (q (w 0x279416541099596 0x162408483f70892 0x10e2084cacb048a 0x1afc2bf83a7069a) (w 0x36c56a826f0466 0x7d4134838483eb 0x2bf42d98af50946 0x2ac45148a15145e)))))) (q (q (q (q (q (w 0x1624006800b000e 0x144c29885cb092a 0x248c2a485a70b42 0x42427689890a9e) (w 0x11c4e8883483eb 0x7d61fb81f4808f 0x2ad4057819d0e45 0x7d441787f11112)) (q (w 0x1d2417a8986842b 0x216210ac1f5042a 0x7a41b680d1085e 0x169426a82d7097e) (w 0x102411586f10b42 0x9f42ad855f0ae2 0x1ffc11589b310c2 0x36c0fa8109042a))) (q (q (w 0x7d42388076846b 0x169c296842e848b 0x13040ec84d506da 0x21641a587e31592) (w 0x8ac378860510c2 0xb242048235102e 0x1ffc08480db0ae2 0x8d60fa8867042a)) (q (w 0x1de238847500ed 0xa4211ac23507d9 0x2cc40628665067a 0x10642b4856b06e2) (w 0x7d410a86250b06 0x219c2518234818b 0x218427b84ad018a 0x91210ac10903ea)))) (q (q (q (w 0x16c4ff83b508ea 0x218c4fc852b0a16 0xed211ac1f5042a 0x10142ef407780ee) (w 0x13bc0e482458d1e 0x1dc2ec8227156a 0x142c02d82350b12 0x854431852b13f2)) (q (w 0xfcc257407783ea 0x269a03bc10900ee 0x7d429584ed048a 0x12b4062840e8393) (w 0x4240fa80770392 0x3164d7828e80ef 0x1532084c4530465 0xbc05441c987fe))) (q (q (w 0xd343c941f58106 0x8564188b3f002e 0x153a11ac0210209 0x3240b1424589ca) (w 0xb1601483968523 0xb2e2d082fb0b4d 0x2a92172ca17051d 0x16b428a85e503d6)) (q (w 0xc0e342825c85f7 0x20e216ec2dd0b91 0x16d441943318db2 0x3bc10a4345907e) (w 0xf5e2db81ea86d7 0xb7619285b105b9 0xc162d585730609 0x1e7c397818b1079))))) (q (q (q (q (w 0x8ce06d823287cf 0x9c2172c2e50a05 0x88a138c1bb0372 0x7ec16343ed9572) (w 0xa5613e829487e7 0x103e38881870e29 0xd8c1b384fd109d 0x1fb423888728833)) (q (w 0x10be1d588d08837 0x260221cc44f0a81 0xbc0824449831e 0x1efc0c385968897) (w 0x24ec09687cf0c8e 0x16fc492887310de 0x11220c3c0110b6e 0x16fc224c9250936))) (q (q (w 0x442db887308ea 0x114e27987ee889f 0xf7401280ef0059 0x1ebc20f803306fa) (w 0xb420a8646805b 0x61c153844f0f9e 0x21cc00885b70ca2 0xce0968164805b)) (q (w 0x21cc23a802d0bb1 0x19a41428064805b 0x1734350887308ea 0x162c15b82b1005a) (w 0xcc0c487ce80cb 0xb42e6858b056e 0x1942cb887308ea 0x19424d898080cb)))) (q (q (q (w 0x126a032c87308ea 0x165a0c3c87308ea 0x61e0c389810312 0x4b40198143054d) (w 0x21cc23a81870f9e 0x1942c4802d0b9a 0x1942c4897d08a6 0x1a8443984750cd2)) (q (w 0xcc59488728067 0x11d42df84490067 0x19600885b710e6 0x26341af82e101c1) (w 0x19c229866102fa 0x111421c89d70dba 0xfac1a9803b04b2 0x2494328849b1302))) (q (q (w 0xeac40b8033063a 0x1f3c096895f0732 0x144c295882500ca 0x11d400885b7005a) (w 0x16fc2ed88730d42 0xce0978160805b 0x21fa032c34d10e5 0x50e294864d0036)) (q (w 0x21fa0c3c07903c5 0x62c3268727167a 0x16d41a2806515a6 0x63c4a540658022) (w 0x852142c9490d1a 0x18447d42b781e2 0xd1606d825c80c3 0x10421eec4e90f2d)))))))) (q (q (q (q (q (q (q (w 0x107e052820b0266 0xc46188890d1129 0x112641085b11159 0x6ca227c5bd10fd) (w 0x9a42a7445387de 0x17ec4ac862c88bb 0x1a8418083a5069a 0x85a180c0110b66)) (q (w 0x20ea10bc31b0696 0x2921d2c8130b76 0x16ec40e42a7854e 0x11a61d2862d031e) (w 0x11ae38e85bb0e59 0x100c235818b0749 0xd4436b8469093a 0x11b61a486ad1212))) (q (q (w 0x24241808b030429 0x1da42dd877888fb 0x123e0cd83a48903 0xedc0dc80870fed) (w 0x1ec13843b780be 0x28c133826d0102 0x1a2401a83b70156 0x4b44af85450b02)) (q (w 0x131c24684690dae 0x123c24084750602 0xe92138c9090d5a 0x9c6138846b0346) (w 0x9c438b81a10749 0x9c424e89a084e3 0x9c6356890908fa 0x11d42ec821708b5)))) (q (q (q (w 0x1e3210bc33f026e 0x8e011876b089a 0x9c410b89590229 0x85e203887e822b) (w 0xd3432685b90dfd 0x4541d2c271091a 0x62c59e872c876f 0x20ec138834d0f3a)) (q (w 0xede08a83b7042e 0xedc2dc834d0285 0x291208ac11504e2 0x1af20a1c83b0652) (w 0x102194c62d0b5a 0x16e44ed40418bda 0x6a60d48202876f 0x4a101c5e507a5))) (q (q (w 0x164402040138bd6 0xf462f583d08083 0xb72182c5e30609 0x10142c942dd8bd2) (w 0x210c0a1871e87a7 0x127c31d84cf0126 0xec1148933167a 0xd343dd83290696)) (q (w 0x45608a821904e2 0x50e42785bb1029 0x2ab210cca030f11 0x45c3ba427187f2) (w 0x226c2d8881c822f 0x51402581688653 0x18c05541458296 0x52e028814a880f))))) (q (q (q (q (w 0x2d1c566823105a5 0x59c052444d92fe 0x2264470892c88d3 0x1e8a235c98f112a) (w 0x27a43d1447d8432 0x8c456644818f36 0x3740634231968e 0x5160a28164818f)) (q (w 0x19400a83f50f4d 0xe9410b448f8936 0x16dc4064217891e 0x9ec01643a58ff2) (w 0x1fb4180806508ea 0x441eb89d6805b 0x136c4c18a010da2 0x26041c8838d14de))) (q (q (w 0x134c26a821f0a26 0x240c2d082ad024e 0xc0403285db06e2 0x126a13dc7ed0b12) (w 0x28ec4be43718836 0x106e25787ed0602 0x6ec0c480ef0f9d 0x19e459084150b2e)) (q (w 0xc04106806509be 0x13cc4be841b0c8e 0x9ec1b8898109ce 0xdc60cd8812841b) (w 0xb400885b702ad 0x1943f684711302 0x14bc11385d902af 0x1fb4180827b12fa)))) (q (q (q (w 0x125c1b88980844f 0xb400885b70ed2 0xb2a0abc38b02ae 0x1401380cf020a) (w 0x55c26881df003e 0x7e13d820d005a 0xd4c3e781811025 0x442db8769003e)) (q (w 0x1a0c0c3401f805a 0x3ac16087cf0c82 0x6ec20a842d01a2 0xe641b6864706fa) (w 0x143c1d584db0762 0x73c032852f044e 0xc042578a470076 0xe9413d897d0fda))) (q (q (w 0xb2a00fc01f1152 0x10a420a81bb01ce 0x83400f86470862 0x14bc113850f0762) (w 0xc043f6827b12fa 0x20fa00fc2d700ca 0x6ea013c8130b6e 0x7c32389c50272)) (q (w 0x14bc113850f0762 0xc043f6827b12fa 0x7e10685a700ca 0xb400885b70039) (w 0x7c17c8027003b 0x262400fc20d0b4e 0x2734408402789da 0x15245818016819f)))))) (q (q (q (q (q (w 0x7c0f987e9045e 0x210a09cc53f09da 0x4e44d441578b62 0x7c20981dd0852) (w 0x9c00b853f09da 0x5c2c285a0802f 0x85200bc01f09da 0x26e4282825f002a)) (q (w 0x57400f890905de 0x14bc4c4862514ea 0x9e00f85831212 0x262409cc53b0429) (w 0x29a4013820d803e 0x127c23d4027803e 0xe440ae8343041a 0x160c093898914ea))) (q (q (w 0x189401385d1003e 0x16c43a14027803e 0x4e400f420d8eba 0x55a09cc0270a7e) (w 0x55e106811b0342 0x83641e83eb105d 0x7c1b688c30429 0xec405c42278a7e)) (q (w 0x97e30e88168173 0x85209cc1390b4d 0x1ec175427b8e06 0x404064817d0102) (w 0x19c35142cb825a 0x58418e822d12ba 0xec12c81cf0596 0x4b401b806306a6)))) (q (q (q (w 0x2c439a87d9019e 0x68c17c82f505ee 0x176c4218157031e 0xb5c2aa86ad0a7e) (w 0xbbe2d882eb8652 0x9dc32182bd019d 0x6bc2b786870796 0x11441bf81c51196)) (q (w 0x23a451583990762 0x139c2558045044e 0xca423f82ef0892 0x1554356853f003e) (w 0x97c09c82d7002e 0x1a6c10a40cf804e 0x33c29f8473003e 0x89e4a780cf804e))) (q (q (w 0x112411382eb08fd 0x4e406783ab008a 0x1ab429f801f0b62 0x1a8a022c017004e) (w 0x36411687af00f6 0x18c082816101be 0x1c743f480370596 0x55c0d182f905ee)) (q (w 0xdc43b4812d1026 0x114356853f002e 0x5e09c80270652 0x5c058818f1025) (w 0x5e01380450652 0x2cf438e81971025 0x11400b84730ed2 0x15ba00bc0270a7e))))) (q (q (q (q (w 0x116413980bd036a 0x104c55983b1085a 0x1ab410a802792da 0x11600f80170a7e) (w 0x21ec0d0844f0235 0x160c53a40b18306 0x36600f8045019f 0x3640ae82ad0c49)) (q (w 0x5c0228231168e 0x16f44454017803e 0xbc200fc0171052 0x1160058007001a) (w 0xdd41fb83730e31 0x98c1338a2081b3 0xce06480328273 0x10c421684c903b5))) (q (q (w 0x67a0abc0e905ea 0xabc082419f8742 0xac2a041db8216 0x1ac409e89508057) (w 0x89e51f8014827b 0x97e18082870229 0x572143c29b0415 0x2d1c31280cf055a)) (q (w 0x196415d84a8819f 0x8040f5832f06d2 0xaec1b442ad864a 0x7ac32c84a9058e) (w 0xb2e0d089c28577 0x1cdc3a7819b0e89 0xbac165829685d7 0xb2e34281e2852f)))) (q (q (q (w 0x294a067c231019d 0x37c0be4231875e 0xacc0b340df8102 0x336004805f019a) (w 0x150a159c11f02e9 0x844ea40c5818a 0xbb6176857885df 0x85217bc44f1039)) (q (w 0xeec17b4329947a 0x75c364821486e3 0x194255816b008a 0xd2429f846d0a5e) (w 0x62c59e893e808b 0x10417b83510fca 0x60c00f81e1008a 0xfc428740458692))) (q (q (w 0x3b410a416b875e 0xbdc1fa816b05e2 0x7c19481e10082 0x7e23680450692) (w 0xebc17882731299 0x11400f84ab078a 0xd240f0806508da 0x2f4518401f8652)) (q (w 0x6d416640418182 0x1041d5834903c2 0x7a020c329003e 0xa344a8404584f6) (w 0x12bc10a83ab0702 0x7c020842f008a 0x4541678328803f 0x2cf4011401f803e))))))) (q (q (q (q (q (q (w 0x1dca022c0a50083 0x1ec0be40bd8b7a 0x193c11b40ed8256 0x4f20b5c0eb01de) (w 0x63444841d78702 0x9ee23a8a0884e7 0x10a146c3d50f19 0xff42914043823e)) (q (w 0xb3e2b982fa859b 0x5217dc3031191 0xba2181cb0307ea 0x7a426a82d70b4e) (w 0x4400e827d018a 0x127c12c83e50606 0x5f439f80d10936 0x36c499875706a6))) (q (q (w 0x1d041a687430e8a 0xc0e59e8710803b 0x4ac39b8745032e 0x21ea00ec351003a) (w 0x114a194c597147e 0x1a0c26a82410502 0x1d4c14780c512b6 0xd443a083290752)) (q (w 0x1d2439f8a3307de 0x22c04480510e22 0x74033805500f6 0x1d1406d89330eae) (w 0x2b439e401d869a 0x1d4c1118443036e 0x1d443a3873b0752 0x1d02044c74501b6)))) (q (q (q (w 0x1d0c044828186a2 0x226033801d069a 0x9614580250e79 0x942cb808902a9) (w 0x21ea012c01d069a 0x92044c59714da 0xd4c39f817d04b2 0x8dc3a289330eae)) (q (w 0xea41404025803a 0xe0c3a9874900de 0x10b4061873d0886 0x36c11b80890862) (w 0x984012834d003a 0x24cc3ab8b3d0e22 0xc0a00ec1550e8a 0x7439c87450316))) (q (q (w 0x11842318976803b 0x22611b874a804b 0x9fc11b817b03e1 0xbac3a5842d0852) (w 0x102431c874f10ea 0x33606683c082ab 0x2c20f8c0f701d9 0x9863a78875069a)) (q (w 0x1d542418491033d 0x93412c87570f52 0x1d1c39d8223036e 0x97434285f50ea2) (w 0x2b4363817d00ce 0x9fe43a85f50e7a 0x9fc040808902f9 0xd4c39f83510e82))))) (q (q (q (q (w 0xd5c0f4408990ea 0x4421081dd04fa 0x22c40b08015055e 0x17c0f880d102ce) (w 0x17d4044800901da 0x10fc43a83510e82 0x11143ab40898786 0x176439f85130a56)) (q (w 0x5d41d0875506a6 0x44c368869908be 0x21d42fa81eb04ba 0x422044c089021e) (w 0x174c008857104fa 0xd7c28982e9159a 0x88c3308259088a 0x7762fa81eb0da2))) (q (q (w 0x144c29581c30ea9 0x7743ab826d135a 0x17d41478a170e82 0x2ac1ab82428387) (w 0x57c205803914ea 0x1d040e18015056a 0x2a6418e83c3087e 0x88c33083430682)) (q (w 0xd4c39f874b0bea 0x46c044887506a2 0x10fc1308155069a 0x18e43a7887505d6) (w 0x93c12985248073 0xaec16d82590113 0x1d54289850f03f6 0xb7430583990736)))) (q (q (q (w 0x1cec1118a7f0906 0x46c39f84650bea 0xe43ae834d06a6 0x21d41a8874102aa) (w 0xe621f82610e9e 0x5561fc83751521 0x21d401c87490e96 0xc3a01cc74f0c72)) (q (w 0x57e13e86290472 0x5f420a80810e79 0xb1a0e1c237085a 0x440fd875d04fa) (w 0x2e41d8805d08ea 0xe544da41dd954e 0x96403080a10eae 0x1d543ae82ad049a))) (q (q (w 0x18423a80cc80c3 0x1ec02f81dd0e2e 0x1d2c1a6811b0386 0x1d3409683530e7e) (w 0xbac1a887410072 0x1d3c31c85f510ea 0x70e242801080c3 0x11620eec6250021)) (q (w 0x1e402141f188e2 0x90e00a8acc8087 0x1d12127c7630021 0x196c09c406180c2) (w 0x91a09cc26304ce 0x36c062424781b6 0x6740c58738818b 0xcc441e4253881e)))))) (q (q (q (q (q (w 0x98603e8a9c84bb 0xa5413e823b07d9 0x104c008423b81b6 0xa062b5801084ff) (w 0x1632156c4ab0021 0x243c00842af8aa6 0xaee2a984b0856b 0xd7a16dc5670021)) (q (w 0x154c14942e981b6 0xbae2a984208527 0x42181c0db0b31 0x36c29e4329882e) (w 0xd7e06d85c48663 0x171a0a7c0db029d 0x36c2a1437381b6 0xe0651f801086ff))) (q (q (w 0x295a1c1c553095d 0x29e400843958aa6 0x7a606d81e88737 0x86a1d2c5531611) (w 0x111c008421b8aa6 0x7ae06d81ea8777 0x8aa111c0db0445 0x36c147422b81b6)) (q (w 0xf0606d8482851f 0x102a1e2c5531615 0x1bdc00843cb8aa6 0xfbe381801087db) (w 0x7621f8c51b0021 0x36c16441d981b6 0xff64bf80108593 0x2482205c58f0021)))) (q (q (q (w 0x29a4008440f8aa6 0x105e57580108827 0x42193c0db064d 0x29b4008441b9606) (w 0x10fe29d80108843 0x42197c0db065d 0x36c0b944478c2a 0x11264d8801082e7)) (q (w 0xe7a1b4c0db06d1 0x36c1d4439f81b6 0xf3e06d83ce8753 0x40a227c5530fd9) (w 0x154c211410381b6 0x5600a80108847 0x42229c96d0021 0x36c08943a38746))) (q (q (w 0xa2e14580108227 0xa520dbc0db036d 0x36c21c429581b6 0xb9606d82e48873) (w 0x54a1ebc0db07ad 0x154c032415381b6 0xc062a9830080cb 0x42084c0db0211)) (q (w 0x9c008415d82ba 0x89e1138010804f 0x10aa226c44d0021 0x36c240442b81b6) (w 0xb62a9802c88c3 0xaa05cc0b90021 0x33c008402b81b6 0x10d62a98434819f))))) (q (q (q (q (w 0x4206dc0db05f5 0x18bc00842438486 0xbee0d089c88023 0x2a1dbc4a3076d) (w 0x23c2131c26704c6 0x68401c426789ae 0x118e13e81e88073 0x1fea236cb3d0e35)) (q (w 0x6843fd419d833a 0x1d9c0c8846c88f7 0x1d0423d880508ee 0x65c236880488ff) (w 0x1fea236c7fb0336 0x1d9c23b88050346 0x1efc3d5448188da 0xdc071812301da))) (q (q (w 0x28c02f80e08907 0x120c10a448582fa 0x11dc240871b146e 0x11fe23f846d0ece) (w 0x1eaa240cb3d146d 0x1ec04089750522 0x38c10a409d813a 0x274247c17d0907)) (q (w 0x2a34596810a8923 0x124409580e106a6 0x124604e80a1080a 0x5f44ba81510895) (w 0x274248805f01c2 0x544070844a813b 0x28c242805f12ea 0x324082409d813a)))) (q (q (q (w 0x1ec04080e10f56 0x1604124409d813a 0xbc01a89750a8a 0x27623f8481013a) (w 0x274225c46d0ecd 0x65459e8804813b 0x65604e87410ece 0x684236c01b1009)) (q (w 0x65404e87410ff6 0x1fec0d1846c813b 0xa220cac09d0e36 0x1c6c0ca87670332) (w 0x85204ec47f013a 0x38408541959626 0x1fec0d6848f0256 0x1eaa0ccc44b167a))) (q (q (w 0x28dc040c07b0102 0x112c59e81990192 0x2cf40d64199821a 0x28c2028b2c8513) (w 0x37c3d5446d8142 0x38408280c902a2 0x1fec144844b00be 0x546116834681bf)) (q (w 0x2841a6817702c2 0x6b4070807b0256 0x37c225809d167a 0x3863fd81990202) (w 0xed401580711325 0x5f43fc812d064a 0x202c0d6834d01da 0xfe420284030492))))))))) (q (q (q (q (q (q (q (q (w 0x28c12681f307ca 0xb5c04e88110142 0x3840ed80df0332 0x204144402b8896) (w 0x38408280c90056 0xae01b87fb0896 0x1c628a83a10871 0x852040c3c50429)) (q (w 0x1fec0d188050f0e 0xac516802b0e36 0x1d040ce871a8057 0x201206fcb3d0056) (w 0xac3a080df08f6 0x37e23980148057 0x3862028401008d 0x106c2a8826b008d))) (q (q (w 0x11d42988215087e 0x384220410188e2 0x14c408085d90282 0xec03783a881c3) (w 0x19b2037c24d04ca 0x13b40238101880a 0x5de23a84710a62 0xa6c0a080af008d)) (q (w 0x122c20740af82ee 0x2be29880e1015e 0x60c17b81a3127d 0x11c2028a9481c3) (w 0x50649983430a62 0x19e4313817b07c1 0x9ac1fb820b0a92 0x103c2ec89ad002a)))) (q (q (q (w 0x8540a089330a62 0x90c10a4141815e 0x124c19780b282ef 0x5dc1c1827d079e) (w 0xec111860b053a 0x14c402381c906a6 0xd0c184831d015e 0x50419e8017045a)) (q (w 0x2ce1a18933014a 0x40629884ed0201 0x104c2a883cb0429 0x10240ca417789da) (w 0x9f42ea85710212 0x68c0d080610e3a 0xd34298841300ca 0x2bc05981010416))) (q (q (w 0x20441c41098282 0x19403b817700de 0x2bc08081090e3e 0x50429880b30826) (w 0x1bc04088908213 0x424394807702ee 0x2cc20980650202 0x24cc05781410a62)) (q (w 0x1ae03583a880df 0x85203bc11710fd 0x148c10580370246 0x2be13584068103) (w 0x3a040c0810149 0x2af2059c94b031a 0x56c02f83a70042 0x294040859d0152))))) (q (q (q (q (w 0x4061058523006e 0xb041bd81cf0551 0x88c014864301f2 0x87c08a8547072e) (w 0xac4152812701a2 0x41404e82d70053 0xd0406581d5021a 0x9a4136803b1452)) (q (w 0x2bc040818f0202 0x2941058523006e 0x414073894a8203 0x52a084c15b00be) (w 0x76c0b080e70c1e 0x9b457a83410196 0x11d4084859d0092 0x4042918037015e))) (q (q (w 0x294040820b080a 0x3e42a382c48093 0x7540ed8283024e 0x2bc040826d15ea) (w 0x252a07cc0a5006e 0x56c02f81050042 0x12407c859d0152 0x10140808523006e)) (q (w 0x12605280810416 0x21454f82350131 0x2ac054815b00be 0x27423e80288133) (w 0xd040ea81db0506 0x2641348ab70076 0x101401b80af03de 0x1e5c040820b0a46)))) (q (q (q (w 0x1e6a014c0a50092 0x1260e281cf0666 0x20ea040c23b02a5 0x10241e0855f00e6) (w 0x117c1da8455085a 0x8ac4d9882f1066 0x10a2039c06506a6 0x1ec02f82eb14b6)) (q (w 0x27413e80730012 0x46c0aa83510796 0x18441a82fb069a 0x85423a84770a46) (w 0x3b406881e880e7 0x25607580948133 0xd6c0af409d8846 0x190c30581b70153))) (q (q (w 0x5f401d80670446 0x274056812906a6 0xb7c13e8099012a 0x212c44787c300ca) (w 0xd4401540998342 0x18e41a6811b0132 0x854291806100e6 0x1c7a039c47708ea)) (q (w 0x1d1404cc191167a 0x27603982970ed6 0x27407ccb3d028d 0x902039c073052e) (w 0xf342fe81c704aa 0x88411f409d82e2 0x406183829f066a 0x7f4252875b0ab5)))))) (q (q (q (q (q (w 0x1954080830f065e 0x73c0e685ff0d56 0xb0c08e816f0232 0x25bc13e808103d2) (w 0x26cc111860b0c86 0x156a080c5b70456 0xa7c15186291216 0x7fc2ff809d0d56)) (q (w 0x10ac1e7829503fa 0x40406a80d302da 0x8ac4b786431366 0x27613e85b70446) (w 0x1082069c1f1054d 0x2fe1f881c3017e 0x252206ac9b30455 0x190c1114101870e))) (q (q (w 0x68c4a441098586 0xba208bc00f1296 0xa3a08cc2230cc2 0x96c035411d8d06) (w 0x82c03f828480d7 0x253c0748522824f 0x7444a441418f26 0x94c1ea801c82bf)) (q (w 0x5c607481410416 0x3cc0a080c102bd 0xb341f040f381d2 0x3cc0b8807f01d2) (w 0x148c59e825281e7 0x252c3ef800e82bf 0x63c0c5815f01ca 0x3cc0a080c11062)))) (q (q (q (w 0x8a409383e281cb 0x50600183ad008a 0x166027805902c5 0x3cc07281410839) (w 0x109c10a40e58182 0x1cb2072c0e501e7 0x50638d872b0cf6 0x251c4fc815d09e9)) (q (w 0xe6453f8037072e 0x6e40da81bb037a 0x3d44a587c10362 0x9c40eb843d07b6) (w 0x394060840907f2 0x49a0aec215084e 0x57e10a80e70182 0xf8c1d780b30d19))) (q (q (w 0x109c06080e702be 0x574179815d042a 0x57610a84270436 0x6fc29b84750dcd) (w 0x116c2878a8103be 0x8c402880530706 0x29bc4f983ab085e 0x6c40da851080a3)) (q (w 0x842fb83f900a2 0x9fc4f983ab14de 0x109c07280c102ba 0x841424051842a) (w 0x1ac007415d8182 0x1a343d586bb0d3a 0x5c607382f282bf 0xf8a0afc03b02be))))) (q (q (q (q (w 0x5de10a842702ba 0x73c3d184d51589 0x1e6c39280c50946 0x1e5c3cf88f30bf2) (w 0xc043c4879d0e2a 0xb2403a873282f7 0x504251826709aa 0x8ac378806b0e5a)) (q (w 0x2252035c1cf0602 0x1aa03ac72f031a 0x88c32181cf12ca 0x9cc395406b8602) (w 0x504035802a8283 0x7ac368817b00ea 0x1b6c529803b011e 0x3442fb81770006))) (q (q (w 0xc0421380e50812 0x14410a827f0576 0xc04060815e80d7 0x6ec13a824a80eb) (w 0x1d40b881b10372 0x24c436480c102ba 0x14415d806b075a 0x1d610a827f01ca)) (q (w 0x1d41fb82ef0165 0x1d603583ad0182 0x1d41fc815d07c1 0x85403583ad084e) (w 0xcac3da87a480eb 0xde416484fd0ae2 0x8cc01089a30d7e 0x1d43ce868d0f36)))) (q (q (q (w 0x11441d689310d92 0xc0415d806b0732 0x854060840904fe 0x80c3d2406b80a2) (w 0x841dc407589d2 0x1ac21380c10d1a 0x11820a0c051042a 0x12b41fe87a30432)) (q (w 0x1e7c03a81eb0dda 0x77423e415d8f3a 0x57e13b82bf05ae 0x1e74068807502ba) (w 0x1e2411186430f2e 0x1e7c028806b042e 0xa0203ac21501ca 0x5763c480d102be))) (q (q (w 0x13a405b839907c5 0x102403a857102ba 0x12b43ca8797084e 0x88c32183450d32) (w 0x144035821701ca 0x17e41d44075842a 0x19c04680850076 0x2141758074810b)) (q (w 0x1e243cd80c10282 0x854035821701ca 0x1ac4346407580a2 0x30403a80d907ee) (w 0xc2c3ed4075842a 0xb0c05a80250532 0x190c0ba80b70582 0xd1411182e50d32))))))) (q (q (q (q (q (q (w 0xe641c883890942 0x10245408a43038a 0x1e543cb878f0f32 0x2164ad828e804b) (w 0x2a0401d81c50482 0x19c048803b0bf2 0x3441fb83f9004a 0x1e2403582170182)) (q (w 0x4f4028879d01ca 0x86c10a8075084e 0x960358215084e 0x2b82028c0590149) (w 0x1ebc251822b04fa 0x136202cc6eb0d3a 0x82a035c07f00be 0x13c26c407587f2))) (q (q (w 0x82c027c07f0db6 0x3d410a842700ea 0x1fe07280c10006 0x2ca027c3f9009d) (w 0x1fc01280c102e2 0x109c1f04025842a 0x9610a802507f2 0x3040128021024d)) (q (w 0x9615b8021929e 0x252c4a483f90709 0x85203fc94f0182 0x1fc0798a9102d6) (w 0x84060894f1296 0x81a03fc02106d6 0x3dc21383e107f2 0x1fc0458025129e)))) (q (q (q (w 0x8601084830042 0x12b2012c2eb0029 0xb4231407f8746 0xec10082e4811b) (w 0x13dc0a1836706c6 0x844624091902a 0x11bc20c402195c6 0x8cc34286bf03a6)) (q (w 0xd841a58143068a 0xb2a059c4f706c6 0x50c3c7834500da 0xd8c1b0834b06a6) (w 0x2ce05982690e42 0xd343c740b589ee 0x1a14060c187016f 0xd8c1b083450122))) (q (q (w 0x36642280b50076 0x71426682db01a5 0x1a1c4b780790482 0xd8c1b0878f030e) (w 0x153c202872081cb 0xc64072824d04ae 0xb4c272882d069a 0x97c42b884900de)) (q (w 0x16b408a83010b72 0x2d401d80d90286 0x211a05ac4f7108a 0x20b205ac0b50042) (w 0x24cc42580d9831e 0xd9c2db8a0681cb 0x4740c340f386ca 0xd941b182b281eb))))) (q (q (q (q (w 0xd8c1b080f481ef 0x2d41dd884e81eb 0x35407940b5908e 0x2d605a80d58b6e) (w 0x1e3c05a834d1029 0x63c3c740b581ca 0x3ce1d5871881cb 0x1c8207bc5bd01ed)) (q (w 0x1014143411d88ba 0x212442b892308ea 0x60407b85b10eda 0x20b43c78697051e) (w 0x106c491413d902a 0x16c42de88571092 0x4720a0c34b102a 0x78c0e9806d07ca))) (q (q (w 0x3dc42480f3108a 0x1a0c0a083450d32 0x1e3c1b18361027a 0x211c1a5881506a6) (w 0x16f434a823280db 0x3ce40a878f01ee 0x212413f84df00d9 0x211c1a9834b01e6)) (q (w 0xd2c40a406d81aa 0x35440a406d80da 0x8f412687a881e7 0x20542d8830d10ae) (w 0x3060608844823b 0x249c425818f016d 0x23d4147811d105a 0x1adc32182bd12de)))) (q (q (q (w 0x73c1b08367098a 0x2d4426806d0fc2 0x1ad434283630182 0x25bc32182bd023a) (w 0x131447a828f0d6e 0x1f841b08367039e 0x1b605a884d00da 0x20b4170898710a9)) (q (w 0x213a036c06d05ae 0x1c82059c06d0166 0x212c1ff80b78346 0x12fc26a854907f6) (w 0x144c1b0822b0de2 0xd9c1478a1709fa 0x1b4427834b0286 0x21141b180b5109a))) (q (q (w 0x20b2059c82d0166 0x13c420b885505c2 0x1bc15e82d305ae 0x45412f885704ee) (w 0x23d4321828f0b5a 0x73c0ec84c50d6e 0x213c05987e10122 0xd8405a884d00da)) (q (w 0xd844e7406d86ce 0x2cf4425406f86ce 0x1e3c0c5818f0e42 0xd3405ac82d0167) (w 0xf9424e884a8183 0x74c555884a822b 0x16f414786831196 0xd8c1b08849002a)))))) (q (q (q (q (q (w 0x45442b411d8786 0x1a1419688cb03a6 0x213403786b511ea 0xd8408e80bf055a) (w 0x21443f082b906c6 0x244427881500da 0x30440a80d50182 0x3ce06080f281ab)) (q (w 0x114a06ac0d5108d 0x215c42484710756 0x23d4147832d0b7a 0x1f84010884d00de) (w 0x211440a806d10a2 0x24442780f301aa 0x212208ac8470182 0x111c5a9885714fe))) (q (q (w 0x1bc4037884d055a 0xd941b180170456 0x35442287e10572 0x304048884f01e6) (w 0xab4221808e802f 0x212404388f6811f 0xa3c39285bd0e42 0x1bc46b88f50da2)) (q (w 0x2154423808f109a 0x244079884f002e 0x1b442887e10572 0x35442280c1102a) (w 0x212200bc1151096 0x1ad434c80f707de 0x211c010884d00de 0x211400b878f01e6)))) (q (q (q (w 0x1f84060881501aa 0x20b41a980b2802f 0x211a00bc01700db 0xd443c7406f8746) (w 0x3c42398044811f 0x211c13f842d004e 0x242059c0170ffa 0x5c3fe827f0736)) (q (w 0x2cc256884f00da 0x20b2037c84700de 0xd44037884b01ca 0x212a037c0170ffa) (w 0xd2440a4091816e 0x2de1a787e08167 0x23a06ac0f7011d 0x212c00b87fd01b2))) (q (q (w 0xfd41fc809081b3 0x246422882d07be 0x2d6422808b0169 0x2d4072c3ed0cad) (w 0x5c3fe81e1108e 0xebc07240b5908a 0x1ff40f080b50122 0x2464238845002e)) (q (w 0x140c362869901a9 0xd8c048884f0402 0x30440a85bd06ce 0x5c3fe806f1092) (w 0x24403687e08123 0x5c1a887fc80db 0x1a0c0c380b68123 0x1bc42480f70d2e))))) (q (q (q (q (w 0xd8403680c1102a 0x1b600b87fd06c6 0x1b603680910f1d 0x1db40cb8b3d0e41) (w 0x1b4416849b086a 0x362037c84701b2 0x168442a4091924e 0x135404888510db2)) (q (w 0x8ac2b886f1119a 0xd9c1b0801f0592 0x1bc426806d06ca 0x23a00fc0170ffa) (w 0x5c3fe87e101ea 0x2ca00fc01f108a 0x5c3fe801f0b6e 0x5c3fe834f00da))) (q (q (w 0x7e1148064802f 0x226c00f8b3d099d 0x16ac42185ab031e 0x7e22785ab040a) (w 0x1d12036c5b70539 0x102a037c253051a 0xd3429f408f855a 0x226c59e87348123)) (q (w 0x2ce3d28189030a 0x64c3c0812d14e1 0x2d6059827f1086 0x2d444d81a11085) (w 0x2ca05ac87d003e 0x2352048c0b50122 0xec4578085810a 0x2de06e842c816b)))) (q (q (q (w 0xec0db835d0151 0x5c0be835300ce 0x21e043817c8153 0x2060c329018d) (w 0x5c3374001802e 0x35600b8620818f 0xf3206cc01702e5 0x5c0d540e5802e)) (q (w 0x3ce00b82e281e3 0x27201fc017007d 0xd343cf4017802e 0x27644a883d031e) (w 0x107201cc48d0071 0xf3c3fd4025804a 0xc09340f59026 0x253c367808b0012))) (q (q (w 0x22e13f84588007 0x2cc3ae87bf128d 0xbac21940f7849e 0x2ec1be8946822b) (w 0x10c42168abd023b 0x45209ec0b30eba 0x11cc1c9838b0246 0x1e0444d849b093e)) (q (w 0x4f439a817f031a 0x1e9407b80b30eba 0x3de03281ea8167 0xf9c0c78b3d1129) (w 0x58208ac83d0f3e 0x41209ec2630196 0x20c0ac4105806a 0x43617c810c8107)))))))) (q (q (q (q (q (q (w 0x29c0fa805f074d 0x82c041825110e2 0x12341058405091a 0x50606882c28107) (w 0x204a0a1c26d0489 0xc120acc833023e 0xbc0ed415d88ca 0x9a4041415f81ce)) (q (w 0x18a407e82c28107 0xbfc04640fd84fa 0x11cc1e5849e82d7 0x13420b8c94f01be) (w 0xf2c06f4173838a 0x5c60b8849a81bf 0x20604087bd02a5 0x1e5c40e84ff10fd))) (q (q (w 0x3940a9414f829e 0x5de06e82d881cb 0x3920bdc14b014d 0x71c0e685fd01e6) (w 0x8fc12081ff03fa 0xc2072c22312de 0x21440e403181ce 0x2242042c8931342)) (q (w 0x3ce41c872b0346 0x6000861101ad 0x1daa06bc0ef09b9 0x3be0a3871f0322) (w 0x18c003837d03f1 0x51e24f820a800f 0x148a0bfc0d7077e 0x35c0bf8181893e)))) (q (q (q (w 0x60606b818082ff 0xc624c815b0061 0xbc0af80070215 0x60407380310416) (w 0x292003c0d702fe 0x1e06b8007093e 0x148c017cb3d00dd 0x1be1c980068063)) (q (w 0xba0adcb3d0a45 0x941b7402f81ae 0x141fa849b08e6 0x122401780e7000e) (w 0x1bc002802f01ce 0x143df8522800b 0xc74167400581ae 0x2a9c09a86ff02ce))) (q (q (w 0x1e10580a500be 0xbe20a813108ad 0x140178aa30509 0x39401d402f814a) (w 0x23413082a106ba 0x5bc0b681fb06e6 0xf5c19382c70df2 0x1e5c41a832504fa)) (q (w 0x1a405287c3111e 0x138c088406f8416 0x9340f683a90276 0x28c055803b00ce) (w 0xa1402f84050106 0x148c01b80a5000a 0x282a041c2b90416 0x9340d9837f06da))))) (q (q (q (q (w 0x35e05180ab00ce 0xea412081730275 0x502072c22312de 0x20dc06c84310472) (w 0x36612c878d0f62 0x19c50983f300b9 0x29402f80d901ca 0x36611186430416)) (q (w 0x134187831d0279 0x36401d826103f6 0xfac06b83910716 0x1a14305808309f6) (w 0xf5c1a282230da2 0x17c034827d00de 0xdc0528005050a 0x1be4ec820b0a46))) (q (q (w 0x143c08180850075 0x2bc033807d049a 0x28c0558225045e 0x246c005837b05ea) (w 0xbb42d184310216 0x117c037802b01d2 0x82c291803700be 0x4d40178003044e)) (q (w 0x5dc0528005050a 0xbe10580a50a46 0x105409880d30165 0x294291800901ba) (w 0x4d44ab86e480df 0x14017806f050a 0x124084402f814a 0xb44015807904fa)))) (q (q (q (w 0x42c10080d101d2 0x93413181f30076 0xdc05180a107ca 0x151437f82bb0016) (w 0x15404580cb13b2 0x14400181350762 0x1b94142847500be 0x294291800500de)) (q (w 0xbc1cc80690416 0x59c06581508093 0x10a2028c05f0822 0x2841c5805108a2) (w 0x17c02a80370146 0x16fc10580a50a46 0x2be0bb82848107 0x29429180050106))) (q (q (w 0x4c414240838416 0xbc0248083026a 0x8a4017c005014a 0x25ea017c02f0082) (w 0x1e1c07c404181d6 0x1e1c04c801c8093 0x12611480490ed6 0x162041c56503c5)) (q (w 0x20c1cc83770666 0x10240d783450d0a 0x5f421687b900ce 0x18411b8353010e) (w 0x68405f802b001e 0x25240da83510346 0x12402080051296 0x9bc29a400f805e)))))) (q (q (q (q (q (w 0x42c18889f5136e 0xdec1c781b30706 0x1acc1ca868506da 0x177c4af8679068a) (w 0x5f4076806700aa 0xc07183510842 0xe741ab400386a6 0x3f40e7883902d6)) (q (w 0x5ac11182df0c86 0x18410380ed01a2 0x1fa02cc3530076 0xac02c80bf0172) (w 0x3c001811b06a2 0x252a001c02f0092 0x38c0be807b0202 0x140018297008e))) (q (q (w 0xe01780490082 0x4fc09681010da5 0xbc02080490006 0x2c4c14b4003800a) (w 0x3e00181490186 0x1dc19183cf049d 0x1441a894b0eea 0x2a2017c29701c6)) (q (w 0x190c0cd87610eee 0x2c1423340418c16 0x1a6412780410ed6 0xf1c05683450446) (w 0xd44015802f0202 0xa740018005001e 0x1362007c29701c6 0x1ec0be804b1236)))) (q (q (q (w 0xa5c0718047001e 0x1b7c01c8454801f 0x4ac066402f81c6 0x5403984788083) (w 0xbe071802f0082 0x2a2023c1290521 0x12e11186430c16 0xcbc41d87cb113a)) (q (w 0x11c08d405984fa 0x128457040478f5e 0xc7402c83770456 0xca405d827d02ca) (w 0xd4c216803b0812 0xd4401580ad0252 0x1660768003076a 0x22203bc0030845))) (q (q (w 0x12a41e08247077a 0x119419282dd14fe 0xaf42268279023a 0x7ac11186590c86) (w 0x1a7416b82fd039e 0xe3c204810b157a 0x10b40de81b906f6 0xd4c01d80770d66)) (q (w 0x6d40d287b90072 0x1402c87c11292 0x5541a8802b0006 0x26c091403981da) (w 0x1ebc08d8047118e 0xbc07680050072 0xe6007800302aa 0x11e4039817700ed))))) (q (q (q (w 0x5540178039002a 0xa2a017c00f0006 0x252c05681290096 0xd44015800501da) (w 0x20d440e888f0f86 0x5201cc00f005e 0x10416f815502d6 0x344071809500c2)) (q (w 0xbc40e88350072 0x3c00183510056 0x140948096805f 0x81c0718005022e) (w 0x9342a780928073 0x19e41bd80f30752 0xac03386b31236 0x4ac01d835102fa))) (q (q (w 0x81c071803906a6 0x1aca007c00f005e 0xbc103800f06ea 0x253c06f849a801f) (w 0x121c077801c805f 0x3c001849f005e 0x74201800e803b 0x1da2007c00f093e)) (w 0xd640b5401d824a 0xc0174039879e 0xbe0078b3d0046 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,10276976379467807206752262),(1,120410953171066),(2,1761415),(3,4543804511029778163382455238549617),(5,98967590600843),(6,98967590600851),(7,118209983537274),(8,136901345615986),(9,4501550551669362262064),(10,995415378846400626),(11,168799163937384778608992708832252615974940),(13,16980385949),(14,837756402579021882),(15,16912441459),(16,15503909071),(17,10604478608),(18,995415378577965202),(19,1058466873409724530),(20,1139543211910078622),(21,1490998),(22,102265118482547),(23,1013428127685623930),(24,1294488),(25,6936818031167041331340),(28,47454581463777563367391254),(29,1425454),(31,4427668986586934640664),(33,86441553765684210439544854),(34,1294492),(36,123709756727455),(38,792727552393306248),(39,932353984785686667),(40,5111711969959087980787826905194635),(48,15033630744),(50,14630740083),(52,123157785854010),(53,7674777866107970789515),(54,1008908581582364787),(55,8265127751548377653372),(56,309519165923762285324668370958),(58,123159329759390),(64,34231393810873791832649159822215954454),(66,70730425426523139070091278),(69,990912328974418034),(70,56220843407665797922218006),(71,76171477279255116050219122),(72,138546787606553),(78,131956429250672),(82,15033680028),(87,554662123192532926029035028614),(88,1008926175781912699),(90,594281947437446426140374073358),(91,118211594100883),(92,8670956121169920614514),(94,981870488928608284),(96,64986330538815023928729714),(98,549501283926147120),(99,224307083640908),(103,139104932823154),(106,216060746432588),(109,4501487489178407657542),(112,1008926175781847163),(118,716158662482206859),(120,247605841542286926641138581510),(122,6863008513778348687386),(123,27717746803),(130,761192459732680849),(131,8892267487368790024334),(134,1121489226216669320),(137,549489738181656602),(138,16107421808),(140,549474892694093872),(141,123157785804858),(145,968360241816297608),(147,8265073677015962476678),(156,6641625099887354978401),(157,126458870874214),(161,1085494517749325969),(162,544759510679549846363074363538),(163,13959938192),(165,8043618172539877081231),(167,58493050082922192805653971590628130896),(168,1135011022429913265),(169,549456198714441742),(171,9187528014428556943513),(172,981886977643372571),(173,10604445841),(174,4612231017211466883163),(181,5792795585541298380822),(184,15101255837),(186,12765696388194831515674),(187,968360241816297617),(188,131956429013104),(189,4422080332873951448263024276807820),(193,119859250683968),(207,12322906976431257542670),(212,262473513392659557448776220682),(229,13208413748962376736809),(237,99516071198856),(244,549469944556175382),(245,3383418),(261,15033680016),(262,1080977166776803392),(266,214),(267,128657491943547),(269,119861197455475),(273,3539066),(277,3440762),(281,3407994),(291,11806425149670160793647),(295,118207567519858),(302,108207716328559133046915136),(304,61057211016662830317445259),(305,810745251450986635),(317,1139531115805499549),(319,120410953375858),(321,828761847775830152),(322,1008893187748610182),(329,819754100241612915),(330,4501523500381562552346),(331,15033663640),(334,123157785837626),(341,37783101309053563100954672),(342,129208120270962),(343,138554908246131),(346,842271545871089778),(360,24181431311148993462222862),(362,8744747577974642131084),(371,856725237389638830773229846554),(372,1441187618913452080),(373,119860928594035),(376,8043618165941666365563),(379,1008926175781675104),(384,15704481907),(385,1693419988130267192),(393,563013731606028348),(394,563016481593065532),(399,7674777866107433869448),(408,1657386792527921232),(412,563012083009585200),(418,3506298),(431,14020088513050675347516),(436,549465545972727846),(440,1008926175781961851),(448,986406529451376754),(449,15436898419),(463,28991971419),(466,1139547061006073971),(468,4501469454986541129742),(475,109412029908202684592807978),(482,127008224501875),(487,517946946456313882),(488,4501550551669362327608),(489,132504440086673),(492,16711819448),(494,9298167939323516395550),(518,792727004046802990),(520,8117274542246028517515),(525,120410953359474),(527,8265132239754842243211),(528,120410952876146),(529,981902926334279795),(539,264946674421302480245042307086),(546,111225344855148633803726895),(548,1058472919582457970),(564,8265132240304598106252),(565,931005871798895180185370263648),(566,55919239398813110285467784),(620,936832844864536716),(640,136354475524216),(646,129206508986507),(657,15033680024),(671,138553096355963),(674,9335043388333347782801),(686,114852565058373787260248124),(721,824251650810232977),(769,15089887040847405711394),(772,3514655),(777,7674552679528794251400),(793,123159933337690),(801,3547447),(825,102262836715584),(837,9335137998015014060238),(844,3514715),(854,138554170097787),(863,3416427),(876,13208413754460270772294),(882,138553498779772),(888,3449191),(895,128657894129770),(1018,136904701190297),(1024,792717656788680844),(1127,196819561537571),(1135,121508719665298),(1160,11437526296992653131814),(1162,13577348635934797389872),(1191,1843407),(1209,3416445),(1257,3416435),(1260,123159128031310),(1280,13577312604388730871887),(1289,927828388952268815),(1333,11437499272096421175318),(1339,118210789040281),(1391,1062978719844090062),(1420,15503909014),(1426,9187311814154826997899),(1438,1843345),(1447,136905573728425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1061a183410015 0x1032023c4050415 0x15c08c8247049a 0x5140b1831d0296) (w 0x3c2025c1eb0cb2 0x12d40f38321039a 0x98c06282e90076 0xd5202bc03d049a)) (q (w 0x3fc02b80a100fa 0x148c08a804b0196 0x82c052805f00d2 0x7140f481eb0cb2) (w 0x34428082e10582 0xf9411186430056 0x27c59282828097 0x148c03e880104c6))) (q (q (w 0x15e10580a500be 0x53c2908425007d 0x1e7c1ee84450626 0xec02187990f2e) (w 0x33c372832500ae 0x182434c804b0b22 0x7ac1a2869f0da2 0x3ec4ec863307ca)) (q (w 0xa14023852314ee 0x10c40688069000a 0x10a4012821b0812 0xc1c5800f005e) (w 0x9406e8430804b 0x3c01785230716 0x2940bb8522804b 0xfe007802f0416)))) (q (q (q (w 0x190c0d481e50585 0x87411180db053e 0x9f40408295011a 0x344074802b01ea) (w 0x56441b82eb085a 0x10e007878d0006 0xab410883990a21 0x284c17381750076)) (q (w 0x18cc1a281530d32 0x943c6800302b2 0xbc002803f050a 0x102421880d1001e) (w 0x972023c38b0852 0x15c28885010942 0xec10883990792 0x1bc450982e702ea))) (q (q (w 0xd1411581530d32 0x10a40688409008e 0xc0ac86330862 0x9410584050f1a) (w 0x1401f828513b2 0x86c007802f0716 0x1d2012c0030716 0x944a78025001e)) (q (w 0xa12017c49f004b 0x29401b831f0246 0x940a38005005e 0x3c0a3815b001e) (w 0x3c018403f804a 0xd7c1928834808f 0x2b7a025c57302ba 0x1b9402585130706))))) (q (q (q (q (w 0x140401f80f70df2 0x3c03480030c66 0xd3c015404b805e 0x156c100827d0076) (w 0x1afc37f84a3076e 0x14042b9823313a6 0x276409d86e50096 0x1a40018633007e)) (q (w 0x31a025c00f005e 0x156c2bb85750c06 0x29dc015827d0396 0x145c28c86d906da) (w 0x1bc426b88cf0946 0xe8427e84b70456 0x35434840578946 0xf4418184250876))) (q (q (w 0x223c41a835d07d2 0x144c50089150662 0x135c02b86ff15be 0x1404319838301f6) (w 0x1afc07b86ed0da2 0x276409d823313a6 0xfc023802f00d2 0x3c0bc8003001e)) (q (w 0x144c1d24057805e 0x1bfc25183a109fa 0x18cc1c180290d16 0x276409d82330d7e) (w 0xc017804b00ae 0x93a014c03f001e 0x1514028404b81ba 0x76c0f9814b0016)))) (q (q (q (w 0xe3c08580ab0146 0xc00a80250862 0x11c025828500be 0xa40228005007e) (w 0xea02bc00f0416 0x93413180670752 0x32c07f80ab0146 0x52c26c405980be)) (q (w 0x16403ac16300e7 0x17c02b80e90056 0x14105813b050a 0x540078045004a) (w 0x11c014804b0006 0xa400a8497007e 0xa60128003007e 0x82c052806b0a45))) (q (q (w 0xfc0258284807f 0x127c2918005002a 0xb5c0b5802a807f 0x108c2d380d101d2) (w 0xdc10d8123071a 0x82c052803f008f 0x29201fc49f0a46 0x1a4291820b008e)) (q (w 0x3c0128029093e 0x5440bd40478006 0x15e02f81450822 0x1ae07480590055) (w 0x2ac051814b00a1 0x1ac218838f00a3 0x12c142805f00ae 0xfc02380cf0022)))))) (q (q (q (q (q (w 0x82c0528003000a 0x127c291813b00d2 0x46014800f004a 0x48a014c05f00a1) (w 0x11406e8431071e 0xc54280403f801e 0xc1e28014808f 0x10a028c0110042)) (q (w 0x44c204842906da 0xf44ec863300d2 0x294002803f050a 0x3c3c6800302b2) (w 0x840178835041a 0x55c2d340438022 0x4e401d405785ea 0x52c0658017014e))) (q (q (w 0x10c234816908ca 0x20dc0ac80f5063a 0x943c688350f62 0x534001863300d2) (w 0x1401f828500be 0xbc028820b014a 0x108a00bc02b001e 0x10b201cc03901a2)) (q (w 0x104175802901fe 0xe4087841102ce 0x1fd402b802b002e 0x17c03480250006) (w 0x294002803f050a 0xbc08a80510416 0x2021c00f0022 0x47c09081a70032)))) (q (q (q (w 0xb8401c891114d6 0x3ec015801704fa 0xfc142803d00d2 0xe7c32180a5000a) (w 0x3c01780030c66 0xc07484228003 0x42804017807e 0xbc00781150086)) (q (w 0x52c16a4001802e 0x6613581070a9a 0x514087831d079d 0x50c005403982c6) (w 0x400c80390196 0xa1402f8069004a 0x82c0528005007e 0xc028800f005e))) (q (q (w 0x600b802b0022 0x17c001802500e9 0x294002803f050a 0x144007802f0416) (w 0x2141f58436802f 0x112413686ff016a 0x15402980410076 0xa4126826300ce)) (q (w 0x9407f80ab0146 0x2764001863300d2 0xa1402f80110042 0x1441058005007e) (w 0x29400b80cb0002 0x42a000c00f005e 0x5e01a80ab03e6 0x600880011631))))) (q (q (q (q (w 0x144000807308d1 0x294105828500be 0x3c0018005005e 0x3c018803f004a) (w 0x126c4a780148003 0x4001c04900ca 0x11d4048400f8062 0x4b401685b10116)) (q (w 0x2c403082970236 0x3e0008031001e 0xbc407680bd0539 0xbdc0cd80e10096) (w 0x400284210306 0x1b2007c00f01c6 0xc000800f005a 0x11cc01340038002))) (q (q (w 0x11400d853f0d5a 0x19ca007c0030002 0x4601685b7003a 0x1bc37f80b90509) (w 0x1a41b885b10b76 0xc0088045001e 0x184a000c0050002 0xa1401b841b00aa)) (q (w 0x4dc13f8381016e 0x82c0528523000a 0x540b340038002 0x4099850d00be) (w 0x4bc06480c0801f 0x40028285056a 0x4ea008c0a50a46 0x140404781150026)))) (q (q (q (w 0xf941ec8405049a 0x82c051846d0142 0x101402c80168027 0x143c22485370276) (w 0xac02f801300aa 0x143400a841f0692 0x18cc19f86e50b5e 0xcec19b800b006a)) (q (w 0x82c2918003001e 0x4410980a50696 0xc00783170002 0x405280110416) (w 0xe5c1bd813a801f 0x2ac12681f70752 0xd24015800f042e 0xd403382610076))) (q (q (w 0x11a419d83370016 0x1402e8127002a 0x17c09980030012 0x148c00080a50022) (w 0x157441a40138416 0x1c433f825912e6 0x27400983e5033e 0xec00786ff0c66)) (q (w 0xc744ec806704c2 0x54234833f0dca 0x24002805d024e 0x4402f81330006) (w 0x4e05280010416 0x4c202826d0155 0xcec19b800b006a 0x174093801508d2))))))) (q (q (q (q (w 0x240018523000a 0x4402f80010266 0x582009c20b014a 0x1b9200cc0cb066e) (w 0xc7419f83dd0556 0xe84168846900f2 0x2741fc89d9002a 0x28c126826d07ca)) (q (w 0xec0058035009a 0x7ec104820f00a6 0x3c37f80030c66 0x4cc105805f0032) (w 0x429180a50022 0x28c1fc83b28037 0xdd4027401d806a 0x2c19d8167002a))) (q (q (w 0x6c0098055003a 0x4cc02f800f0032 0x148c00080030022 0xc6a001c20b014a) (w 0x824007c3490526 0xcec01982850266 0x400281c100c6 0xc10580a50a46)) (q (w 0x400c800e8023 0x4e07485a2801f 0x56052833f055d 0x107c086845f008d) (w 0x6e1058523006a 0xdec00b80590275 0x6c015801f0716 0xc7419f86e50026)))) (q (q (q (w 0x24008800b001e 0x4cc00c820b0006 0x5e0008523014a 0x18cc1e2846508d5) (w 0x16442b98007062a 0x1e000809d0006 0x1c28082f9169d 0x5c1e981eb0dda)) (q (w 0x4c00a801b11be 0xc7419f86e5003e 0x24001820b001e 0x29409980190016) (w 0x1e00880010a46 0x1b9409d827b0789 0xac1b48339039e 0x29429180010026))) (q (q (w 0x2741f280030416 0xc04051824d04da 0x14c026803b0dfe 0x7ec107821300b6) (w 0x640058035000e 0x29429180010266 0xe00880030416 0x32400c81050019)) (q (w 0xc142812f01ba 0x2942918001000a 0x2ba001c0110416 0x294105800300be) (w 0x2cf4001c0050a46 0x140b88022800b 0x854000834d0006 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h16 h43 h55 h59 h95 h96 h97 h100 h108 h114
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u102 := (R u100 (R u98 Z1735 98) 100)
  have u106 := (R u100 (R u98 Z1736 98) 100)
  have u36 := (R u100 Z1799 100)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4039 u43 43),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1038,(R u100 Z2054 100),Z3327⟩,⟨⟨Z331,Z4125,Z331,Z331⟩,Z1259,(R u63 Z2385 63),Z3683⟩,⟨Z594,Z1452,(R Z2724 u55 55),Z3879⟩,⟨(R u16 Z780 16),Z1789,Z2991,Z3960⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4059,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1087 18),(R (R Z2115 u97 97) u106 106),Z3491⟩,⟨⟨(R Z400 u80 80),Z4147,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u18 Z1303 18),Z2488,Z3760⟩,⟨Z637,Z1502,Z2767,Z3904⟩,⟨(R u16 Z796 16),Z1866,(R (R (R Z3118 u108 108) u123 123) u128 128),Z3978⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4077 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1154 u31 31) u55 55),Z2281,Z3577⟩,⟨⟨(R u65 Z447 65),Z4167,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3805⟩,⟨Z660,Z1545,(R Z2883 u55 55),Z3923⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),Z3195,Z3998⟩⟩,⟨⟨⟨Z276,Z4108,Z276,Z276⟩,Z1202,Z2330,Z3619⟩,⟨Z544,Z1401,Z2678,Z3835⟩,⟨(R Z718 u80 80),(R u34 (R u1 Z1663 1) 34),Z2946,Z3941⟩,⟨Z966,(R (R Z2009 u111 111) u119 119),(R u63 (R (R (R Z3247 u31 31) u55 55) u59 59) 63),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4045,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1057,Z2064,Z3337⟩,⟨⟨Z340,Z4130,Z340,Z340⟩,Z1271,(R u63 Z2398 63),Z3697⟩,⟨(R Z615 u108 108),Z1456,Z2736,Z3883⟩,⟨(R u16 Z784 16),(R Z1798 u97 97),Z3004,Z3964⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4063,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1108 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3517⟩,⟨⟨(R Z404 u80 80),Z4155,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u82 Z1322 82),Z2513,Z3765⟩,⟨Z645,Z1509,Z2779,Z3909⟩,⟨(R u18 (R u1 Z836 1) 18),Z1877,(R (R Z3123 u108 108) u128 128),Z3982⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4083,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1161,Z2297,Z3589⟩,⟨Z486,Z1370,Z2630,Z3813⟩,⟨Z669,(R u127 (R u95 Z1592 95) 127),(R (R Z2906 u119 119) u128 128),Z3928⟩,⟨Z924,Z1971,Z3201,Z4006⟩⟩,⟨⟨⟨Z307,Z4112,Z307,Z307⟩,Z1218,Z2341,Z3635⟩,⟨Z548,Z1413,Z2682,Z3849⟩,⟨(R Z723 u80 80),(R u34 Z1723 34),(R (R Z2959 u123 123) u125 125),Z3945⟩,⟨(R u18 Z981 18),Z2014,(R u63 Z3268 63),Z4025⟩⟩⟩,⟨⟨⟨⟨Z88,Z4049,Z88,Z88⟩,Z1065,(R Z2088 u43 43),Z3427⟩,⟨⟨Z345,Z4135,Z345,Z345⟩,Z1282,(R u16 Z2450 16),Z3726⟩,⟨Z622,(R Z1470 u31 31),(R (R Z2752 u119 119) u125 125),Z3895⟩,⟨(R u16 Z788 16),(R u100 (R u98 Z1837 98) 100),Z3071,Z3969⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z4068 u43 43) u96 96),(R u100 Z176 100),(R u100 Z176 100)⟩,(R u82 Z1120 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3539⟩,⟨⟨(R u1 Z420 1),Z4159,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1329 82),(R (R Z2539 u97 97) u114 114),Z3787⟩,⟨Z651,Z1516,Z2794,Z3915⟩,⟨(R u82 (R u65 Z862 65) 82),Z1898,(R u63 Z3128 63),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4095,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1186,Z2307,Z3596⟩,⟨Z512,Z1381,(R (R Z2645 u119 119) u123 123),Z3826⟩,⟨Z702,(R u127 (R u95 Z1598 95) 127),(R Z2911 u128 128),Z3932⟩,⟨Z936,(R Z1982 u55 55),Z3223,Z4010⟩⟩,⟨⟨⟨Z314,(R Z4116 u43 43),Z314,Z314⟩,(R Z1230 u96 96),Z2358,Z3644⟩,⟨Z557,Z1428,(R u100 Z2692 100),Z3861⟩,⟨(R u16 Z729 16),(R (R Z1768 u36 36) u43 43),Z2965,(R Z3950 u43 43)⟩,⟨(R u82 Z1000 82),Z2025,(R u63 Z3272 63),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4054 u43 43),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,Z2109,Z3465⟩,⟨⟨Z352,Z4139,Z352,Z352⟩,(R u18 Z1290 18),(R (R (R Z2483 u80 80) u108 108) u111 111),Z3739⟩,⟨Z630,(R u95 Z1485 95),Z2757,Z3900⟩,⟨(R u16 Z792 16),Z1852,(R Z3093 u59 59),Z3973⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4073 u96 96),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1130,Z2242,Z3553⟩,⟨⟨(R u1 Z426 1),Z4163,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1341,(R u34 (R u18 Z2561 18) 34),Z3794⟩,⟨Z656,Z1533,Z2859,Z3919⟩,⟨(R u82 Z901 82),(R (R Z1903 u97 97) u102 102),(R u63 Z3138 63),Z3994⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4103 u43 43),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1191,(R (R Z2325 u111 111) u125 125),Z3614⟩,⟨Z539,Z1395,Z2656,Z3830⟩,⟨Z707,(R u16 Z1618 16),(R Z2933 u59 59),Z3937⟩,⟨Z961,Z1997,(R (R Z3227 u125 125) u128 128),Z4016⟩⟩,⟨⟨⟨Z320,(R Z4121 u43 43),Z320,Z320⟩,Z1236,(R (R Z2376 u102 102) u106 106),Z3665⟩,⟨Z564,Z1440,Z2705,Z3873⟩,⟨(R u95 Z764 95),(R u100 Z1779 100),Z2972,Z3956⟩,⟨(R u82 Z1011 82),(R u100 Z2044 100),Z3318,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4040,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1046,(R u100 Z2055 100),Z3328⟩,⟨⟨Z332,Z4127,Z332,Z332⟩,Z1260,(R u63 Z2390 63),Z3684⟩,⟨(R Z612 u80 80),Z1453,(R Z2726 u55 55),Z3880⟩,⟨(R u16 Z781 16),Z1790,Z2992,Z3961⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4060,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1089 18),(R u34 Z2125 34),Z3495⟩,⟨⟨(R Z401 u80 80),Z4149,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u18 Z1306 18),Z2499,Z3761⟩,⟨Z638,Z1503,Z2768,Z3906⟩,⟨(R u16 Z797 16),Z1867,(R (R Z3119 u123 123) u128 128),Z3979⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4078 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1155 u31 31) u55 55),Z2285,Z3579⟩,⟨(R u65 Z450 65),(R (R Z1367 u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z3806⟩,⟨Z664,Z1546,(R Z2884 u55 55),Z3924⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1958,Z3198,Z3999⟩⟩,⟨⟨⟨Z287,Z4109,Z287,Z287⟩,Z1211,Z2331,Z3620⟩,⟨Z545,Z1403,(R u100 Z2679 100),Z3837⟩,⟨(R Z719 u80 80),(R u34 (R u1 Z1666 1) 34),Z2947,Z3942⟩,⟨(R u18 Z971 18),(R (R Z2010 u111 111) u119 119),(R u63 Z3265 63),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4046,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1058,Z2070,Z3339⟩,⟨⟨Z341,Z4131,Z341,Z341⟩,Z1274,(R u63 Z2402 63),Z3703⟩,⟨(R (R Z616 u80 80) u108 108),Z1464,(R (R Z2747 u119 119) u125 125),Z3884⟩,⟨(R u16 Z785 16),(R u100 (R u98 Z1826 98) 100),(R (R Z3015 u106 106) u114 114),Z3965⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4064,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1109 82),(R (R Z2218 u108 108) u111 111),Z3521⟩,⟨⟨(R Z405 u80 80),Z4156,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u82 Z1323 82),Z2525,Z3773⟩,⟨Z646,Z1510,Z2781,Z3912⟩,⟨(R u18 (R u1 Z838 1) 18),Z1892,(R u63 Z3125 63),Z3984⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4085,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1178 u119 119),Z2299,Z3591⟩,⟨Z497,(R u95 Z1372 95),(R (R Z2641 u119 119) u123 123),Z3816⟩,⟨Z670,(R u127 (R u95 Z1594 95) 127),(R (R Z2907 u119 119) u128 128),(R Z3929 u43 43)⟩,⟨Z926,Z1973,Z3220,Z4007⟩⟩,⟨⟨⟨Z308,Z4113,Z308,Z308⟩,Z1224,Z2343,Z3637⟩,⟨Z551,Z1415,(R u100 Z2683 100),Z3854⟩,⟨Z724,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R Z2960 u123 123) u125 125),(R Z3946 u96 96)⟩,⟨(R u18 Z985 18),Z2019,(R u63 Z3269 63),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4050 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1069,Z2102,Z3428⟩,⟨⟨Z346,Z4136,Z346,Z346⟩,Z1285,(R u16 Z2453 16),Z3733⟩,⟨Z625,(R Z1471 u31 31),Z2753,Z3896⟩,⟨(R u16 Z789 16),(R u100 (R u98 Z1838 98) 100),Z3085,(R Z3970 u43 43)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4069 u96 96),(R u100 Z177 100),(R u100 Z177 100)⟩,(R u82 Z1121 82),(R (R Z2222 u111 111) u123 123),Z3540⟩,⟨⟨(R u1 Z421 1),Z4160,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1331 82),(R u34 (R u18 Z2551 18) 34),Z3789⟩,⟨Z652,Z1521,(R (R Z2802 u102 102) u114 114),Z3916⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1899 u97 97) u102 102),(R u63 Z3135 63),(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4097,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1187,Z2320,Z3601⟩,⟨Z524,(R u95 Z1384 95),(R (R Z2646 u119 119) u123 123),Z3827⟩,⟨Z703,(R u127 (R u95 Z1599 95) 127),Z2912,Z3934⟩,⟨Z937,(R Z1983 u55 55),(R (R Z3224 u125 125) u128 128),Z4011⟩⟩,⟨⟨⟨Z316,(R Z4118 u43 43),Z316,Z316⟩,(R Z1233 u96 96),Z2359,Z3649⟩,⟨Z558,Z1429,(R u100 Z2693 100),Z3864⟩,⟨Z735,(R (R Z1770 u36 36) u43 43),Z2966,Z3951⟩,⟨(R u82 Z1007 82),Z2031,(R u63 Z3273 63),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4055,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1077 18),(R (R Z2111 u97 97) u106 106),Z3467⟩,⟨⟨Z380,Z4140,Z380,Z380⟩,(R u18 Z1293 18),(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z3745⟩,⟨Z631,(R Z1498 u125 125),Z2761,Z3901⟩,⟨(R u16 Z793 16),Z1854,(R Z3094 u59 59),Z3975⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4074 u96 96),(R u100 Z187 100),(R u100 Z187 100)⟩,Z1141,(R (R Z2245 u36 36) u43 43),Z3572⟩,⟨⟨(R u65 Z441 65),Z4164,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1343,Z2594,Z3795⟩,⟨Z657,Z1534,Z2871,Z3920⟩,⟨(R u82 Z902 82),(R u34 Z1910 34),(R u63 Z3139 63),(R Z3995 u43 43)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4104,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1192,(R (R Z2326 u111 111) u125 125),Z3615⟩,⟨Z541,Z1398,Z2665,Z3831⟩,⟨Z715,(R u16 Z1620 16),(R Z2934 u59 59),Z3938⟩,⟨Z962,(R (R Z2005 u111 111) u119 119),(R u63 Z3232 63),Z4017⟩⟩,⟨⟨⟨Z328,(R Z4122 u43 43),Z328,Z328⟩,Z1247,(R (R Z2377 u102 102) u106 106),Z3670⟩,⟨Z565,(R Z1441 u96 96),Z2708,Z3874⟩,⟨(R u95 Z767 95),(R u100 Z1780 100),Z2977,Z3957⟩,⟨Z1023,Z2045,Z3321,(R Z4035 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4041,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1048,(R u100 Z2056 100),Z3333⟩,⟨⟨Z333,Z4128,Z333,Z333⟩,Z1265,(R u63 Z2392 63),Z3686⟩,⟨(R (R Z613 u80 80) u108 108),Z1454,Z2732,Z3881⟩,⟨(R u16 Z782 16),Z1791,Z2995,Z3962⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4061,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1103 82),(R u34 Z2131 34),Z3496⟩,⟨⟨Z402,Z4153,Z402,Z402⟩,(R u82 Z1316 82),Z2511,Z3762⟩,⟨Z639,Z1504,Z2776,(R Z3907 u43 43)⟩,⟨Z830,Z1874,(R (R (R Z3120 u108 108) u123 123) u128 128),Z3980⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4079,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u95 Z1157 95),Z2291,Z3582⟩,⟨(R u65 Z452 65),(R u95 Z1368 95),(R (R Z2620 u55 55) u59 59),Z3808⟩,⟨Z667,(R Z1547 u96 96),Z2897,(R Z3925 u96 96)⟩,⟨Z917,Z1959,Z3199,Z4000⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),Z4110,(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,Z1212,Z2332,Z3632⟩,⟨Z546,Z1404,Z2680,Z3847⟩,⟨(R Z720 u80 80),(R u34 (R u1 Z1668 1) 34),Z2948,Z3943⟩,⟨(R u18 Z972 18),Z2011,(R u63 Z3266 63),(R Z4023 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4047,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1059,Z2083,Z3341⟩,⟨⟨Z342,Z4132,Z342,Z342⟩,Z1277,Z2435,Z3704⟩,⟨(R (R Z617 u80 80) u108 108),Z1465,(R (R Z2748 u119 119) u125 125),Z3885⟩,⟨(R u16 Z786 16),(R u100 (R u98 Z1828 98) 100),(R (R Z3016 u106 106) u114 114),(R Z3966 u96 96)⟩⟩,⟨⟨⟨Z139,(R Z4065 u96 96),Z139,Z139⟩,(R u82 Z1113 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3536⟩,⟨⟨Z406,Z4157,Z406,Z406⟩,(R u82 Z1325 82),(R (R Z2537 u97 97) u114 114),Z3774⟩,⟨Z648,Z1513,Z2783,Z3913⟩,⟨(R u18 (R u1 Z840 1) 18),Z1893,(R u63 Z3126 63),Z3985⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4091,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1182,Z2300,Z3593⟩,⟨(R (R Z509 u66 66) u106 106),(R u95 Z1373 95),(R (R Z2642 u119 119) u123 123),Z3817⟩,⟨Z671,(R u127 (R u95 Z1595 95) 127),(R (R Z2909 u119 119) u128 128),Z3930⟩,⟨Z934,Z1976,Z3221,Z4008⟩⟩,⟨⟨⟨Z309,(R Z4114 u43 43),Z309,Z309⟩,Z1227,Z2345,Z3639⟩,⟨Z554,Z1423,(R u100 Z2690 100),Z3858⟩,⟨(R u16 Z725 16),Z1746,(R (R Z2961 u123 123) u125 125),Z3947⟩,⟨(R u82 Z997 82),Z2020,(R u63 Z3270 63),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4051,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1070,Z2103,Z3441⟩,⟨⟨Z347,Z4137,Z347,Z347⟩,Z1286,Z2456,Z3735⟩,⟨Z627,(R Z1473 u31 31),Z2755,Z3897⟩,⟨(R u16 Z790 16),(R u100 (R u98 Z1841 98) 100),Z3087,Z3971⟩⟩,⟨⟨⟨Z184,(R Z4070 u96 96),Z184,Z184⟩,Z1126,Z2235,Z3542⟩,⟨⟨(R u1 Z423 1),Z4161,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1332 82),(R u34 (R u18 Z2557 18) 34),Z3791⟩,⟨Z653,Z1526,(R (R Z2804 u102 102) u114 114),Z3917⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1900 u97 97) u102 102),(R u63 Z3136 63),Z3991⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4099,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1189,(R (R Z2323 u111 111) u125 125),Z3603⟩,⟨Z529,(R Z1391 u123 123),Z2647,Z3828⟩,⟨Z704,(R (R u95 Z1600 95) u96 96),Z2920,Z3935⟩,⟨Z938,(R Z1984 u55 55),(R (R Z3225 u125 125) u128 128),Z4012⟩⟩,⟨⟨⟨Z318,(R Z4119 u43 43),Z318,Z318⟩,(R Z1234 u96 96),Z2365,Z3651⟩,⟨Z559,Z1430,(R Z2695 u114 114),Z3866⟩,⟨(R Z750 u31 31),(R u100 Z1777 100),Z2968,Z3952⟩,⟨(R u82 Z1008 82),(R u100 Z2042 100),(R u63 Z3274 63),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1081 18),(R (R Z2112 u97 97) u106 106),Z3488⟩,⟨⟨Z383,Z4143,Z383,Z383⟩,(R u18 Z1297 18),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3756⟩,⟨Z632,Z1500,Z2762,Z3902⟩,⟨(R u16 Z794 16),Z1855,(R Z3096 u59 59),Z3976⟩⟩,⟨⟨⟨Z194,(R Z4075 u96 96),Z194,Z194⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2247 u36 36) u43 43),Z3574⟩,⟨⟨(R u65 Z443 65),Z4165,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1363 u31 31) u59 59),Z2597,Z3801⟩,⟨Z658,Z1535,(R Z2880 u55 55),Z3921⟩,⟨(R u82 Z903 82),(R u34 Z1911 34),(R u63 Z3140 63),(R Z3996 u43 43)⟩⟩,⟨⟨⟨Z244,Z4105,Z244,Z244⟩,Z1197,(R (R Z2328 u111 111) u125 125),Z3616⟩,⟨Z542,Z1399,(R Z2670 u36 36),Z3832⟩,⟨Z716,(R u16 Z1623 16),(R Z2935 u59 59),Z3939⟩,⟨Z963,(R Z2006 u111 111),(R u63 Z3235 63),Z4018⟩⟩,⟨⟨⟨Z329,(R Z4123 u43 43),Z329,Z329⟩,Z1248,(R (R Z2380 u102 102) u106 106),Z3680⟩,⟨(R u16 Z571 16),(R Z1442 u96 96),(R Z2721 u55 55),Z3875⟩,⟨(R (R Z772 u80 80) u111 111),(R u100 Z1781 100),Z2978,Z3958⟩,⟨Z1025,Z2046,Z3323,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4044,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1053,Z2057,Z3335⟩,⟨⟨Z335,Z4129,Z335,Z335⟩,Z1268,(R u63 Z2396 63),Z3688⟩,⟨(R (R Z614 u80 80) u108 108),Z1455,Z2733,Z3882⟩,⟨(R u16 Z783 16),Z1792,Z2998,Z3963⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4062,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1107 82),Z2211,Z3500⟩,⟨⟨(R Z403 u80 80),Z4154,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u82 Z1319 82),Z2512,Z3763⟩,⟨Z640,Z1507,Z2778,Z3908⟩,⟨(R u18 (R u1 Z833 1) 18),Z1875,(R (R (R Z3122 u108 108) u123 123) u128 128),Z3981⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4081 u43 43),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u95 Z1160 95),Z2294,Z3585⟩,⟨Z455,Z1369,Z2623,Z3809⟩,⟨Z668,(R Z1548 u96 96),Z2898,Z3926⟩,⟨Z922,Z1965,Z3200,Z4005⟩⟩,⟨⟨⟨Z300,Z4111,Z300,Z300⟩,Z1214,Z2333,Z3633⟩,⟨Z547,Z1412,(R u100 Z2681 100),Z3848⟩,⟨(R Z721 u80 80),(R u34 (R u1 Z1669 1) 34),Z2958,Z3944⟩,⟨(R u18 Z974 18),Z2013,(R u63 Z3267 63),Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4048,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1063,(R Z2086 u43 43),Z3422⟩,⟨⟨Z344,Z4133,Z344,Z344⟩,Z1280,(R u16 Z2448 16),Z3706⟩,⟨Z618,(R Z1469 u31 31),(R (R Z2750 u119 119) u125 125),Z3886⟩,⟨(R u16 Z787 16),(R u100 (R u98 Z1829 98) 100),(R (R Z3017 u106 106) u114 114),Z3967⟩⟩,⟨⟨⟨Z172,(R Z4067 u96 96),Z172,Z172⟩,(R u82 Z1115 82),(R (R Z2220 u108 108) u123 123),Z3538⟩,⟨⟨(R u1 Z417 1),Z4158,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1328 82),(R (R Z2538 u97 97) u114 114),Z3784⟩,⟨Z650,Z1515,Z2788,Z3914⟩,⟨(R u82 (R u65 Z859 65) 82),Z1894,(R u63 Z3127 63),Z3986⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4093,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1184,Z2302,Z3594⟩,⟨(R (R Z510 u66 66) u106 106),(R u95 Z1379 95),(R Z2643 u119 119),Z3823⟩,⟨(R u16 Z674 16),(R u127 (R u95 Z1597 95) 127),(R (R Z2910 u119 119) u128 128),Z3931⟩,⟨Z935,(R Z1979 u55 55),Z3222,Z4009⟩⟩,⟨⟨⟨Z310,(R Z4115 u43 43),Z310,Z310⟩,(R Z1229 u96 96),Z2354,Z3641⟩,⟨Z556,Z1424,Z2691,Z3860⟩,⟨(R u16 Z726 16),Z1765,(R (R Z2964 u123 123) u125 125),Z3949⟩,⟨(R u82 Z998 82),Z2021,(R u63 Z3271 63),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4053,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1072,Z2106,Z3445⟩,⟨⟨Z349,Z4138,Z349,Z349⟩,Z1288,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3738⟩,⟨Z628,(R u95 Z1474 95),Z2756,Z3899⟩,⟨(R u16 Z791 16),(R (R u100 Z1850 100) u108 108),(R Z3092 u59 59),Z3972⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4071 u96 96),(R u100 Z185 100),(R u100 Z185 100)⟩,Z1129,Z2239,Z3543⟩,⟨⟨(R u1 Z424 1),Z4162,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1334 82),(R u34 (R u18 Z2560 18) 34),Z3792⟩,⟨Z654,Z1532,(R (R Z2805 u102 102) u114 114),Z3918⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1901 u97 97) u102 102),(R u63 Z3137 63),Z3993⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4101,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1190,(R Z2324 u111 111),Z3613⟩,⟨(R Z534 u43 43),Z1394,Z2652,Z3829⟩,⟨Z706,Z1617,Z2921,Z3936⟩,⟨Z952,Z1988,(R (R Z3226 u125 125) u128 128),Z4013⟩⟩,⟨⟨⟨Z319,(R Z4120 u43 43),Z319,Z319⟩,Z1235,Z2371,Z3661⟩,⟨Z562,Z1436,Z2700,Z3868⟩,⟨(R u95 Z762 95),(R u100 Z1778 100),Z2969,Z3953⟩,⟨(R u82 Z1009 82),(R u100 Z2043 100),Z3317,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4057,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1083 18),(R (R Z2114 u97 97) u106 106),Z3489⟩,⟨⟨Z398,Z4145,Z398,Z398⟩,(R u18 Z1299 18),(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z3758⟩,⟨Z634,Z1501,Z2763,(R Z3903 u96 96)⟩,⟨(R u16 Z795 16),Z1860,Z3112,Z3977⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4076 u96 96),(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1153 u31 31) u55 55),Z2276,Z3575⟩,⟨⟨(R u65 Z446 65),Z4166,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3803⟩,⟨Z659,Z1536,(R Z2881 u55 55),Z3922⟩,⟨(R u82 Z906 82),(R u34 Z1917 34),Z3177,Z3997⟩⟩,⟨⟨⟨Z275,Z4106,Z275,Z275⟩,Z1200,Z2329,Z3617⟩,⟨Z543,Z1400,(R Z2673 u36 36),Z3833⟩,⟨Z717,(R Z1628 u31 31),(R Z2938 u59 59),Z3940⟩,⟨Z964,(R (R Z2008 u111 111) u119 119),(R u63 Z3239 63),(R Z4019 u96 96)⟩⟩,⟨⟨⟨Z330,Z4124,Z330,Z330⟩,Z1251,(R (R Z2381 u102 102) u106 106),Z3682⟩,⟨Z593,Z1447,(R Z2722 u55 55),Z3876⟩,⟨(R u16 Z779 16),(R u100 Z1782 100),Z2990,Z3959⟩,⟨Z1037,Z2047,Z3325,Z4038⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
