import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2520773 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 105563585773596) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368227) (lf 5436448843) (lf 139104396091597)) (node (node (lf 43433863553039) (lf 16912449582) (lf 43433863553039) (lf 43433863553039)) (lf 15906218125) (lf 6241820693) (lf 1693419987324829752)) (node (node (lf 100615582834823) (lf 14630559834) (lf 100615582834823) (lf 100615582834823)) (lf 1107986675685277846) (lf 1558296054712647706) (lf 3424567)) (node (lf 18144022454287) (lf 35737953509409) (lf 123710025179297) (lf 3359091))) (node (node (node (lf 4765048839) (lf 10603839518) (lf 4765048839) (lf 4765048839)) (lf 30239724199943) (lf 5436465227) (lf 13503521123394619293742)) (node (node (lf 97316511015053) (lf 117660227125306) (lf 97316511015053) (lf 97316511015053)) (lf 35737416572945) (lf 1540279456911474710) (lf 16980484317)) (node (node (lf 88520954929289) (lf 15705350250) (lf 88520954929289) (lf 88520954929289)) (lf 136901614297269) (lf 68725718605901) (lf 3547567)) (node (lf 999886538786652302) (lf 1745097) (lf 860261) (lf 3219847))) (node (node (node (lf 110511187435657) (lf 12885426211) (lf 110511187435657) (lf 110511187435657)) (lf 15637749927) (lf 53331750363153) (lf 7852417075)) (node (node (lf 5570453523) (lf 15369502784) (lf 5570453523) (lf 5570453523)) (lf 1466419) (lf 66526963769431) (lf 3244301)) (node (node (lf 50031738724379) (lf 138555109113976) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 139103053766861) (lf 3277139)) (node (lf 53328528777233) (lf 126457260597382) (lf 1108013067185963174) (lf 105562780467216))) (node (node (node (lf 11476787339) (lf 16912449571) (lf 11476787339) (lf 11476787339)) (lf 1053936882281627786) (lf 5839151123) (lf 139104664330421)) (node (node (lf 17044108140551) (lf 1876046) (lf 17044108140551) (lf 17044108140551)) (lf 16443154611) (lf 136903762043033) (lf 3490079)) (node (lf 102815008776339) (lf 12550774941) (lf 14967070879) (lf 3440993)) (node (lf 88521223381137) (lf 14027399305) (lf 7181262891) (lf 105563317338136)))) (node (node (node (node (lf 1204363) (lf 123155772080156) (lf 1204363) (lf 1204363)) (lf 368675) (lf 5436448781) (lf 9298226494919463764140)) (node (node (lf 43432789794823) (lf 12214452278) (lf 43432789794823) (lf 43432789794823)) (lf 3288719375) (lf 16443416787) (lf 1121531563521933528)) (node (node (lf 118208171532435) (lf 131956025983066) (lf 118208171532435) (lf 118208171532435)) (lf 1515577) (lf 121510733439131) (lf 3391803)) (node (lf 1288047087694594070) (lf 1441187618644951072) (lf 123709622460577) (lf 3506547))) (node (node (node (lf 11208351879) (lf 15369224222) (lf 11208351879) (lf 11208351879)) (lf 127005875314855) (lf 43435743043599) (lf 7584161873)) (node (node (lf 7674566190327676371080) (lf 15369453626) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607917) (lf 122610110881943) (lf 3162371)) (node (node (lf 119309428072601) (lf 16644874360) (lf 119309428072601) (lf 119309428072601)) (lf 101717107875993) (lf 68725987057741) (lf 3260741)) (node (lf 35736342749213) (lf 1876181) (lf 1908965) (lf 3441021))) (node (node (node (lf 1138699) (lf 14362001443) (lf 1138699) (lf 1138699)) (lf 12416524425) (lf 132505178579089) (lf 203416228479026)) (node (node (lf 10403111059) (lf 136352327729216) (lf 10403111059) (lf 10403111059)) (lf 102816619602099) (lf 66526963769429) (lf 3277077)) (node (lf 50029859659787) (lf 172627285327898) (lf 123709890928797) (lf 3424599)) (node (lf 53330676293657) (lf 4899528713) (lf 108807456308923179341512744) (lf 123154966773776))) (node (node (node (lf 13624500363) (lf 12885426222) (lf 13624500363) (lf 13624500363)) (lf 7315234859) (lf 118211795902611) (lf 16712130791)) (node (node (lf 47832447000599) (lf 16643981390) (lf 47832447000599) (lf 47832447000599)) (lf 1482901) (lf 136904298930377) (lf 3227941)) (node (lf 120409073901723) (lf 16980123829) (lf 53332555800609) (lf 3162467)) (node (lf 123705863938193) (lf 8560262142083443769480) (lf 129758144512202) (lf 123155503644696)))) (node (node (node (node (lf 1006706695) (lf 131951865233436) (lf 1006706695) (lf 1006706695)) (lf 1482915) (lf 14027432139) (lf 925775)) (node (node (lf 79174434898054) (lf 12214640694) (lf 79174434898054) (lf 79174434898054)) (lf 11142049619144025096206) (lf 14564368533) (lf 1121530463204868280)) (node (node (lf 7895918115861830975622) (lf 15369764960) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524816023607) (lf 999920078253801626) (lf 3522875)) (node (lf 122606352326811) (lf 106115221553312) (lf 1013431976446263456) (lf 3375481))) (node (node (node (lf 13356032135) (lf 136350046027806) (lf 13356032135) (lf 13356032135)) (lf 1384489) (lf 1712209) (lf 132507057856721)) (node (node (lf 7674638256168252833928) (lf 136351925076026) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 9076798002144061571222) (lf 3326211)) (node (node (lf 7969822186296669536392) (lf 131956831289446) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184565) (lf 105180088500219139439820828) (lf 3342663)) (node (lf 53328528793625) (lf 43435608825863) (lf 57731273252903) (lf 83572547584016))) (node (node (node (lf 1812062219) (lf 15033720928) (lf 1812062219) (lf 1812062219)) (lf 1400875) (lf 132506252353681) (lf 8121131061)) (node (node (lf 10182981059645284720658) (lf 14630469699) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 837768498751226002) (lf 123709622509781) (lf 3522841)) (node (lf 87421711769739) (lf 102816351084699) (lf 139103053717661) (lf 3391835)) (node (lf 106113677910173) (lf 7047159881) (lf 136904835915977) (lf 136349106503696))) (node (node (node (lf 112710479093899) (lf 14630469678) (lf 112710479093899) (lf 112710479093899)) (lf 1417387) (lf 119860996235410) (lf 16577781943)) (node (node (lf 47830836371463) (lf 14362124374) (lf 47830836371463) (lf 47830836371463)) (lf 1396146674501828630) (lf 9150593986187843240136) (lf 3244331)) (node (lf 1286173) (lf 16980025501) (lf 1585320401323098144) (lf 3211625)) (node (lf 123708011454617) (lf 50033081278475) (lf 1941613) (lf 131951596797976)))) (node (node (node (node (lf 2617368583) (lf 10603577374) (lf 2617368583) (lf 2617368583)) (lf 1482925) (lf 15906513101) (lf 876591)) (node (node (lf 1187857) (lf 136351656640566) (lf 1187857) (lf 1187857)) (lf 35737416622097) (lf 9003002018649834406036) (lf 208915598835804)) (node (node (lf 31338296188951) (lf 136354475212896) (lf 31338296188951) (lf 31338296188951)) (lf 66524816023577) (lf 53332555817037) (lf 3440961)) (node (lf 8191075032088930599054) (lf 811075) (lf 106993846205060452603936802) (lf 3473785))) (node (node (node (lf 40133852274697) (lf 12214255651) (lf 40133852274697) (lf 40133852274697)) (lf 7046897705) (lf 53331750412305) (lf 132506990739664)) (node (node (lf 1812127763) (lf 117660629778496) (lf 1812127763) (lf 1812127763)) (lf 1080961228892078224) (lf 1777753) (lf 3514795)) (node (node (lf 17044376608787) (lf 136355146301546) (lf 17044376608787) (lf 17044376608787)) (lf 136902151184537) (lf 139103322218715) (lf 3440975)) (node (lf 18143888220177) (lf 98531217785703672605851654) (lf 128108608643271) (lf 10939924496))) (node (node (node (lf 5033385995) (lf 16107044899) (lf 5033385995) (lf 5033385995)) (lf 102815948431499) (lf 50033618231379) (lf 112434676557187076642734132)) (node (node (lf 954862087519248530) (lf 14362001486) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852204085) (lf 136904298930391) (lf 3522845)) (node (lf 120407060603027) (lf 12953542813) (lf 15101321435) (lf 3244381)) (node (lf 123705863954585) (lf 14564270279) (lf 8855486620552901755048) (lf 10939990040))) (node (node (node (lf 1171471) (lf 15435874350) (lf 1171471) (lf 1171471)) (lf 11879686285) (lf 7852433491) (lf 66528305946681)) (node (node (lf 118207768879251) (lf 131955757547606) (lf 118207768879251) (lf 118207768879251)) (lf 101717107859607) (lf 9150593986187843141784) (lf 3211569)) (node (lf 121506572230805) (lf 1135012671697289372) (lf 123710025212121) (lf 3309933)) (node (lf 319523) (lf 129207314768011) (lf 132507057873101) (lf 10940022812))))) (node (node (node (node (node (lf 1138823) (lf 10469621788) (lf 1138823) (lf 1138823)) (lf 1400995) (lf 6241755211) (lf 139104396091565)) (node (node (lf 25840603750411) (lf 102266795671606) (lf 25840603750411) (lf 25840603750411)) (lf 26941189349415) (lf 7852433429) (lf 136905775554777)) (node (node (lf 118207768879239) (lf 15369715802) (lf 118207768879239) (lf 118207768879239)) (lf 9076626847213796245654) (lf 1558296054712582170) (lf 3506487)) (node (lf 18144022421519) (lf 175926222979120) (lf 123710025113761) (lf 3391859))) (node (node (node (lf 9597689991) (lf 117658348077086) (lf 9597689991) (lf 9597689991)) (lf 56628540203047) (lf 5436465223) (lf 1974385)) (node (node (lf 114910844559497) (lf 119859250413626) (lf 114910844559497) (lf 114910844559497)) (lf 62126769446929) (lf 1540279456911376406) (lf 139104597410012)) (node (node (lf 101715631349911) (lf 16107044965) (lf 101715631349911) (lf 101715631349911)) (lf 106115288719529) (lf 68725718605853) (lf 3178821)) (node (lf 1318945) (lf 1876169) (lf 893029) (lf 3375485))) (node (node (node (lf 110512261243017) (lf 12886237248) (lf 110512261243017) (lf 110512261243017)) (lf 12416589993) (lf 62128917192721) (lf 203417436569682)) (node (node (lf 10134659219) (lf 126456722931776) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 53332287348761) (lf 3457297)) (node (lf 32437673615379) (lf 32439015923739) (lf 121510733389981) (lf 3342675)) (node (lf 53330676293661) (lf 1646665) (lf 1108013067185733798) (lf 9664315408))) (node (node (node (lf 13624270987) (lf 16912769148) (lf 13624270987) (lf 13624270987)) (lf 1417261) (lf 6107586579) (lf 1135043461982748884)) (node (node (lf 30238650343447) (lf 15435874382) (lf 30238650343447) (lf 30238650343447)) (lf 1515701) (lf 136904298930389) (lf 3522847)) (node (lf 120407194820755) (lf 16980074669) (lf 14967038111) (lf 3490145)) (node (lf 106113677893785) (lf 15638143177) (lf 130307900334283) (lf 10201186328)))) (node (node (node (node (lf 1335435) (lf 15369207836) (lf 1335435) (lf 1335435)) (lf 10773348927599370633250) (lf 7315628109) (lf 9298240007367613317292)) (node (node (lf 43433863667727) (lf 117659958689846) (lf 43433863667727) (lf 43433863667727)) (lf 3154468903) (lf 14295916693) (lf 1121531563521933496)) (node (node (lf 100615985488007) (lf 136354072559706) (lf 100615985488007) (lf 100615985488007)) (lf 35737953558581) (lf 122610245001371) (lf 3440955)) (node (lf 1288047087694594062) (lf 12953526449) (lf 1013431976714764496) (lf 3539315))) (node (node (node (lf 13355835527) (lf 126454441230366) (lf 13355835527) (lf 13355835527)) (lf 127005875298439) (lf 5302214671) (lf 7584161841)) (node (node (lf 7674638247921714299016) (lf 126456320278586) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833297) (lf 122609976533143) (lf 3187075)) (node (node (lf 6789122479188201341064) (lf 16912449637) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297257) (lf 53332555702301) (lf 3293509)) (node (lf 53328528793629) (lf 125358554317000) (lf 1941733) (lf 3506557))) (node (node (node (lf 1006739467) (lf 14362632278) (lf 1006739467) (lf 1006739467)) (lf 15637881001) (lf 132506252353737) (lf 2007157)) (node (node (lf 12013723795) (lf 138551351017536) (lf 12013723795) (lf 12013723795)) (lf 100617462112403) (lf 53332287332377) (lf 3375385)) (node (lf 50031738740763) (lf 1414162721943142426) (lf 139103322218701) (lf 3490135)) (node (lf 53330676293649) (lf 5973352521) (lf 136905372803303) (lf 9664503824))) (node (node (node (lf 7453250302387237781643) (lf 548910) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315267629) (lf 120410819158163) (lf 16712130775)) (node (node (lf 30238650327059) (lf 16912449614) (lf 30238650327059) (lf 30238650327059)) (lf 2007221) (lf 123709622395033) (lf 3309861)) (node (lf 120409073868939) (lf 12953428125) (lf 53332555735073) (lf 3309923)) (node (lf 123708011454621) (lf 1663051) (lf 129758144512170) (lf 15369175064)))) (node (node (node (node (lf 2617319431) (lf 136349911810076) (lf 2617319431) (lf 2617319431)) (lf 1417385) (lf 14832738507) (lf 925743)) (node (node (lf 86871083442314) (lf 15369420854) (lf 86871083442314) (lf 86871083442314)) (lf 1450033) (lf 16443482325) (lf 2072701)) (node (node (lf 7896026202252887867526) (lf 126458870415456) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 66524279136281) (lf 990912328639266970) (lf 3350935)) (node (lf 122606352326807) (lf 581699) (lf 1013430876934635680) (lf 3408249))) (node (node (node (lf 1122313) (lf 138549069316126) (lf 1122313) (lf 1122313)) (lf 3825541159) (lf 53331750412365) (lf 132507057856689)) (node (node (lf 1543675923) (lf 138550948364346) (lf 1543675923) (lf 1543675923)) (lf 132504104607889) (lf 9076770979996205891734) (lf 3350935)) (node (node (lf 7969822190145161576584) (lf 136354877866086) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280857) (lf 105181121517887267174711324) (lf 3457353)) (node (lf 35736342749201) (lf 47833655336967) (lf 6913024071) (lf 85771570872336))) (node (node (node (lf 2885804043) (lf 15435874339) (lf 2885804043) (lf 2885804043)) (lf 32438747504683) (lf 1008921229187940496) (lf 8389566549)) (node (node (lf 10182981059645553156114) (lf 16107044931) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1482805) (lf 136903762043093) (lf 3244315)) (node (lf 102815008792731) (lf 102816283967642) (lf 139103053652125) (lf 3440987)) (node (lf 123705863954589) (lf 7047028745) (lf 136904835915945) (lf 138548129792016))) (node (node (node (lf 95118293082253) (lf 15033172014) (lf 95118293082253) (lf 95118293082253)) (lf 11611234445) (lf 119861130453138) (lf 16577650871)) (node (node (lf 47832447049751) (lf 15369683030) (lf 47832447049751) (lf 47832447049751)) (lf 1396146674501730326) (lf 8265118743802991411352) (lf 3309867)) (node (lf 10478164982626875818004) (lf 16979959965) (lf 1585320401323032608) (lf 3309929)) (node (lf 123708011454609) (lf 99740291179273090748661770) (lf 68727060930667) (lf 136349643374616)))) (node (node (node (node (lf 4764852231) (lf 100066161770526) (lf 4764852231) (lf 4764852231)) (lf 1876141) (lf 15906611405) (lf 843855)) (node (node (lf 44533509398543) (lf 138550679928886) (lf 44533509398543) (lf 44533509398543)) (lf 62126769446959) (lf 1761367) (lf 208915598770268)) (node (node (lf 48932092911641) (lf 138553498501216) (lf 48932092911641) (lf 48932092911641)) (lf 66524279021593) (lf 68725987057755) (lf 3473729)) (node (lf 999887088878043286) (lf 630857) (lf 126459139874978) (lf 3506553))) (node (node (node (lf 84122371432583) (lf 12215148598) (lf 84122371432583) (lf 84122371432583)) (lf 11879653543) (lf 62127843434513) (lf 132506990739632)) (node (node (lf 3422740499) (lf 119859653066816) (lf 3422740499) (lf 3422740499)) (lf 1080969475564863632) (lf 53332287348821) (lf 3547567)) (node (node (lf 17044376608779) (lf 138554169589866) (lf 17044376608779) (lf 17044376608779)) (lf 136901614182553) (lf 123709890977949) (lf 3457359)) (node (lf 35736342732825) (lf 127008023060679) (lf 128108608643239) (lf 9664053264))) (node (node (node (lf 9597722763) (lf 16107462768) (lf 9597722763) (lf 9597722763)) (lf 129205167038635) (lf 5839167571) (lf 139104933028053)) (node (node (lf 1237015) (lf 14630469710) (lf 1237015) (lf 1237015)) (lf 12416622771) (lf 123709622509721) (lf 3359007)) (node (lf 102814874558603) (lf 16980123835) (lf 15101321431) (lf 3318163)) (node (lf 106113677910161) (lf 15638012103) (lf 9150634525732254580904) (lf 10200924184))) (node (node (node (lf 17043571204103) (lf 15704342574) (lf 17043571204103) (lf 17043571204103)) (lf 15906250925) (lf 5704933397) (lf 1693419988130267224)) (node (node (lf 87421443301511) (lf 136353804124246) (lf 87421443301511) (lf 87421443301511)) (lf 100617327796375) (lf 9150593986187708924056) (lf 3277107)) (node (lf 121506572181645) (lf 1135009372759752860) (lf 123710025212113) (lf 3285391)) (node (lf 352291) (lf 119860459298954) (lf 132507057873069) (lf 10469359644))))) (node (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (lf 1466531) (lf 6241787981) (lf 132507057627309)) (node (node (lf 43432789794827) (lf 105565330604086) (lf 43432789794827) (lf 43432789794827)) (lf 3288719403) (lf 14564368595) (lf 136905775456441)) (node (node (lf 118209782161559) (lf 126458467762266) (lf 118209782161559) (lf 118209782161559)) (lf 1107986675685179542) (lf 1558295504352788506) (lf 3522871)) (node (lf 17044242358287) (lf 175926222979104) (lf 123709890961617) (lf 3424627))) (node (node (node (lf 11208302727) (lf 119857371365406) (lf 11208302727) (lf 11208302727)) (lf 88859811084653856798556166) (lf 5436465167) (lf 7584194641)) (node (node (lf 114910844690577) (lf 123157785346106) (lf 114910844690577) (lf 114910844690577)) (lf 91882494582086001678942224) (lf 1540278906820018198) (lf 2023647)) (node (node (lf 119307817394327) (lf 16108003440) (lf 119307817394327) (lf 119307817394327)) (lf 106115288719513) (lf 68725987057749) (lf 3195205)) (node (lf 18144022470681) (lf 1745101) (lf 958565) (lf 3391869))) (node (node (node (lf 900812294115631238) (lf 639011) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879653513) (lf 132506252353741) (lf 203417436569650)) (node (node (lf 10403094675) (lf 128655746220096) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 66526426882121) (lf 3522833)) (node (lf 50029859659795) (lf 172627285393450) (lf 139103053766813) (lf 3359063)) (node (lf 35736342700049) (lf 5436416071) (lf 1108012517094375590) (lf 117657408552976))) (node (node (node (lf 11476885643) (lf 12214255662) (lf 11476885643) (lf 11476885643)) (lf 3288703019) (lf 102157552558725185994768402) (lf 1117027413064843444)) (node (node (lf 47830836387863) (lf 15704342606) (lf 47830836387863) (lf 47830836387863)) (lf 12416622741) (lf 123709622493337) (lf 3178789)) (node (lf 102815008776331) (lf 16980074653) (lf 1008928926708973726) (lf 3514795)) (node (lf 123705863938201) (lf 14564270217) (lf 130307900334251) (lf 117657945423896)))) (node (node (node (node (lf 1335443) (lf 126454307012636) (lf 1335443) (lf 1335443)) (lf 1384611) (lf 6241755149) (lf 925803)) (node (node (lf 87420906365067) (lf 119858981978166) (lf 87420906365067) (lf 87420906365067)) (lf 3154468879) (lf 14832836821) (lf 1121531563521802424)) (node (node (lf 118208171532423) (lf 138553095848026) (lf 118208171532423) (lf 118208171532423)) (lf 35737953558569) (lf 999920078253867210) (lf 3473723)) (node (lf 1288047087694561294) (lf 12953460897) (lf 1013431976714764448) (lf 3342709))) (node (node (node (lf 11208417415) (lf 128653464518686) (lf 11208417415) (lf 11208417415)) (lf 819747502366670982) (lf 5302181903) (lf 7583965233)) (node (node (lf 7674638256168252850316) (lf 128655343566906) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751733905) (lf 9076798002144061571270) (lf 3227907)) (node (node (lf 7969714099905612644488) (lf 16913309820) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297241) (lf 68725987057693) (lf 3342661)) (node (lf 18144022437905) (lf 1630279) (lf 2007269) (lf 3539325))) (node (node (node (lf 1812045835) (lf 14630469667) (lf 1812045835) (lf 1812045835)) (lf 15637749897) (lf 123709085524113) (lf 8389599349)) (node (node (lf 14161207443) (lf 639043) (lf 14161207443) (lf 14161207443)) (lf 102816619585683) (lf 66526963769417) (lf 3424537)) (node (lf 85232590957988797898440714) (lf 12550824107) (lf 123709890863261) (lf 3539287)) (node (lf 88521357631641) (lf 7047094345) (lf 132506789404873) (lf 15369109520))) (node (node (node (lf 9887797121270329483274) (lf 639022) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7315234829) (lf 120410953375891) (lf 16712130743)) (node (node (lf 47830836371475) (lf 119861129461846) (lf 47830836371475) (lf 47830836371475)) (lf 1499191) (lf 136904298930329) (lf 3326245)) (node (lf 8043492070650799079562) (lf 16980123821) (lf 53332287299617) (lf 3342691)) (node (lf 106113677861009) (lf 50033081294923) (lf 129758144315562) (lf 126454038577176)))) (node (node (node (node (lf 4764803079) (lf 138548935098396) (lf 4764803079) (lf 4764803079)) (lf 1482921) (lf 15906480331) (lf 876647)) (node (node (lf 86871083442310) (lf 126456051843126) (lf 86871083442310) (lf 86871083442310)) (lf 35737416622125) (lf 14832803989) (lf 1711436585663037532)) (node (node (lf 7896026205551422750854) (lf 128657893703776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524816023605) (lf 999919527894007962) (lf 3375425)) (node (lf 122606352326799) (lf 614467) (lf 1859683) (lf 3424633))) (node (node (node (lf 13745036271623) (lf 376867) (lf 13745036271623) (lf 13745036271623)) (lf 3825606697) (lf 53331750412361) (lf 132507057660081)) (node (node (lf 1812111379) (lf 12885450816) (lf 1812111379) (lf 1812111379)) (lf 864788446778294416) (lf 9076798002144061472918) (lf 3416479)) (node (node (lf 7969822190145161560200) (lf 138553901154406) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288604825) (lf 123709890978005) (lf 3342667)) (node (lf 53328528793617) (lf 56630687948871) (lf 6912794663) (lf 86871082516496))) (node (node (node (lf 5033287691) (lf 15436374118) (lf 5033287691) (lf 5033287691)) (lf 58827831894059) (lf 1080978823225868432) (lf 68727597867093)) (node (node (lf 99516339658901) (lf 16643981379) (lf 99516339658901) (lf 99516339658901)) (lf 3557187605) (lf 119311441764505) (lf 3391773)) (node (lf 120407194837147) (lf 12953542837) (lf 8265136760400524181660) (lf 3490139)) (node (lf 88521357598865) (lf 99135754527527676485877768) (lf 136905372803273) (lf 85772107743256))) (node (node (node (lf 112710479126669) (lf 827438) (lf 112710479126669) (lf 112710479126669)) (lf 15906218155) (lf 1744981) (lf 1117028512710705334)) (node (node (lf 87421443301523) (lf 126458199326806) (lf 87421443301523) (lf 87421443301523)) (lf 1396146124410372118) (lf 9150593986187843240088) (lf 3326251)) (node (lf 10478164982626875817996) (lf 1135012671697354924) (lf 1585320401054597152) (lf 3342697)) (node (lf 8264866511433774596240) (lf 129207314784459) (lf 110016382146554406048989228) (lf 138548666662936)))) (node (node (node (node (lf 2617434119) (lf 102265185058846) (lf 2617434119) (lf 2617434119)) (lf 1876149) (lf 15906480269) (lf 843823)) (node (node (lf 82209907429036952849072140) (lf 105565599039546) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695688721) (lf 48934106488855) (lf 139104664527069)) (node (node (lf 84628054252200188107210772) (lf 15435874405) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288719541) (lf 53332555816989) (lf 3506497)) (node (lf 999887088878043278) (lf 11953940565911115726914) (lf 128658163130530) (lf 3539321))) (node (node (node (lf 110511187370119) (lf 12482723875) (lf 110511187370119) (lf 110511187370119)) (lf 12416524455) (lf 62128917192781) (lf 132506990543024)) (node (node (lf 3422773267) (lf 123158187999296) (lf 3422773267) (lf 3422773267)) (lf 1080969475564830864) (lf 66526426882133) (lf 3383707)) (node (node (lf 32437673631771) (lf 136355548954736) (lf 32437673631771) (lf 32437673631771)) (lf 7084382990303170461848) (lf 139103053766869) (lf 3490127)) (node (lf 53328528777241) (lf 127008023044231) (lf 128108608413863) (lf 100065222246416))) (node (node (node (lf 10403029131) (lf 16643981347) (lf 10403029131) (lf 10403029131)) (lf 129205167022219) (lf 6107603027) (lf 139104933028021)) (node (node (lf 17044108140563) (lf 15033172046) (lf 17044108140563) (lf 17044108140563)) (lf 1482931) (lf 136903762043081) (lf 3408159)) (node (lf 120407060603019) (lf 12550840477) (lf 15101321375) (lf 3375457)) (node (lf 123705863954577) (lf 14564335817) (lf 1925227) (lf 100065759117336))) (node (node (node (lf 25840603766799) (lf 16107044910) (lf 25840603766799) (lf 25840603766799)) (lf 1417357) (lf 6241853525) (lf 1693419988130267192)) (node (node (lf 100615985504407) (lf 138552827412566) (lf 100615985504407) (lf 100615985504407)) (lf 135801968418967) (lf 1794139) (lf 3359031)) (node (lf 8117288054694580748428) (lf 1135012671294636188) (lf 123710025212065) (lf 3309935)) (node (lf 417827) (lf 128656552321162) (lf 139104127639757) (lf 100066027552796))))) (node (node (node (node (node (lf 1335431) (lf 119857237147676) (lf 1335431) (lf 1335431)) (lf 1859747) (lf 7315529805) (lf 8855504637150434525356)) (node (node (lf 25840603750407) (lf 12214362166) (lf 25840603750407) (lf 25840603750407)) (lf 3288719399) (lf 14832804051) (lf 136905641238745)) (node (node (lf 100615985488019) (lf 128657491050586) (lf 100615985488019) (lf 100615985488019)) (lf 1107986125593821334) (lf 121510733439179) (lf 3359035)) (node (lf 10551681742394114621454) (lf 175926222913568) (lf 123709890896033) (lf 3473779))) (node (node (node (lf 10134610055) (lf 123155906297886) (lf 10134610055) (lf 10134610055)) (lf 100616656707719) (lf 5302214727) (lf 7584194609)) (node (node (lf 6493974569610265067656) (lf 12483076154) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766673) (lf 122610110881991) (lf 2015454)) (node (node (lf 101715094462601) (lf 16643981413) (lf 101715094462601) (lf 101715094462601)) (lf 136902151184567) (lf 53332555767837) (lf 3227973)) (node (lf 18144022470673) (lf 1876173) (lf 1876195) (lf 3416479))) (node (node (node (lf 900812294652502150) (lf 1335374) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637815465) (lf 123709085556881) (lf 203417436438578)) (node (node (lf 12013707411) (lf 131954281152576) (lf 12013707411) (lf 12013707411)) (lf 92484965266054652776169490) (lf 66526426882073) (lf 3178773)) (node (lf 32437673615371) (lf 172627285393434) (lf 139103322218709) (lf 3408215)) (node (lf 53328528744465) (lf 7047028807) (lf 1908841) (lf 119856431841296))) (node (node (node (lf 13624369291) (lf 12482723886) (lf 13624369291) (lf 13624369291)) (lf 3020251149) (lf 120410953392339) (lf 1135041811574325428)) (node (node (lf 47830433718279) (lf 16107044942) (lf 47830433718279) (lf 47830433718279)) (lf 16443187381) (lf 136903762026649) (lf 3195173)) (node (lf 120407194820747) (lf 12953493661) (lf 1843297) (lf 3539297)) (node (lf 106113677893777) (lf 15638012041) (lf 130307900137643) (lf 119856968712216)))) (node (node (node (node (lf 89070240874630) (lf 128653330300956) (lf 89070240874630) (lf 89070240874630)) (lf 1417379) (lf 7315496973) (lf 925799)) (node (node (lf 87420906365063) (lf 123157516910646) (lf 87420906365063) (lf 87420906365063)) (lf 3154436111) (lf 16443449557) (lf 1121531562716496056)) (node (node (lf 118209782210711) (lf 15033213024) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558553) (lf 999920078253867162) (lf 3506491)) (node (lf 1288046537603203086) (lf 106115288670369) (lf 1013431976714698912) (lf 3252619))) (node (node (node (lf 13355901063) (lf 131951999451166) (lf 13355901063) (lf 13355901063)) (lf 1035920284480454790) (lf 12322785372643846045710) (lf 62129454063665)) (node (node (lf 7674638256168252850312) (lf 131953878499386) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607913) (lf 8191327264458147414166) (lf 3293443)) (node (node (lf 7969822190145161576596) (lf 128658296356966) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288703129) (lf 68725718491165) (lf 3162439)) (node (lf 35736342749209) (lf 47834058006599) (lf 1892455) (lf 3383707))) (node (node (node (lf 2885787659) (lf 14631067738) (lf 2885787659) (lf 2885787659)) (lf 8560118009301034123400) (lf 132505178546321) (lf 8121131093)) (node (node (lf 14161240211) (lf 14362001475) (lf 14161240211) (lf 14161240211)) (lf 819754100241744018) (lf 66526963769369) (lf 3490073)) (node (lf 87421711769747) (lf 12550758555) (lf 139103322218653) (lf 3359067)) (node (lf 88521357631633) (lf 5436416009) (lf 132506789404841) (lf 131951059927056))) (node (node (node (lf 9887797121271134789642) (lf 14362001454) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11879686315) (lf 117661972979858) (lf 16577781975)) (node (node (lf 30238650327047) (lf 123159664394326) (lf 30238650327047) (lf 30238650327047)) (lf 1396146674501828646) (lf 136903761928345) (lf 3309863)) (node (lf 8043618171440365453450) (lf 16980123805) (lf 1585320401323098192) (lf 3178857)) (node (lf 123705863905425) (lf 58829979639883) (lf 129207784521898) (lf 128653061865496)))) (node (node (node (node (lf 1543626759) (lf 10940039198) (lf 1543626759) (lf 1543626759)) (lf 1876137) (lf 14832771277) (lf 876623)) (node (node (lf 86871016292486) (lf 131953610063926) (lf 86871016292486) (lf 86871016292486)) (lf 35737416622121) (lf 16443416725) (lf 208915598835820)) (node (node (lf 1253401) (lf 131956428636256) (lf 1253401) (lf 1253401)) (lf 66524816023593) (lf 1810525) (lf 3408193)) (node (lf 720663361889681550) (lf 680003) (lf 7181492323) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 1335342) (lf 22541666230281) (lf 22541666230281)) (lf 7046832169) (lf 62128917192783) (lf 132506789224625)) (node (node (lf 3422724115) (lf 12885540928) (lf 3422724115) (lf 3422724115)) (lf 1080969475564863656) (lf 9076798001593970114710) (lf 3449251)) (node (node (lf 1269787) (lf 131957099724906) (lf 1269787) (lf 1269787)) (lf 136902151184553) (lf 123709890977997) (lf 3359055)) (node (lf 53330676293663) (lf 47834057990151) (lf 135805324288227) (lf 9663963152))) (node (node (node (lf 2885902347) (lf 15704809578) (lf 2885902347) (lf 2885902347)) (lf 90068884478223274941366282) (lf 1728595) (lf 68727597867061)) (node (node (lf 117108525703317) (lf 16912449603) (lf 117108525703317) (lf 117108525703317)) (lf 7852171315) (lf 123709622509769) (lf 3490077)) (node (lf 102814874558611) (lf 12953542829) (lf 9298154428528259072156) (lf 3539291)) (node (lf 106113677910169) (lf 14027399367) (lf 136905372803241) (lf 86871619387416))) (node (node (node (lf 918828892453707914) (lf 1876014) (lf 918828892453707914) (lf 918828892453707914)) (lf 1450157) (lf 6241820755) (lf 2039929)) (node (node (lf 100615582834835) (lf 128657222615126) (lf 100615582834835) (lf 100615582834835)) (lf 101717107957911) (lf 9150562459341049888920) (lf 3359023)) (node (lf 10805813403) (lf 1135012671697354908) (lf 12986944727638820388896) (lf 3244397)) (node (lf 8265006124671624773776) (lf 129206375243915) (lf 139104396091627) (lf 86871887822876)))) (node (node (node (node (lf 4764917767) (lf 105563719991326) (lf 4764917767) (lf 4764917767)) (lf 1026919682631073954) (lf 8707854109071898132620) (lf 647215)) (node (node (lf 82209907429036952849072136) (lf 12482887738) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416605713) (lf 1540279456911474758) (lf 16980549869)) (node (node (lf 84628054252200188107210760) (lf 15436914790) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107974297) (lf 68725718605909) (lf 3522881)) (node (lf 999887088878010510) (lf 1679561) (lf 827491) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 12483584058) (lf 92919001391241) (lf 92919001391241)) (lf 11342766217) (lf 53331750395921) (lf 132506722107568)) (node (node (lf 5570256915) (lf 12885729344) (lf 5570256915) (lf 5570256915)) (lf 8855301943827363070096) (lf 53332287348809) (lf 3178765)) (node (node (lf 50029859676187) (lf 138554572243056) (lf 50029859676187) (lf 50029859676187)) (lf 9150418326558640242840) (lf 121510733455517) (lf 3162451)) (node (lf 35736342732817) (lf 117661167575174) (lf 1108013067185963206) (lf 102264245534736))) (node (node (node (lf 10403045515) (lf 16644333688) (lf 10403045515) (lf 10403045515)) (lf 837764100167843978) (lf 6107619411) (lf 136905641074869)) (node (node (lf 47830433718291) (lf 827470) (lf 47830433718291) (lf 47830433718291)) (lf 12148170901) (lf 119311441666201) (lf 3440927)) (node (lf 120409073885339) (lf 16980074677) (lf 14967070935) (lf 3408225)) (node (lf 123708011454623) (lf 15638077641) (lf 7315742819) (lf 102264782405656))) (node (node (node (lf 43432789811215) (lf 16643981358) (lf 43432789811215) (lf 43432789811215)) (lf 1941677) (lf 7852466261) (lf 1693419988130136120)) (node (node (lf 118208171548823) (lf 123159932829786) (lf 118208171548823) (lf 118208171548823)) (lf 1107986675685277862) (lf 1558296054712647754) (lf 3408183)) (node (lf 1302559) (lf 1581121) (lf 123710025179345) (lf 3482023)) (node (lf 811043) (lf 1679437) (lf 139104127639725) (lf 102265050841116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7614e82a310d1 0xa743dd829b0f81 0x250e30888e2853b 0x24c24a2c3dd0755) (w 0x187443e49319286 0x1b6a307c9310c1e 0x24c638a86db8f5e 0x1ebc38a49438312)) (q (w 0x25264988386928f 0x1c7a4a5c14b0311 0x25361c4871f8d76 0x1b841c486b90e39) (w 0x25463cb8794929f 0x137c1d549538e32 0x1bde3d786f692ab 0x1e544abc7970ec1))) (q (q (w 0x256e33f857512b3 0x1d724aec1b70ae9 0x1ebc3c8495f8db6 0x1c1e3d7870692c3) (w 0x15d24b1c3490eba 0x254c1c449658396 0x258437e49678cfe 0x25a6184830092c3)) (q (w 0x1b8a4b5c4111289 0x147440846e38d76 0x3cc4a5496d9212 0x25c606d830092df) (w 0x62a4b9c1030969 0x6cc3e449758296 0x43c0d04977836e 0x25ee18882ee92f3)))) (q (q (q (w 0x25f60d880e30319 0xd144bfc7070e29 0x260e0db83851303 0x26162ae81df033d) (w 0x25aa4c3c5f70c71 0x143c2c6858f090a 0x1c9a4c4c5590a22 0x14c41ce87590f1e)) (q (w 0x262e270868e8a63 0xe1c4c6c9310319 0x2646197821e931f 0x264e3d287a70ebd) (w 0x1e8a4cac66f0d4d 0x1d943b149978d7a 0x15cc4cdc71d1333 0x1cee3bf873a933b))) (q (q (w 0x16424cfc2af0721 0x1d9439e49a18896 0x1c0635b87008e7b 0x1c5a4d1c95f0ae5) (w 0xe1c4d2c7a50f4e 0x26a63d7874e934f 0x1ae438749ab8eba 0x1c263d38708935b)) (q (w 0x26b43aa49af8dba 0x213e427800e935b 0x3a4d8c99d070d 0x210c00749b390c6) (w 0x2146428800e9087 0xeaa41fc83f001d 0x26424dac54b0a8e 0x13544aa4991866a))))) (q (q (q (q (w 0x26de4cd838692ab 0x19fa4dcc7af0df9 0x1c7c1c349bb92a6 0x26fe4dc8714937b) (w 0x19cc18049c185e6 0x271635c87029387 0x271e2d585ad0d45 0x1b7c4e4c7970e91)) (q (w 0x1d124e6c4a31397 0x27463c889cf8f5e 0x3a4e9c7010dbd 0xc4447d49d59076) (w 0xeaa4ebc8b91116 0xb0c17a49d98a82 0x222c260889893b7 0x273c3ae49dd911e))) (q (q (w 0x27863d387a493bf 0x1d12370c6b90dc1 0xc4448c4745928e 0x15ca4a3c88f117a) (w 0x264235cc6b90ec6 0x220c449883b06ae 0x61e4e681868ec7 0x20ee479884b043d)) (q (w 0x87a425c7230739 0x2082431c92d10c6 0x22da4f1c82f0c22 0x1bb24f2c8c70c22) (w 0x66a359c20b0d66 0x279e0b086ed81ea 0x213a4f4c55b0d4d 0x27ae0b4816502c2)))) (q (q (q (w 0xd1a4f6c7090dfd 0x1ebc39b49ef8586 0x27c622589b48e6f 0x1d1c4f9c7a70ea1) (w 0x24d42e5893e93eb 0x27e622f850093ef 0x27ee43c85cb10f9 0x21bc4fec9cd0319)) (q (w 0x185c43d49ff9032 0x20ac30d88209403 0x208430b882c9407 0x281e30f88b6940b) (w 0x253c0c64a0990d2 0x280c2e589e29417 0x283e41b800e941b 0x31424a817901b1))) (q (q (w 0x22dc30d88c2818b 0x236430d88f482f3 0x211e423800e91eb 0x23fa16fc2df01b1) (w 0x12c2508c809027e 0x8ba234c4d508d2 0xf7c2ed422f8402 0x1a2a509c63d0c76)) (q (w 0xc0250ac5a90b5a 0x18fa50bc0f7059a 0x21f250cc3dd07c6 0x21ea49bc9370c32) (w 0x24de49b86130c1a 0x286e03385ed0b39 0x287643784c110fd 0x202448d852311fd)))))) (q (q (q (q (q (w 0x9c413f85ec943f 0x16ac20c860a9443 0x1e54326867e9447 0xa641c44a258d6e) (w 0x1e163cb8784944f 0x1ebc3c04a298e16 0x28b632686989457 0x1c5c35ac6b50f4a)) (q (w 0xad2517c3850f4b 0x26941c24a318486 0x1e9c37f4a338d32 0x1e0251bc783146b) (w 0x25642bb4997932e 0x28e60a7819a8aef 0x1e5434c86b70f51 0x18262d586088d6f))) (q (q (w 0x1aa23cac9e10f25 0x193c33f4a3b8f3e 0x28f6267867e8c9f 0x18f23c1c7a70f05) (w 0x1e043224a3f8526 0x23c0c2c10d7a 0xbc2354c6ab0d52 0x191a355c6bd0dfa)) (q (w 0xb0c1784a418c9a 0x1c5435e86fd1487 0xc443f946bd870a 0x25fc1a446fd861e) (w 0x22c412a887e948b 0x21941888868948f 0x292e0b4850e9493 0x28f235dc6bb0e21)))) (q (q (q (w 0x133c2bb87118626 0x81c2d3859a8aef 0x293638387a2947b 0x114a527c699068e) (w 0x294631d863d07be 0x294e03080630bdd 0x17aa52ac3110711 0x17dc3514a578bee)) (q (w 0x296e334859a94b3 0x276252ec6710b35 0x3e4257453d8a7a 0x27b41a249d992aa) (w 0x297e17586a293db 0x1cfa530c5cd0c71 0x77c0cd473f8f3e 0x23aa532c6a514c7))) (q (q (w 0xf940584a678c9a 0x21f414c87ce87cb 0xc4c464429d853a 0x12c41ec83c094d3) (w 0x14dc1d54a6b896e 0x18f412385da94db 0x135c1d54a6f8c72 0x13a41d54a7189a2)) (q (w 0x28d651a875094e7 0x1a2434782e70ccd 0x29b629a8a6c94eb 0x193453bc4c70cfd) (w 0xaf410982ba94f3 0xaf624384708577 0x288a53dc2470d1d 0x1f640074a2384fe))))) (q (q (q (q (w 0x29f617183908fb3 0xe740008a3b0e45 0xd6c1ac85569477 0x836106800e94ff) (w 0x29d2540c44b0755 0x672541c6890b5a 0x105c2c64a85811a 0xe9427b8a878b22)) (q (w 0xf742c64a89873e 0x123c3514a8b8b1e 0x2340ee819c951b 0x2a461ec83be951f) (w 0x15d2549c9b70ae1 0x25544b94a958886 0x15740ec89e692e7 0x1a24125868c952f))) (q (q (w 0x2a6e4af85709533 0x104c2874a9d8312 0x3940c44a9f8a2a 0xb2e16583009543) (w 0x62a551c7a70db9 0x2a960d98347135e 0xde01b831b023d 0xbc218dc66f0b35)) (q (w 0x117c1618501146a 0xfb41f88a3a8b37 0x143403383fc946b 0x274c0c64aa78a1e) (w 0x26ec1c24aa985e2 0x223422f888a9557 0x18ea556c5610ac6 0x172c31f4aaf855e)))) (q (q (q (w 0x128c4ef85749563 0x1d4655187509567 0x2a8e0a585031296 0xeaa55ac6690d15) (w 0x18fa55bc4eb09ca 0x138c5394ab98b8e 0x2a062228a8094e7 0x2aee1f7813f0a05)) (q (w 0x62c55ec95f0ae9 0x62255fc07f0872 0x130c4e64ac1827a 0xfea561caa101ca) (w 0x1f52562c3ab08ce 0x11a563c7b1034e 0x11e05880ad0046 0x15c2056c51b0a05))) (q (q (w 0x1e22564c5011356 0x2b2e3aa86430eca 0x112566c62b0cf9 0x1c4c39a4acf8492) (w 0xfce00083f30d62 0x24239ac1550339 0x7540cb4a5394a6 0x27143a54ad1811a)) (q (w 0x274e4e982f0938b 0x255c2b84ad38312 0x272c0c647498e92 0x28c09549578942) (w 0x2b5655e81888147 0x273607989cd0311 0x1fea56bc4350ae9 0xca41824ad986ca))))))) (q (q (q (q (q (q (w 0x1cb41ce4adb844e 0x2b7609787da8e5b 0x1a6a56fc1050fb5 0x10c42b949a5934a) (w 0x2b8e318868895c3 0xe423a5c7650e95 0x1c7c1c249919322 0x1c12573c76715cb)) (q (w 0xbc25847058e42 0x257c0c54ae9895a 0xb41174aeb8ae6 0x622576c2ff0602) (w 0x1e7c3914aef81e6 0x2642391c39d0ed2 0x21a43dd87db0566 0x68c0db81b50362))) (q (q (w 0x128241bc877106e 0x2bc63b089919392 0x174c2e0823d0d1d 0x1c9e393839c95e7) (w 0x16fc2e08031077d 0x1a2257bc5c715eb 0x7c43ed4af98b96 0x2194524831315f7)) (q (w 0x2bfe0e587ba95fb 0x2c061fa85370a19 0x140a2ecc2410bb1 0x1cac1ce4b038296) (w 0x2c16224863c8e57 0x133c25880f90fb5 0x2b644334b078972 0x1eea56cc14b027e)))) (q (q (q (w 0x6dc0da88690566 0x1d563b287549613 0x15c2585c36d10d1 0x1a41fd4b0d95ce) (w 0x2b7a587c5eb0bd2 0x2b7e4348a490632 0x1a04588c9530709 0x2c5635188809627)) (q (w 0x164258bc5170a36 0x1a9458cc58f091a 0x29240e18b129637 0x171c33d4b1390d2) (w 0x2c7e2e58638963b 0x2c860cd805f033d 0x1a62591c3191555 0x14043a787af0f46))) (q (q (w 0x1fec3d7c13f0e9f 0x1fc0c54b259102 0xc0401682fe964f 0x2cae193868c9653) (w 0xb42063c0c705bd 0x80411642d1840a 0xb7e2d68662845b 0x199a331c5ad0cc9)) (q (w 0x81c2ce46658b5a 0xb3e10282ce8b3b 0x98212fc20304bd 0x16ac30342618406) (w 0x182e2d5860a8c0f 0xa722edc5a90bb5 0x81c52d429d86fe 0x296e1038a5c8ccf))))) (q (q (q (q (w 0x2be218dc2070635 0x7ec12b4a5d8cd2 0x17262d085c884af 0xb1a32cc5a50cb1) (w 0x168c2fa42c783fa 0x11961cb84648beb 0xee2112c1f90449 0x7fc2cc43b98726)) (q (w 0x1666192876283ff 0x2a3a234c0f908d1 0x40456d47638aba 0x2b6e3348af2951f) (w 0x286a1f9c39507e5 0xe5451a4a1b840e 0x1abe3578000872b 0x2358c6b10001))) (q (q (w 0x1b9410540018d5a 0x1b96373820a8d5b 0x82a373c6e90415 0x1c941ce420b8dd6) (w 0xe76394839c8dd3 0x18821eac73307a9 0x1e9c36a46218efa 0x1b363cb86cc8dab)) (q (w 0xf52361c77f0d85 0x1d9436743d58efe 0x1b5e3b286d68d9f 0x1b42362c7210d89) (w 0x1c8436c46d18e42 0x1bae3cf87688db3 0x1b92390c79f0e5d 0x1e8437446e58f42)))) (q (q (q (w 0x63c780008dd3 0x1c9a373c78f0dcd 0x1dec1ce47258f1e 0x1abe3ad86ae873b) (w 0x1bd2393c75b0e55 0x1c4c35846f58e26 0x806100800e8d63 0x3a108c211001d)) (q (w 0x80c0074207840e 0x816102800e8407 0x3a107c20f001d 0x21540074713902e) (w 0x1cae42d800e8e53 0x3a397c7f9001d 0x215c007473390be 0x3e3dc800e8eb7))) (q (q (w 0x87a003c007043d 0x3410f400b8016 0x167c1cc81fe801b 0x87e2d3859c83ff) (w 0x2afa032c0651435 0x6c45614399836a 0x1d96154825e8b3b 0x8123b4c141068d)) (q (w 0x18f23bdc00b000e 0x9c089477d8836 0xd4c13882608eff 0x1e5e3a8818a8f1f) (w 0x1e7e33f89d10941 0x1e864328afd01e6 0x20623d3c13f15dd 0x9ec30447b98316)))))) (q (q (q (q (q (w 0x1ac23fcc6390c7e 0x205e0c680f101da 0x2bda42ac9a5070d 0x9ec51848578b2a) (w 0x2ac431c868f10b7 0x7a42c7485f8b96 0x98250dc54d088e 0x6741a9835700c2)) (q (w 0x2afe1498386946b 0x2b0e1c489530d01 0x18f431c82930b8e 0x340038a0e95e7) (w 0x140b74af78016 0x1fec09f8aa082df 0x68c0f881eb0fb6 0x25a6160896895f3))) (q (q (w 0x18fc2f8829310a9 0x2642596c5cb0c72 0x20624c8c6df098e 0x6ec0d787fb02aa) (w 0x1a62597c319070a 0x118c1ca4b3193c2 0x2cd628085031667 0x2cde43c861b10d9)) (q (w 0x128259cc5f10d29 0x131c072850113ea 0x145c34c4b3b88be 0x151c43f88810c9a) (w 0x28d259ec8770756 0xb0440c8867161e 0x4dc09f81410b2a 0x28ac28086430c8e)))) (q (q (q (w 0x288c59e87a31352 0x117c2c387fb0a2e 0x15ec353866f10de 0x152443f88810c9a) (w 0x14d44388b370a8e 0xe0a511c8770756 0x1ea438f8951159a 0x21a452486990f5a)) (q (w 0x15ec35386711446 0x220443f864d0a2e 0x2cdc43b83ab0a8e 0x131c3d04a2390fa) (w 0x77c0f888190fb6 0x1e8451988688f43 0x21bc57e81a308be 0x145c33786711636))) (q (q (w 0x2204326853510e2 0x2c3c43d47a18a8e 0x1a542ca85f10be6 0x26a43c287a30c86) (w 0x117c09f85010ea6 0x156c2ae886f1032 0x145c51187a10d4e 0x14d443885490ff6)) (q (w 0x151c440887f0c9a 0x21f459b88770756 0x16542f88b0e8be7 0x1e143d186430d2a) (w 0x288e28087531352 0x1e7a51acb310db9 0x9c529479f81d2 0x206443d8a65033a))))) (q (q (q (q (w 0x4dc09f83ef0b2a 0x28ac28084ff0c86 0x193434c87a31352 0x28ca529c45f10da) (w 0x294c4348a49037e 0x1a9c337867110de 0x15ec2c384510f76 0x193443887fb0a2e)) (q (w 0x288c5004a539102 0x21b440c845f027e 0x1a9c2ad855d10de 0x2cdc2f98a530f42) (w 0x220428b887f0c9a 0x21c42a487fb0a8e 0x17ce43b83ab0a6a 0x21b23d0c6690d4d))) (q (q (w 0x2cda511c87d0c22 0x124c2468a2314ba 0x17ce2f988770756 0x21dc198833715ed) (w 0x29963a8850094a7 0x20643ed813f1542 0x2b360d181df03e2 0x2cf634d85f10c79)) (q (w 0x1a6259fc1410e9d 0x269e3268523134e 0xc6456e4b41837e 0x2b76434830915be) (w 0x2be44c8c0e51321 0x1f6c0ef881908be 0x3a42504adf83e2 0x1e7e189879e95f3)))) (q (q (q (w 0x28ea5a1c6b70cfd 0x5240a283b70a42 0x1ea40c784a50d32 0x1e243c286e30e96) (w 0x2bd20a2c45f0f16 0x10ba5a2cb0f0c62 0x3c424e80ed072a 0x190c3c381450e76)) (q (w 0x21e443d8b450b2a 0x21d4326861b0c2e 0xeac23a883510d6 0x117c21884fd10ee) (w 0x21b422887bb00fe 0x190a0a2c86f098a 0x2d1435185950c96 0x21e443d87830bee))) (q (q (w 0x62c30d86170dba 0xdbc3fd81a7093b 0x21bc22f84fd15b2 0x1dca3c3c86d00fe) (w 0x8e42e485210e4e 0x19fc33d8699075e 0x1d2c3c987a9093e 0x190c3c487830f0a)) (q (w 0x21e443d8b450b2a 0x19340a2861b0c2e 0x21ac43a87871102 0x2064352862309fa) (w 0x117c22887bb0aba 0x164c436855b10de 0xeac23a85f30b1a 0x6b44ab452190ee)))))))) (q (q (q (q (q (q (q (w 0x5123c3c4c701ca 0x157440c85930d4a 0x288c2f9858d0ab6 0x2b6424e414590fe) (w 0x21bc22f886d09fa 0x17243588774893b 0x3b40a483af062e 0x127c33f867b01e2)) (q (w 0x1d2c3c9818d0316 0x1e2c3c487830dc6 0x21ec5a285950c86 0x51430d861710f2) (w 0x6cc24e88810c9a 0x117c03f852110d2 0x114443788190f76 0x21b4352855b0aba))) (q (q (w 0x20d4435858d0b26 0x188c27e887f0be6 0x215c33d41459446 0x2964440449d8c86) (w 0x21e443d849d0c9a 0x1e0c3c8861b0c2e 0x3942508747139e 0x1a9c2ae886d1032)) (q (w 0x1276437845f0972 0x1a8c290c5f71401 0x19c443c47759102 0x1e7c30d886510af) (w 0x21b43ba8b478c9a 0x21bc3ed845f093a 0x12e426884e5091e 0x17cc43b83ab028a)))) (q (q (q (w 0x2c3a0a2ca2310fe 0x3b41ca449d8bee 0x141421384a501e2 0x1b7436f89f31392) (w 0x1fec03f813f0316 0x7640f287bb1032 0x131c26287db03de 0x2d260d1883510ea)) (q (w 0x27242828427093d 0x62c36e86df13e6 0x20643fd807f027e 0x7bc0ec81e50f76) (w 0x12825a5cb490346 0x273c40c8b4d81ca 0x19fc35387910aba 0x2d1e18c864d168e))) (q (q (w 0x1a9a5a7cae50e99 0x21e42ae8b518ce2 0x3a41da881910ca 0x2d3c250849f01ca) (w 0x2d245a587db0632 0x68c22f8adf10d2 0x265443c4b4990da 0x1de25a5c55b0c36)) (q (w 0x21e23bcc5f50e4e 0x2d563378b538c36 0x11d45a48b4b10dd 0x2d2643b83ab10da) (w 0x1dd25abc7710b91 0x2d240a24775968e 0x23c0cf414590fe 0xed403f81869693))))) (q (q (q (q (w 0x3240338a0e830f 0x12c4574850d0a1e 0x190433f406788ce 0x219457e8b5985e2) (w 0x21e4380895116a2 0x2a840c387870dbe 0x206426380e500fe 0x68c0f881df0fb6)) (q (w 0x2d6e2ac86a6830f 0xe1430d885715f9 0x68c42bc6db0e2a 0x1f6c2638b2296bb) (w 0x2c9c5afc81903b2 0x4dc0d1864d16ba 0x68c42b8b2696bb 0x192c5af84510f76))) (q (q (w 0x2d7444085f70d46 0x4dc0c3886916b6 0x68c436850f154e 0x162c22887bb0b1a) (w 0x1e1a42bc5590be6 0x1f6c40c8b5d80fe 0x1dd25afc1f103be 0xe125b0c7db098e)) (q (w 0x2bf44c6c0f3131a 0x21e4353867110ca 0x2d7c43481a30c36 0x21b40ec881900fe) (w 0x21a45b084510f76 0x215c22b848916be 0x163443688770756 0x17cc2c584510f76)))) (q (q (q (w 0x2d5403348578ab2 0x288c436885710de 0x21fc2f988770756 0x215e0a288710ab2) (w 0x2a825b0cb5110c9 0x5a44334b63835a 0x2d8c17888190586 0x19fc3ce86e30e0a)) (q (w 0x2d44432831301d2 0x11443dd861b10f2 0x1eea5b2c1370ab2 0x2d942c781f3030e) (w 0x2cba0c3c1370ab2 0x61c43483191376 0x2a9c52c88810c9a 0x61e2ac850f10da))) (q (q (w 0x123c43787db1446 0x12e4268848509ca 0xeac0a2887110ae 0x51643f85f310ee) (w 0x215e4ec8103141d 0xae24ddc523167d 0x21f215cc39104ee 0x18dc1c849d98c22)) (q (w 0x288c1ab8a530d1e 0x1f6c3718b62965f 0x165432183390f16 0x172c5a2864b0d1e) (w 0x21bc438845f14ba 0x288c22887bb16a6 0x164c59788670296 0x1564438881910da)))))) (q (q (q (q (q (w 0x1634352855d0ab6 0xeac0a284e30be6 0x2b943c54b2f90ee 0x1a3c2ca83090c86) (w 0x29742e58b450c96 0x1eec0d9861b10f2 0x2cbc4348a2308a2 0x117c40c886d0b26)) (q (w 0x156c437855910e2 0x17cc2c686a50aba 0x21dc1d5814509c6 0x2bda572c86d1402) (w 0x1a3435185ff05c6 0x2cbe43b865b1532 0x7ac3fd85231599 0x148c5968b52959b))) (q (q (w 0x18e259fc8810ff6 0x217c43c485b90b6 0x21a459f81e90c36 0x21bc22f8a23159a) (w 0x2204353855b0b06 0x51427185f3165e 0x2b940d188770756 0x21b4500886d10e2)) (q (w 0x217e3348b528be7 0x17ce0a2886d0be6 0x17ca566c1370a1d 0x19a459b45f396b6) (w 0x2bd20a2c1450be6 0x17ec31d45f38b96 0x4fc326874e95cb 0x15344da87fb1102)))) (q (q (q (w 0x117c0a288770a2e 0x4fc29185008e9f 0x192c3268b14965f 0x2cde22289d8962b) (w 0x21bc40c874f0b26 0x514543855b0aba 0x1a9a3a7c87f10da 0x2cdc0a24b3f8afa)) (q (w 0x1eec5ae87da968b 0x2c925adc1e903ca 0x1fec349864d0a46 0x198e1758662964b) (w 0x21f443d8b5d94b2 0x2c9444086110c2e 0x21bc40c845f16b6 0x2d142c5855b0aba))) (q (q (w 0x21b40a283a5167e 0x1d3e438874f10fe 0x269c4378adf10d1 0x29bc3fd82930cde) (w 0x162c20d854d0c7a 0x21dc308887d088a 0x21fc3528a870346 0x2d142c54b3f828a)) (q (w 0x1a9459f88810a96 0x21c443681450e9e 0x2cfe3c287528e9f 0x12da565cacb09fd) (w 0x171c31c4b458056 0x2d8e3a989510cf6 0x163a5b2c5790d4d 0x5144368b65166e))))) (q (q (q (q (w 0x1dac28f8726966f 0x109c1d781ff09fe 0x273c515849f0c86 0x171c2d7867b0f22) (w 0x17e45b1863914de 0x117c32683ff0bba 0x21bc5118a010a3f 0x21dc59b855b0afe)) (q (w 0x21b40a2886b10ea 0x13fa59bc87f0972 0x145c20d83ef16c6 0x111428f858f10f6) (w 0x21d443b845f13b2 0x21fc326814510d6 0x2d544374b638d4a 0x21b459b84b916c6))) (q (q (w 0x17f43008936966f 0x198c3514b55828a 0x152c1d28b550cc7 0x21c459b8881028a) (w 0x104c2f44b378e9e 0x112457f838696ab 0x2bfe31d86390526 0x1c743dd899912c9)) (q (w 0x259631c8aff0892 0x2a4a57bc87715ed 0xac42294aff8386 0x2d8e2e7863b0c72) (w 0xdcc57b861b10f2 0x198c3fd8661074a 0x148428b851d162e 0x15ba5b2c87310da)))) (q (q (q (w 0x27243af849f0846 0x127a5b3c75313e6 0x1084213856f13be 0x2d944efcb6709fe) (w 0x21cc437845f1446 0x158c3534b6590da 0x2d8c57b4b679032 0x2d8e33083a506e6)) (q (w 0x21ec2fb8a590cc6 0x21f430d861710f2 0x145c28e87fb0c22 0x17225b4c86d10e6) (w 0xba456e4b6b8472 0xaac2e38af70d02 0x18e43dd82b10566 0x15bc21884390c7a))) (q (q (w 0x1d4c4f989510ebe 0x2d9a5b6c61110fa 0x2dc62808b6f95b2 0x2b745b9caaf15ed) (w 0x198c24b866104ee 0x17dc31d887f14b2 0x12541598adc96eb 0x2dd420b83ab08a6)) (q (w 0x19fc2e3863b0c72 0x17dc43f88770cf6 0x12c407f87da892b 0x206443485630392) (w 0x18f43dd8b090566 0x15bc2b884310872 0x158c0e187b896eb 0xd6c35387fb10d2))))))) (q (q (q (q (q (q (w 0x9441a5886706ca 0xfac21586410bda 0x1aec4a88503092a 0x1d9c3b08b6f0dc6) (w 0x2db45b8845716ea 0x21f430b887b0bee 0x21cc5b28b690c22 0x125643f888110da)) (q (w 0x21bc3dcc45f13bd 0x2da430d88790cde 0x21c44368873092a 0xe1443444959102) (w 0x198c24b836f15ba 0x1fec28b887f162e 0x172433e49df8a3a 0x2bdc56e89510462))) (q (q (w 0x19841b783730e32 0x198c58a89df092e 0x21f443d85f714b2 0x1dc430d86110c2e) (w 0x15a428e86e90ff6 0x21ac43a85170a32 0x21fc26484cd143a 0x158c07f84b08463)) (q (w 0x15442a983aa8ad3 0x277e1b788688aa3 0x6ac0db8add8ff6 0xacc1c38868962b) (w 0x2c5e31e87bb0526 0x2d962b984310872 0xda41c8833515ed 0x19bc58a8b6696d3)))) (q (q (q (w 0x140c215818a96db 0x26a43b386e315b2 0x2dd65b38b6f8eba 0x2dde30d88790cde) (w 0x115c56c85691031 0x10844d484ff0a06 0x2ddc5b285730e2a 0x21ec33785f716da)) (q (w 0x184430b887910fa 0x21c443682310c36 0x21fc26787db143a 0x8c64408873092a) (w 0x2a3224ac5211101 0x4141814521891a 0xb8c16e83691626 0x173c57b84f10636))) (q (q (w 0x18e42dd826f0b8e 0x1fec2f485ed0c7a 0x13ec2a98413082e 0x21ec29083ab0cc6) (w 0x125430d861710f2 0x220443f887310ee 0xaac57b43038972 0x21b22a9c2b1092b)) (q (w 0x8c61188a230606 0xe12181c5210cc5 0x277a511c3190392 0x277e2b18819036e) (w 0x12d425680cd08e1 0x15541dd89df151b 0x2c3c3318a3d0636 0x8c42fb839f0742))))) (q (q (q (q (w 0x12e42b388771102 0x5c59a49df943a 0x17342df4b138316 0x2c9a59ac3bb0cde) (w 0x2a342b1881915b2 0x18e4371844f0f76 0xe841dd85cd0ece 0x159c4ef82310ae6)) (q (w 0x287433784b909fa 0x15ca4efc8810bee 0x28744ef81a316ee 0x21ec440861b10f2) (w 0x1e5c28149df8c2e 0x7543fd8819027e 0x1eec2e6823103c2 0x108421284390c72))) (q (q (w 0x17dc4ef84310ada 0x21f427e85671102 0x21ec30d88790c22 0x21fc26787db0c2e) (w 0x2b6641b881893bf 0x2d9632184570ad2 0x20641d68181085d 0x13fc22b8569095a)) (q (w 0x1dac39383ed015a 0x21ac43a8b6503fe 0x1d5439e88790cde 0x6042b18ad88303) (w 0x21a41b587fa8303 0x7fa39ec1b70356 0x13fc32183ed0e46 0x1cf440c856908ae)))) (q (q (q (w 0x21d43d18a2b0302 0x1d5443c866f10d6 0x60632686990c9a 0x19340c087ab0d31) (w 0x52c589894a8303 0x1cf6598875e8e47 0x186c30b81810ae6 0xca457b41818c9a)) (q (w 0xb1c4e182d306c2 0x1fec35880ef10ca 0x52406d88670582 0x6343918645027e) (w 0x1b8c4d48a2b0316 0x206434c87ad0f46 0x2b2c22b84630ad2 0x1cb437d876b03fe))) (q (q (w 0x1094219839d0e4e 0x21ac43a856d0842 0x19bc25c8617106a 0x19340c0861b10f2) (w 0x12e4308887d13be 0x1f6c50e84c9099a 0x8b20c0c87f099e 0x2c545bb42c7820a)) (q (w 0x21e433785691032 0x75c15a45698c36 0x2064123826f03aa 0x2dbc31e86390bda) (w 0x198c0d184170826 0x137c4aa84d50462 0x13f42b388770ad2 0x1d744d48b7108ae)))))) (q (q (q (q (q (w 0x17dc30d88790cde 0x185c43d861110fa 0x6f456e44d59102 0x2dd444044df8392) (w 0x137c30d88790cde 0x135644084d50fb6 0x68c31c85cd0461 0x159c2b785710862)) (q (w 0x13f444084d50bee 0x186c43c861110fa 0x1ee4437861710f6 0x1ba45ab42318302) (w 0x19ec33f845d0472 0x1ea44d4895109fe 0x10d421986990f46 0x8e6326861b0842))) (q (q (w 0x8e426ac73d0add 0x21ac43a82310c9a 0x6060c0861110fe 0x198c35183a116c5) (w 0x185c43c887b0bee 0x147444087fb0c36 0x21f40c085170a36 0x18e20c0c5670c22)) (q (w 0x18ea118c3db07ae 0x21a211cc63d07be 0xeec2e145698712 0x1bee11483048adb) (w 0x18e431d855308a5 0x171c33183a1074a 0x1a8c32582eb0cf6 0xacc5b4455390fe)))) (q (q (q (w 0x70c0e088690f76 0x1c8e26f87db0346 0x20642b081550331 0x36c0d180790306) (w 0x10e42b58b168307 0x2c2c39141998862 0x14cc0cc85750386 0x21ac43a87250eb2)) (q (w 0x9dc31d41999102 0xf5457b85c70a67 0x4b409780330492 0x1f6c1d784a301b6) (w 0x10d42ba81a309be 0x15840aa850e8067 0x1fec2ba8b151032 0xcc0cc852b080a))) (q (q (w 0x1e6c38f89cf1332 0x12243ce87910f32 0x154c175848f092e 0x22042fb86a30cc6) (w 0x287443785170ace 0x2dac33f403390e2 0x158456c41998cf6 0x219c1618b6087ab)) (q (w 0x137e1ea850f02be 0x1e4c391c9e10d2d 0x21d437487710332 0x1934294862310d6) (w 0x1c8c3af473d8be2 0x55456c47598be2 0x1d642ba83d50a1e 0x127c22b85fb143a))))) (q (q (q (q (w 0x1d1a3acca1d10de 0x10d41d787590e46 0x21bc28b85f10e7a 0x1fec43f864d143a) (w 0x21ec43880330a5a 0x1c8e0c0861b0c2e 0x19ec43489bd0f39 0x1eec2e382930566)) (q (w 0x10e42b586390c7a 0x10ba2b5c64d0862 0x1a5a0c1c4a30306 0x115c26f82630bea) (w 0x266432286430aea 0x1e4c3cd8a2b13c2 0x1dac0cc81ff0f22 0x1c9439387710eee))) (q (q (w 0x188c43588750dd2 0x1fec326861710f2 0xaa41b38af689bf 0xa4c1c38869155e) (w 0x254433d85c70c76 0x15d43b387610e3e 0x17d643f864d143a 0x14342f6827107a9)) (q (w 0x114c06b80a287ab 0x46431c863b0fb6 0x19ec33f85c70612 0x60c1d5873912a2) (w 0x68c1ea83eb07ea 0x128c22b80db0bea 0x137c1e183af093e 0x145c2b388770ad6)))) (q (q (q (w 0x19342948a1d10de 0xcc29687fb10fe 0x186c30b887b10e2 0x662051c7230302) (w 0x292208cc6e90ee2 0x9bc12f835916a2 0xfe432185950bd6 0x554287851108ae)) (q (w 0x15d458488190ac2 0x171c31c863b0862 0x1d843c8867b0cfe 0x1d1c4e489cf0f06) (w 0x19343fd87230146 0x145c43f80330a5a 0x21ec30d8879143a 0xce0c088710c2e))) (q (q (w 0x11d42928b5d1101 0x145c30b887b0066 0x304232403393b2 0x17a2051c6450c86) (w 0x1a9a0c1c5f907ea 0x11d633783af8abe 0x137e438861b10f2 0x2964331848f00cd)) (q (w 0x137a033c55f0bee 0x2a019c0330302 0xacc1c8456b86ce 0x462374c1e70beb) (w 0x1d1a08cc64d0d6e 0x46422d849f1662 0x186c21184350866 0x46632684d50c9a))))))))) (q (q (q (q (q (q (q (q (w 0x18f43dd85cf0929 0x15bc2188439130e 0x198c330879b1332 0x22042fb8a590aa6) (w 0x185c43c887b0232 0x21fc43588750c36 0x1844437887d0ace 0xda45b944d58066)) (q (w 0xa4c13b8a9310d2 0x261c22787bb0382 0x15142e682390ff6 0x21ec44085f70a7a) (w 0x186c30b811910f2 0x21fc435887510ee 0x21f4437818110e2 0x137c26a80330c22))) (q (q (w 0x264c2b841198302 0xb0c52744d58d32 0x145409b816b10ce 0x283c08283f910ca) (w 0x12e458384b115d2 0x193426787db0abe 0x1a644cb80a289bf 0x212c3b5873f03fe)) (q (w 0x6d43dd45538e4e 0xfa42b98819089e 0x1e24021899901fe 0x170c3218105045a) (w 0x17342ca8973096a 0x10cc1d58b350776 0x115c233855307fe 0x21d443b85dd09be)))) (q (q (q (w 0x130426684b910d6 0x1f6c438855f0992 0x19bc2d7864d099e 0x28740198b531402) (w 0xce43f81190302 0x12d42e1823b058d 0xeec2e6823912e6 0x19bc033853d0a82)) (q (w 0x19e2fb855f10ee 0x143c1a7827104bd 0x8c442b84ae858f 0x157c43b82c70a7a) (w 0x119c28386628463 0x17ac1fa83f90462 0x17dc0338a3d0bd2 0x1f6c50e84b91402))) (q (q (w 0x21c443f8119099e 0x276401988810302 0x19e01f824e8067 0x170208cc0c70261) (w 0x15c20c0c5c507b6 0x10c431c423195e2 0x19bc1de84b4858f 0x137e16e82ce87d3)) (q (w 0x268c0c4450786a6 0xf741f189868aa7 0x1444067846e8cc3 0x14dc1fa8b010d6f) (w 0x1f6a391c559074a 0x162c25c84eb030e 0xe842ac88771502 0x7cc5af87ba830f))))) (q (q (q (q (w 0x13ac3ed8b4710d2 0x2a044c4858b0972 0x1564437887f10ee 0x1ce61d0803310e6) (w 0x11143a784b90a3d 0x21fc435887510ee 0xcc439814510e2 0x74c5ad88188a3f)) (q (w 0x1cfe540858e8e7b 0x115c23780cf0e71 0x1d662df88788e73 0x51443787230a3d) (w 0x147e500803310e6 0x21cc43f8739030d 0xe841cf886f0066 0x1f6c1898b60830f))) (q (q (w 0x1ce625c84eb0cfe 0x19fc43484c715f5 0x68c5a88afd070a 0x1c7c4a887390b22) (w 0x17c434a87ad0f52 0x2d4c22585cd0c72 0x21cc43781870a2e 0xb7c43f864d0066)) (q (w 0x61e440851f0742 0x13ac43487750fb5 0x1cfc2c58adf0972 0x112c1d0887f10ee) (w 0x1ce622f803310e6 0x1e7c4328b5116a5 0x164425c84eb0fb6 0x117c39c85570e7a)))) (q (q (q (w 0x1934437818710e2 0x21cc225839f10fe 0x147c1d082df0066 0x16043a741879102) (w 0x1d6216fc559166e 0x1e0c321861b0b2a 0x1f6c07284a10e8e 0x12e427583d907c6)) (q (w 0x21fc39e8b248a3f 0x21bc22f803310e6 0x2ec07883948e73 0x109c24f84a5097a) (w 0x26a451584ff0c8e 0x17c434a87a3139e 0x186c43c85cd0c72 0x147c39c85930a2e))) (q (q (w 0x117c16f83c30896 0x15742ac881910e2 0x21d432681870d4a 0x21bc440887f106a) (w 0x61e4ec803310e6 0x156c39f84d10b19 0x112c2228144897b 0xf5c54644d18b16)) (q (w 0xeec54643d78742 0x1fe228fc3a10cde 0x61a2c5c39f0b9a 0x61e01988731696) (w 0x51420c83a50cc5 0x268239cca8b0b1e 0x185c43d89d90cc2 0x26d40c3803310e6)))))) (q (q (q (q (q (w 0x21cc0c388770e72 0x180433147398066 0x27641d281870e7b 0x1d3e0198873028a) (w 0x28023acc4d113b1 0x21cc0c384d10cc2 0x13463a789d90066 0x261c58785cd1479)) (q (w 0x21ec4ec874f8bee 0x152c29c85870c2e 0x21dc39c84d1136a 0x13460198873030e) (w 0xe7c225874f1401 0x13442ac818705be 0xce4ec803310e6 0x21e443d85cd130d))) (q (q (w 0x3620c3c61b0c2e 0x30e09981350186 0x61e308818710f9 0x20642b0885f0d4d) (w 0x158435342df8066 0x150c29f83aa89a3 0xc243258ab48e73 0x1c7c4f083850d32)) (q (w 0x10c42b987670ebe 0x1bc412b4775965a 0x4341f446e78dce 0x1dd62e587748de3) (w 0x261a16fc2df10e1 0x10c421b887d0baa 0x15cc4c9869a8eef 0x16fc018822c8f23)))) (q (q (q (w 0xb6c16840318b82 0xb6e1158307060a 0xe223c9c4b90d19 0x125422947998612) (w 0x125631d86390486 0xeaa3d4c5d50755 0xca42bc4dd09a6 0xeb42ce487f8f42)) (q (w 0x8f409b87db0b86 0x178c57b85130676 0x122457a84950bf6 0x1a3c32f83a1074a) (w 0x21dc2e58a5d14ea 0x25ce437866910e6 0x21941ab82c310cd 0x2762433c32714a6))) (q (q (w 0x157c01982df12e6 0x2bd24b9c87110fe 0x1e621ecc5bf07b2 0x1d9c34588690e3e) (w 0x114c2ba848f0566 0x2c2421883dd12d6 0x178c31d86390526 0x21cc019887707ea)) (q (w 0x139c1d547998972 0x3943ed899389de 0x18e458485f913fe 0x10c421184251562) (w 0x12e4437817f10ee 0x39456a49978b96 0x144c3ed81370362 0x268e25c848509ce))))) (q (q (q (q (w 0x2ad418082e10cc9 0x3cc3ed8865065a 0x277e33480db01ca 0x2b5441b85fb07a9) (w 0x1a2a1eac513026e 0x2574325886910ce 0x1e0c3b086430c92 0x115c25087471392)) (q (w 0x19a44d189df07aa 0x172c25c855f10de 0xf642ca8799132e 0xcc33488730b96) (w 0x21fc4b989d90abe 0x2bba1eac2df10e2 0x2d4a3a3c457159a 0x1dd443443d587aa))) (q (q (w 0x18fc3dd8b090566 0x145c44084310872 0x29d23ccc0330b96 0x172c3348a5d0926) (w 0xc2452985688927 0x192c50c868b0526 0x106c2fd86950756 0x123428b88770be2)) (q (w 0x123420b89448ad3 0x18fc5848568906f 0x1c7c4f088370c72 0x12e42b787670ebe) (w 0x19a42e587990926 0xcc28b888110ee 0xe842ea8a748ad3 0x15a62b48b528f33)))) (q (q (q (w 0x29d2433c5f90c71 0x15a44ec49458ba2 0xf5616f83d510e6 0x1a3c13b824315ed) (w 0x29642e5863b0cba 0x14322b4c6690bee 0x15a44ec46b78d6e 0x26f443449738066)) (q (w 0x2bdc2ba8aaf0ece 0x2c5414982770862 0x172c31d86390cba 0x265e25c85f714b2) (w 0x25ce019897313b2 0x2d4a4d1c3390d1d 0xf5416f887312e6 0x2bdc154886892e7))) (q (q (w 0x8e414982430712 0x1a744ec89df8612 0x19a4344868f0cba 0xcc43b853d0ba2) (w 0x21dc41b818693ff 0x283c4ff8b52941f 0x6ac2b987670e3e 0x14f42a287770ff6)) (q (w 0x21dc1ea89730a2e 0xb7c43988710066 0x39455942df9402 0xf7c53a43d58362) (w 0x15643ac47778742 0x25124b9c87105be 0x14dc0a28b530cd2 0xb7c43889730a6a))))))) (q (q (q (q (q (q (w 0x1d624a2c8770066 0xb7c2ac89450a72 0x1c8c500475990e2 0xb7c3ac8a7309b2) (w 0xb7e019887710e2 0x125419d85fb15ed 0x1e6453a868f0cbe 0x21f433485cb14ba)) (q (w 0x21dc30d861110f2 0x19a42e58a7489b3 0x136443c887d074a 0x136643b861b0c22) (w 0x1ee426187db0066 0x21cc16f88810a36 0x251633586a68eb3 0x197c1d28b390929))) (q (q (w 0x297453a868f0c96 0x25ce44088770b96 0xcc3ac894510dd 0x90c2188ab0928b) (w 0x17ec4cc8af70ae6 0x25cc1d284950f56 0x6c453a868f0cbe 0x1f6c2e58a5d0f32)) (q (w 0x184426c887910fa 0x1a9443988770c36 0x12242de84b289b3 0x414347868d060a) (w 0x136440c4879865a 0x25143ac886f0ac6 0xb7c440851b0066 0x266c4ef44d990e6)))) (q (q (q (w 0x1eec43481cb0ae6 0x125457b844f0552 0x19741218431082e 0x18ec31c85170d1e) (w 0x17dc2b485cb14ba 0x2764019866910e6 0xcac347449589b2 0x1a3a26cc6690ba6)) (q (w 0x175c31d85698486 0x12545a947598bee 0x29d42e58b52892b 0x21dc3cc8145074a) (w 0x5124a2c033092a 0x27620a2c3a1074a 0x217e019885f128a 0x251630d861113f5))) (q (q (w 0x2a044c349738066 0x217c4b989d913bf 0x125643b8495028a 0x280235cc4310d71) (w 0x13451d4495892a 0x10bc04e80350792 0x1fc5b3404d813e 0x13fc22e8463009a)) (q (w 0x20d44358875015a 0x71c43b885707fe 0x1ee443784e10fb6 0x1cdc3b386c50066) (w 0x146c2b7875d1352 0x13624a84b905be 0x17a2056c45d1665 0xe521e4c87712d6))))) (q (q (q (q (w 0x190c3248653017a 0x16541e44395815a 0xe40568501072a 0x134215809f006a) (w 0x71c36289a91456 0x15bc3dd87670eba 0x18ec21884490526 0x185c43d85f90c72)) (q (w 0x172c334883510ea 0x21dc42b861110fa 0x21bc27087db09a6 0xb7c28d84b90f72) (w 0x265a01ac4950066 0x184443e8987106e 0x25cc24a803310ee 0x21f2026c0351102))) (q (q (w 0x27e2188437130e 0x21a2056c02f1521 0x14841b783ab12ca 0x12e443b86610bee) (w 0x1ee44ec851d0ff6 0x27c40c856310de 0x125425c82df009a 0x21fc4b980351102)) (q (w 0xf6425385be806b 0x25cc43f8035043e 0x21cc24a80330cd2 0x2a04433403596a6) (w 0x29cc0a289d9009b 0x1254019803510ee 0x15d2019ca0112e6 0x38c0c440359336)))) (q (q (q (w 0x5162fc83aa813f 0xfcc398839b0771 0x7c02c80b90d62 0x128424f84ff0a02) (w 0xa9437286f8803f 0x175c2e5822e8173 0xb7e155863c854b 0x130c57c43958bf6)) (q (w 0x62c09d88168737 0xeac2fe86628793 0x7e22f801e87b3 0xffe340862b0711) (w 0x2bda231c9590ae1 0xbc224ac36d06d2 0x3cc0c645bf8c82 0x18ae21889868bfb))) (q (q (w 0x17dc33085210755 0x19864a687668ca7 0x18f2362c2430c7d 0x1cc615486f984fe) (w 0x7a3fdc5cf155d 0x15c43ae89cf1352 0x1e5e3cb8500803f 0x11c241ac4c10ae9)) (q (w 0x8ec2e1485f890a 0x1cf61d2873c90cf 0x19a42e9833b0d1d 0x21de22f84a090eb) (w 0x2aaa24fc45f093d 0x117c4ab487b8c9a 0x41c0cd487d81ca 0x2206072818c90ff)))))) (q (q (q (q (q (w 0x21b21ecc9b507b1 0x197434640338066 0x1a8c41b8688929b 0x163c27489b492b3) (w 0x38c55449658b22 0xeac20d863892d7 0x265e074859a92e7 0x18e24ecc3370d1d)) (q (w 0x27ee30086a30d0e 0x1ad62b886b50ebd 0x1a2c4ffc48f0cc9 0x14b40e084d49403) (w 0x15c45128760941f 0x5042804a258a5a 0x293e336868e9493 0x29d601680cd0401))) (q (q (w 0x2194546c61f1111 0x2b2e28d8a929523 0x2c32566c6610ae9 0x14b45494ad98a5a) (w 0x2b7e308888895bb 0x342578c3191131 0xd4a068c6a90d8e 0xc645864af984ba)) (q (w 0x51c3584afb899e 0xc541c24afd8286 0xe1416c86989603 0xa5414b86ac960f) (w 0x291652283869613 0x2c2e2a685490755 0x82a57fc51d15fd 0x1452589c295052e)))) (q (q (q (w 0x186c4444b1582d2 0x2c4ea4895912a 0x21924eac893001a 0x1c4ea48658c3e) (w 0x146c3dc888893ab 0x2c9603f8888962f 0x2cb63de84391111 0x1ee256fcadf112d)) (q (w 0x193458e47b98a36 0x1d744e7849e963b 0x15be28d856e893f 0x29ca4fec0e513f9) (w 0x672598c4e3009a 0x2cce2ae815303a6 0x13fe2b889ab09fd 0x17bc2f5841507f5))) (q (q (w 0x13d41d084f89357 0x13e644989d489eb 0xab4449c3350721 0x2cd60ed839093ab) (w 0x2cde1ab835509f1 0x15c259cc2770c79 0x4fc0c54b478eba 0x2d4e0e087f69697)) (q (w 0xdf25abc41108a5 0x27041c44b5b85ba 0x2d7e42f84b49383 0x27025b0c0cb0409) (w 0x42442749c1861e 0xb0c1774b63821a 0x2d9e0df838696cb 0x12da5b4c1090335))))) (q (q (q (q (w 0xb0c3234b5f96be 0x2db650a892896d7 0xf6e1f183db0969 0x2dbe38a89b905dd) (w 0x1b600086c100d9 0x682360c299070d 0x11ba5b8c163019a 0x44a237c511090e)) (q (w 0x1452089c0030012 0x172c2e0446f88de 0x854109837a96e7 0xc0417f810b045e) (w 0x2dde2188ab896eb 0x18fa0a2ca190289 0x10542f7485b90b6 0x22c3da44158bd6))) (q (q (w 0x1f43e140818102 0x1282040c0811042 0x6d43e04b7981e6 0x14425bdc8bd103e) (w 0x2df62ac83f50a6e 0x200a5bfc1530335 0x2e0644f8821027a 0x17aa5c1c52d0ae1)) (q (w 0x3cc5544b858bf6 0x22dc045881e970f 0x2c003883e9713 0x58c376483f9152) (w 0x2e2e4cc87888ddb 0xaf241fc00d107d 0x2c38942bd8a12 0x20a40068829000e)))) (q (q (q (w 0x1c4e51e85ea8a13 0x1c005800d1085 0x10643044b8d9182 0x6825c7c63b0c7e) (w 0x19fa5c8c0f502c2 0x6041df4b9388c6 0x26ee22f89ba8303 0x17aa5cac1d51691)) (q (w 0x110c47345ff8bfe 0x147440a44438872 0x27cc4fc4b978a36 0xf041d084709733) (w 0x1f521e0c85f096a 0x1f9a5cdc813099e 0x18fa5cec90b099e 0x17dc31d4b9f9502))) (q (q (w 0x2e8e0a78b689743 0x2da62b1816116d1 0x15de21c852d0aed 0x2e9625c84390ae9) (w 0x24325afc02b16bd 0x2e9e5cb88070a5a 0x2bd23a4c74910ed 0x2ea62d383a30b52)) (q (w 0x2eae1cf83a10aad 0x2a2a50fcba7143d 0x133c35a4a8b9756 0x2eb619b83909757) (w 0xeaa5b7cb6f0705 0x1762223c447089a 0x2ebe345868d07c6 0x123c1d085d90d1d)))))))) (q (q (q (q (q (q (q (w 0x14422eccbaf0cca 0x12ca5d7c3f902ba 0xe94229447188e2 0x2ece121863a9763) (w 0x14225dac4370ae5 0x162a5dbc2ab0562 0x14222c5c3a11502 0x18e431f86030476)) (q (w 0x2eee1758a589773 0x20625dec5cb0c75 0x20825dfc8210c3e 0x15645534bc18c3e) (w 0x2f0e30a882a954f 0x19842b84bc58cd2 0xcc43eb881f0392 0x1a2c25c89930612))) (q (q (w 0x19744148bc50d12 0xb8c34846618a2e 0x1a3c34e8bb2978b 0x1b125d9c5d71532) (w 0x2f1e41488370bae 0x2f1c345869d0c71 0x175c4148bb3106e 0x2ece30a882c8d3b)) (q (w 0x1a745e3c6691405 0x266416385748d3b 0xa4c31d42c78e3a 0x1fdc0e182c7070e) (w 0x17dc50242c786ca 0xb1e2eb84b9058e 0xb1e163835b103d 0x209c539844513f5)))) (q (q (q (w 0xb1e34e8829058e 0x8f410f85c11405 0xb1c4fdc7590d1e 0xd7c28485d7178e) (w 0x2f1e2e08bc2858f 0x97a4fdc5d713f5 0x1a62f585e900d2 0x19a44158bb30bee)) (q (w 0xb1c41489fb0cce 0x27ee32e8bc484bf 0xd1a5d9ca591765 0x50452487570d76) (w 0x154441287f708be 0x2ecc41485170a7a 0x19ac40d88230586 0x1754171868d0cda))) (q (q (w 0x197452e882b13f6 0xb1c40e825f0a12 0x20a44da8bb284bf 0x20ac3438bb2858f) (w 0x28fc57f49fb8b96 0xeac3008369103e 0x20dc24688250fee 0x209c4fd853d0aa2)) (q (w 0x1a1c284882b058e 0x20a42eb85d50b96 0x1982163c25f0972 0x29cc413863f0526) (w 0x20dc4c3882d0c02 0x20a441b86391052 0x154434e85088aa3 0x27022a8c2c704be))))) (q (q (q (q (w 0x206440f81cb0446 0x2edc15780e90f6a 0x20ac31f881b0526 0x1b143458ab50cda) (w 0x29cc41187d7104e 0x1a8c30088571326 0x2ee45e342239052 0x20b41118683043e)) (q (w 0x26dc2ba4223930e 0x148454088270396 0x207c21884b91052 0x2edc15786350f6a) (w 0x2f0a111c2230526 0x2e845024521956a 0xb1c12f85090446 0xb8c29042238aa2))) (q (q (w 0x88c32e8a59105a 0x140a111c2c70aa2 0x113c1d5425f87de 0x1486263879e858f) (w 0xdde1bb821906f1 0x1f7a1bcca1d10e5 0x29222a8c8b1098e 0xc9c52745d588be)) (q (w 0x130426387e88cc3 0x1fcc26189188d07 0x133c3f246878d06 0xe9422a469d91de) (w 0x1a7447d479f8742 0x130c46c48198d0e 0x32c16848298fc6 0x1422168c30505fe)))) (q (q (q (w 0x26824dbc36b06ce 0x2024e0c39f156e 0x123c0a249fb88a2 0x5163478b8f0d16) (w 0x27a50ec5d7171d 0x1a3c40c409f834a 0x13cc3444a3f8972 0xe8c2d683a90b52)) (q (w 0x1ed40e588269767 0xaa427c497792ee 0x197c1d54bb9855e 0x262629d89889787) (w 0x4d25e3ca710b21 0x70c4d84bc981aa 0x264c1998bc89797 0x2f3e1d284f2979b))) (q (q (w 0x296a333c5a70ccd 0x169c18d4a5b8b4e 0xaf606782bc8637 0x25e24a2c61f1289) (w 0x25dc5bd49798ac6 0x2dee0f689d492ef 0x61a341c6830d39 0x158439a41878c3e)) (q (w 0x1cd6006877a8d3b 0x2caa3bdc56116e1 0x3ec5ca4b2b8cda 0x1bb62b086ec96e3) (w 0xf5a032c5a700c9 0xe8c3cc43d787ba 0xf5626183d48f33 0x287256ec1c315b9)))))) (q (q (q (q (q (w 0x8745e64a1d8426 0x21e62698878972b 0x2522bbc1b90aed 0x21e2049c0930006) (w 0xe7c3a740958ce6 0x21e60e48afa8e9f 0x2d1241fc8a9107d 0x10642294afb804e)) (q (w 0x5be001816e968b 0x2f3647584390fa5 0x2f463d984391005 0xb2a304c39f0c11) (w 0x2f3c2294bd3820e 0xe9c2d58b0e979f 0x18ea5ebc5a717ab 0x176a5ecc5a90b56))) (q (q (w 0x53c43f45db8c12 0x18262ae8a62829f 0x66a43fcbd30019 0x8a41684a6381fa) (w 0x2f6e11d82d097a7 0x23725eec2eb0d15 0xc0221dc7c90876 0xb86336868b05c2)) (q (w 0x2f7e2f584150c15 0x1c005800d0e65 0x6042e24be19252 0xfbe1f785048303) (w 0x1da231c4630d01 0x280433045c5883a 0x270e08289c28cc3 0xeba5f1c45f0c85)))) (q (q (q (w 0x153453843af8ce6 0x24a4326892c97cb 0x1ccc32689b29253 0x24a4003800b001a) (w 0x2c00682069253 0x1cd25f3c5a7000e 0x341004be98592 0x2fb6072887697d7)) (q (w 0xd5c1aa82ad0a11 0x8a451e4bef8722 0x7045f787b497e3 0x2fbe0e1881f0346) (w 0xd4c5f9c36117d1 0x89c5f4830097eb 0x131c43b4bf7805a 0xb8c1b1850897f3))) (q (q (w 0xa4013830497f7 0xf7c1ee868e97fb 0x1996164866487bf 0x2fa22edc5db171d) (w 0x19c418083050452 0x30062eb866097ff 0x6f45f783350fad 0xd5428483590fee)) (q (w 0x173c5014bef86ae 0x17c421887909807 0xabc601863b0c7e 0xd542848bef13c6) (w 0x20cc413852d06ae 0x1e461ac87f706b6 0x2ad45f7c9ff0d1d 0x300e19b86690ba6))))) (q (q (q (q (w 0x301619a81f10721 0x8b2603c3371569 0x170c11e82f9005a 0x19ac25484ab0d1e) (w 0xcac5f3402d8b96 0x1e941c342f98642 0x2c00687d88957 0x1e963f580070fd6)) (q (w 0x3400580070eb5 0x1c10147d99242 0x157c46d4921801a 0x2c00388469813) (w 0x114a605c8e1001a 0x303631d863f0c02 0x303e345869f0c75 0x304630e8619125d))) (q (q (w 0x4f44034c138066 0x305e0c58975182b 0xc260cc6190fb1 0x295c60c4c1b8b96) (w 0x2c0038af70406 0x2bda60ccbe7001a 0x306260ec7d90c32 0xda41b6867716da)) (q (w 0x295c30a87d89833 0xdb45f382030e52 0x187424a4c1f86d2 0x19a40038495923e) (w 0x30861b683691832 0x18e4159858508a5 0x16ac5ec89c70d22 0xe8c2d683a70b52)))) (q (q (q (w 0x30643348c1f0016 0x1616610836d06d2 0x19a42c284950019 0x12561b4836d1832) (w 0x30322c2c69f155d 0xabc2c286911432 0x1612606c4950bae 0x16722c2c4950bae)) (q (w 0x24bc47b88e5076a 0x16143458c070cd6 0x22b440787ef027a 0x2e841b7835b122a) (w 0x30340ed822303da 0x125415785d7175a 0x185c47143b586da 0x52c60a459d8c2a))) (q (q (w 0x175c603859c91ef 0xed62c283b5092a 0x18fc34f85890d21 0x175c5d683b50c76) (w 0x294a1dac495055e 0x17dc30187d90c32 0x12561da83370662 0x1a1424a838b0c75)) (q (w 0x1874394438b876a 0x161630e891e892b 0xcdc1988495000e 0x16140054495876a) (w 0xed41988337092a 0x12542c2800c892b 0x306c1da8331066e 0xcdc5f3838b064e))))))) (q (q (q (q (q (q (w 0xcc457b83b50662 0x1f921c5c3b5066e 0xe2a1dac0f301c6 0x1874482438b86da) (w 0x161630e8932892b 0x2c006800710a1 0x1cbc0e0800e8b13 0x1676005800d000e)) (q (w 0x1a160e081bd0f61 0x1a464568617113d 0x1f960a0814b0fed 0x1ffa428c61711b5) (w 0x394450492f827e 0x222a529c7df103a 0x2bde1da87dd01ca 0x301e0d681b10f91))) (q (q (w 0x1622606c00b001d 0x1c39445899222 0x305648f800b001a 0x187c60cc61911c9) (w 0x308630c8938983f 0xbca611cc1f0065 0x4f404f4c2581e6 0x17fe12d85fe984f)) (q (w 0xe12614c0270335 0xc12615c30f035e 0x10743054c2d97ee 0x8cc16c820a883b) (w 0x174c4ec42338b4a 0x30be30f88dc85b3 0x1f4505487390e6 0x117c5b54c318532)))) (q (q (q (w 0x15c4325879296d7 0x16a43444c338d32 0x26941c14c358b5a 0x30de12182b6934b) (w 0x302a3d7c5230f5d 0x62a61cc3330676 0x67261dc14b00fa 0x1c9a61ec55d03be)) (q (w 0x254c1c14c3f8a4a 0x149439649538d02 0x133456b4c418a52 0x30fe2948c3e95af) (w 0x310e11581010609 0x1912112c01d0449 0x14b44024b8b9716 0x311e045818a988b))) (q (q (w 0x2a12624c4410ef1 0x51c354415182a2 0x2ad62e58ab4950b 0x2012625c4ed0d19) (w 0x114431e4c4d827a 0x11962328648989f 0x31462fc83f50bd9 0x111a629c5170b25)) (q (w 0x2adc2c8858d0a92 0x1bd412b45499436 0xd244d7818e8deb 0x315e07786a898ab) (w 0x2cc00b83cb1475 0x1a64204804b0906 0x62c0c485710ae6 0x26643d1817502e6))))) (q (q (q (q (w 0x1c3c38386d70dc2 0x5e09e852d068e 0x18fa059c5cf1741 0x2aea1f0c3e707c2) (w 0x8e429e44098ea2 0x2aee28e8a488daf 0x1a3a23cc4790cb1 0xcec30085d71326)) (q (w 0x31662ac850e8cb3 0x316e39f84e30b19 0x2f2a62ec64b14b1 0x13942234c5f8a3a) (w 0x27ba630c58d0b1e 0x27ba631c7670d76 0x31961c387150e0e 0x224a570cae10c79))) (q (q (w 0x187c46c489383ae 0x17c42188b1e98cf 0x21be633886e98d3 0x31ae2fc8449163d) (w 0x18f450c841b0755 0x27b64f682ee98db 0x2a12637c2c3002d 0x3ac62b4a858286)) (q (w 0x31c64b08a4298af 0x29ca639ca731341 0x15362c785910a9a 0x27b65b7828513d9) (w 0xa1c14589810705 0x191423c86489303 0x1acc375878d03fe 0x194432244798d5a)))) (q (q (q (w 0x19463b5820b03fe 0x1e3604380830d5d 0x11445b7c5f70c79 0x774228858e98eb) (w 0x31e657b882298ef 0x1632636c48d18d9 0x9ec2f64c7b936a 0x18143d44c7d84de)) (q (w 0xb1a302c63d0c7e 0x112630282c78892 0x181615882ab1075 0x29822cbc5970c91) (w 0x113c31f47a9889e 0xb8c17f444f8b9a 0x22c4ba4c7f85ba 0x320e539858c9903))) (q (q (w 0xdd2630c1ef18c1 0x51431d4c8581aa 0x13c136806c828b 0x1a6c06e80e1081e) (w 0x278456081750692 0x1d7c37186d90d76 0x2bb2027c13d0ece 0x1b633683270b96)) (q (w 0x23aa06ec64d1029 0x187c14c880315ba 0xe12070c0331412 0x185c462426d8622) (w 0xc443fe440f916e 0x23a430f83788db3 0x321e24d80e10982 0x23a2644c61f11d5)))))) (q (q (q (q (w 0x146c4854c8b8c3e 0x940984c8d9282 0x323e21c88e8804b 0x17f436d875d0aea) (w 0x7a648c8991062 0x324e28d86190c3a 0x208252ac29914a9 0x26642fe85750872)) (q (w 0x325638a871d0db6 0x22dc2fe84391579 0x20464a8a55103e 0x1f46484abd951a) (w 0x263a55ecabd1062 0x324614c807d01e6 0x13044ee88c91062 0x68c24d8033157a))) (q (q (w 0x191a55ecc87039a 0x1fc4744c9788be 0x2c7658e863e9933 0x110a3adc6150eb5) (w 0x1e742ba8431163a 0xcc14c89bd0ece 0x326e30f8032963b 0x282264ec0810065)) (q (w 0xa644de4b1d963a 0x15d43b38033193f 0x2c7446488e90872 0x1d9c5e68574963b) (w 0xcc14c8ca1937a 0x304258ecb1d1196 0x8ac137827b0e26 0x4045478305056a)))) (q (w 0xe1a389c0330d4a 0x252440b4ca38e2a 0x3104389884f0092 0x285c48088d1109a) (w 0x1c4e28d82930d4a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(11,20771215915279992755492794126762762269),(15,144296673199045706213600313230392679481376),(18,65288783413194361027068039),(22,9187564043226113040535),(24,9076843046387410452648),(25,46),(26,1445708812606111776),(27,693282995252667918627511648273),(35,515043509127709532471063355532),(38,72846451646456524242059469),(39,480499473145944359174848778923432426545168),(50,129757607059595),(51,70124486732194071539032209),(52,1062978719843827884),(54,75264524651099022461124776),(64,86871082655759),(73,10604380303),(74,9187518998433074962585),(79,10551785325185745502233),(81,111838108835818465202454612),(86,119311374540951),(89,9335137998015349260457),(92,2271877479334687806636249575604240),(97,534854176828936409132123234440),(98,121508115734677),(99,116560246309013),(104,1703885830509216127492984450138118),(110,1134992876125462556),(112,9298023790046486396945),(137,963870386017198219),(140,534854176828931903333271257224),(162,5111783788617615348115299561242796),(167,8191178615430451536019),(168,8191075032089131884683),(183,981886983818403975),(188,15436611648),(192,9076838540038198575238),(193,1085496717980950733),(195,139102181204047),(204,931039717331005828323848421448),(255,194620672491619),(256,91819019944070),(257,94018043199622),(258,98416089710726),(259,124804368777350),(261,14905419600110310195234),(262,92918531571846),(263,95117554827398),(264,99515601338502),(271,1917155),(273,9335174030106943537182),(274,10847144907794660253719),(278,100066833784966),(279,126455112851590),(280,29319845722928921511723030),(281,14905496164052754554914),(284,132506990485680),(299,10994736874783114616842),(303,12765628834750780792858),(304,128654404575370),(310,1441218405574565920),(334,131951059542065),(338,1121528814004134022),(348,8855306451275012636816),(349,131954281685136),(350,14832787611),(355,1085492868750647441),(357,9076626847213997441171),(359,100067639189650),(360,9076635854963142459558),(364,9187586561223779950761),(365,74357461139831894129655943),(367,1085497266528428177),(368,9187523484988258820246),(380,1121521114201645228),(385,1139547061006074073),(397,16577749207),(443,138551351525532),(444,1117015867252219950),(453,139104932995265),(458,1085496716772614289),(460,3579064710499651502097),(461,12618009843415447429145),(462,14794739153262386675778),(471,14698602679),(474,963853886832238615),(476,12027736546106405347334),(480,4990042282019808936635462403113094),(484,8296213655892576140887563882962958),(490,3579060207452397232153),(491,9076798003243573190857),(492,76473708734157127096631496),(493,9076847545038497456278),(495,1121531561172869304),(496,132504641470601),(498,65591900464948588764602508),(500,8523395679932774531207),(503,12765628834200420999194),(505,262466865186225991416331452422),(511,931027628072796158036596424736),(516,86744375574962615928217629),(519,15705047104),(522,129207784546474),(526,1135039063398908045),(541,1008885488952279121),(545,131947905556497),(547,1026944424327389329),(548,75264524628591469214933137),(551,1085494517279621265),(561,36573843403009611417452576),(562,916177786918906049288787607570),(564,9076798001594171072659),(567,8191340774706736480402),(568,609132393755537922864322887826),(570,15503941847),(572,503638508511075218679651362702857299361826),(585,76171514199764864455123160),(586,126458467663919),(590,9335137998015014060236),(591,1589820702147141702),(597,4612231004564197081120),(606,8892357587952868188320),(616,16510574751),(618,4612208489316651565088),(620,1121523315305275561),(623,12215279762),(634,1117015867454570648),(636,819754099772031030),(639,29319845736440270149992480),(643,842273197286178962),(644,810742502202261534),(655,8523395681032353800393),(656,4464634531228745654297),(664,2028478672963555933725056765018140),(665,132506990739629),(670,1139536064883155144),(676,68917073752754121000296593),(678,75264044999740253589995677),(680,9150422813659485626426),(681,29319845686869884500394006),(692,9187586561773535633577),(693,8412584586908913606795),(694,9076843046386672410790),(695,12987070831177367224400),(699,2535600817008393658009086796701713),(706,136354877866031),(708,1008905284121591904),(709,76171219020334487710736585),(715,1666390692912054322),(716,869296443176206390),(717,227808473500905415388657041430),(718,564555065922452715531917860897),(735,11437508292489815449622),(738,1067447680156934282),(740,13282160193960348811304),(746,12765561280206345822237),(748,5111783788617578445619952887431335),(749,5111781311226231937892171847663784),(761,75264709154589450182508744),(762,1085473625417711761),(766,10551929453568162258958),(767,1139539913509134509),(770,8892294512816187121750),(771,1080994218401956012),(772,1013416029702013078),(773,1135039063399170220),(775,1966310),(784,14905473672996545216558),(789,1139543212648366161),(807,1693419986251063352),(808,67133518578305132504567109716080394274),(809,9335137998015148269772),(812,626472924587557011847808098457),(816,623997044508945694709155029172),(817,1139547061006074068),(818,9298262511619103187123),(819,16712130787),(833,1008923974476701785),(834,684626314707345437),(835,1117015863091470423),(840,15704997946),(846,986376289995956366),(852,14351864145614343323654),(853,1860017436120989718),(854,14315123789751604543522),(855,14942159955973048975366),(856,15089733908562725388294),(857,15089887040847405711394),(858,4612231007314788417568),(859,8191345281055948701898),(860,1932159145617358880),(861,3547451),(862,2398342472750273396758),(864,1441187618040840209),(865,3481873),(866,1085495067505270953),(870,3449113),(871,3514649),(872,3547417),(874,3416349),(875,76473450484243694521901232),(876,6715317470896962609180),(877,3383583),(880,3514655),(881,3547423),(882,14499591230488700059682),(883,2150183021712667094620374800023562),(884,1085473625417687185),(885,3187043),(886,986376289995923603),(888,8523395679932774604935),(890,15089914059146635075594),(891,3383599),(892,132505111232685),(893,9076838516946374041750),(894,1116976274834137143),(896,3449143),(898,3547447),(899,3383611),(900,3416379),(904,13872496542762679066649),(905,751598202987972799926013977959847305668364255066523658582794250215438),(911,3547457),(912,3187015),(913,1058469622188785869),(914,14647165200672710262850),(915,14942313105852063088706),(916,1035908187906162790),(917,1080944184179867760),(918,15052993570294320398402),(919,702641815480746012),(920,132505111371949),(921,1116972981198831736),(922,1026919683100868776),(923,3383631),(924,1026942225773822109),(925,3481935),(926,1139547061341618381),(927,72846193360510996046315680),(930,2810177),(931,5801318858520820594658659476439071),(932,29319845736440270485192726),(933,3514711),(935,9335137998014477107401),(936,2842911),(938,3514715),(940,76473745677192017913512105),(941,1053922586415644775),(945,1013397337668722827),(946,8892199940522547437706),(948,1414180314733232157),(954,616566985867709923647262564384),(955,76171514222281212519129289),(956,2271899778577775247328590166507564),(957,986404327542382734),(958,1085489020191482032),(959,7896026202252887867535),(960,227061164572770),(961,3416435),(962,3449203),(963,36573216146123571549315086),(966,122406174417886809864421391),(967,1053945129088532618),(968,1008912431953723422),(969,1121531563521540185),(970,3121529),(971,27808651527870649867649038),(972,9298280544712934490313),(975,131955691233424),(976,16711999710),(978,810742502202212376),(979,86441553801710807428620317),(980,1085497268072161425),(983,4612208486017445126173),(988,4612122917624928198735),(1004,1053941280395296874),(1010,711654509138894875),(1020,9298244509318241714380),(1021,1085497268072095913),(1035,8296213655892576140887563882840074),(1036,1117015867252736089),(1044,963853889651286094),(1050,12987052816778589241376),(1051,125359158403281),(1053,963869287847886934),(1055,837768498281513018),(1057,864771402066083904),(1059,80273610948686),(1061,14315123807345938333762),(1063,981864992377716826),(1064,14630608986),(1066,4612172457769041264672),(1067,1121521666105204940),(1069,8892375593003649540240),(1071,119861331779730),(1073,1135006073687965820),(1074,12214460470),(1075,9076843046385531363497),(1079,1753174),(1081,1835104),(1082,1121523315305160857),(1083,1540281106246066198),(1084,544988887400325145),(1085,4612231002365173891104),(1086,27506309415020548453507086),(1087,609135414889351201539526746259),(1088,10551929440923711381518),(1097,869291496448450713),(1098,15436529718),(1146,15436791894),(1147,981870484633411611),(1168,8412526040113959207050),(1172,9298276004824792498293),(1175,6862891406993494630427),(1176,2629919),(1179,1966314),(1185,1445673074652561430),(1186,16712015951),(1187,9150593972441799458873),(1188,157784281055264),(1189,10551947470165694996502),(1190,9335174032858675609781),(1191,1292568830941724704),(1192,3449209),(1193,4464580488581832179760),(1194,1026940026482163865),(1195,26599578134303431016497166),(1196,626472924587570522097203314897),(1197,36574286124865180886564896),(1198,12986944725439260139551),(1199,2892063),(1200,3088695),(1201,194067762069530),(1202,76473745596118427655340192),(1203,36574286084320138245832736),(1204,1107986123713880115),(1205,16926990841650492131713038),(1206,8855419025868775497821),(1207,86441553801713007995387935),(1208,1107986675685277719),(1209,72846340947973834312122568),(1210,10551947470165694996494),(1211,1008911880251637793),(1212,968374535870169230),(1213,11437526296992653131814),(1214,10551974489564368805902),(1215,2629947),(1216,2398342472749937975335),(1217,29318849468127507424559135),(1218,1013416029701980302),(1219,1139543212648366288),(1220,8412728727934975844506),(1221,9187586561773468582041),(1222,26296534905579584641818638),(1223,2398292919958622093326),(1224,10588976081698453446681),(1225,1121521666105114777),(1226,15503966423),(1227,227808473500905415388657041433),(1228,3514721),(1229,2892097),(1230,1445708812874547232),(1231,1085473625417785504),(1232,8892344075504450085024),(1233,9187586561773535764633),(1234,4612172457769041330224),(1235,37783396384886302861164573),(1236,3383643),(1237,1058470171877130378),(1238,2842939),(1239,2580767),(1240,3579082725450198679584),(1241,1134987379708313724),(1242,1139536065151606984),(1243,869287097663725598),(1244,3383607),(1245,4612208486017780899869),(1246,238048629882912),(1247,2629943),(1248,72846193360510994770821273),(1249,968375087236792473),(1250,2810167),(1251,16980418780),(1252,3449175),(1253,2810143),(1254,26599578080272879938953242),(1255,3383639),(1256,3088727),(1257,1292563883072307222),(1258,869287647553724561),(1259,9150548936445525671993),(1260,9187586561773535764649),(1261,1396148323769171990),(1262,9150593984536427307062),(1263,76473450479742294387597524),(1264,3416445),(1265,16107421726),(1266,16107700288),(1267,8191196629828960985235),(1268,16510623959),(1269,842260551895662682),(1270,19647221536770240874405926),(1271,172627285434394),(1272,9335137994166656278737),(1273,3416411),(1274,2842967),(1275,9298280537558256320614),(1276,1558296054712688666),(1277,8892344068353730928655),(1278,26599578080260235488075790),(1279,138554908549300),(1280,76171514222283411609288884),(1281,15436333086),(1282,15704768542),(1283,12885426223),(1284,1572928),(1285,19647110820264355939139598),(1286,136904835317790),(1287,4612208489316382646289),(1288,8265123215508995563547),(1289,74962293209726508034556072),(1290,136905708314808),(1291,9076640358562769608851),(1292,132505715417264),(1293,1013431975707648145),(1294,9298280541963685331113),(1295,1135030266030686301),(1296,15772237997),(1297,1441218407722131481),(1298,37783396411920545545977885),(1299,11806208971939372072977),(1300,3039547),(1301,3383667),(1302,208915598876764),(1303,4612231004564197146656),(1304,864792845160382608),(1305,4612208486566060294176),(1306,157788308144220),(1307,3039543),(1308,8191075032089131925651),(1309,2028448957264014187361744988487686),(1310,1884387),(1311,74357498204473872100819033),(1312,1666400589724663858),(1313,1396148323836420118),(1314,2398342468351354470426),(1315,1116994970223206443),(1316,12765561280206010277917),(1317,8191345281055680061599),(1318,3121467),(1319,1121523865061097655),(1320,8892393616199057277072),(1321,7896044219949998620695),(1322,96718529974000387191210001),(1323,1139543212648317098),(1324,1139544862318485724),(1325,16577749175),(1326,1121530463808970968),(1327,139104060407989),(1328,1085497268072218825),(1329,8191178615430451511449),(1330,1292583676697788442),(1331,138546586230862),(1332,9150449786876590481433),(1333,74357424408490929508499590),(1334,1026944424931451080),(1335,74962293209726508034818248),(1336,1026944424662982860),(1337,1121521666642092236),(1338,116009685147786),(1339,13872496542762007986201),(1340,13872514559909296537625),(1341,9187586552975295127721),(1342,106115020226720),(1343,8154442781860312916155),(1344,1085492869623087313),(1345,9298280544712330510548),(1346,117570471193471488694116358),(1347,1013431976446238880),(1348,74961702850856956909060248),(1349,76170628670473784838586524),(1350,12214255663),(1351,1107986124989735047),(1352,1490998),(1353,3579082729848245190688),(1354,12987016787981636993041),(1355,1013412731167121555),(1356,1121531563521802409),(1357,1292586425544015904),(1358,29319845722898681519357974),(1359,999919527894032538),(1360,10551929440923711389721),(1361,27808651491856696322809878),(1362,19647221509735447359791118),(1363,8634089657373206134988),(1364,16926990841650492131688462),(1365,4464634531777360625696),(1366,1004402783132737590),(1367,1085497268139204777),(1368,1121528813870252208),(1369,29319698144468883111936022),(1370,1121530463808970936),(1371,1026944424662892697),(1372,132505111232617),(1373,12765583798204147130397),(1374,343045836467910478768266716487112859508753),(1375,175933739245600),(1376,10551803340134145040406),(1377,36573843362462369216593952),(1378,68916704768357243251392650),(1379,5756068777307792465944),(1380,29319845736440270149648410),(1381,37782510941183410327388192),(1382,29319698112935438443741216),(1383,900821639964467334),(1384,5866758253904959512715),(1385,16926990841650492131721238),(1386,29319698112917294823981078),(1387,12987052816778052313120),(1388,37782510927659966457446429),(1389,1121523315976634537),(1390,4612122915974116933661),(1391,16107618358),(1392,106394364519677170971017248),(1393,75264709168105747360973009),(1394,1085496718383251629),(1395,194068164837408),(1396,9076798002144061571207),(1397,29319845686869884500393998),(1398,9076834013346746745000),(1399,10551929453568162258970),(1400,9150404751430072582169),(1401,596758433233301074223644999712),(1402,9076843046387410714824),(1403,963870386016215063),(1404,1058448728715903115),(1405,9076798001593969664135),(1406,123615100291544634567647238),(1407,3579078226248617820189),(1408,1441218405574549536),(1409,12765561280205473407007),(1410,1085497266327126161),(1411,114859759342597481028821024),(1412,117269494144196338226946082),(1413,1026944424931295389),(1414,3579082729848245256224),(1415,1062978719844090060),(1416,207262304370720),(1417,122105197422654854925770786),(1418,8191340772507713495199),(1419,55010736915383252377329718),(1420,1013431976244936864),(1421,1112512817314529440),(1422,5111781296414639739438881998897169),(1423,1121528814205984976),(1424,999887088878010507),(1425,4464634531777360429081),(1426,819684821075894287),(1427,10551893412126692425745),(1428,1107986675685277831),(1429,1121530462130938039),(1430,819734303528853558),(1431,12765709898993713274909),(1432,75264524660127665212891353),(1433,1013412731167154318),(1434,869295894964723857),(1435,869297544634892342),(1436,132506990543021),(1437,36573400654127492019470361),(1438,14020610977890476990556),(1439,3039579),(1440,37783396384886302861139985),(1441,4612231017760148881464),(1442,1067476271016509584),(1443,1855536378965327904),(1444,8191075032088662122631),(1445,10551947455322220896270),(1446,12617969311018800898073),(1447,188570606698528),(1448,15503966391),(1449,5829873742162616893457),(1450,1062978719844114637),(1451,1008921229120831632),(1452,931024605758134528723592339478),(1453,1135012671227527324),(1454,9335169526511544533204),(1455,609133602755144479699985621127),(1456,98416425255046),(1457,8043748777478558138458),(1458,1396148323836420134),(1459,1441187618107924497),(1460,968376734960574611),(1461,13651113082135461191735),(1462,135255299653752),(1463,1139543212648169648),(1464,999886538719502471),(1465,9187586566722344992934),(1466,5111776356139646999329503888793756),(1467,132502963167313),(1468,12617969311018801094687),(1469,106114214731921),(1470,1058469622188712090),(1471,8191196629828961018006),(1472,837756402579128347),(1473,12987070831177165439005),(1474,1085496717980573866),(1475,26296202859679909463449614),(1476,864777994169081871),(1477,194071587733554),(1478,864790096045736000),(1479,9298244509318241452204),(1480,8191196629278802469006),(1481,36574286124867380446691360),(1482,75263159357832243644145800),(1483,1134992874514653275),(1484,1878051628255993882),(1485,9150287705671201398812),(1486,9150566928848098377817),(1487,8892375604000980631728),(1488,1139543212648366256),(1489,8191322730618527391891),(1490,12987485162342279544849),(1491,1135026963334570077),(1492,135255434240214),(1493,4612231007314787958809),(1494,1121502421899878560),(1495,8670969634721742692491),(1496,1008923428546740368),(1497,9187586560124805365912),(1498,12987016787981905813536),(1499,8892141388778314014750),(1500,8892199938323725557814),(1501,1139543212648267957),(1502,1121528814205984944),(1503,1294366),(1504,10603585566),(1505,9187582055974079889589),(1506,1121530463204868277),(1507,68917073752784360993030304),(1508,65288783476248604570755208),(1509,3579082725450198679581),(1510,1134986279256858705),(1511,67707852749232456374354064),(1512,702640713217220636),(1513,74357461139832446100340905),(1514,129207986045146),(1515,15772459226),(1516,16175112368),(1517,74355800923858063028789417),(1518,1121531562716233909),(1519,9298240006267967209642),(1520,1116991675178483832),(1521,1666395640378908759),(1522,8412728729038313152669),(1523,124806650757288),(1524,8412557571359201657000),(1525,68915413320611904489603206),(1526,12617982822367774367769),(1527,76171514222290559441502388),(1528,124806852059303),(1529,8412557571359201624221),(1530,68915671624569631903293594),(1531,609135415000036175628993880199),(1532,12618117932005862875158),(1533,9334894776143452553246),(1534,1107986675684991111),(1535,69823878640316744065187990),(1536,5111783788617615172450724770906281),(1537,9298280536463375761577),(1538,1013416030842986649),(1539,1008885483583037465),(1540,122609975640142),(1541,98967590600782),(1542,564555065922452710034360025104),(1543,76473745677192017711923376),(1544,15705358383),(1545,1917158),(1546,1035926881885814886),(1547,86446239585456102966550542),(1548,15704113199),(1549,75264709154589450182246568),(1550,128654941454504),(1551,1916975),(1552,136355146301487),(1553,234),(1554,11437373169657520111647),(1555,10551803352778528759833),(1556,8191075032088930541703),(1557,1441187618577702937),(1558,609135415000036175628993740935),(1559,15033172015),(1560,19647110815760756311769105),(1561,7708187234440000566639473120215072),(1562,136905708314840),(1563,1080969476101775532),(1564,1121498023584800846),(1565,86441553675605619815735313),(1566,1013416029702013070),(1567,122408351372412926619615298),(1568,123315045737123898500644930),(1569,9076838516946373910663),(1570,7895909093815544946774),(1571,10551893420373096783898),(1572,152464613262206036424844822986513319297041),(1573,9187586568371209437337),(1574,7895909072372517560347),(1575,1085497267669303441),(1576,1085496717511073962),(1577,1013428677374115933),(1578,2176904968926251892750),(1579,117570471175457090184601610),(1580,1013430877135978650),(1581,75264524628598619127906464),(1582,1139543212648267893),(1583,3579078221850571309085),(1584,8412728729588269785233),(1585,194067762176026),(1586,2398342472200047820826),(1587,14362001455),(1588,1121528813869441105),(1589,9187564045425673085073),(1590,8892357585753643548848),(1591,20771215915279992755515312124899614749),(1592,1697889498870243350),(1593,616566985757479887894736347296),(1594,9335137998014946607249),(1595,8892344075504718176401),(1596,7896026205551489368087),(1597,76472970819354883301900448),(1598,129206173704365),(1599,135252212621478),(1600,86441553765684210439553055),(1601,75264044999740254395662496),(1602,76169411023210041702555797),(1603,623996741465653887476741890065),(1604,16912449583),(1605,16643981359),(1606,9298276025712023183453),(1607,1116958684795772945),(1608,26296534901071586967937041),(1609,20771155053202551454208625957174263840),(1610,6511044701144298530709072452395022),(1611,1666395639909113906),(1612,1116958680366063631),(1613,79),(1614,10604380175),(1615,1950094375933706257),(1616,623965305704567213026145861664),(1617,226503757791264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2520773,get4 s2520773 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2520773 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x329615a826f17e9 0x128c0cc85b30c89 0xc1416080db0c9a 0x1dcc652823b05fe) (w 0x238446f88cd187e 0x1104389815f11d2 0x1e742b885750872 0x26f43a687670f16)) (q (w 0xcc14986a500fa 0xcc5e082bb0c46 0x2c741498ca1163a 0x322c01941999412) (w 0x2af40cc84c10b67 0x1c4e0d18c87039a 0x1b6c3b9c7150709 0x321e4dc8772963b))) (q (q (w 0x7342b08a1f1619 0xc4443d4c8b8346 0x1f043e981a30f7a 0x187c3dd4ca18982) (w 0x1c4e38987bb8f86 0x2af655e8ca10fa1 0x10c421c885b11cd 0x1a0454a85750b8e)) (q (w 0x1c6438e89511332 0x68c01982990712 0x804183485b8612 0x2fa400680070016) (w 0x130442d43078d4a 0x216c1b08be090b7 0xd845c6485b83ee 0x323a42dc1f710b6)))) (q (q (q (w 0x2e362b885730982 0x289c46484c101c1 0xcc5c687670e3e 0x216c0e68561143e) (w 0xc7c19483090346 0x7da070c713157a 0xc1c2608c8b06c2 0x3843e687d10f82)) (q (w 0x48c55e8329063e 0x1ad2070c7130612 0x9c41be47138a5a 0x18fc49f485b86a6) (w 0xe242e3862f0526 0x10c44a887150d02 0x62456a86df0db6 0x128c21688b68c5f))) (q (q (w 0x1d7437189cf0bfa 0x14b407985710ece 0x232440088850982 0x1aba55ec81f1196) (w 0x62c07880ed0276 0x1b8c444808b031a 0xa5418a87670416 0x2b7456c8571052e)) (q (w 0x20e444387fd0a5a 0x53241cc4c11122 0x632443c0010da6 0x2c746438c25051e) (w 0x20e4448c31101e6 0x1fdc1888ad89073 0x20e626088391036 0x23ac589808b1415))))) (q (q (q (q (w 0xb04357885b05a6 0x4dc09d81390442 0x321c3178c2505e2 0x2054419831101e6) (w 0x235c495889b10c2 0x1e32169c4c11072 0x1b8c2fe8aef0272 0x15c418587671626)) (q (w 0x1e362968add15b2 0x20e62fe808b11d1 0x2c4c39384070d35 0xe1c2b983850616) (w 0x1b6c4f087150eba 0x12fc25d88390dba 0x2264418852d0f1a 0x249c42e89411026))) (q (q (w 0x2af401982d311aa 0x3840ea81e10346 0x1e3630f880285a7 0x130438988d58066) (w 0x28841fc856491af 0x32240194abd86fa 0x308246bc8d7163b 0xd4c080820104ba)) (q (w 0x1a9450b82ff0602 0xc1411585849917 0x30822c2c6a50202 0xb242c28733157a) (w 0x1a9450b849b1916 0x7840ea88d70066 0x2afc05545858346 0x10c402f805d0e2a)))) (q (q (q (w 0x6242a987330db6 0x68c06d81210202 0x17609b81d51062 0x28f42f786151271) (w 0x5b4115850b1266 0xa240c5405f8e66 0x1d5c38f86e3070e 0x5ac485845f165e)) (q (w 0xc04182835100be 0x14b42c2813700ba 0x235c4a088131062 0x7540f081a30066) (w 0x232a02ec6a5142e 0x15c43af89e1145a 0x232c400852d0982 0x68c169805d1192))) (q (q (w 0x21ea02ec0e103c2 0x200202fc4c10612 0x1304184805f144a 0xb04171885a80bf) (w 0x321c31782f1026e 0x232c260830901e6 0xcc30c893a8157 0x24fc15586f885a7)) (q (w 0x15d421888eb086e 0xc7c18388cb15ce 0x20cc055889b0652 0xc24260805f125a) (w 0x226441c837880bf 0xb7c49e40ab8936 0x10c434d85f10c4a 0x2ac194831f17c2)))))) (q (q (q (q (q (w 0x1b6c4f089990ae6 0x2b6438a87170e3a 0x204c41883850a5a 0x48c02f88c91282) (w 0x7840ea805d0612 0xca02ec1a301c2 0x24c40c5405f80fa 0x17602e88728157)) (q (w 0x22f448c8947145d 0x195402580d081c3 0x28cc0ba81730cae 0x12e1c287170daa) (w 0x17f4068c2890065 0x12e45488a930247 0x225a0b9c6a50d1a 0x48c0bac4f90bae))) (q (q (w 0x15cc25c862d0d1e 0x1c7c4cc83870ae2 0x192c34c87ad0f56 0x5d20b9c6a502e6) (w 0x30ca0bac7bd0546 0x1d7436e89e10d4a 0x216410542df8db6 0x168c135863d187e)) (q (w 0x12921a8c6970be2 0xbd21bcc393072e 0x1b4c00081fd03f2 0x14400d8461029a) (w 0x2bbc5bc83790946 0x273c54880f30bfa 0x10943e140019372 0x15d459685fd0136)))) (q (q (q (w 0x438a875d070e 0x118405e86468003 0x168c39286d3029a 0xe1c38b89e10d2e) (w 0x2bbc1bc805101a2 0x28ac54880f30bfa 0x48c0ba409b939e 0x192c04d8715070e)) (q (w 0x12e425f868d0d1e 0x14a4292851b0002 0xee2000c6a502e6 0xbd439080210b6a) (w 0xd442d286411096 0x10c43168423078a 0x14a42ba8b790946 0x3cc1bc82930a4a))) (q (q (w 0x177c0fe86448043 0x189c62087790d66 0x192c34b85a304d6 0x8425c84bf0d1a) (w 0x8d4079830b06f2 0x14a429283871522 0x1c044e487150eba 0x1b6c16f878313c2)) (q (w 0x1a9400086dd0dbe 0x6405e88868003 0xbc41bc805103f2 0x3cc2fe8aef184a) (w 0x273c0b9851b1522 0xe1438a86db1372 0xd041ae83610002 0x68c02e81e102e2))))) (q (q (q (q (w 0x862eb860e8003 0x26e352868f10ea 0x2d1a068cbef0d15 0x13f42b241238972) (w 0x15d42208c40829b 0xa841c441738ae2 0xd4630c803282eb 0xd743528a0d01a1)) (q (w 0x60e6800100ba 0x34607989d315dd 0x1aaa1c9cb990db9 0xe1427c871501e6) (w 0x534443455386c2 0x645778051017a 0x273c2fe8c2506f2 0x1c5407986db1372))) (q (q (w 0x154c1c284f903fa 0x68c1a0849b06c2 0xd8428440bd82e2 0xc24199833b017a) (w 0x60e6805d0002 0x12e4347861113ed 0x1b6c3ae861b0aea 0x23ac5e6807f0bfa)) (q (w 0x1f4c02e86a50346 0x226c0e6883303c2 0xd8443140bd8002 0x405e83330676) (w 0x8ac24a400180ba 0x213c08083050066 0xe4a05ec6a5142e 0x17c0c5414d8a36)))) (q (q (q (w 0x53405e41fd826e 0x1eec0fe8137065a 0x7840ad815f0346 0xc141208bf2817b) (w 0x2854346868b024a 0x263a0a6c6a5065a 0x36c019829d0102 0x2fa412085d7060a)) (q (w 0x5344ff8a4f06c2 0x7840e681a30592 0x7f6352832d142a 0x293c120800b0405) (w 0xd741b081250202 0x7f41a9830105fe 0xcb450b8a15017a 0x2f600086a500ba))) (q (q (w 0xd8428485d30041 0xb240a689ff149e 0x293a010c32d039a 0x49428481fd8482) (w 0xc0417f835d06c2 0x73435280bd0042 0x8602e8001065a 0xcc05ec07d131d)) (q (w 0x175c182829d01b6 0x293c1b08be90482 0x68c164814d13fe 0x1f4c352832d142a) (w 0x5360e6883303c2 0xd8409281fd10c5 0x53418082ff06ba 0x1a94000832d0042))))))) (q (q (q (q (q (q (w 0x175c0a2400180ba 0x23520a6c2b10043 0x22c01941fd8a5a 0x192c25c8a0e8457) (w 0xa76352868b0d1e 0x184c471877511cd 0x326c01983798c3a 0x20ac3ba882e892b)) (q (w 0xde22a9c61d0c26 0x172c47143798c3e 0x1584403458591ce 0x2e5c29685b58fee) (w 0x9fc13b8bbc8bbf 0x235429684948c2b 0x1740008b1d0346 0xa6405e40019412))) (q (q (w 0x6000887280bb 0x172c36d81231345 0x238c473852d0bfa 0x187430988031112) (w 0x20464486a50c3e 0x7b40f181a30066 0x2f60eb8bbf03ae 0x2e32091c4c10ae1)) (q (w 0x23ac3e1875d0a5a 0x17f430f86db1006 0x18960408a8d092b 0x2e342b884c10fa1) (w 0x185c30688e68c4f 0x204c5e888348c1b 0x25045e688348c5f 0x1916313862f0a5a)))) (q (q (q (w 0x78c0d186250065 0x2efc05e81d703da 0xabc01040bd83ae 0x189609f89f88043) (w 0x110c3e184370f9d 0xd5c2eb8be8886f 0x184c01944439346 0x804175800a8cab)) (q (w 0x4044d18b2b0482 0xc0417f8357024a 0x10dc25c84428d57 0xc12221c5730ae2) (w 0x2cac34581250482 0xd5c5f486990c96 0x27843528325142a 0x7b40d184430ebe))) (q (q (w 0x7f43528325142a 0x285c3558b1d03c6 0x1a9405e8325142a 0x187447141fd8002) (w 0xcc355c61f0887 0x36c1ab8bff0da7 0x247a02fc05f031a 0x16a44708af50c36)) (q (w 0x1eea36ac5a70746 0x1d9c37186d500be 0x17e352849b0c8a 0x17a392c13f1539) (w 0x7b40f181a303fa 0x17e00080bd064a 0x1e4205ec613105d 0x600081d700be))))) (q (q (q (q (w 0x21ca010c6a50041 0x184448b40018002 0x7f621f8a3a80bf 0x20a221fc4c111d1) (w 0xf8c27947ab8c3e 0x20ae346868b091a 0x20e62eb82b10c7d 0x187c443c61311cd)) (q (w 0x1f7248fc63d11ab 0x1f82496c6fd15e2 0x118a37ec6fd14d2 0x3a43eb44638a36) (w 0x1f8a49dc49b15ee 0x123c33249d38c3e 0x27de2e58ab5149e 0xcac605825b17e9))) (q (q (w 0x187446a88e313ee 0x28360af82c9183e 0x23344228c9311b5 0x2896045818c941f) (w 0x283c4754a2f81ca 0x2ca2534c0330c3e 0x2c4904a9d8d4a 0x2af63528c349243)) (q (w 0x2a6e3d3851d1535 0x5b6006800b02d9 0xc04194831f060d 0x14743924ae78d4a) (w 0x132426681fc8e4b 0x62c2b885730292 0x3bc07586db1332 0x295461887150e3a)))) (q (q (q (w 0xd940fb41fd80fa 0x18e40528ba095e3 0x235447185cb0bee 0x2ca630f8c1f0c3a) (w 0x18ea596c9cb0bf9 0x17aa5a3c5d70562 0x2bc25cccbe71242 0x2f4601980011652)) (q (w 0x307c30985f711cd 0x2fce0198be18c3e 0x308628e84b9003d 0x236c40188e70eb2) (w 0x186439a88cd108a 0x187c60f86130c3a 0xd8c24d86a50daa 0x26a619c03306be))) (q (q (w 0x236c4018c391842 0x186449088cd108a 0x1a9436a861f0c3a 0x10c45b7409b8936) (w 0xd4c1b1809a9843 0x40d18c3306be 0x6442b081cd0066 0x26e0198c2f17a2)) (q (w 0x19663528659168d 0x189e313851d0c5d 0x130421c803514a9 0x18be485888d0f8e) (w 0x2d1e3e883110f79 0x1f0c313899b14a9 0x2f4644488e911b6 0xe1c1c28299168d)))))) (q (q (q (q (q (w 0x18bc31387670e3e 0x28240198b4797a2 0x15940e681d5185e 0x26c019849b0346) (w 0x30ce04585fc97a3 0x2dde1588b770ae9 0x10c431f8c33176d 0x266434085750b8e)) (q (w 0x1c6438e86db12a2 0x130418883850e2a 0x2940598c0a976f 0x1304579836306be) (w 0x222447488e30622 0x68c30f8c1f0c3a 0x281c0198bf311aa 0x22c4c640a58066))) (q (q (w 0x22f446e888f128e 0xd940fb80a5104e 0x68c04d8bd10ac2 0x17b204dc0330002) (w 0x80417f40a587f2 0x2f46003800b131b 0xcb450a81011859 0x2ffc4714c2d8d4a)) (q (w 0x1a9436a861f0c3a 0xcc24d83631867 0xea42aa89c6986b 0xd8c18343a9874e) (w 0xea461a8329063e 0x126c2b281cd0326 0x211a04dc09b0002 0xac4059449b8c3e)))) (q (q (q (w 0x235460588e30aab 0x30d630f8c1f0c3a 0xcc643c36306be 0xd940fb80011917) (w 0x26e04d85610002 0x323e4758379116d 0x1616309861d0b09 0x287c21c82991361)) (q (w 0x23bc45c88d90f8a 0x324e0fb85630ac2 0xcc04d81a306c2 0x125e24b80c69943) (w 0x68c647c61f191d 0x28d45a54ca78066 0x23fc46e88090116 0x192c653891b104e))) (q (q (w 0x159450f84e10d1a 0x78401981a30d4a 0x181431e4a3583aa 0x329e2af8c668c0b) (w 0xcc04d8ca1146a 0x1a546348572946b 0x29744f089990c96 0x239c38b871d11c6)) (q (w 0x146c3098a270c3a 0x302447588b70f86 0x10e44ce8a2698d3 0x159464d8c68933b) (w 0x157c4374c698066 0x68c0e68c2f18d2 0x4a418480330136 0x287c4ce4129946a))))) (q (q (q (q (w 0x23bc45c88d90f8a 0x4a40fb85630ac2 0xc24019809b0346 0x9fc3024129946a) (w 0x15cc5da843111f2 0x14b41c2871d1332 0x22e446c88fd100a 0x287c64746058432)) (q (w 0x68c302855f133b 0x2ac1c246058066 0x23742af8a110116 0x18144778827117a) (w 0xc2409481e103aa 0xcc04d81a3146a 0x1cd449083528253 0x161630f85848c0b))) (q (q (w 0x284601986a51316 0x1cd4490817706a5 0x2af450883330676 0x734094856509c2) (w 0x324c019809b194e 0x4a6019809b0346 0x7846178ca71339 0xcc04d81a30252)) (q (w 0x146c18881fc8253 0x233442288df0f86 0x208444488b711d2 0x187c2b18c0911d6) (w 0x5de0d18c67185e 0x4ec07784331475 0x62c0c685730272 0x132426686db1332)))) (q (q (q (w 0x14b456c87150e3a 0x275c402808b070a 0x222c47e882311f6 0x23c442488b911b2) (w 0x3ac0254139919e 0x1b6c0c58189010e 0xc4409f83850e2a 0x23a446688451006)) (q (w 0x23ac4108889116e 0x157c50f861f1812 0x287c070404b8272 0x12c477891b0abe) (w 0x4a40bb81e103aa 0xcc04d81a3022e 0xcc04d8c668097 0x3842b18af081c3))) (q (q (w 0xaac5de41298096 0x2f8446a8c3511c6 0x10245a541398c3a 0x24840b6835282ef) (w 0x14ac293872c82db 0x12c643812883fb 0x94117404b8066 0x904270809501ae)) (q (w 0x1a944c58105060a 0xd943324025865a 0x13840fb868d004a 0x26c46c85631386) (w 0x326c352804b065a 0x2542de8470804b 0x125c098803b045e 0x262c34683050482)))))))) (q (q (q (q (q (q (q (w 0x157c4e184e1020a 0x285c01281e101c2 0x9602586a5065a 0x146c47584ab11d1) (w 0x1f0c60488eb0532 0xcc61780330c3e 0x7dc01281a306ca 0x12e50480e10ac6)) (q (w 0x2563d686e31695 0x23ac4d38a2d0512 0x23a460488211006 0x187c2af8a1f0ac6) (w 0x4a65f48ae68137 0xcc0d18c8b0135 0x12c0f080e1004a 0xa2c1a540259412))) (q (q (w 0xa141c3404b85ea 0x1b6c38487150692 0x32443e1409b8dba 0x4c630f80e19112) (w 0x187c44f422f90de 0x7342ef87748813 0x235441088eb11c6 0x11c60d1861f0c3a)) (q (w 0x8be0d1822f185e 0x125e43781a30261 0x10c44018c5f11b5 0x2c7c0e685610532) (w 0x23545df87c311c6 0x12ae30f861d17c2 0x30bc019822f092e 0x28a45b5422f8066)))) (q (q (q (w 0x14b41bc44e193de 0xde630f88eb1006 0x78401981a31652 0x8be1178033185e) (w 0x2952293c43115e5 0x1ed441384c1192a 0x30ba295c0811062 0x14ac0e68561168e)) (q (w 0x2bfc44645bd8346 0x7342b082990ffa 0x223c40d87bd13ba 0x21bc01984970b7a) (w 0x26c560422f845e 0x102430f88031702 0x2f044378a8d01e6 0x68c11781e103aa))) (q (q (w 0x8be50480250066 0x62a24bc4090065 0x25c456045bd8136 0x1cd23d6c2df0582) (w 0xb841fa82291442 0x4944c983050602 0x235447185cb149e 0x285430f8c1f0c3a)) (q (w 0x5fc2b286a5065a 0x12aa092c22f0066 0x187c238882103aa 0x236c0a0880288e3) (w 0xcc09284708957 0x91c15a412590e6 0xdc45e98b9888e3 0xd22424c6a506e6))))) (q (q (q (q (w 0x2912445c707051a 0x25d4467c289051a 0x5ca477c14b0136 0x1b6c4cc818b15fa) (w 0x17438a871d01e2 0xca442441738d82 0x15145dd83731816 0x1f0c0b988eb17c2)) (q (w 0x15940d181f70102 0x1b54117840902fe 0x233446a8c1f0d4a 0x187447188df108a) (w 0xcc30f88e90982 0x7de012886f024a 0x2e0404d88cf0315 0x68c30f81f703c2))) (q (q (w 0x94019840902fe 0x239c5b788e483ef 0x16942d0867a845f 0xcc0fb8c2e8d83) (w 0x1f0c14c8afe83ef 0x15840ea880311b6 0x23a441084c1039a 0x49443780330c3e)) (q (w 0x28240198c2f03ee 0x2e645f882d0824b 0x17dc1b98bbb00d2 0x8e45ab41cd8d4a) (w 0x7de2fb85ed16de 0x102430f88ef1811 0x49401280330346 0x212630f8c08804b)))) (q (q (q (w 0x158c01980251781 0x1a3a012ca09024a 0x3cc44641258b96 0x324444448cf91da) (w 0x302a4b8c7c3036e 0xd741b082ff0452 0x1a9430e8a0d11c6 0xd9419688e10066)) (q (w 0x1a046528ab8933b 0xc2419488e70862 0x13040cc8a9512ba 0x1e744ce88e906ca) (w 0x57c4b88c9f0ece 0x159446c88e10f86 0x6660db803302fe 0xcc0db80e111b1))) (q (q (w 0x27fc315895c92e3 0x2ad434782eb0972 0x187446a88e30b96 0x1d9c19686a5183e) (w 0x18ae0db8033193e 0x11040fe89490791 0x23a45c684c112ba 0xa6464f87670c56)) (q (w 0x237c04087c31006 0x25c446c88cd108a 0x6dc019817f0332 0xa1c3808c248333) (w 0x3cc2fe8a0b0dbe 0x26fc61241fd836e 0x2dbc1558b988793 0xf241c444418bee)))))) (q (q (q (q (q (w 0x2ad2315c1b70793 0x25c62e586a517de 0x4e44b883611871 0x187447188d506ba) (w 0xde41af8138933b 0xa3c315499d933a 0x23a418881fd0512 0x222446c81b7133a)) (q (w 0x310a0fec0330332 0x1244063462b8d4a 0x5b2063c1330256 0x9bc053416d8e6a) (w 0x302a248cbf500e6 0xd744708bf504b2 0x2ff42488006934f 0xd74352803b151e))) (q (q (w 0x173c114824e8923 0x187446a88e30562 0x211c4d3803f137f 0x23843528a170922) (w 0x96c60c449182be 0x12441948bf51816 0xcc0af835d11c2 0x6dc4ce819882bf)) (q (w 0x321c46b44918066 0x23640af849111d2 0xcc0db819903fa 0x57e0bf8565004a) (w 0x66618a86571555 0x30320afcc9b02bd 0x18120fec007001a 0x18f2248c35f06c6)))) (q (q (q (w 0xca302c23916ae 0x2bba070c1b701c2 0x1ca232bc8890136 0x345f3800b1836) (w 0x1a3246bc6a5000e 0x2e544c980411786 0xaac572499d8d4a 0x25c41758ab4934f)) (q (w 0x238c2e589a71872 0x187407088d5183e 0x4e2070c86f0066 0x23542a281311776) (w 0xcc0bf8565183e 0x326c070886f036e 0x4c62eb868e81c3 0x18e24eecc8502f9))) (q (q (w 0xdd2238c63d08e2 0x1a941968a15133a 0x293c2e586aa86eb 0x1f0c0b984b911aa) (w 0x6dc019817f0102 0x227c46f8845119a 0x18ac221417391d6 0xcb40ae8159108e)) (q (w 0x221e44380328887 0x5f629f80d702f9 0x5f413b8449110d 0x285401980730886) (w 0x4aa039c6a5065a 0x2a3c01d800701aa 0x5740ac88470202 0xdd42a1807513ba))))) (q (q (q (q (w 0x942b2817300e6 0x28540af886f02fe 0x1ce35280e1065a 0x2f4203ac24105a1) (w 0x307a06ac6a50e6a 0x1a9450a88d5039a 0x5fc03985650a8a 0x384196815f0066)) (q (w 0x386102898c80e7 0x1ca0acc23f0609 0x2e0432b40739936 0x187c0db817f113e) (w 0x1cc0af886f0066 0xcc0db837882bb 0x227c5c085bc82e7 0x5f60db817f0c3e))) (q (q (w 0x736019817f0102 0x2354471865d1569 0xdd630f861d0272 0x5741968173039a) (w 0x1ce0af803300e6 0x187c444889111d1 0x5764378033036e 0xd120b9c5171775)) (q (w 0x272433d84a10c82 0x1b7436f870912a2 0x73626081b7031a 0x1c521bcc1b70b79) (w 0x6dc1c383791116 0x112652389388887 0x21c1e28afd1881 0x273c549898f0946)))) (q (q (q (w 0x1c744cc895d0e2a 0xd1229fc1b7070e 0xc04160820b04a6 0x1a941848315062e) (w 0x82c1e689528417 0x3c43578afd1882 0x26644ae853f01b6 0x1c740a381430e0e)) (q (w 0xe1c54984430e2a 0x128a105c4c1036e 0x1b7c2e489c90766 0x1dc4078818d039a) (w 0x6dc58986e50d5e 0xa54260861d0c26 0x6641428289052e 0xa241bc81470286))) (q (q (w 0x66626081b70416 0x257461a843108e1 0x2e044cc83731776 0x2a4c221871d0a2e) (w 0x307c0db817f070e 0x2f8430f889f11aa 0xdc460541cd8066 0xa24059817d06e6)) (q (w 0x66447581cd0526 0x237c47488e30982 0x235444f88cd108a 0xcc30f861d183e) (w 0x57c039815d10de 0x30e42fd853280e7 0x307c35285cb1316 0x187c30e88e311aa))))))) (q (q (q (q (q (q (w 0x146c516415d8066 0x2d2a0afc71713c2 0xd8c4018c350102 0x57c475836506be) (w 0x5fc0bec7150db6 0xe1430f88e91812 0x23a40db88890622 0x5f41c341998c3e)) (q (w 0x23a460481b702fe 0x270a0bec0330c3e 0x1a6418487a30f02 0x193437581ff070a) (w 0x146c0af8b011612 0xa643e18c8711d6 0x574474819902fa 0x1864604884511be))) (q (q (w 0x6dc019861f0c3a 0xca45ff415d80e6 0xa24221415f8252 0x187c44f814b06f2) (w 0x1cc0ae80331092 0x57619486fa80e7 0x1ce0198073185d 0x1a94125823d0b81)) (q (w 0x20842b088da82fb 0x22320e6c61f0333 0x1eca105c81b0ac2 0x732125c1c30396) (w 0x238a129c56509fa 0x187c30e88d513ee 0x302a14ac0fd0602 0x3f430f8c330652)))) (q (q (q (w 0xde62b18bc0852f 0x4c21d9c073177d 0x2c12098c6a50676 0x130434044438bf2) (w 0x19345a144718622 0x23a428d83110982 0x187c46c888911d6 0xe045a14533839a)) (q (w 0x146c32684c1003e 0x233442288eb11d2 0x187c30e88d911b6 0xd841ae85088703) (w 0x150e5f389aa8a7f 0x25c22dec8d50065 0x200c1b0835d1872 0x238c28d87750386))) (q (q (w 0x195e30f861d11b6 0x19ee401835d1815 0x195e64485610cad 0x18f40e184311361) (w 0x248400585428dcb 0x1b9440a45438ac2 0xd8413b827f174e 0x16f432b80328dcb)) (q (w 0x1b6636c88128caf 0x1bae444831111d1 0x200c47484c115b9 0x4d237dc61f11b2) (w 0x195c299477181ae 0x10241d980730066 0x1c4f545338066 0x195e1b1835f0922))))) (q (q (q (q (w 0x19640988ba50f8d 0xe1c38e89990cae 0xd940cc85b50386 0x16d61b182230ac2) (w 0x2c003800d0eb5 0x1e3232cc8d70a86 0x4c432c475b86ca 0x70c28e8a930972)) (q (w 0x16d41b1835f0eb6 0xd8c11185610752 0x2edc295422386ca 0x1fdc41088310386) (w 0x11c2295c8231036 0x195c31784c116ee 0x15840cc820b1216 0x11c461a862688e3))) (q (q (w 0x1c6438e89511332 0xd7c3c681c3070e 0xea4633836306ca 0x2354111852b0ac2) (w 0xd941af80730066 0x11c62608b0c8447 0x1a942eb833b181d 0xa4c5ec8bbf0cb2)) (q (w 0x14740e184708677 0x236c40188e90dd6 0x1c006872e88e3 0x16c2e245b58016) (w 0x189e31e80b1015e 0x14ac2b0861f08e1 0x189a238c35f06ca 0xe1401f871d0d72)))) (q (q (q (w 0x20ec3e281c30a3a 0x11c4476880513ae 0x235419d852b0ac2 0xd8c11182930532) (w 0x1cc019835f06ca 0x14cc0198409004a 0xcee1bc80328447 0x154a111c22300e6)) (q (w 0xd843fb85df0386 0x199417f44719066 0x51434584e70476 0xcb450a85d70262) (w 0x14fc05e84e78d4a 0x1cc111803308e2 0x2b741758792817b 0x1a9405e87f706fa))) (q (q (w 0x88c19684711066 0xbfa05ec0730066 0x139c0a28be9054a 0x2f4149829b105e) (w 0x1cc0198471185a 0x1a94111832d142a 0xcc352832d052a 0xd7414b40bd8446)) (q (w 0x1bec372429586c2 0x4a410e837c854b 0x158414a88d5054a 0x84c14b412981fa) (w 0xe02094c129042a 0x94c09485610c32 0x88c0398033017a 0xc1411f80c6817b)))))) (q (q (q (q (q (w 0xea41838ae70652 0xd8c5df856101fa 0x1a9405e835f06ca 0x2f6111802500e6) (w 0x31e1b98371107d 0xde401980bd0811 0x267205ec0730066 0x269c61c897118d6)) (q (w 0x172c3ba81cb0f86 0x236c47588e30a36 0x187436a8c1f11aa 0x4a62b086a50c3e) (w 0x5363528a150299 0x2c003800d0e55 0x88e0e18802843b 0x18e44cc84310add))) (q (q (w 0x26942e3871d0be2 0x94e28d89530706 0x23a437584c10702 0x186446a88db11d6) (w 0x1e8c51642958c3e 0xa9628d82978e0e 0x8142dd89a710fd 0x4dc1288ad11356)) (q (w 0x8a41608347068a 0x1f0c18283010c56 0x2b2c12981cb0612 0xe0407e85610d4a) (w 0x23ac47184c1054a 0x307c46a819911d2 0x187c30e86190daa 0x2e3a128c5610d4a)))) (q (q (q (w 0xa52129c63b04fe 0xecc2b0812904a2 0x94039803306ee 0x9605e834110de) (w 0xc44161898113d9 0x72c4de878a8253 0x192c22f87c30c86 0x1a44ac83750b2a)) (q (w 0x172c58f82931872 0xd043528bbd0c2a 0x238c46a8c1f17c2 0x2222128c61f0c3a) (w 0x8ec51882d10252 0xdc461a8c0b0166 0x307c1a086a506e6 0x187c30e88e311aa))) (q (q (w 0xa144b185708253 0x12ac0e18aff0a3a 0x23a426081291006 0x187c36a819904a2) (w 0x1a2094c86f0d4a 0x4a2128c5eb04e2 0xcc01283b30ac2 0xcc1bc80bd00e6)) (q (w 0x564099402580e6 0x9443940738652 0x17dc4ac8986804b 0x230a05ec6a50b96) (w 0x9450441298c3a 0x5660d58800804b 0x18ea142c601163d 0x1a940ae429584fe))))) (q (q (q (q (w 0x9be137892082bb 0xd5c49042a5848e 0x4f40c542c186a6 0x262a183c1ab05a3) (w 0x30ec3e143758672 0x22c18343779042 0x22b4472882d101e 0x22c0d58c16860f)) (q (w 0x228c46d8825100e 0xdb41b48be686f3 0xece1c882af0703 0xece1d983350701) (w 0x10260d581b50f65 0x1fe2238cb4b06f1 0xe8c1d385a908a6 0x5b42af883a89cf))) (q (q (w 0x14ce00680d48a57 0x46608281191385 0x5742e78121049d 0x7b42fa41218452) (w 0x10245a987b4849f 0x227c045881c8a7f 0xae411d83048aa7 0x1a940eb80fd0722)) (q (w 0xea42a142b9864a 0xe4413b836f06d2 0x16ac12843a98ac2 0x17d62a18be70adf) (w 0x70455a843f141d 0x23ac40187c311c6 0x21bc019861f0c3a 0x17d41b382eb185e)))) (q (q (q (w 0x308c2b185610752 0xabc12782770066 0x9421d4c0250722 0x1ca21d9c5f70766) (w 0x1c006800b0062 0x9442d586330c3a 0xcc352836717ce 0x200a21fc2af04ee)) (q (w 0x2224475882118de 0x227c466884511be 0xe4421f853f0c3e 0xecc019824f0752) (w 0xcc61780251846 0x10fe0d58ac08753 0xea601983a911a9 0x8e429e873d08a5))) (q (q (w 0x9442d3838b16de 0x181451046018bee 0x11c43ff46058bf6 0x9443fd838088e3) (w 0x9a462446278bee 0x15cc2b8847f080e 0x14b434c869b0692 0x27843ae862711d6)) (q (w 0x62c36e86db0e12 0x200c5c087c311c6 0x227c46688df1042 0x187c309861d11aa) (w 0x78c0d18c230bba 0xea40eb81ed0102 0xcc61780250066 0x2f9c13881f68753))))))))) (q (q (q (q (q (q (q (q (w 0xecc12881ed071e 0x7de19783350bee 0x1940538127032d 0x28845c283fb011a) (w 0x17d42fd827104fa 0xcbc19a82b30886 0x150a032c56103ae 0x17d2046cbd90c0a)) (q (w 0xcd4032808d0552 0x6ac6374065865e 0x2114466836b1006 0x302443740a791be) (w 0x302c05388ea824f 0x187c44f88891042 0x7dc19783350066 0x9461183a900ca))) (q (q (w 0x1962de8033185e 0xb0202fc05f11b9 0x1cd40b685ef0a16 0x2f9c1ac85431242) (w 0x27541aa835717b2 0x232053c1ed0566 0x236053889306aa 0x1a6a0cbc7fb0d55)) (q (w 0x23ac4018c09012a 0x287c0cb85f10c3e 0x29c65380810aca 0xd5429587910346) (w 0xe44000808d06b2 0x2561ad8bd906ae 0x1624295859d0929 0xcbc1ab85990f22)))) (q (q (q (w 0xd6c04a8339066a 0x2f64046808106b2 0x2f52046c0a70682 0x15841aa854317ce) (w 0x18cc14e800e812b 0x2c2c485b510c6 0xd545cc8007001a 0x1a9450a8359014e)) (q (w 0x23415782a90716 0x941ad8064801f 0x2f9c5ea816c832f 0x9f64af864483ef) (w 0x7dc2af883b0bfa 0x1e4459b85890812 0xd64007819706aa 0xabc15480950102))) (q (q (w 0x308c03280a7011a 0x2482007c0250066 0x29e5f389ab17aa 0x302a0cbc1b50f99) (w 0x3c197829d8c3e 0x308c04682af0552 0x3e03280250066 0x2352032c3570129)) (q (w 0x17d2007c033001e 0xe44180827705ba 0xc9435281d701fa 0x17dc1c08250811b) (w 0x2f643028532812b 0x2f9c2b7873481fb 0x3f616e80fd04ee 0x208446c827d0319))))) (q (q (q (q (w 0x352128c0810c3e 0x14fc1b389b7032e 0x2ad412840d5864a 0x187c605836705d6) (w 0x2884192824f01aa 0x65e0d3880881ab 0x8041fc80d5185d 0x2a742b280db01ee)) (q (w 0x270c18082ff15da 0x1a94127809501fa 0x3c0468033064a 0xcc46a80251846) (w 0x25662688a0811b 0x2bd42f5834d15d9 0xe8c2d485ab075e 0xd5c2998be703ee))) (q (q (w 0xd6403286a506aa 0x3c1928c23011a 0xabc15c4065804a 0x2352046cb7b1126) (w 0xe440f1837b1742 0x414182823b0482 0xc9461186a50aca 0x1940468213042a)) (q (w 0x356012800f0066 0xc940f18bdb0721 0x83207ec6a5042a 0x180446a41f787f2) (w 0x35407e837b16f6 0x94611800f0066 0x2f6c03282150426 0x1943528215064a)))) (q (q (q (w 0x46206ac025001e 0x18fc4aa8b570742 0xd345ef85ef082a 0x90411f8a3d06b6) (w 0x270c182815d0476 0x85c10986a5020a 0x3f6192835916f6 0xe44000812111e9)) (q (w 0xd6c07e8325055e 0x29420e806a8003 0x4106816b04ba 0x15940fb821306b6) (w 0x2a3c1928a1701fa 0xabc2de40018d4a 0x24c00080d4814b 0x3c0328b7b011a))) (q (q (w 0x12a000c0251846 0x1b7436f87090e02 0x960d58a9a801f 0x22bc025c7ad002d) (w 0x216449188d31022 0x12a032c6a5127e 0x2434480884d11a2 0x12e35288a3100e)) (q (w 0x1f82046c2470cc1 0x1f5a06ac1b70362 0x1f8c3f387df1902 0x2c003884e81fb) (w 0x1c944094105801a 0x6ac3ea41199216 0x6f43fb41218362 0x1fea090c1210fae)))))) (q (q (q (q (q (w 0x249410e415d8bee 0x1d603a863e82d7 0x23a204ac095188d 0x1d20fbc7e3099e) (w 0xdb46054075855e 0x187430f88e30ff6 0x8361b488d517c2 0x1ec2082c9030209)) (q (w 0x7dc21c87d1099e 0x282210ec5710ae6 0xc844a6420d841a 0x1f540e387b2847f) (w 0x6f42da424f8d0a 0x146c47542518f4a 0x1fd4267894084fb 0xb0630f81f68573))) (q (q (w 0xce640e855308e1 0x23ac4228c3b009d 0x187c1cb88031042 0x3f419c87e51592) (w 0x42b887670dc6 0x13e27e8567143e 0x3f62b380010581 0x187c093404f809e)) (q (w 0x1fd451788328583 0x20642af8b9c869b 0x254411438f8ace 0x25609383790abe) (w 0x287c2af8c4511f9 0x1b8c04a41278ace 0xde609385710ece 0x6643f18b811541)))) (q (q (q (w 0x1d9c37183a98c3e 0x159c000838f06f2 0x177c51787d486f3 0x159c000834d0a5a) (w 0x200c29688ea875f 0x101e2b8861f0767 0x1b8c30f8377113d 0x146c5e6441d8ece)) (q (w 0x110e20e85750ae2 0xae420e851b0439 0x8762b380010886 0x187c0cc88810fc5) (w 0x1d9c37180810582 0x20bc2ef8bb48583 0x12a20ec8331042 0x10dc2ba404b943e))) (q (q (w 0xa9c159816a8887 0x11c615988d4854f 0xff224ac2af11a9 0x324305851300d2) (w 0x20ac1d284850012 0x12a427985650222 0x1a2c2dd8ab50ba2 0xc045768a9d1656)) (q (w 0x86416e82eb18fe 0xecc2b840698d4a 0x157c064c61f1052 0x12a088c5670002) (w 0x2b82025c1110ace 0x12c419841d0bbe 0x1b8c1d480948097 0x159c000804b0ece))))) (q (q (q (q (w 0x12e13f827706d6 0x20c04380bb0d61 0x25d400b843f0e5a 0x227c40182df0996) (w 0x237c3f18845119a 0x1945da843d11d6 0x10c41e5863d083a 0x159c00085710ae6)) (q (w 0x28841834065972e 0xd24281825507d6 0x1aec4d483390fca 0x1943b3875d0dc6) (w 0x9fc02584fd172e 0x1a4299836b04ee 0x159c00086a5142a 0x1961c784068097))) (q (q (w 0x15c2034c5670002 0x1a60348b9701fa 0x13f419c894b1781 0x1a43b383790dc6) (w 0xd9c16e830101b6 0xde403240698d4a 0xdac02785670002 0x12c034804f853a)) (q (w 0x2db42968baa8097 0x14cc43187a51016 0x12c1aa835906ae 0x12e2b380010d4a) (w 0xc9c02783570539 0x1e92025c04b063a 0xd9c4db836b0362 0x159c000804b0242)))) (q (q (q (w 0x84c01088d48097 0x13e0258323042e 0xc8c10a86a500e9 0x15d421883590096) (w 0x159c000804f071e 0xab40f3839080cb 0x1a4032844280d3 0x13c1c7804b0646)) (q (w 0x416085670002 0x12c19180690ace 0x1d630f88da80cb 0xd64027821d00c9) (w 0x196025832300d2 0x23619182150119 0x25609383af0765 0x2ee47e834d11d5))) (q (q (w 0xc8c10b82130041 0x4460458b4a81fb 0x322093c81511d6 0x159c000855f00ca) (w 0x93430f89be8193 0xc8c34d85f1155e 0xc8c157839103ea 0x2ec04a875f13c2)) (q (w 0x3243b386e30abe 0x159c000804b00ca 0x10c459e409591aa 0x1d742b885730572) (w 0x2ee36e86db13c2 0x3264858a2d1219 0x36c08c872501b9 0x17c45578241060a))))))) (q (q (q (q (q (q (w 0x278419186990d36 0x159c50f85710ebe 0x1d7c4f080c9024e 0xdec3c886a50ae2) (w 0xabc05d8213042a 0x19404a8a1f0096 0x3262b38001009e 0xe3c0fb81111735)) (q (w 0x415780bb0192 0x84c10a837b0f22 0x25450f804f0096 0x13e46a80650ace) (w 0x1960da81c70fad 0x1943da81b10f61 0x13c090806900cb 0x159c000804b0646))) (q (q (w 0xd9c1b585328097 0x13e3528327142a 0xa9c2fa84e70a65 0xd9c1c8835906d6) (w 0x1d2034c62303a2 0x24a434c40958ac2 0x15c43af89e106d6 0x206404a8c890a36)) (q (w 0xc742b185670002 0x12c2b3804f00d2 0x256191899e809f 0x235402581d1009e) (w 0x18f40ed8452809f 0xe941bd82770722 0xf8c5ba84f305ba 0x17c4595868b156a)))) (q (q (q (w 0xc9c34c869b0c96 0x23f42ea88148177 0x278403a80bb1166 0x15c43ae875f1352) (w 0x287c2b180010d4a 0x12c2b08567009e 0x159c2b180010f56 0xd5429940bb8096)) (q (w 0x285405d83570193 0x319a05dc6a5064e 0x2ec088c81914d2 0x15842b385630002) (w 0x2ffa05dc8d50096 0xc1208cc19306ae 0x2eb40c981190bb2 0x85435280fd011a))) (q (q (w 0xdec0888323042e 0x13c05d82150426 0x158c2b085670002 0x11c4127404f8096) (w 0x2ee308816a811b 0x159c1b380691816 0x1f8c0de880280d3 0x9dc034808c81fb)) (q (w 0x402781a30722 0x307a034c04b0ace 0x187c07e408d8bea 0x159c000808d06d6) (w 0x13c0258069063a 0x1e940de880a8097 0xd641aa835704a2 0x13c2b380010096))))) (q (q (q (q (w 0xc8c24a83908097 0x282402781a30096 0x1d4412f404b841a 0x2d44471404f8316) (w 0x12c034c61f0c3a 0x272c4a5408d86fe 0x19c4307411190ee 0x22c5c041198d4e)) (q (w 0x2872093c18d0312 0xdac2b5416b855e 0x227c1bb88da8327 0x8543388bd2837b) (w 0xc8c10a8c0083cf 0x2c0038bea83eb 0x154c0a588da841b 0x8760c681890116))) (q (q (w 0x84c15785cf171d 0x1f341b381fc8483 0x228a0fec1b50812 0x62c60b87ff027e) (w 0x94607b82ca849b 0x956560894b100d 0x23e212fc80b0b69 0xa5214ec7f10986)) (q (w 0xa042e242958552 0xa9e33482d88503 0x24ea0fcc1f90465 0xd94063423385da) (w 0xae61d1858a818f 0x542160c55d18ed 0xe9c0264151839e 0xb2e19082e0809b)))) (q (q (q (w 0x1b216cc2151805 0x187c09c406d8bae 0x7d61c581f48273 0x1dda16fcbd91425) (w 0x168c3bc42e18746 0xc1e3348c1a8603 0x1720f0c1e10a91 0x6cc618405d8366)) (q (w 0x536109814c8673 0x8200bc1ab002d 0x2f640a240218716 0xd361d189c0828b) (w 0xb820fac66d03e9 0x2f6463642e187ba 0xde60d5872486ef 0x821c7c1c315b1))) (q (q (w 0xe845d84021842e 0x42c08382028753 0x9d613a89208217 0x30ba1d7c61b11b9) (w 0x394560408d811a 0x164458c84f68797 0xff6544845507c7 0x236c53389bb1005)) (q (w 0x187c47488eb113e 0x10260d687b2880f 0x204220ecac70fad 0x2b0221ec82f034a) (w 0x6942044443834a 0x139439f4409883a 0xaa460544538b1a 0xbac036868a88e3)))))) (q (q (q (q (q (w 0x1b6193866d05ba 0x11e2c883e5008d 0x2c00682010301 0x2412100cbe7000e) (w 0x163a16ec80d0282 0x1a401943e58a72 0xebe1d7891280d3 0x2292102c2cd0409)) (q (w 0x2042166c8a10982 0xf2e3f8882f0796 0x23aa24ac5db05bd 0xf8402244a98c36) (w 0x1f240cb882687c3 0xf2c45741978a7e 0x10f43f843cb91f2 0x132e0d28808887b))) (q (q (w 0xd1a273c51b1209 0x23401944f7827a 0x142e2918a2c811b 0x1ed2254c4a91269) (w 0x102420e87f70372 0xb3616688b08813 0x279a20ec1c70f81 0x145c11841d583aa)) (q (w 0x8c628a851108ae 0x207a20ec41d0fc1 0x25441ff415982b2 0xffe3b387610e3e) (w 0x15d431686291585 0x6dc3fb43ff87fe 0x20820acc1590386 0x165a289c8b7036e)))) (q (q (q (w 0xf04535452b88be 0x5d618b81748783 0x1b5a18bc61d0065 0x186c44f45338d42) (w 0x7243d8453f9156 0x7043e045498396 0x24ca125c24b1002 0xd1a2a9c8e90c36)) (q (w 0x1c74387838512d2 0x15be0d787e28ad7 0x18e22c5c00516bd 0xd4a2cbc5a90b56) (w 0x8cc63c42fd85fa 0x16760868b488b33 0x1f8a051c1ff0145 0x9e403b45b5898e))) (q (q (w 0x170411d8a1c8b77 0x1632183c3070b96 0x59439545c583be 0xb9406c45d182c2) (w 0x22122ecc12d0266 0x6a43d945db8dfa 0x52c28045df8366 0x17d603f87d28bdf)) (q (w 0x17be4a587510bdd 0x1943f48c07104d 0x144e28988dc80cb 0x180641281a9100d) (w 0x20043f081a5103d 0x182e0d787d48c0b 0x18ae61580e31285 0x15243f481c50f91))))) (q (q (q (q (w 0x15261578bac838b 0x1df2316c851120d 0x106c537462f882e 0x158c3784633882e) (w 0xcdc53d8bac8caf 0x182e0d4860a8cb3 0x198622681ef0b21 0x22dc41081b30f85)) (q (w 0x85c2d480308ccb 0x6a441345a78b4e 0x5660ac88bd1012 0x22f22d4c0411791) (w 0x26d20e2c1c5083a 0x88c45b441d89ae 0x135e1568bac8447 0x182c3eb81bb0fed))) (q (q (w 0xc643f346058c0a 0x200c0d287e28c17 0x200c59788208d0b 0xaac158883e8d17) (w 0x56c0ab82068d43 0x56c0ab88468d73 0x56e30888c682af 0x1b5e40081771189)) (q (w 0x1b9622681dd0b21 0x1bc63fb81bf0f69 0x1bc2111c22311b9 0x299c47445df8bbe) (w 0x142c52687688de3 0x2c2c5f2851e8a17 0xa5e14b83468df7 0x1086215842115d5)))) (q (q (q (w 0x1d740c584250ae5 0x140c3ab89a90dc6 0x180c5f744218842 0x1c965de8ab50b96) (w 0xcdc50085d713b1 0x1cae1c582150bae 0x166657b85991035 0x1ffa397c9cb0949)) (q (w 0x228c44f88ad02ee 0x11143188b0e82ef 0x1a942c0868c8eb7 0x236c22f868a8d1b) (w 0x24ba345c8d911d6 0x6323bbc1891296 0x9c2c5477980fe 0x1bee29d86fa8b17))) (q (q (w 0xa1219ec2e70679 0x2ac5b34285888a 0xddc2c840ab827a 0x11dc05f8a3a86ef) (w 0x120405a8a3a817f 0x11de3018b38816b 0x8a42e7832900cd 0xca632d8a5c80cf)) (q (w 0x120658f827b1561 0x4b201ac035144d 0x2be2062c58d018a 0x1d1c5bc477d82ca) (w 0x7bc55b85928e8f 0x1e360eb819a8f03 0x1f823c8c1d316fd 0x274453b4793835a)))))))) (q (q (q (q (q (q (q (w 0x22f23d6cbf90c9a 0x28f43ad47b38096 0x15645de863b0c7a 0x1a3c1ef84f28eb7) (w 0x175c31d82430002 0x4f406847c58d4a 0x15fc2b447f98586 0x1a942eb86390c76)) (q (w 0x1d463a885048ad3 0x1e9a415c41307f5 0x22123d3c13f0ea2 0xd22416c7e101d2) (w 0x24b42ed483b84d2 0x21262a5873c8bb7 0x21360ee84470b1d 0x31ea428c1af145d))) (q (q (w 0x16b454048639342 0xa7c35945ad963e 0x26d42c3874e8d67 0x19a42f9487f8a72) (w 0x2b6c3ac821e8be7 0xca42d647598cd2 0x1854605432994ba 0x16b652e865d0eb2)) (q (w 0x228a440c3851179 0x2c3a12ac2550eee 0x8fa208c5e90822 0x1aac436423f8cda) (w 0x18aa2d6c5ad0eef 0x3dc0af462b835e 0x7ce0f9839081ef 0x2d32436c6eb116d)))) (q (q (q (w 0xab40f9488b898e 0x22460d78aa083e7 0x200a450c0e50fc5 0x2b434748c58352) (w 0x2c2c22940ad860a 0x253c0c548d1869a 0x235e2e7863e91a7 0xada171c2e317b9)) (q (w 0x1a3a472c2150432 0x219ec689067a 0x157400048ed83e2 0x1986275866091fb) (w 0x2e7a483cc61136a 0x244e4da85470b9a 0x492468c1e511a1 0x2daa490cab513fe))) (q (q (w 0x3cc5bc8a430cf2 0x1e144e487570e0a 0x22ea492c45f0ea6 0x12fc3964929870a) (w 0x179c52844bb8976 0x24b64a18384897f 0x2642497ca01149d 0x180445d493588be)) (q (w 0x22c4188889c8c03 0x24a630089289277 0x24fe484814b115d 0x49206ac0d51179) (w 0x137c3be41258cd2 0x84c30182de89bf 0x19fc32084a09287 0x27c36f89511392))))) (q (q (q (q (w 0x27e26380e301a2 0x309c4a7c9af09ed 0x271452149538586 0x131c4acc0e90946) (w 0x258e32985ac92bf 0x170a4b4c42d0945 0x16c03b422d845a 0x2dbc123898692e3)) (q (w 0x139427583d892eb 0x3cc39785fc87b3 0x24be336892e89d7 0x16f206ac1af01a9) (w 0x19b436985c30b96 0xbe102802f05f6 0x2c2c50d81e91905 0x87c5b98c129303))) (q (q (w 0x49217dc2fb0cda 0x17b451e83f70ca6 0xbec12e8a570bee 0xbdc3368a15005e) (w 0xcc5c28c1085f7 0x175c51e873504b2 0xb2417d892f1242 0xbc17b866d142a)) (q (w 0x9662b08a4a805f 0x16f2164c29d122d 0x10ec48b402f805e 0x2db406442f7886e) (w 0x32619386a50cee 0x227a17dc7491211 0x236221bc8af0c22 0x13045c1443b8ac6)))) (q (q (q (w 0xcb42768a4e8cef 0x286454084f28e6b 0x2ad40928ab1091e 0x3a4251448f97b2) (w 0x273c25244f38986 0x24be539868e9243 0x11c24a7c94f1581 0xc9c04a839100da)) (q (w 0xc9e59d87e280db 0x1a340f8852311d2 0x29f417588eb1006 0x236418e836906ce) (w 0x156446d814b0ab6 0x1a42ae8821113e 0x23a41928326863b 0x23642c1806d0722))) (q (q (w 0x208444f814b0ab6 0x200c47585230aba 0x1a4046855911b6 0x1b61b6836b0df2) (w 0x7ac1bd8619045d 0x302c04a80330b06 0x234311831d00da 0xda4345406d80d2)) (q (w 0x69c16886dd13e6 0x302c04083671006 0xacc15780330f86 0x208444f806d0552) (w 0x2342ae85590ab6 0xc12036c88700d2 0x324353402f805e 0x1b4336835703ea)))))) (q (q (q (q (q (w 0xd546054095910e 0xd5c03640c980da 0x1f0c040878680db 0x30140f980330fc6) (w 0x1b40648323055e 0x23a441088db08be 0x15744f4855911b2 0x221c03486a5011a)) (q (w 0x1740194069812a 0x1b62b7882080bb 0xe144648a770fc1 0x1b7c36d89510e2a) (w 0x19b401782fe811b 0x256113832b005f 0x1f02064c5ab04e9 0x177c400881f034e))) (q (q (w 0x1361d2804c83e7 0x94206ac11701a9 0x150439e41f5863e 0x8be2ae86e4844f) (w 0xf92033c2b100cd 0x158458a42518ab2 0x8619b802084eb 0xf2a17fc9750881)) (q (w 0x5fc0934305887a 0x8760bf821c824f 0x1c9218ec39f0c65 0x157442643238cd2) (w 0xc9e0fd86e6864b 0x2aa1bdc55b178d 0xc4c4af40ab8352 0xf2e27683d88723)))) (q (q (q (w 0x1f12183c669060d 0xe5c05f43d98ad2 0xf9600484de817f 0x82056c66d0159) (w 0xe9c18e40218426 0xc7610c83228427 0x1f414c89490315 0xcd4197800680fb)) (q (w 0xcbe2608b928647 0xee21d3c43112b5 0x504404443d8b62 0x12143298aa68883) (w 0x15644e3873f088a 0x326c034425184a2 0x29c5eb800a80d3 0x20ca222c36d014f))) (q (q (w 0x18443e744718bea 0x148e305890a89bf 0x48609084cb0fd1 0x18e2265ca99014d) (w 0x17e4208863d054a 0xc6445842a5882a 0x52c44f44158fbe 0xfba2a0c82111b6)) (q (w 0x9fc35143ef8296 0x15be49d88828ad3 0x24f22d5c2a50939 0xa8c3da45b18c22) (w 0x91c31c42a3905e 0x9f446d45df8c7a 0x17d6390876e84fb 0x25ca305c0430185))))) (q (q (q (q (w 0x1f22319c48d106e 0x92c40488bd037e 0x15d421a8c40837f 0x9ac356424b8ae2) (w 0xe1411a869b160e 0x994193468d870e 0xc9e1a3834500ae 0x2602205c40b0a61)) (q (w 0x124a298c54d089a 0x166a2a6c5cb0c66 0x26b44f7459b8fca 0xb0c28546e59492) (w 0x1b9e22f85208a17 0x1e5a37cca3d0939 0x1be4609472588be 0x1be630785390a96))) (q (q (w 0xcd455b860b1369 0x151c2a78215042e 0xe2c2de460b8a96 0x22343fc88248e7f) (w 0x236c30889088edf 0x4dc03984908f8b 0x6340c580db119e 0x153c419c6a5049a)) (q (w 0x157441285790afa 0x20de2ac89030ab6 0x213645d8601157d 0x1c5442689130df1) (w 0x184448488370db6 0x180446d882500fe 0x1564481855d0a9e 0x2c430189708df3)))) (q (q (q (w 0x2afc426cc4f015e 0x152c41b86db0e2a 0x180445d857d0af6 0x1f1c020855d0a9e) (w 0x156448189b50df2 0x18041c388ba8df3 0x20ce48188328f8f 0x1c543e3829b10e1)) (q (w 0x1be448488330db6 0x20942bc857d0ab6 0x15742a786011176 0x22c438429b8ab2) (w 0x156441288db0536 0xb94096429b8aba 0x175440e42e58266 0x17564d485170fee))) (q (q (w 0x156c40086251171 0x180614d854f0a2e 0x26d4308874f1021 0x15ec2a785591006) (w 0x1be62ad86a50daa 0x203a312c9a90c49 0x189440186f90c2e 0x3237cc54f0a2e)) (q (w 0xb942ec82790486 0x36c05480af0266 0x6a45a5818900f2 0x1be414d4133827e) (w 0x23cc099880485cb 0x153c2ad860105ca 0x15e42be857b0a8e 0x2efc4d486db0536))))))) (q (w 0x15745df41338aba 0x9cc2f689368c03 0x20ac03b8281109a 0x153c2ac805b0142) (w 0x16e2be857b0a96 0x4fc3f284910ffd 0x50c243026e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15034212505),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,86742604520875811462660118),(11,2535548817783202240660741470543901),(15,144296673199045706213600313230392679481376),(16,1121528813333258409),(18,29319808829440772280672285),(22,9187564043226113040535),(23,1121499123901980838),(24,9076843046387410452648),(25,46),(26,240186966941167111731060932625),(27,693282995252667918627511648273),(35,4564091869069705184797558127599756),(37,1004403328727646255),(38,1085496718383653069),(39,264946977058585738679398121486),(45,626465670183998974106333716616),(46,35736208457745),(47,16107962464),(50,1008893188151312417),(51,8892371075658583056529),(52,1581239),(54,711652309243273249),(57,74356907723991188050747542),(58,14630469679),(62,2398288416358994755601),(64,86871082655759),(70,710652543034858720026270564384),(73,10604380303),(74,1121499123834757255),(77,10588723864723809107994),(79,2454386980535678538050598802243609),(80,5132014186301136766897210226106395),(81,7505368117057443985594019069214804),(82,12953460905),(83,1058465771280498856),(85,19647221500728248306376718),(86,75264192524140601371189414),(89,9335137998015349260457),(90,16617236399593237087901235419493253126),(92,2271877479334687806636249575604240),(93,1080962878159519823),(94,626472924513770034453660074207),(95,2028471242300489109506482273075206),(97,534854176828936409132123234440),(98,4564091871487704361947860422541448),(99,139099496489018),(100,130304208887976),(104,26296202859679909463449626),(106,1008911871862104089),(110,1134992876125462556),(112,9076626847211648532614),(123,571997215149653851487989866643),(126,702645111263707169),(130,981883686357368922),(133,824252750724522122),(136,27506309415035391927640086),(137,963870386017198219),(140,16107946167),(144,8264852999535111446559),(145,12987052816778924843040),(146,1121528813870317752),(147,86445058993828788485480470),(148,126456722620463),(152,9187564038827596390553),(153,8377261631978323884090160309215368),(156,1139547607003177007),(162,623997044508986248546278047916),(166,76171514199760463455395985),(167,8191178615430451536019),(168,999886538987937931),(171,842259452384034894),(172,1008911880251736097),(173,131954280882240),(174,9335137998015349399721),(175,571997215149653851487989866646),(181,9298280541963685470377),(182,564566551271195428713596698780),(183,981886983818403975),(185,1139543212647948381),(186,11806461178465904492561),(187,4746623645332425715597820526059534),(188,15436611648),(190,1040455773703315625),(192,9076838540038198575238),(193,1085496717980950733),(195,139102181204047),(201,1026926829188128907),(203,1008893188419747873),(204,122601586933790),(222,708167595791306957863470358560),(223,1008911880117420065),(226,1008911879848984609),(230,122601586679838),(234,8191196629278802469009),(240,8412728729584041926801),(243,1040433780853498025),(249,864778000343892001),(250,1107986125795041427),(251,1116976276981882958),(252,1819518574713471015),(254,58337017233051122510602271),(255,194620672491619),(256,74357461329000122922926248),(257,94018043199622),(258,842273747645841542),(259,124804368777350),(261,1004402778501988382),(262,1026919682631073959),(263,95117554827398),(264,99515601338502),(265,1117025214175879373),(270,86446239720557494717898774),(271,1917155),(273,1008911880116879393),(274,10847144907794660253719),(275,1139547061341610189),(277,5301854223),(278,74357498235990273265303686),(279,1013428676904345745),(280,4503237210804313755287719671758870),(281,711652309847171095),(284,132506990485680),(287,1139547609419407541),(288,9298244509318174482601),(293,8276094665860160089353458796740640),(294,86446239720617418101612558),(295,702645114417979425),(296,76473450434699700440080544),(297,1135039612953886896),(298,86446239720617418101612566),(299,10994736874783114616842),(300,990912328639144095),(303,810742502202245148),(304,128654404575370),(310,1441218405574565920),(311,1026919682966642856),(314,986403780672577695),(318,1135026959375114318),(322,9335174030110903509197),(330,132506721984685),(331,4612231004563794444314),(333,76472860129882690423038042),(334,8855401009271242760281),(337,8855148803290908991518),(338,72846451628441025751130292),(339,1121523315305357481),(348,9298244509318174744777),(349,131954281685136),(350,14832787611),(352,1085491220019667089),(355,1085492868750647441),(356,8855446079355061403737),(357,1121523862846480534),(358,9150593984536695742522),(359,100067639189650),(360,10551803340134145040398),(361,16913350780),(364,1135044010798751913),(365,74357461139831894129655943),(366,8486484144393913065499),(367,9150670557827942449320),(368,1135044011805515977),(369,136905708339381),(370,8377261631978323884090160308740127),(379,131956428898385),(380,1121521114201645228),(381,4868318080587031359486662940033046),(382,9113533846159560491159),(383,76473450479740094021795985),(384,277331515939597768003812868140),(385,1139547061006074073),(386,708174245916458614943049252976),(387,76171514199766513923932342),(395,103),(397,16577749207),(398,9187564043223495475373),(401,8412584594056007590023),(402,8412728728488221335697),(403,6368939089060275454118814315561000),(404,76473745654671270729228504),(407,36574286124867380379582496),(412,2398328957001978265617),(413,14967037982),(414,616568497062287809880083726488),(422,8892344075503443116185),(424,107),(442,9187586561773468655769),(443,72846082666535204345479328),(444,3579078226246335963158),(445,8412728725739174199456),(448,139103456207016),(453,139104932995265),(455,4612122915974116999197),(456,4464503917492159569945),(457,1292583676697829402),(458,1085496716772614289),(460,3579064710499651502097),(461,12618009843415447429145),(462,14794739153262386675778),(467,63170838709401101084852256),(468,123159598211216),(471,15436873824),(473,1134992874514653262),(474,963853886832238615),(476,12027736546106405347334),(480,609136020754371208081289920646),(484,215421213946507966182341214239),(485,9335110972568892022937),(490,3579060207452397232153),(491,9076798003243573190857),(492,616566986052618781477324857513),(493,9076847545038497456278),(495,1121531561172869304),(496,8892123369431062618246),(497,614086269754220192650973413528),(498,1058448728984379531),(500,8523395679932774531207),(503,104576031409769848825667615),(505,262466865186225991416331452422),(510,5030631860934739919242770175426704),(511,36574175444400737622622240),(515,76171477202669181761937455),(516,711654513233231905),(517,2211030263823540322784191168659484),(519,15705047104),(520,1062978719844090065),(522,9150422813657874776121),(526,9335079445721964552407),(528,29319845736435318991872026),(539,16107651130),(541,122606217510990),(542,98531328466168114862940166),(543,10551974491763392094230),(544,8264843959346414444571),(545,10551803339584254976022),(546,9335110967069186097320),(547,1026944424327389329),(548,1117021362931564587),(551,1085494517279621265),(553,72846193360510996045889689),(561,309521583664748077786442694688),(562,916177786918906049288787607570),(564,9076798001594171072659),(567,8191340774706736480402),(568,9297870661063897899023),(570,15503941847),(571,139104395853997),(572,503638508511075218679651362702857299361826),(576,1121528813870252205),(583,75264524642103368145567896),(585,76171514199764864455123160),(586,623996742093032377854448730280),(587,1523770),(589,80273610948655),(590,9335137998015014060236),(591,1589820702147141702),(596,16913318012),(597,981870485908709403),(605,123314123386405015691821122),(606,8892357587952868188320),(607,596758131592515842923497349264),(613,616568497505095250337965965484),(616,16510574751),(618,4612208489316651565088),(619,1121502421430042769),(620,1121523315305275561),(623,131951059656720),(624,4280054500499422371866),(627,8486484127351483146333),(629,26297162157928485549760526),(633,12618009843414642122777),(634,1117015867454570648),(635,1414162721943052317),(636,819754099772031030),(639,29319845736440270149992480),(643,842273197286178962),(644,810742502202261534),(645,4612231004014038671389),(649,1008911880251097121),(655,8523395681032353800393),(656,4464634531228745654297),(657,9150566928847628410937),(659,596758430023418982762189094944),(661,13651072556336153288754),(664,75264044999740250368745617),(665,9335137994166387826864),(670,1139536064883155144),(671,15436562490),(672,981886983951990811),(673,71032804622058760063746207),(676,1121528811319795872),(678,76171514199764864455123144),(680,9150422813659485626426),(681,16644882552),(682,9335137998015349203089),(692,139104597278893),(693,1059751029318375721667783819290),(694,9076843046386672410790),(695,9150449853955188408377),(699,2535600817008393658009086796701713),(706,16712015919),(708,1008905284121591904),(709,9076798003243572650119),(715,16175112400),(716,963870386419859479),(717,3205006982477872516032927319384086),(718,8191322730618527293575),(723,135255434240182),(724,534850852282936972501587271825),(725,76473450479740095230066868),(726,1139547611097399374),(728,136355548954703),(729,2031736),(730,684613669787197518),(733,918831641232777354),(734,240),(735,11437508292489815449622),(738,8302034753247350628511),(740,13282160193960348811304),(744,8855279415932480438384),(746,1022605272464158265257671450654),(748,534854175943384603354314457224),(749,1116998272919207993),(751,132506990543017),(759,27808651527885493341773846),(761,9187564043226314358984),(762,2957639),(766,10551929453568162258958),(767,1139539913509134509),(768,15101321246),(770,864778000343957537),(771,1080994218401956012),(772,1013416029702013078),(773,76472860120860096462061721),(774,1966187),(775,1966310),(778,136905372786861),(784,14905473672996545216558),(786,15237424986083425509405),(787,9335137998015349399738),(789,292764214429433881),(790,15705260122),(791,132505983885488),(793,8892375604000712237256),(802,871585959133831136440144814112),(807,1693419986251063352),(808,67133518578305132504567109716080394274),(809,9335137998015148269772),(810,113),(811,1040450275608092807),(812,9187586552975899041952),(816,1013431975439179921),(817,1139547061006074068),(818,864777999538044961),(819,16712130787),(827,106390084357094681826557981),(829,842267699593199644),(833,1008923974476701785),(834,702645109988270111),(835,1117015863091470423),(837,104581381537580950341517390),(838,7870515857365382719099762832064544),(840,15704997946),(846,986376289995956366),(848,8892168412026620747834),(852,14351864145614343323654),(853,1884207),(854,14315123789751604543522),(855,14942159955973048975366),(856,15089733908562725388294),(857,1012665177679242374300435759121),(858,4612231007314788417568),(859,8191345281055948701898),(860,1022419930287661190),(861,3547451),(862,2398342472750273396758),(864,206716307021912),(865,3481873),(866,1085495067505270953),(870,3449113),(871,3514649),(872,3547417),(873,230),(874,16510656726),(875,38883813485617791311710777597212483598),(876,9150404801458388541468),(877,3383583),(880,3514655),(881,3547423),(882,27808651527885494885261338),(883,4464634533428104454169),(884,1085473625417687185),(885,1116992768381034553),(886,986376289995923603),(888,138555109056590),(890,15089914059146635075594),(891,3383599),(892,1022614945309853989750321111071),(893,69823878811474423176683677),(894,1116998270905163831),(896,3449143),(898,3547447),(899,3383611),(900,3416379),(904,13872496542762679066649),(905,4612231007314519523357),(911,3547457),(912,3187015),(913,1058469622188785869),(914,27808651550388648004501518),(915,14942313105852063088706),(916,1035908187906162790),(917,1121531563320287401),(918,15052993570294320398402),(919,1292580927314640918),(920,132505111371949),(921,1116972981198831736),(922,1121523865665069209),(923,3383631),(924,1026942225773822109),(925,3481935),(926,1139547061341618381),(927,16980582593),(930,2810177),(931,56830298138663674387236916285111795743),(932,29319845736440270485192726),(933,3514711),(935,9335137998014477107401),(936,1292583126337929242),(938,3514715),(940,9335174030110903435433),(941,75264524664632913906360496),(945,1013397337668722827),(946,8892199940522547437706),(948,1414180314733232157),(951,4422015951526254711397291114364957),(952,65289853400915678606860424),(953,226503757856800),(954,616566985867709923647262564384),(955,1884238),(956,10551893412126692392977),(957,986404327542382734),(958,1058448728715944075),(959,7896026202252887867535),(960,68917073743773313178738833),(961,3416435),(962,3449203),(963,36573216146123571549315086),(966,8191223650876633850006),(967,1053945129088532618),(968,8302034735101583270038),(969,7084234306634415071249),(970,3121529),(971,27808651527870649867649038),(972,9298280544712934490313),(975,131955691233424),(976,16711999710),(978,810742502202212376),(979,225331384312115152915699851293),(980,1085497268072161425),(981,963853889651286063),(982,37783396384898398025883670),(983,4612208486017445126173),(985,8265145753304180457519),(988,4612122917624928198735),(989,1179664),(994,16107913306),(1004,1053941280395296874),(1010,711654509138894875),(1020,26296313544650700127199261),(1021,1085497268072095913),(1035,8296213655892576140887563882840074),(1036,1117015867252736089),(1044,963853889651286094),(1046,7084369463005371957271),(1050,12987052816778589241376),(1052,1121528812326428817),(1053,1414190210337841178),(1055,837768498281513018),(1057,864771402066083904),(1059,80273610948686),(1060,1139547061341659341),(1061,14315123807345938333762),(1063,981864992377716826),(1064,86441406191734919298015257),(1066,4612172457769041264672),(1067,1121521666105204940),(1069,76169411027718040785748122),(1071,119861331779730),(1073,76473450448213248302579872),(1074,12214460470),(1075,9076843046385531363497),(1078,1116998272918601785),(1079,1753174),(1081,1835104),(1082,1121523315305160857),(1083,1540281106246066198),(1084,544988887400325145),(1085,4612231002365173891104),(1086,27506309415020548453507086),(1087,76473450479740095162982561),(1088,11806925119050203201568),(1091,1966158),(1093,12618117929806504124441),(1096,10551929459065653248025),(1097,869291496448450713),(1098,15436529718),(1104,684594977350869015),(1122,702604427185627167),(1128,8892357587953001930905),(1129,19647110820264355939172366),(1130,1966127),(1131,1085494517749383337),(1138,131954281717937),(1142,122608499826841),(1143,3357600187829664874527),(1146,15436791894),(1147,981870484633411611),(1150,14966579353),(1155,9335079445722031136913),(1161,76473450461725696653500592),(1167,129756332163119),(1168,1860034480363323414),(1170,104878779373510317423648799),(1172,96722109214364471684448312),(1174,2398328948755641090070),(1175,75264709114055404201541816),(1176,2629919),(1178,10588976083897812246553),(1179,1966314),(1183,8855419042361449373723),(1185,9335169526511208628397),(1186,16712015951),(1187,9150593972441799458873),(1188,157784281055264),(1189,10551947470165694996502),(1190,9335174032858675609781),(1191,2176940998273362272278),(1192,3449209),(1193,265742616665235481),(1194,1026940026482163865),(1195,26599578134303431016497166),(1196,26599578080275080573018137),(1198,12986944725439260139551),(1200,3088695),(1201,76473745654670720771915854),(1202,76473745596118427655340192),(1203,36574286084320138245832736),(1204,12617969311018599497743),(1205,16926990841650492131713038),(1206,8855419025868775497821),(1207,86441553801713007995387935),(1210,1139543212648169641),(1211,1008911880251637793),(1212,968374535870169230),(1213,11437526296992653131814),(1214,10551974489564368805902),(1215,2629947),(1217,29318849468127507424559135),(1218,1013416029701980302),(1219,1139543212648366288),(1220,8412728727934975844506),(1223,2398292919958622093326),(1225,1121521666105114777),(1226,15503966423),(1227,227808473500905415388657041433),(1228,3514721),(1229,2892097),(1231,1085473625417785504),(1233,9187586561773535764633),(1235,1085496718383227025),(1236,3383643),(1237,1058470171877130378),(1239,2580767),(1241,1134987379708313724),(1242,1139536065151606984),(1244,3383607),(1251,16980418780),(1252,3449175),(1254,26599578080272879938953242),(1255,3383639),(1256,3088727),(1257,10200932376),(1261,1396148323769171990),(1263,76473450479742294387597524),(1264,3416445),(1265,16107421726),(1266,16107700288),(1271,172627285434394),(1272,9335137994166656278737),(1273,3416411),(1274,2842967),(1276,1558296054712688666),(1277,8892344068353730928655),(1278,26599578080260235488075790),(1281,15436333086),(1282,15704768542),(1283,12885426223),(1284,1572928),(1285,19647110820264355939139598),(1292,132505715417264),(1295,1135030266030686301),(1297,1441218407722131481),(1298,10551893420373096783894),(1299,11806208971939372072977),(1301,3383667),(1302,208915598876764),(1303,86441406191725022686732313),(1305,4612208486566060294176),(1307,3039543),(1308,8191075032089131925651),(1310,1884387),(1311,74357498204473872100819033),(1312,1666400589724663858),(1313,1396148323836420118),(1316,12765561280206010277917),(1320,8892393616199057277072),(1321,7896044219949998620695),(1322,96718529974000387191210001),(1323,1139543212648317098),(1324,1139544862318485724),(1325,16577749175),(1326,1121530463808970968),(1327,139104060407989),(1328,1085497268072218825),(1329,8191178615430451511449),(1330,1292583676697788442),(1331,138546586230862),(1334,1026944424931451080),(1335,74962293209726508034818248),(1336,1026944424662982860),(1337,1121521666642092236),(1338,116009685147786),(1339,13872496542762007986201),(1340,13872514559909296537625),(1342,106115020226720),(1343,8154442781860312916155),(1344,1085492869623087313),(1345,9298280544712330510548),(1346,117570471193471488694116358),(1347,1013431976446238880),(1348,74961702850856956909060248),(1349,76170628670473784838586524),(1350,12214255663),(1351,1107986124989735047),(1352,1490998),(1353,3579082729848245190688),(1355,1013412731167121555),(1359,999919527894032538),(1360,10551929440923711389721),(1361,27808651491856696322809878),(1362,19647221509735447359791118),(1364,16926990841650492131688462),(1365,4464634531777360625696),(1366,1004402783132737590),(1368,1121528813870252208),(1369,29319698144468883111936022),(1371,1026944424662892697),(1373,12765583798204147130397),(1374,136904567415000),(1378,68916704768357243251392650),(1380,29319845736440270149648410),(1382,29319698112935438443741216),(1383,900821639964467334),(1385,16926990841650492131721238),(1386,29319698112917294823981078),(1387,12987052816778052313120),(1391,16107618358),(1393,75264709168105747360973009),(1396,9076798002144061571207),(1399,10551929453568162258970),(1401,596758433233301074223644999712),(1402,9076843046387410714824),(1405,9076798001593969664135),(1406,123615100291544634567647238),(1409,12765561280205473407007),(1413,1026944424931295389),(1416,207262304370720),(1419,55010736915383252377329718),(1421,1112512817314529440),(1422,2064508),(1423,1121528814205984976),(1424,999887088878010507),(1425,4464634531777360429081),(1426,819684821075894287),(1427,10551893412126692425745),(1430,12654858277971051143182),(1432,75264524660127665212891353),(1433,1013412731167154318),(1434,869295894964723857),(1439,3039579),(1440,37783396384886302861139985),(1442,1067476271016509584),(1445,10551947455322220896270),(1447,188570606698528),(1448,15503966391),(1450,1062978719844114637),(1451,1008921229120831632),(1452,931024605758134528723592339478),(1453,1135012671227527324),(1454,9335169526511544533204),(1456,98416425255046),(1457,8043748777478558138458),(1458,1396148323836420134),(1459,1441187618107924497),(1460,968376734960574611),(1461,13651113082135461191735),(1463,1139543212648169648),(1464,999886538719502471),(1465,9187586566722344992934),(1469,106114214731921),(1470,1058469622188712090),(1472,837756402579128347),(1473,12987070831177165439005),(1475,26296202859679909463449614),(1476,864777994169081871),(1477,194071587733554),(1480,8191196629278802469006),(1481,36574286124867380446691360),(1487,8892375604000980631728),(1488,1139543212648366256),(1489,8191322730618527391891),(1492,135255434240214),(1494,1121502421899878560),(1495,8670969634721742692491),(1497,9187586560124805365912),(1500,8892199938323725557814),(1501,1139543212648267957),(1502,1121528814205984944),(1503,1294366),(1504,10603585566),(1506,1121530463204868277),(1509,3579082725450198679581),(1510,1134986279256858705),(1511,67707852749232456374354064),(1516,16175112368),(1520,16980484143),(1521,1666395640378908759),(1523,124806650757288),(1526,12617982822367774367769),(1529,2072813),(1530,68915671624569631903293594),(1531,609135415000036175628993880199),(1532,12618117932005862875158),(1533,9334894776143452553246),(1538,1013416030842986649),(1541,98967590600782),(1545,1917158),(1546,1035926881885814886),(1550,128654941454504),(1551,1916975),(1552,1139543212647907409),(1553,234),(1556,8191075032088930541703),(1559,15033172015),(1562,1139509673315147823),(1563,1080969476101775532),(1566,1013416029702013070),(1567,122408351372412926619615298),(1568,123315045737123898500644930),(1569,9076838516946373910663),(1573,9187586568371209437337),(1575,1085497267669303441),(1576,1085496717511073962),(1577,1013428677374115933),(1578,2176904968926251892750),(1579,117570471175457090184601610),(1580,1013430877135978650),(1581,75264524628598619127906464),(1582,1139543212648267893),(1584,8412728729588269785233),(1585,194067762176026),(1586,2398342472200047820826),(1587,14362001455),(1592,1697889498870243350),(1593,616566985757479887894736347296),(1594,9335137998014946607249),(1598,129206173704365),(1604,16912449583),(1606,9298276025712023183453),(1611,1666395639909113906),(1612,1116958680366063631),(1613,79),(1614,10604380175),(1617,226503757791264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2520773 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ce28b8393031d 0x17640028009012d 0x25c06d8272812f 0x1e60508079100a) (w 0x22da04bc1a90711 0xa4c03c8097030e 0x153c2ad805b0162 0x15e42be857b0a8e)) (q (w 0x4cc38a829b0aba 0x16e18483a30c02 0x2c2ec831f0229 0x9e42dd80030012) (w 0x16c05480af0486 0x151c2a7855b0aba 0x15e42be857b0a96 0xba4061405b8746))) (q (q (w 0x153c02d8079826a 0x16e2bc857d0a8e 0x16c04bc6d51369 0xafa02dc55b0d4a) (w 0x28610b821b0b2e 0x137a054c9491695 0x7cc14980a900fe 0x16c2ae829b0a9e)) (q (w 0x2be443815b110e 0x22dc03f874f0dad 0x15ec28b85590f82 0x26d42a7855d03e6) (w 0x30c64e80a88187 0x15740f9829b015e 0x16c05082930a9e 0xb9440240a18af6)))) (q (q (q (w 0x2004651854f0ab6 0x153c2ae81f30142 0x2d9a050c05b0526 0x207c3fb85d50e2a) (w 0x1e41218bfa8153 0x28441187b50152 0x153c2ad855d0526 0xa6c2bc857d0a8e)) (q (w 0x15ec48f405b80b6 0x16e02d803317c2 0x1dca03cc0a71839 0x932050c81f0baa) (w 0x15742ac86db193a 0x2be18487730a9e 0x5dc30889df115d 0x1f943ff411580fe))) (q (q (w 0x1be43b94133827e 0x61e46089b482ef 0x85e2a7880b1369 0x9ce2ae8177177d) (w 0x9ca13cc8a91369 0x2efc0c382170352 0x9ce2ad886f0aba 0x22dc061c0c302b5)) (q (w 0xc240f980a1015e 0x15742a7855b10de 0x45608a87be815f 0x9cc1d18041015d) (w 0x2be02d829b0612 0x9e41f380410229 0x1564454889f103a 0x15742a3854f0a2e))))) (q (q (q (q (w 0xc54359411580b6 0xe14055872d02ea 0x20444918859127a 0xa4c055880e82eb) (w 0xfb40ba863f130e 0x1c541cb84591606 0x13c3cb89f30c22 0x2c9c03f86dd0db6)) (q (w 0x145c392404f8786 0x5d62a7855d0fca 0x36c079856b0f79 0x1a942818aa30eaa) (w 0x145c02781750856 0x157414d87e50af6 0x16c02083e70a9e 0x2d9c37c8714809f))) (q (q (w 0x221c3e1863f0526 0x15ec2a7804f1006 0x16c02083e70536 0xa4c1f082a2809f) (w 0x1a3c02787b50152 0x10c1f38041007a 0x15e42a7855d0d4a 0x156c437805b0536)) (q (w 0x1a9404b8115015e 0x104061404f8ab6 0x230445b881f030e 0x16c14d855d009e) (w 0x61c0d48216809f 0x153c0f98041177e 0x156c35286d48083 0xd8c0b64097936a)))) (q (q (q (w 0x13c04b83a30086 0x15642a7805b0082 0x104027835f0aba 0x1112020c05b0aba) (w 0x15f430583690ab2 0x228a020cc230082 0x2072021c8f70266 0x20c41898a7f0b36)) (q (w 0x145c35285090cb2 0x1a440d87d7104a 0x1a42cc886f06d2 0x1a1404587da809f) (w 0x27240c4818f1116 0x14043ab87530dc6 0x1a42cc886f0a2e 0x15e4020836d009e))) (q (q (w 0x153c2a3854b0afa 0x117c2ae855b0ab2 0x17ba02dc55b10de 0x1fcc4588097834a) (w 0x1dbc45140a99026 0x6944858a7f0626 0x223408287e70cb2 0x2be034886f100e)) (q (w 0x4cc02d845f0151 0x21bc28b865914fe 0xda405780690b32 0x15e4020836d009e) (w 0x153c2a3854b0afa 0x1a942ae855b0ab2 0x20fc22f809680b7 0x16c1ad87a504be)))))) (q (q (q (q (q (w 0xdb40278369015e 0x1a94034886f0b32 0x145c2ac855b0aba 0x15f42a585470a9e) (w 0x952027c0410af2 0x156c43781330726 0x157402786050a2e 0x16e2ac854f0082)) (q (w 0x97a04bca650311 0x117c04b813f06c6 0x145c2ad805b10de 0x1042ae804f0c0a) (w 0x156c43740978a9e 0x18443a787f08153 0x1f8c4da86170fde 0x25c05480e50fd6))) (q (q (w 0x2efc2ac80410af6 0x1d3c48440978aba 0x240c4da862d0c22 0x15642bd809711b6) (w 0x23544ba8c1e812f 0x25e04b857b0066 0x28441240a986be 0x22343fc88a28143)) (q (w 0xc24050805b100e 0x1a9411f894d0b32 0x13c30285790ab2 0x25c2a780410aba) (w 0x25e2ad80a910de 0x1f9c485809f1119 0x284021805b100e 0x18142ac85990bb6)))) (q (q (q (w 0x153c020855d009e 0x25c2ad80a910de 0x9544988928813f 0x13c302855900b6) (w 0x2a42a780410aba 0x1f9c0bb87e0815f 0x18142ac80af01ca 0x153c020855d009e)) (q (w 0x15aa057c55b10de 0x1f8422f85010eaa 0x36c0728a530fce 0x30e021886f0c0a) (w 0x30c02d85231175 0x156c2ae86a5015e 0x13c020854f0a2e 0x27c04b85590152))) (q (q (w 0x20c418c80a080b7 0x16c30287d7103e 0x13c054886f012e 0x156c2ae854f0082) (w 0x16b447440418ab2 0x129425c8427110e 0x117c43b8bf90a0a 0x16e64d88da809f)) (q (w 0x3940274097809e 0x1b7c4e486dd13e6 0x13e2ad886f1542 0x1f8a04fcbbb0b55) (w 0x17841f940a19936 0x100c07880ed00a6 0x95412683490a0a 0x1b6c38389a90c4a))))) (q (q (q (q (w 0x117c40181a9108a 0x313c0de405391b6 0x15642ae8be10136 0x28f404f409b910e) (w 0xca04fc9c71826 0x1c541c382930136 0x21bc40181a900a6 0x15742ac80430ab6)) (q (w 0x2efc50484971936 0x1fec05340538aba 0x280c1b685f71776 0x156402089e3140a) (w 0x235a04dc0530aba 0xc4c47440a9855e 0x1a143f1838b0ff2 0x200c443889f1112))) (q (q (w 0x14c034855b10de 0x1c244f740af8136 0x2262076c6dd0187 0x1a4076888d17f2) (w 0x110c078c6df1392 0x1414214818e822b 0x117c07889250722 0x45440388130ffa)) (q (w 0x31d4204411580d2 0x24941f782550fde 0x1f743f9845f01da 0x10c43781150fce) (w 0x1a42cc85590136 0x3014057855b0aba 0x1e9a08ac0530716 0x69443e89cd0852)))) (q (q (q (w 0x1ffc2a8888308be 0xe2c08a87df1146 0x10c034855b10de 0x2bc2ac855d0136) (w 0x13a08ac053180a 0x1f7c45187ff034a 0x15742ac809b0086 0x183a099c053180a)) (q (w 0x5d65d68581054e 0x5d407886110609 0x16642ac804310de 0x156c2ae8069180a) (w 0x10c30887f08087 0x301405781150266 0x14c052809b00a6 0x14ac59f83ee8087))) (q (q (w 0x60439482c308be 0x13e441f81050fb2 0x29c005800d000e 0xdb41068be71816) (w 0x1044e386a506d2 0x14c034855b10de 0x2e02185590136 0x25a021c22b031d)) (q (w 0x27cc2ad886f0ab2 0x14e36f89c90dba 0x14c04bcc9b0a81 0xca029c5590aba) (w 0x223403488bb10a2 0x21bc2ac85410296 0xca04dc55d0ab6 0x22440c7836f1712))))))) (q (q (q (q (q (q (w 0x156c43780530136 0x10a029c00b0aba 0x1292021c7e70296 0x27cc4e48505084e) (w 0x117c02186dd0dbe 0x14c3f187e70296 0x10e2ad886f0ab2 0x21bc02180e50141)) (q (w 0x10e2ae8bbf0ab6 0x1f045dd845105fd 0x6bc0d6840f118e 0x1bfa029c041138e) (w 0x1f9c0a58a430186 0x10b41c8890a8137 0xb0c068896b0296 0x14e2ac861100a6))) (q (q (w 0x22dc2a081af009d 0x1bf404d805311b6 0x10c2ad886f0466 0x1b9a027c55d0ab2) (w 0x20c44f18a0518ba 0x156402788250fae 0x156c43780430082 0x13e005836f0aba)) (q (w 0x18aa029c5f31825 0x184446387f1127e 0x15642ae888713c6 0xa1453983288137) (w 0x156434f809b013e 0xdbc0218041138e 0x1a8a021c00b009e 0x10e020804317e6)))) (q (q (q (w 0xa142fb86530651 0x185c30888ad115e 0x227c02089c70a7e 0x2d3c43b404f8086) (w 0x13c2a884150137 0x1f7c437889d035e 0x294c2ac88a3103a 0xdbc2ae855b0086)) (q (w 0x9143b840438016 0x2cc4ef83030486 0x1e461185cf0bee 0x1044e38559013e) (w 0x2c1b9804303ca 0x334239404f8b7a 0x27e06b812d0932 0x181a052c3710015))) (q (q (w 0x1a9434f84190996 0x104443a8a3c815f 0x15640578937014e 0x29402784ed0b26) (w 0xdcc02181e50082 0x11404f40af8016 0x114422580070cb6 0x156c05781311502)) (q (w 0x13b42c989c70ab2 0x79402080a5009e 0x2e00583730086 0xd044e380c702d9) (w 0x1f0c03e80328087 0x177c09f81a908a2 0xd9402188b71006 0x20845f98a5f06b6))))) (q (q (q (q (w 0x15642ae888711b6 0x10664d800b0082 0x10e41781a91021 0x2e00583630081) (w 0x34c1dc87210d8d 0x47c23d82d50072 0x1b7c06086cd023a 0xe6263818d0f0e)) (q (w 0x1b7c00a86cd023d 0x38c4b5818d0072 0x200200ac313098e 0xc4c18c87fd00d2) (w 0x1063388c428073 0x102022c06d116d 0x16c44744041865a 0x128c211895c809f))) (q (q (w 0x1b6c3ae86df1392 0x21dc4fa8a4880db 0xe43ea407d88be 0x26e42df84a08073) (w 0x1064558409f939e 0x60c15240a5977a 0x3061138652815f 0x232c4c38629118d)) (q (w 0x1c44340864d0b8e 0x30e21884cf0f3a 0x20c063c3cf0169 0x47c08e82f30032) (w 0x1b44382897d0312 0x15c420280c30dc6 0x210445a88bf0aea 0x38c2b380d5099e)))) (q (q (q (w 0x25f414782f28107 0x20c3b386e30e0a 0x23243f080e30066 0x210a041c5db110a) (w 0xad2061c0f90206 0x29b206acb6f12ea 0x2d5424e40f18cc2 0x19bc09440f98bee)) (q (w 0x1f3c0d9882e8207 0x23443c94105918e 0x234208ac8c10f82 0x6bc0d987b10f9a) (w 0x20c40f4115822a 0x1584614869c8107 0x1214096412982aa 0x24045f188f0825b))) (q (q (w 0x20c2099c5a50b3e 0x23ec48587f317da 0x5de42f84b682eb 0x2c8a096c48b0259) (w 0x2c48341818d06 0xe453c87d48307 0x61e07f878c8073 0x6961068be716e5)) (q (w 0x6a62eb86c50d1d 0x13fa0d6c3190f59 0x76453141b38986 0x8ae2b18ba2842f) (w 0x67c0d081d102dd 0x8aa0b7c563021a 0x158c437419f83a2 0x36c07481a10457)))))) (q (q (q (q (q (w 0x8fe26784628467 0x6340c4807b1509 0x9362ac800080f7 0x172212ac5e70ff5) (w 0x8841e3843d0bea 0xdc27982f3047e 0x1b4426080e90626 0x1d744e787670e0a)) (q (w 0x114a01bc51b0246 0x8fe2ac834d14da 0x316c29b8c7314d9 0x133c01a42738ab2) (w 0x163a01ac1c90632 0x5ec09a427986ee 0x2dbc13b80d482f7 0xa0618982f281ab))) (q (q (w 0xa1627b89af05a1 0x273214dc53314b1 0x91c43342a38846 0xa9e0348868854b) (w 0x170215fc1411001 0x1a1a168c6390bc6 0xd1216ac4b9067a 0xa0e1618b650506)) (q (w 0x1f42172cb250f79 0x3a444b42e99932 0x1a444442ff8fe2 0xc0c03488648607) (w 0xbfc4b682fa8607 0x107425e42fb922e 0x218a182c00b10c6 0x94629c800b04a2)))) (q (q (q (w 0x44c18ac0270121 0x44e0348609187a 0xc1e034821f060d 0x3162194c0e30141) (w 0x17ec3ad432d8a72 0xd360a086e4867b 0xdde159845104f1 0x30121c8c0f310dd)) (q (w 0x1a942574393855e 0x231445b43978966 0x273c4b485fc8747 0x3cc3b3875d0dc6) (w 0x236c477889e8773 0x7f428443c38c3e 0xccc32f8c4a83fb 0x156c10f80528667))) (q (q (w 0x29a029c79f0742 0xccc2ac8053067a 0x15fc3cf81310d4a 0x28f42088c1280a7) (w 0xefc11640a78ab2 0x87c63e83fb0006 0x156415a80a70be6 0x156c35286370c6a)) (q (w 0x14c31b87351346 0xe841d2879f0262 0x2a02029c57f0d4a 0x221a053c57f157a) (w 0x15fc54180a7128a 0x14e02986a50016 0x14c053c4510b79 0x156c352820080a7))))) (q (q (q (q (w 0x8063ad8c128263 0x1a2452e8ae30c6e 0xcce19c87c2845b 0xcf6504861f1042) (w 0x17cc5de85fb043d 0xcf44508820877f 0x156c019861f10de 0xcf618480530aba)) (q (w 0x222444f89531005 0x326c1e3c8210fc6 0x1574029835706d6 0x196403c833d00d2) (w 0x15fc2ac86a5067a 0x16f2029c0a70b06 0x1a9402982e7045a 0x49410040538afe))) (q (q (w 0x15fc34786370c62 0x1a3a100c0530d4a 0x1a942bf8053128a 0x1382029c201110e) (w 0x326c44482018de2 0x21bc029800b0296 0x156402d86010ab6 0x22dc4778032845b)) (q (w 0x236c2ae80690cca 0x125c11685591936 0x29f4605422d8c02 0x1a2c1ac88b6867b) (w 0x1b6c4f9871514aa 0x1eec11685fd0dba 0x22242ac805311d2 0x27ec410855b10de)))) (q (q (q (w 0x326c443800b0066 0xd6440143e18aba 0x20841f08665034e 0x8b42ae87bb1936) (w 0x1cc06d805c834f 0x160c2bf86a50cf6 0x1f0c2ae8821045a 0x5c40d38069116e)) (q (w 0x1ce07281ac80bb 0x200c378845f0f5d 0x2c475855d1042 0x156c46c855911b6) (w 0x5c41b0805c82e3 0x23a445b80730fc6 0x208447588db11b2 0x156c00585590aba))) (q (q (w 0x69c034822d00a6 0x187c15340539936 0x14e053805280bb 0x8d4161830b064d) (w 0x10b42128ab2814f 0x394261806d031a 0x68447e87e280db 0x1f8a0b8c0db0466)) (q (w 0x69e47e843b01d2 0x6b6378827d1725 0x1bc4116c3b31725 0x3c60788c608467) (w 0x304a193c5630969 0xece2ee89370b96 0x1474260849f0245 0xf9e0f8832887c3)))))))) (q (q (q (q (q (q (q (w 0x1a5a1f6c9351541 0xfbe3268a2d0816 0xfce3c0805318c1 0x5ee55b817b0b25) (w 0x9c451e8a571825 0xe0a205c6150807 0x112418882838506 0xd14382871f0066)) (q (w 0x19f21c1c2c30d76 0x14cc18885690c96 0xe0c1a8879d1272 0x18ec2e383630436) (w 0x103c20582770c06 0xe0e1b1869106da 0x1a9c093824d0119 0xdcc1b18bbf01e6))) (q (q (w 0x18ec13885eb0b6e 0x100c301829b0c96 0x102c13b821b0706 0x21bc268836d0066) (w 0x18ec13885eb0b6e 0x9dc1c184030c06 0x49e2af84ac811b 0xbb4019861f10d9)) (q (w 0x9442688158881f 0x49c207808d0346 0x16e414d83ab0912 0xe0c2f580c10b6e) (w 0x9c420182390c76 0x102c113837304ee 0x236301821b06da 0x250c2f585b70d4d)))) (q (q (q (w 0x308c13b82711742 0x326c11140c18c06 0x3040058373024f 0x72c50440c186da) (w 0x6fc09c803282b3 0xdcc1c582190016 0xdcc1c58126837f 0x27c44b241278182)) (q (w 0x6fc09381a318b6 0x304a060c0c10436 0x28f418b88ab0bfe 0x24cc1d9863a824f) (w 0xc34188829308f2 0x1c541c283870616 0x27bc38587070f0a 0xb744618853123a))) (q (q (w 0x180c1318693062e 0x2341b683730182 0x22ea093c1270586 0x15cc45241bf857e) (w 0x192c35185171226 0x1c744a889990cfa 0x15bc44e83850e32 0x88e31d85c71162)) (q (w 0x27bc2b9844111fd 0x1c5438e87071332 0x15cc0a08c628473 0xe1444088bb1002) (w 0x50448542398472 0x27bc0df86d90622 0x251c2b987670d76 0x145c48982ed0472))))) (q (q (q (q (w 0x9dc23b84310446 0x2341b9861506c6 0x180c060836d024e 0x19f20dfc2ed0436) (w 0x23a445b821b9622 0x171c64d822390da 0x49c30a82770c76 0xbb430180c106da)) (q (w 0x3060df85690c96 0xbba093c3110435 0x4d20dfc2f1044a 0x1f201dc3230076) (w 0x50407489970236 0x1fa40dc88088237 0x28209ac24f0f92 0x16720a0c55d0002))) (q (q (w 0x233400f41b98ac6 0x89646d88450437 0x8e630682fb0c22 0x8e414e86111051) (w 0x93e02f823990de 0x68c2b180690b5e 0x15840e88a1f03ae 0x187c11242638aba)) (q (w 0x28fc43985dd044b 0x98c2e58033060e 0x157433485af143e 0x68c2b1886f0ac2) (w 0xda419881d703a2 0x1e45f087fa84c7 0x15842de836d0066 0x5c428b807c84e3)))) (q (q (q (w 0x200c46d889f1112 0x235460f861f1776 0x158c43785610066 0xd6c39f881904e2) (w 0x7442b180690aba 0x1f60c8819503ae 0x1efc3ef864d0aed 0x22cc3ff889f114a)) (q (w 0x109c1f041719162 0x22643fe87dd0366 0x82c5568889111e 0x287c2b1886f02fe) (w 0x93a0c8c5610aba 0xaa41df4195943e 0x6ce16c81a50f32 0x15842b180690329))) (q (q (w 0xf745a241958aba 0x12040d982a90c76 0xb640ca81a50b96 0x15742b185af04c6) (w 0x75c0ed81d10346 0x1a403e86a50b4e 0x1f0c01b88e8832b 0x236c46e87e311d6)) (q (w 0x6540c8861f0c26 0x76c0eb807d0066 0x15842d781a303a2 0x158c034886f0aba) (w 0x21bc1a88224806f 0x30bc0198a1f0f56 0x15742b185af0066 0x1f62ae81350ac2)))))) (q (q (q (q (q (w 0x4d616c83550a85 0x24640c8c64d0a41 0x229448a8357026a 0x1fa422f811b0c2e) (w 0x23fc46e88091236 0x287c2b1886f1222 0x1a454885610aba 0x46c64d80fc8237)) (q (w 0x18542a182528237 0x1a945d982d90b96 0xdc53e855d0ac6 0x65611988e8806f) (w 0x206401983090c3e 0x8e41598037166a 0x287c2b180690b5e 0x46c03e85610aba))) (q (q (w 0x1f61ab8134806f 0x246403e834d1149 0x117c30b89150322 0x2374404891b0fd2) (w 0xdc48888ff111e 0x287c2b1806910de 0x157400085610aba 0x23a437886e6806f)) (q (w 0x2a3403ec61f11b6 0x1e208dc86f13a6 0x46c16c836706d6 0x158401b80010066) (w 0xde2b180690aba 0x4d6611815d0b79 0xdb409a836900f1 0x69201bc0370ac2)))) (q (q (q (w 0xeaa09acbd90c2a 0x2a0a0d9c4f1014a 0x2ac416a83a90eb2 0x82e43788190b96) (w 0x136409283210269 0x89641488dc826b 0x892119c7b3054d 0x206409a82c90c22)) (q (w 0x308413e42398d4a 0x1f0c474801f006a 0x236c42288cd0fc6 0x235430f8351183e) (w 0x30bc11981c50b5e 0x8e435288d5026a 0x15842b1822b0066 0xd62ae803711fa))) (q (q (w 0x82c11286110539 0x21dc3a28a26826b 0x22243e181a7061e 0x187c46d88b70fc6) (w 0x21bc0198c2f026a 0x15842b186a5006a 0x157401b88fd038a 0x2ac41d481b2806b)) (q (w 0x2ea42de81359432 0x158c01a84f50d4a 0x69201ac55d11fa 0xea41b9866307b2) (w 0x3545dd880317c2 0x7c28b851d04fa 0x187c60f8845119a 0x1a945d485af06a2))))) (q (q (q (q (w 0x69e61781c5039a 0x8920d9c56318cd 0xaec0d981a70c3e 0x23f42b0856302fe) (w 0xcc01a855d006e 0x4e432e80bc806b 0x9f43a440bd983e 0x20a405e8a090392)) (q (w 0x3a40e6861f11ba 0xcc43786a51752 0x15842ae817f13a6 0xcc2b1803511fa) (w 0xcc54685bd006e 0x72428b8748817b 0x30d446d88dd14be 0x3a4504861f17c2))) (q (q (w 0xcc4378a8d0182 0x46c0a088d51032 0x15742b18033017a 0xd447e80370ac2) (w 0x200c1b98c34817b 0x7c28b851d14be 0x211446688dd0392 0xd4430f8be111b6)) (q (w 0x246200fc8190b5e 0xc6419741a7991a 0x23a437881c904fa 0x319c00f861f11ba) (w 0x6ce155848e803f 0x7c46a844f077d 0x8cc2b188fd006a 0x15842ae8037017a)))) (q (q (q (w 0x71415588d4838b 0xbc0f341c5806a 0x73615b8c370476 0x172c15882e30349) (w 0x8cc00f8ba9039a 0xdc47e8035017a 0x1a942b085630aba 0xbe42f941cd838a)) (q (w 0x73446a848f089e 0x15842b1801f038a 0x2f4119803511fa 0xcc4e9855d006e) (w 0x326c470401f91fa 0xde2ae8790806b 0x1a0205ec0350305 0x1d420c1c4a113a2))) (q (q (w 0x64a0e2c94b0296 0xcd44cf4193806a 0xb7c2fc8494839b 0x82e18b8c1483cf) (w 0x82a0f3c36b03cd 0x19ac0f382a906ce 0xd405741e78cde 0x79c10a8c13015f)) (q (w 0x19bc335831b0e7a 0x9041b58c1c83cf 0x3072105c6690e7a 0x19d41c5836b02d6) (w 0x18ea0b5c0690416 0x1fec2db8be70552 0x5ac2fc80af147a 0x226c58b888c815f))))))) (q (q (q (q (q (q (w 0x5ae4e9807d111e 0x82e1d283f50d6d 0x2be0f38367015d 0xaa415783671839) (w 0x16dc53741e78c5e 0x18e40f385e90cce 0x2bc20d84170826 0x2be3538035073e)) (q (w 0x25520f3c0350755 0xd429e422b806a 0x90601a8a708473 0x29ca127c0351589) (w 0xd455b4253806a 0x3601a800c84c7 0x124a003c035000d 0xd442b4271806a))) (q (q (w 0xa7601a86528537 0x1ce2155c0350979 0xd44c942b7806a 0xafe01a8b308577) (w 0x2e7a16ac035088d 0xd45fa42d9806a 0xb7e01a8bf685bb 0x57a0f0c03503c1)) (q (w 0xd4536415f806a 0xbbe01a8b0a85db 0x5b2163c035058d 0xd4192416d806a) (w 0xbee01a83f285f3 0x21fa183c03510c5 0xd4468430d806a 0x3de01a80f6862f)))) (q (q (q (w 0x9ba18dc03506f5 0xd44b1426f806a 0x83601a820c864b 0xf2a197c0351311) (w 0xd41914331806a 0xcd601a86328647 0x14c21a6c035125d 0xd42d54351806a)) (q (w 0xda601a854c86c7 0x8fa0d2c0350349 0xd4139423f806a 0xdb601a8c5a84e7) (w 0x3c2182c0350609 0xd409840f1806a 0xdee01a86fa8263 0x5ea128c03504a1))) (q (q (w 0xd401d417b806a 0xd601a81348077 0x47a09ac0e90501 0x31e202811d018e) (w 0xba140c2eb1789 0x864336832105be 0x21ac30f88cc805f 0x246c1ad88bc85bf)) (q (w 0x25604a800685d7 0x29d412785cd0b85 0x19bc57483bd07d2 0x14c15f81a8849f) (w 0x170a0d4c5d70d4a 0x1a941958229015a 0x55419740ad8ba6 0x3e607c8bba82ab))))) (q (q (q (q (w 0xeba017c02f0129 0x130c2ba4095803e 0x272421184f28453 0xee44f143218dbe) (w 0x3e41b1432b8aea 0x19bc1ed856c81f3 0x3c62ac80f086c7 0x1fc21c1c9610cfd)) (q (w 0x245c0db88f900da 0xe960d787f0873f 0xeae07181af0d79 0xcac190842512f9) (w 0x6c44638069112e 0x239c3f8839f0592 0xb2648b88f9105e 0x143c105846b03cd))) (q (q (w 0x2cb42514321856e 0x17f2195c423084a 0x2daa1cfc26d1262 0xb7c35743b38f06) (w 0xf6616f86b08797 0xe721edc2df102d 0xb7c393439d85be 0xf8616f884a87bb)) (q (w 0x1aa21f9c2df0e59 0xb7c57e440385be 0xc0616f83008817 0x3102207c2df187d) (w 0xb7c00b441185be 0x104e16f8c56802f 0x12ea05ac2df0169 0xb7c125441585be)))) (q (q (q (w 0x1ee16f807a8497 0x31a1f7c2df07dd 0x1a45dc40c785be 0x4860bf812085bf) (w 0x85a20bc66916e5 0x1a411942178aba 0x10662ae85c48467 0x692183c00b060d)) (q (w 0x156c1bd41a58cd2 0x1b60d8806c86f7 0x7ca16dc67105b5 0x2bba08ac977022a) (w 0x4ba20dc0f30e5e 0x1214245812d159e 0x170c1d683d4825f 0xf8620183e087ab))) (q (q (w 0xb16178864f058a 0x2b3220ec31116b1 0x72e04c8bcd0396 0x2c72214c1d9047d) (w 0x404022442b8016 0x187c50483c305b6 0x156400280690066 0x1aac2ae8bbf0aba)) (q (w 0x17445b40058066 0x200a16dc06900bb 0x208453387af06c2 0x1574005861f11d2) (w 0x4040af8c8908be 0x106002800b0082 0x1cc4748481005d 0x187c44388210fc6)))))) (q (q (q (q (q (w 0x157400580411912 0x319c16d800500a6 0xcc2ac80750ab6 0x1f8c03988e8800b) (w 0x289447588d911b6 0x1aaa017c0691412 0xe92002c033000a 0x15c1a340418c22)) (q (w 0x7843f84057868a 0x4140db81af122e 0x10e463882f0086 0x2d2039c83b0d35) (w 0x15d41e780110a32 0x266408f811d0ae2 0x2b4c02887030d9e 0x38c0d8896b05e2))) (q (q (w 0x440a480c680a3 0x6244be85710aea 0x1b3c3708999023e 0x2b22008c0e30362) (w 0xe740a485190c82 0x34c36386c90806 0xf4c00980b70906 0xb5c0d8811f023a)) (q (w 0x14641e682c48027 0x15c42ba81490032 0x1b6c3b3818912fa 0xbcc00986cb0da2) (w 0x1e6c38187110d02 0x6c407180510022 0xc4c3f14011899e 0x15642c7401391d2)))) (q (q (q (w 0x1a5c3ca87108033 0x17c447588e90de2 0x1a408b833f0ff6 0x14419b81a480a3) (w 0xdac3748a7d06de 0x184c30f88e70566 0x187430f88e30066 0x1a454880fd0066)) (q (w 0xcc30f81170346 0x187c3e181c91412 0x224a028c1c70066 0xdac1b38c0b055e) (w 0x284019861f11aa 0x7340fe407580a2 0x1940d1836b06ce 0x6d441740658ace))) (q (q (w 0x1d403286550f9e 0x200c0e087c280cb 0x19603280330c3e 0x1d603281590f75) (w 0x430f8a391005 0x211a05ac0f50066 0x54440140b79936 0x2dc0a080330c3e)) (q (w 0x2d605081a3016a 0x70c05a814116e1 0x159c02880a11412 0x326c28940b580ea) (w 0x3d6638867e81a7 0x3f6052829b14b9 0x16f42e5831d0289 0x40636986930d4a))))) (q (q (q (q (w 0x16f4052829b0249 0x12a407c860e823b 0x40408e8c13147a 0x2e8458e41018abe) (w 0x180c106411d8b96 0x87c169841702fa 0x1d7c4f08695023a 0x17c432582e70ae6)) (q (w 0x2ac45de80fd0862 0x2b4a07ec1010da6 0x3f42de410181c6 0x9f41b8880281fb) (w 0x186c273411d8abe 0xc9208fc27d0952 0x2354355827d014a 0x3f4019861f183e))) (q (q (w 0x12e414040fd8abe 0x62436d875d0ae2 0x1e4165888901c6 0x50601986ab0b96) (w 0x90c15284a70249 0x9dc0a041458d4a 0x1aac3f1802d028a 0x157c21080330002)) (q (w 0x16f407e833b0ab6 0x1b4c3ba88ea805b 0x200c1ac8365116e 0x49425385c28283) (w 0x90c11d82470da6 0x5042de41458d4a 0xcec016813f1936 0x158c2af8096805b)))) (q (q (q (w 0x1b8c16381bc812f 0x15c42fc8767163e 0x158c25c84d30536 0xaa445b413f8abe) (w 0x297417383c300f2 0xcc60f813f024a 0xcec2af80970842 0xb407e85bd028a)) (q (w 0x157c02d402d8da6 0x200c1b98078812f 0x157c30f827d023a 0x25c016851d0066) (w 0x21cc07e85bd028a 0xc4c080402d8ab6 0x25e2ad887280f3 0x1e207ec3410785))) (q (q (w 0x8cc44480798586 0x1f8c474854101fa 0x157c01980010c3e 0xb419d855b0ac6) (w 0x25fc13640fd8682 0x13341f0410193de 0x15cc200805508ba 0x62c5818abb0ae2)) (q (w 0x147437087551332 0x443c87e280ab 0xb447480970ab6 0x47664d8069116e) (w 0x4c07183790021 0x222400087e303ee 0x237c42288e9023a 0xb419d855b1936))))))))) (q (q (q (q (q (q (q (q (w 0x462af805b012e 0x326c13e83651005 0x125c008805b0a3a 0x462af809701fa) (w 0xb72016c2b111ad 0xd7446b863d0192 0x3f62ad80008193 0x3f404b81b10141)) (q (w 0x1443eb411d8022 0x4404b80fd023a 0x19bc2c540118ac6 0x114446a40978022) (w 0x47633786aa81fb 0x162209fc0110d4d 0x50612f85090356 0x79a0a2c075185d))) (q (q (w 0x47409f41498776 0x5dc193411d8066 0xc4d5413f8022 0x181407881f282a3) (w 0x5660288c2e81e3 0x9042c683d705dd 0x1844082415f8022 0x5de0088994820b)) (q (w 0x4fa0afc15f0635 0x23f45b8413f877a 0x128c1e2857482fb 0x6d62948411082a) (w 0x10c40dbc9990451 0x108c21289fc837b 0x2e0a0e0c3b90452 0x5cc37841c38eba)))) (q (q (q (w 0x1f8c46e818110f2 0x9342ac801111d2 0x235c37883a682e7 0x30d40c0cc0b0562) (w 0xce43e189a702e6 0x307c35588e90632 0x6c4008822511aa 0x2374025824d0fc6)) (q (w 0x1a94171404b8ab2 0x8f421883d482e7 0x5cc605814d1072 0x1aac00888d90d4a) (w 0x237460f88d5134e 0x53612687e30ab2 0x23a426089a70301 0x520b9c01111b2))) (q (q (w 0x6344fe86db0386 0x4c0b980810f86 0x307c46a804b1112 0x13040bf88eb0b5e) (w 0x23740d8811711d2 0x4446c80e50ab2 0xb7c18c88b6802b 0x14c31f807d0f5a)) (q (w 0x235400a88db0aca 0x2364072817f11d6 0x81a00ac8e90022 0x7940bd86b900d6) (w 0x222444f80f7151e 0x179447787e31006 0x23a400a8b4109d6 0x170416888b70cca))))) (q (q (q (q (w 0x2043e18093075a 0x90c0d4804d0066 0xa9411d80a9048a 0x302c61186d30562) (w 0x208400588eb0d4a 0x156446d845f0aba 0x9ec149801111b2 0x221c02986390c7e)) (q (w 0x200c2d482ee802b 0xad43d781ef05f6 0x98c10a8069063e 0x1a540f28c528097) (w 0x28ac3aa87a30d16 0xc42ca86430f12 0x307c02682630096 0x208400588eb0d4a))) (q (q (w 0x156446d845f0aba 0x18fc13d801111b2 0x221c02986390be2 0x2bd2025c015042a) (w 0x1a9410f8c130572 0xb6a035c00b0022 0x6443d688890632 0x1aac02587e301ca)) (q (w 0x23ac47486f10066 0x117c2ae88210016 0x4446c855911b6 0xd3417386888097) (w 0x1ac026804b04a6 0x563528887002a 0x1a94344865f1505 0x136008886e8097)))) (q (q (q (w 0x1ae0088c9b0449 0x52c0e284270835 0x24e48588e908be 0x1342d984c70141) (w 0x542e587768153 0x2a40358c9b110e 0x12c2c2803280d7 0x2a651780328097)) (q (w 0x1592041c0831179 0x7c2a940f78022 0x3dc00f86d2822f 0x23a4036883082e7) (w 0x2fcc579417b9192 0x1c7c51141818632 0x60421882290ece 0x606034856102f6))) (q (q (w 0x6040d4c87b1639 0x1a42b0817b0632 0x4418c83ff0592 0x1340b9856102f6) (w 0x8cc439806900d6 0x252c1b288b082e7 0x1d243718813034e 0x20c4074874d004a)) (q (w 0x242c44c811702ea 0x440b9886f00d6 0xc4c64d81ac804b 0x304c307889501f2) (w 0x9407b801f147a 0xbaa012c17300d6 0x27c4528715070a 0x166418981910296)))))) (q (q (q (q (q (w 0x223c22f83ed0dce 0x23fc04a88271232 0x5cc437806b004a 0x70447440258022) (w 0x2a4208bc8991062 0x942b081170626 0x1ac008817310de 0x220c0e0889e82f7)) (q (w 0x8a406385708303 0x51c36789990036 0x237c42287031552 0x256452182c300f2) (w 0x16640c08a910382 0x21bc0128561022e 0x5ec035801102e6 0x2bcc0de871c8037))) (q (q (w 0x6a461185f704da 0xffc03682c91112 0x21bc0128561022e 0x5ec035801102e6) (w 0xd6c1ac819480db 0x1b454881c1116e 0x5cc437806b0036 0x1c0a00dc17b0022)) (q (w 0x25645218423036e 0x158400d8bbe80db 0x10b4554401b804a 0x21ca012c9590586) (w 0x564019401b8036 0x1b8c054401b8036 0x5d441888e90e9a 0xc6402e85da8153)))) (q (q (q (w 0x21dc53c890c80bb 0x2082063c74d0f3a 0x1564008861f005e 0x1b8c019855d0016) (w 0x2a4005805d018e 0x6c2ac855d009a 0xbe034801100d6 0x2a4401780e5177d)) (q (w 0xbe00d804d0aba 0x156402ec07d0065 0x6c026802f0016 0x1a464d8044805f) (w 0x2a4203ec01b0aba 0x2c2ac807d00ba 0xbc008886f0036 0x1074250401b8142))) (q (q (w 0xbe4a887011392 0x6cc09283df179d 0x6c00886a50902 0x1f60bf80f680bb) (w 0x2a601983c31411 0x187c46a85cb0029 0x1b4c03e801b0066 0x1a942e582e280fb)) (q (w 0x31e01988d50036 0x1744d383090665 0xeaa02ec01b0b96 0x6940568889061e) (w 0x235444f80c700ba 0xcc504861f183e 0x6c008886f01ca 0xd207bc07d0ab2))))) (q (q (q (q (w 0x23542e5814d056a 0xd7c02580330c3e 0x6c00882150432 0x4e40a640358ab2) (w 0x222418783390f86 0x39402e81a5015a 0x307c46a88d90b96 0xd40198a090c3e)) (q (w 0x156400d801101ee 0x2efa01ac6d300fa 0x241200fc035003e 0x1a32025c61b0f72) (w 0x37c07380590806 0x117c43b84ff13f2 0x4cc02588450332 0x273c4d48a2b13c2))) (q (q (w 0x1d9c3ae875f0e3e 0x3e408f84a90ae2 0x183c2ae8561012a 0x280c47a8c1302f2) (w 0x7c51e803500d6 0x6bc0bc40358022 0x1441d7855d1406 0x2ea00fc035003e)) (q (w 0x16f201acc0b034a 0xefa010c01b0042 0xe2c24082a905c2 0xd42de80110d4a) (w 0x7c00d80c70042 0x20d200dc0a10da6 0x6a00fc3b90656 0x3cc4ed40218002)))) (q (q (q (w 0x12e0798110806b 0x164a02cc4b90b25 0x8202ec4ed04e2 0x9bc064406b8856) (w 0x200c0ab82dd06ba 0x173c2e586f10f5e 0xcc054861f002a 0x117c00580530ab2)) (q (w 0x84002806b009a 0x24c458406b8b7a 0x1bc4111407d81e6 0x326c00a85c70b96) (w 0x16f403580210016 0x842ac805b0da6 0xfdc038841e80d7 0x7d417d80e10bf2))) (q (q (w 0x173409882ef063e 0x541d1839500ce 0xcc30f88d50cca 0x1574029801b0d4a) (w 0x308c010800500d6 0xbbc02c40058da6 0x173443688e90306 0x541d1805d0b8e)) (q (w 0x14c00d861f11aa 0x3cc0d180210016 0x13403580051522 0x1b4c026845f0066) (w 0x2efc010855900b6 0x101a002c0210aba 0x174398813106ce 0xcc008886f0726))))))) (q (q (q (q (q (q (w 0x14c126800511da 0x235400d80010016 0x1cc4098400b8066 0x2354029801b0726) (w 0x4019800b06aa 0x6369801b000a 0x22c44188aa50fa1 0x2e3608926800b)) (q (w 0x1de2008c9ef1131 0x5638a87bf0db6 0x222200dc00116a1 0x8645b88e904da) (w 0x21ba026c0010d4d 0xb0c068805382ee 0x227c2a0888910da 0x12a02ccc9b02fe))) (q (q (w 0x6c02c405b8982 0x144c18b83a280b3 0x176000817f008a 0x225a02cc0591936) (w 0x1642d8814b0202 0x40444440678c22 0x10dc0a5806711d2 0x1643e280590036)) (q (w 0x1640bf804280cf 0x10e32a800100ce 0x34436e86790765 0x2792025c04b12de) (w 0x15ca021c0590086 0x104202cc4330a52 0x1f2c0c48ad70816 0x1b6c4cc85730f6e)))) (q (q (q (w 0x1c74212808900fe 0x19e1c3898f0e2a 0x3542a283a90cc5 0x741e5406b8bee) (w 0xd0c0ff82910ed6 0x143c22b86470c86 0x263c09b81470286 0x1bdc36d85dd0316)) (q (w 0x41c387151456 0x1d0c0da80a2803b 0xd240c2840b0eda 0x149400e8087051a) (w 0x27844cc86990a2e 0x1c7438389cf1456 0x13f41c387150e2e 0x3bc1e5401d8bba))) (q (q (w 0x23745e5880280e3 0xea45ae861f0a2e 0xcc06a806b0862 0x89c2fb8a510526) (w 0x99c037406b8086 0xd1404e80590d7e 0x1c1c36189990826 0x1c5438d871d028e)) (q (w 0x2ac1c38005131e 0xba44a082c30872 0x5fc42e88990fa2 0x274206857280df) (w 0x102c361899907e6 0x1c6c38e84cd0992 0x282c1c481cb01de 0x1f4c5e6831111a6))))) (q (q (q (q (w 0x21e44d88611256 0x1d041ed876b0145 0xe741f983dd0412 0x51c29285a30602) (w 0x28b434b805915ae 0x28ac4f089990316 0x1c5438b871d0db6 0x21e043864d070e)) (q (w 0x11c4080818500cd 0x5fc037808705ca 0x15c0a1807080cf 0x40435e86210e0e) (w 0x222443687150586 0x2114474806f8042 0x10c27e85af00ce 0x1b84209807a80cf))) (q (q (w 0x29c185870f0d5a 0x1bca038c2a1053e 0x1ee07782570796 0x50c03886bd1306) (w 0xb0c14f8005028e 0x217444c87d105d2 0x6fa002c17f124e 0x1c63778651146e)) (q (w 0xfa4258846d1365 0x1240a383990972 0x3bc33780710796 0x2aa443780db01d6) (w 0xc4414f82a1170e 0x218449587d30586 0x12600085af1136 0x1c2043c01b1521)))) (q (q (q (w 0xf440fd8265081e 0x21ec51985a1046e 0xb0c18881271306 0x16bc024864d010e) (w 0x188c03380050086 0x177400d849700d6 0x4040c286bc8093 0x1402482e50622)) (q (w 0x125c035862300ce 0x1ba024c5dd0036 0x19c0028049108a 0x6c31185dd0b5e) (w 0xfba002c06b092e 0x1c5c23e83d113c2 0x21ec51981270093 0x1934161826d050a))) (q (q (w 0x246c447894700fe 0x243c48c88dd0f92 0x23ac14c801c80cf 0x237c42287c30de2) (w 0x1ac03380050c3e 0x10c27e85af092e 0x2cc41f40058036 0x1ea411c8bbb0d42)) (q (w 0x2a4200ec5f7011a 0x4dc2d980678202 0x79c52c84890a1e 0x89c2fb87a90472) (w 0xec4217406b8002 0xf2c2078089086a 0xfac32481ff0ed6 0x145c287851108ae)))))) (q (q (q (q (q (w 0xc02037c0010bba 0x15cc23f8269086a 0x1bc549869910aa 0x27844cc834500b2) (w 0x50c38387371456 0x1c5c38e8137028e 0x17741c38c650e2a 0x1bc34d40718586)) (q (w 0x1cec3c287a304d6 0x1c3438587070172 0x177411a80a70616 0x50c0a381370586) (w 0x1af4132807a80df 0x51c0a1806f1306 0x1be03882c30bba 0x1d0c29281ff08c9))) (q (q (w 0x3ac1ec85730eda 0x2bbc0428089084a 0x26643c2818b0312 0x44387870b0dc2) (w 0x249c2ee84fd00de 0x2264161894110ba 0x2fa008c8e90c3e 0x3bc52084cd0a52)) (q (w 0x28ac43d8a33028e 0x1c5416181010d7a 0x222443686f111d6 0x326c46f88450042) (w 0x26431185af0022 0x6c002849700d6 0x4f402440118086 0x9b443d81271466)))) (q (q (q (w 0x223c4a3864d0202 0x4448789191236 0x6c002849700d6 0x162de804309fa) (w 0xba008c0f30d79 0xa8c56a402f81e6 0x13040798231026e 0xa9c442817710de)) (q (w 0x22f44648043140e 0x1260008005116e 0x93c258846d1085 0x4337822b0186) (w 0x1304079801e80d7 0x2214041806b10de 0xfd41fc8a07054e 0x2324021817f0092))) (q (q (w 0x56c00288b7117a 0x10a002c005116e 0x4f4080401f88ea 0x28b4459889b102a) (w 0xa4c1c3871713c2 0x14ec29c85cd05b2 0x12628b82ed0a6a 0x131429780bf1241)) (q (w 0x4ec044842d0e2a 0x9b4496887b1466 0x20f445387ff073e 0x1ae459864d01e6) (w 0x115c577813718b1 0x1f7c01781910dbe 0x22cc03583170aa2 0x7400a402f8002))))) (q (q (q (q (w 0x15bc079802f04da 0x124437889f1106 0x1400d84750b66 0x1b6400840158086) (w 0x4f403340118ffa 0xed435e40118022 0x4418b8a910bb6 0x11d443785b3002a)) (q (w 0x400d8043000a 0x5650380118b7a 0x9200ec94f1001 0x23243f085db098e) (w 0x72012c88501e6 0x227444282c3062e 0x3cc012815b0002 0xa9c442801f10de))) (q (q (w 0x22dc44e8005002a 0x5fc06940058022 0x114400c4011800a 0x40d1817f022a) (w 0x540828664802b 0x140bf80f10a76 0x10200cc0110086 0x44078853b002a)) (q (w 0x56002817f0086 0x11200ec53b05f5 0x3c400c801d002a 0x1408e872302fe) (w 0x1650480110086 0x2b5c1f984c90495 0x3b421f401180b2 0xc5a00ac0f3027a)))) (q (q (q (w 0x4dc11840198002 0x1e8200ec0010312 0x102c1f9401f8002 0xda426e8270804b) (w 0x10626e8798805f 0x2a1c0af84870aad 0x36c1f384b10b1a 0x7ac19740438002)) (q (w 0x12d42338148808b 0x126000866f0962 0xf1420280250695 0x15d4091828b0442) (w 0x27243ae80350946 0x1b6c22d87090e02 0x17f44ab86dd0dbe 0x9626082c301e6))) (q (q (w 0x1c0c370874b0e8d 0xacc22782f5056e 0x200c0128081051e 0x5407982c30982) (w 0x237c422888911d2 0x5fc034861f11aa 0x5643780330002 0xee4079832b0ae9)) (q (w 0x5444f8883059a 0x5643780690ace 0x2e02012c1f1047d 0x1f8c03c8137008a) (w 0x235447488dd004a 0x23a2022c17f0c3e 0x11401940598b6a 0x254453b40458606)))))))) (q (q (q (q (q (q (w 0x255c55486df0c82 0x19e18980f30bfa 0x5600a8045092d 0x1db400881ff1715) (w 0x11611580488023 0x5600089950029 0x1261bd81eb0555 0xd9c1b581cd1815)) (q (w 0x1ad4475406b83c6 0x1f8a037c8e904fa 0x3c10e407180d6 0x5fc30f8541113e) (w 0x5741c080f8801f 0x5446a8c1f00de 0x64a037c0330c3e 0x4bc0968847007e))) (q (q (w 0x78c05781e708d2 0xd2a01fc0010962 0x1e5c387807b851a 0xfc401851d00aa) (w 0x147c1f484b108ae 0x3ac077806f0972 0x1f8c337800f01b6 0xb0c02d807910de)) (q (w 0x222447488db0a82 0x235446f889f108a 0x5fc03480330c3e 0x1f201fc001002a) (w 0x12e0a582c30096 0x10e02184db0651 0x1f14025899510dd 0x40348adf002a)))) (q (q (q (w 0xfc439404b886e 0x3cc0078032807f 0x15618182c3002a 0x3c02183e70609) (w 0x154437866f0066 0x5401f83030586 0x82a00ac4970096 0x268c15d84ef066a)) (q (w 0xacc5ab403f8002 0x178c58f8bbd05c2 0x3b2021c38b0cd2 0x10c118801d026e) (w 0x222407988dd044a 0x9ca00ec00100d2 0x200c01f801d03d6 0xc443780f3129e))) (q (q (w 0x307c334872b0b96 0x222416180150b7a 0xcc30f889f00d2 0x2943b28c50803b) (w 0x200c2338baf03ce 0x237402180170a1a 0xb0c475884511be 0xbc44f80691112)) (q (w 0x4334838b0082 0x9402483c6802f 0x187c60f801d002e 0x5fc03480330062) (w 0x19a42de872b0b96 0xdd43f14017802a 0x3c07980e310de 0x187c44f88890586))))) (q (q (q (q (w 0x172c00b803300d2 0x3e00a86690b7a 0x211c242836b0075 0x4740d183210a1e) (w 0x5600080d7175e 0x1b84384807b031d 0x315200bc7030dfe 0x5c01a828b051e)) (q (w 0x79c00a8137002f 0x200c22782b70416 0x1f8c03281ab0566 0x21bc079815911ba) (w 0x1a454882c3023a 0x16f461180330c3e 0x5a00ac001001e 0x474437801781e6))) (q (q (w 0x15040348a910586 0x5fc019861f002a 0x16407a4015892e 0x9447486f10026) (w 0x68c00ec25104e6 0x1a4548811d10de 0xcc1618016805f 0x5fc64d802f0a82)) (q (w 0x21bc0348a9101e6 0x542de800f023a 0xdda007c6d3092e 0x1bb439940158002) (w 0xbe260821a802f 0x2c82015c02b072d 0x3c4f140318002 0xee0078bbe806b)))) (q (q (q (w 0x5e40c84c1002d 0x240b383f908dd 0x326c009403f8002 0x15c43b387051486) (w 0x36c066850f0a2e 0x2dc37681630336 0x5e000886f002e 0x23a440184c10e25)) (q (w 0x4a4019861f11d6 0xec01f8497002e 0x189c4ca886f0f42 0x21cc00086d30b7a) (w 0x42c5816e802f 0x4dc50f82968083 0x2d8c427819b033e 0x10e000890b121a))) (q (q (w 0xfc4008861f0de9 0x2c40980dd1006 0x1da41a5850300e6 0x1aec4d489e112a2) (w 0x1d9c3ae875f0ec2 0x287c1618b1d0ae2 0x4dc06784b10972 0x2dc0cf81090336)) (q (w 0x2e00082c30086 0x23a40fb80130359 0x2c01880ff1936 0x17743378041092e) (w 0x1b4c313803b0b5e 0xba005c0170b7a 0x211446d88e904fa 0x1774005886f1936)))))) (q (q (w 0x16f431380170b5e 0xb8c0d2400b8da6 0x19a42a485cb052a 0x4400588728023) (w 0xc0c61186d30b7a 0x3a404f87108017 0x1b200bc7e30026 0x1fc417f802f8626)) (q (w 0x1d844a880170c22 0x206402785750eba 0x10dc3d0899510de 0xbdc0eb80690c1e) (w 0x4005803503b6 0x1780be 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,223),(2,9150643533478849101855),(3,98967590600839),(5,1008912431886630944),(6,98967590600851),(7,12953534495),(8,1121528813870129312),(9,1116976275706552375),(10,1085491218207735953),(11,8855446067812470546464),(12,132506251927705),(13,1892535),(14,40047557457457486078215501725531824150),(15,2040039),(16,11807033205447031636000),(18,1085491219952836761),(21,7969961829221199372423),(22,1085494517749325969),(23,20106541047882150755356057499752144918),(25,46),(27,1013412731167154326),(28,113644783112542010760421404),(29,12953534622),(31,1058466323317907595),(34,8523382168583398432918),(35,4564091869069705184797558127599756),(36,8892371098751414575261),(38,246),(40,6509830169),(41,1892438),(43,172627285393419),(44,1116976276444995662),(46,1085473068547317791),(51,299608089085074732766665580558),(52,1581239),(53,1085473623605715022),(54,16118674516362671603517557238237700118),(56,1085473623605100568),(58,9664471073),(64,86871082655759),(75,1040451375119589511),(77,27506309415038692073144342),(90,105563787370529),(91,9799024774),(94,139103321661585),(96,139104395567159),(98,4564091871487704361947860422541448),(124,1139543212648317146),(126,123709085065263),(129,1112507318345924655),(133,824252750724522122),(137,68009973429068588358238352),(140,16107946167),(141,76171477202684576670089263),(142,215),(144,1008892088638775327),(148,986376289995956359),(154,11437526309087280939033),(159,609136322838238617563699495047),(160,67706487500997274711064609),(162,123154966372385),(167,8191178615430451536019),(168,1058470171877130375),(170,1013430323420323997),(172,123148456697881),(181,5111781306087595994025129409175599),(182,65893357062023359596052636),(184,5111781306086415285310825444098103),(187,1892567),(190,87421443252359),(195,8191322748760469225625),(203,1008893188419747873),(214,5111781304270628213411732624179232),(220,968361891486376071),(230,1085473624411078809),(234,8191196629278802469009),(252,1819518574713471015),(256,623996736558347043025623375898),(257,94018043199622),(258,842273747645841542),(259,124804368777350),(263,95117554827398),(264,99515601338502),(265,1117025214175879373),(267,1013410532143874201),(269,17614339990117884059277381986131656736),(278,5111553493986764110345656603181088),(279,1013428676904345745),(287,1085491219952566425),(298,72846451641939178571522217),(300,990912328639144095),(304,128654404575370),(310,1441218405574565920),(312,9298280541963484373208),(314,986403780672577695),(316,8892344075503913009312),(321,792376537256757216440706588719),(334,1139543212648243404),(341,1085491220020125856),(348,9298244509318174744777),(350,14832787611),(351,9187564045425740357849),(352,1085491220019667089),(359,100067639189650),(362,123709286916241),(374,123709890977992),(380,1013430876665798801),(382,9113533846159560491159),(385,1581110),(387,1139543211977146528),(390,9335137998014946975905),(394,83022792745098),(401,869296444452053127),(406,1139534415481421978),(408,1139539913442271385),(414,7121235940555579719758),(424,9187491980680044454033),(433,8523395679382079324310),(436,9298280541963484373192),(438,9187564039927511089312),(449,1400686012351053880),(453,139104932995265),(455,4612122915974116999197),(456,117651435413527),(457,1085491218207809689),(461,12618009843415447429145),(480,609136020754371208081289920646),(484,215421213946507966182341214239),(485,1823976541990764550),(497,614086269754220192650973413528),(498,1058448728984379531),(510,5030631860934739919242770175426704),(516,711654513233231905),(524,1013430876934512799),(532,1085491219952558233),(587,1523770),(589,80273610948655),(597,981870485908709403),(607,596758131592515842923497349264),(618,4612208489316651565088),(619,1121502421430042769),(633,12618009843414642122777),(643,842273197286178962),(645,4612231004014038671389),(649,1008911880251097121),(659,596758430023418982762189094944),(682,9335137998015349203089),(734,240),(744,8855279415932480438384),(748,534854175943384603354314457224),(749,1116998272919207993),(766,10551929453568162258958),(772,1013416029702013078),(787,9335137998015349399738),(802,871585959133831136440144814112),(811,1040450275608092807),(827,106390084357094681826557981),(837,104581381537580950341517390),(853,1884207),(861,3547451),(873,230),(877,3383583),(883,4464634533428104454169),(885,1116992768381034553),(886,986376289995923603),(888,138555109056590),(898,3547447),(899,3383611),(905,4612231007314519523357),(911,3547457),(945,1013397337668722827),(957,986404327542382734),(958,1058448728715944075),(959,7896026202252887867535),(967,1053945129088532618),(975,131955691233424),(976,16711999710),(982,37783396384898398025883670),(1036,1117015867252736089),(1046,7084369463005371957271),(1050,12987052816778589241376),(1060,1139547061341659341),(1069,76169411027718040785748122),(1078,1116998272918601785),(1079,1753174),(1081,1835104),(1130,1966127),(1138,131954281717937),(1167,129756332163119),(1192,3449209),(1203,36574286084320138245832736),(1212,968374535870169230),(1213,11437526296992653131814),(1218,1013416029701980302),(1226,15503966423),(1229,2892097),(1237,1058470171877130378),(1244,3383607),(1255,3383639),(1264,3416445),(1273,3416411),(1282,15704768542),(1283,12885426223),(1284,1572928),(1305,4612208486566060294176),(1310,1884387),(1323,1139543212648317098),(1325,16577749175),(1328,1085497268072218825),(1340,13872514559909296537625),(1342,106115020226720),(1347,1013431976446238880),(1348,74961702850856956909060248),(1349,76170628670473784838586524),(1352,1490998),(1355,1013412731167121555),(1359,999919527894032538),(1365,4464634531777360625696),(1405,9076798001593969664135),(1421,1112512817314529440),(1433,1013412731167154318),(1434,869295894964723857),(1440,37783396384886302861139985),(1445,10551947455322220896270),(1453,1135012671227527324),(1456,98416425255046),(1460,968376734960574611),(1469,106114214731921),(1470,1058469622188712090),(1480,8191196629278802469006),(1503,1294366),(1504,10603585566),(1541,98967590600782),(1551,1916975),(1553,234),(1562,1139509673315147823),(1566,1013416029702013070),(1611,1666395639909113906)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2520773 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x5e00b86270da5 0x250447580e9005d 0xe4409402f8fea 0x11841e581f88063) (w 0xbd41db805700da 0x3a41cd84f304d2 0x1fcc47484d5068a 0x14b4389869b10ba)) (q (w 0x27844a8802f0062 0x1d8438286bb139e 0x19143b3875d0ebe 0xb0c4ca886f1032) (w 0x7440ed81d702e2 0xec36980170016 0x436987a10002 0x5e00085908017))) (q (q (w 0x1442017c0010b19 0x428a40318002 0xe600081a0806b 0x672020c0010335) (w 0x428740438002 0x13e0008a888097 0x2a1a02ac001153d 0x454540578002)) (q (w 0x17e0008b9080b7 0x53a032c00115f5 0x41f1406d8002 0x11e000804680df) (w 0xf02039c00107f9 0x40ea40798002 0x1f600080c480f7 0xdb203fc00106a1)))) (q (q (q (w 0x413c40838002 0x21e0008362810b 0x61a044c0010231 0x2c61140018002) (w 0xf42ec400b90e6 0x474437403d81f6 0x24e33a804c811b 0x1d4376817d016d)) (q (w 0x187c0ac88dd0fc6 0x47401f80758346 0x25601d80330016 0x2c46e805100e1) (w 0x12ac10088da80a3 0x16f4313889f00a2 0xcc04680950c3e 0x4446a40518da6))) (q (q (w 0x1b4c00581a300a2 0x1dfc021400b8066 0x4608e81a30082 0x2e181800b1845) (w 0x1f8c43780e90039 0x760ef802502ee 0x1ac43786e70fc5 0x236c28588030092)) (q (w 0x23a437888eb003a 0x189c019861f113e 0x2c01d85bd0da6 0x1064410401d9846) (w 0xcc15f861f04e2 0x20a01dc5cb0716 0xae41b48a0503be 0x74369838b0076))))) (q (q (q (q (w 0xc0c005800f0b7a 0x130429388348017 0x760f4807e801f 0x3a01dc1d302a9) (w 0x9b40bb886f1336 0x1aec141400f8bee 0x2822024c71f0e0a 0xa2c1a240518016)) (q (w 0x1c544dc870712f6 0x14447482c304da 0x146019861f113e 0x2372038c5171465) (w 0xcc30f8513016a 0x20e005805100ff 0x256424829d060d 0x23ac53c80490f39))) (q (q (w 0x26618884290fc6 0x1243c58c9711b5 0xc4404c88eb0c9a 0xb0c0468821140e) (w 0x23a40d180950c3e 0x14404184970c3e 0x2c36980050b7a 0x7c36940058066)) (q (w 0x21ba002c0050017 0x1460f40498206 0xbb401740058066 0xbe2017c1dd045e) (w 0xbc27184e905da 0x160028a90805f 0x16002801b0da5 0x12028c01b0d55)))) (q (q (q (w 0xd54002408386b2 0x2661af8004811b 0x1204ec35d0009 0x974002409f84b6) (w 0x28e0b480048143 0x12052c1650009 0x58400240a782a6 0x2ae1a980048153)) (q (w 0x12056c35b0009 0xd8400240af86ae 0x2d61a780048167 0x1205bca970009) (w 0x17c00240b99666 0x2ee5b4800480bf 0x1203dc07b0009 0x174400240bf90b6))) (q (q (w 0x3163c780048187 0x12063c16d0009 0x96400240c98efa 0x34617e8004819f) (w 0x12069c3e50009 0x141c00240d584ea 0xde01b800481af 0x12a002c2050009)) (q (w 0x16c037404b85da 0x37e38a826c81bb 0x82070c0b514ad 0x63430f86db0e2a) (w 0x8407980528043 0x2efc3698033015a 0x2642aa8c0a8043 0xcc010808b0102)))))) (q (q (q (q (q (w 0x308c0608bbf0da6 0xcc46a86d3003e 0x131c03340219522 0x9433b88dc80a7) (w 0x1d74035868b1006 0x1b7436d87e313e6 0x5dc43785fd00a6 0x281c30f88eb11d2)) (q (w 0x842de801f0066 0x1b6c06f40258da6 0xc2033c18d00a7 0x23ac02283f500e2) (w 0x237428d8a328063 0x236c5a588030032 0x4dc37888eb0062 0x1f8c02983910316))) (q (q (w 0x23a403380db01c6 0x7c012861f0dd6 0x16f401086d30066 0xf2200cc0331782) (w 0xe0a012c8b710da 0xc609a84c70626 0x7b45bd80af0679 0x9415980310fc6)) (q (w 0xa3c144817710de 0x2c37888e90b7a 0x20401086d30116 0xcc5e080330032) (w 0x6c5488033183e 0x13200cc0330d56 0x2bc0a040218ce6 0x4841598b7b14fa)))) (q (q (q (w 0x1022012c1a3032e 0x20c012823f002a 0x11600c81a31412 0x31a012c0830049) (w 0x2bc2048393011a 0x282401280150106 0x16f400c81a3008a 0xdfc30f805c802b)) (q (w 0x6401985bd002a 0x80c06b4015977e 0x10c18a80408033 0x2445b08038804b) (w 0xb3c10c8260808b 0xe2029c0c501ae 0x34c04880190212 0x24402f405d802a))) (q (q (w 0x30a02fc00900f6 0x34c00c40678c26 0x20640b54019802a 0x296c07c406b90de) (w 0x43c03c4071809a 0x19bc09f40798ce6 0x1ee08680a90146 0x1f8c4b382870061)) (q (w 0x64007805f0de2 0x236426088890dd6 0x5400f88e902ee 0xcc30f86ab183e) (w 0x281c35588dd0036 0xc6019861f0b7a 0xa6409481cf0f85 0x1bc41c789671006))))) (q (q (q (q (w 0x1bac00781ad11d6 0x6c00f88e91112 0x5dc46c84c10062 0x5400f88e9140e) (w 0x237435585bd183e 0x86a007c0330c3e 0x29c46d88030a3a 0x2364260800f0146)) (q (w 0x237400f88e902ee 0x187400a86ab108a 0x3e019861f0c32 0x3a00dc06101ad) (w 0x76c05d400f80fe 0x1a400c801500ba 0x35412a80aa8063 0x23406680cb001a))) (q (q (w 0x352030c0af0082 0x1dec1c68055097e 0x76c02280910156 0x2b403585bd00c2) (w 0x6402f80d3003e 0xc4019801500d2 0x307c01986ab001e 0x119c27d40318066)) (q (w 0x195c043809700ca 0xa4086801f0cde 0x408680390d56 0xc400780150066) (w 0xa604780428003 0x4c116405583b6 0x237444488e90de2 0x2b400f88190c3e)))) (q (q (q (w 0x404186ab00d2 0xc02a802503ae 0x5400780330062 0x81c4d58c228003) (w 0x28c05480a50406 0xc600a80010027 0x4019807b0d55 0x1a02ac031002a)) (q (w 0x23540e680af011a 0x7c355400783ae 0x2b4003806180d6 0x4051803100aa) (w 0x3c03480150066 0x135c03a806a8003 0x9402f808d001a 0xcc06980af0032))) (q (q (w 0x9c08e80ad00d2 0x3c00a80410086 0x14a003c0010346 0x1c611401b8036) (w 0x2b40348060800f 0x2a4052849a8063 0x14c0be814480a7 0xcc08e80a30062)) (q (w 0x3c0008015000e 0x1740ee80ba8003 0x1e00080150032 0x774020400f8042) (w 0x1dec06680218122 0x298447280468063 0x1dc023c093042a 0x2ac05f809f0bce))))))) (q (q (q (q (q (q (w 0xbc16a804116c2 0xe841968b7d03ba 0x6401880d50096 0x54000800f007e) (w 0x85415a891e805f 0x2fc2c3809f0bce 0xbc02280250156 0xc419680d5019e)) (q (w 0xfc00080330032 0xe2017c015001e 0x14055810b0042 0x54007803f005e) (w 0x5dc03c400f8002 0x1040ee80910012 0x540038979021e 0x26461a40078002))) (q (q (w 0x7c06e40218066 0x8446a86ab08a2 0x1045b080ab013e 0x1c000803303ba) (w 0xbe00a80d3001e 0x281c46d80590135 0x1aac00f85db0c3e 0xe406d886f0066)) (q (w 0x54069802f0122 0x2aa003c00f000e 0x1d8c02080050216 0xbe000801503ba) (w 0x2aa018c0710111 0x132002c0050406 0x18c01c803f81a2 0x3245ad827f0bda)))) (q (q (q (w 0x5401880050142 0x41c04880388063 0x1c01780310012 0xb2003c015001e) (w 0x24446a86ab08a2 0xcc00c80d3001a 0x5404e80b30172 0xfa004c0070002)) (q (w 0x1b4002800f8142 0x1c0e980370012 0x2322002c001002a 0x232c41688bb0f5a) (w 0x307a003c5db0fc2 0xa2002c033000a 0x164555400983ba 0x192c30f8a0711d2))) (q (q (w 0x23542fb830d0d46 0x2c2ed811d10de 0x140048003004a 0xe01980150002) (w 0x23a402c86f11555 0xcc001861f140e 0x2c2ed811d10de 0xcc0288033183e)) (q (w 0x3ec00c801a8007 0x76402180b70082 0x1600a8001042e 0xa004c019183d) (w 0x3f40584003800a 0x2cd4027824900ee 0x34c01982ad09ae 0x2bc046800d0106))))) (q (q (q (q (w 0x30f401380190176 0x5400081df0c12 0x6405d811300d2 0x30f401381df00d2) (w 0x308c00080150c12 0x6405b80088033 0x1a43048c3d004e 0x2600080150066)) (q (w 0x230c3f681bb1019 0xcc00e801f0c3a 0x240018001000a 0x2ac04f80208033) (w 0x9c000876316c2 0xc0d180410086 0x11a00dc0150012 0x1dc1be85e7089a))) (q (q (w 0x2df401d80350096 0x2d84055809f023a 0x4406680010ec6 0x10c013802f0032) (w 0x5400181a30082 0x7600d8009000a 0xac4006809d01b9 0x7446a8451010a)) (q (w 0x4404f80190036 0x474019802f0156 0x43b18b61000a 0x68c0208043004e) (w 0x307c00a80090006 0x3c06940058066 0x10402180270122 0xc0d18015000a)))) (q (q (q (w 0xdf2001cc230012 0x29c052820f0422 0x1600a80030152 0x81c00280e100cd) (w 0xc05480a50066 0x25446a4009802a 0x5400081dd0066 0x13458d8556801b)) (q (w 0x23541608451009e 0xcc00481b9001a 0x77400180a3014e 0x2600580150002) (w 0x3600a80130005 0x17dc1fd80b50bd9 0x29401988d51092 0x2c00a80030146))) (q (q (w 0x1c024400f8002 0x236c14c8b40800f 0x200c3e188e911d6 0x134003861f0023) (w 0x3c02880a70146 0xc01980090016 0x1e0198c1f002a 0x343cf803d08a9)) (q (w 0xcc41838057002e 0xc05480a7017a 0x400a800703b2 0x187c0088a068013) (w 0x2c004800502fa 0xc05180a70066 0xcc60f8015000e 0x26aa003c0ad000b)))))) (q (q (q (w 0x3f403740098406 0x16c019800d0372 0x400281df000e 0x5400180a70146) (w 0x81c004400f8016 0xc05480a3014a 0x28f40a84009802a 0x28c03980b502ee)) (q (w 0xac4c2401183be 0xaf41098557091a 0x28c0bb82ab021a 0x540ef8003014e) (w 0x24008811b0002 0x16c0348033001e 0x400281df000e 0x5400180a70146))) (q (w 0x1e0198c1f0016 0x36409580af0645 0x2614011807d09ca 0x2a4053800d01f6) (w 0x23400a81df0006 0x28001000e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h87 h94 h95 h97 h103 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2520773 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3946,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z859 65) 82),(R u34 Z1906 34),Z2793⟩,⟨⟨Z310,(R Z4033 u87 87),Z310,Z310⟩,(R u82 Z1121 82),(R u34 Z2135 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z546,Z4125,Z546,Z546⟩,(R Z1390 u95 95),(R (R Z2299 u47 47) u61 61),Z3575⟩,⟨Z726,Z1623,Z2468,Z3833⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3969 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,Z934,(R u55 Z1961 55),(R u55 Z2829 55)⟩,⟨⟨Z382,Z4054,Z382,Z382⟩,Z1199,(R (R Z2193 u47 47) u59 59),(R u94 Z3223 94)⟩,⟨⟨Z596,Z4144,Z596,Z596⟩,Z1424,Z2337,Z3620⟩,⟨(R Z776 u95 95),(R u98 Z1736 98),(R u34 (R u18 Z2557 18) 34),Z3868⟩⟩,⟨⟨⟨Z185,Z3987,Z185,Z185⟩,(R u82 Z1000 82),Z2029,(R u57 Z2922 57)⟩,⟨⟨(R u1 Z426 1),Z4072,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1235,Z2229,Z3375⟩,⟨⟨Z628,Z4167,Z628,Z628⟩,Z1447,Z2363,Z3703⟩,⟨Z792,(R (R Z1795 u97 97) u103 103),(R Z2642 u119 119),Z3903⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4015,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1072 u87 87),(R u57 Z2080 57),Z3010⟩,⟨⟨Z517,(R Z4107 u103 103),Z517,Z517⟩,(R u82 Z1323 82),Z2259,Z3465⟩,⟨Z656,(R u94 Z1534 94),(R u127 Z2424 127),Z3760⟩,⟨Z814,(R u98 Z1838 98),(R u55 Z2716 55),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3952,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z886 18),(R u34 Z1918 34),Z2804⟩,⟨⟨Z318,(R Z4038 u103 103),Z318,Z318⟩,(R u55 Z1139 55),(R u98 Z2151 98),(R Z3118 u128 128)⟩,⟨⟨Z551,Z4129,Z551,Z551⟩,Z1394,Z2309,Z3591⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),Z2479,Z3840⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3974,(R u65 Z126 65),(R u65 Z126 65)⟩,Z952,Z1971,(R u55 Z2865 55)⟩,⟨⟨Z401,Z4058,Z401,Z401⟩,Z1223,Z2203,Z3317⟩,⟨⟨Z610,Z4150,Z610,Z610⟩,Z1428,Z2343,Z3637⟩,⟨Z780,(R u98 Z1742 98),(R u98 (R u82 Z2583 82) 98),Z3876⟩⟩,⟨⟨⟨Z194,Z3995,Z194,Z194⟩,(R u82 Z1010 82),Z2053,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4077,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1262,Z2235,Z3417⟩,⟨Z633,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2368,Z3719⟩,⟨Z796,(R u34 Z1803 34),Z2670,Z3909⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4019 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1083 18),Z2094,(R u127 Z3049 127)⟩,⟨⟨Z522,(R Z4112 u103 103),Z522,Z522⟩,(R u94 (R u82 Z1331 82) 94),Z2266,Z3491⟩,⟨Z660,(R u94 Z1539 94),Z2448,Z3765⟩,⟨Z818,Z1850,(R (R Z2747 u119 119) u125 125),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3957,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z903 82),(R u98 Z1932 98),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z4042,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,(R Z1150 u31 31),(R u98 Z2158 98),(R Z3123 u128 128)⟩,⟨⟨Z560,Z4134,Z560,Z560⟩,Z1401,(R Z2326 u125 125),Z3596⟩,⟨Z754,(R (R Z1657 u95 95) u128 128),(R Z2486 u128 128),Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3979,(R u65 Z130 65),(R u65 Z130 65)⟩,Z970,Z2011,Z2897⟩,⟨⟨Z405,Z4063,Z405,Z405⟩,Z1227,Z2219,Z3327⟩,⟨⟨Z615,Z4154,Z615,Z615⟩,Z1433,Z2351,Z3651⟩,⟨Z784,Z1753,Z2604,Z3895⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4000,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1023,Z2057,(R u57 Z2969 57)⟩,⟨⟨(R Z483 u2 2),Z4083,(R Z483 u2 2),(R Z483 u2 2)⟩,(R Z1286 u121 121),Z2250,Z3439⟩,⟨Z646,Z1490,Z2374,Z3735⟩,⟨Z806,(R u34 Z1813 34),Z2681,Z3916⟩⟩,⟨⟨⟨Z282,(R Z4024 u87 87),Z282,Z282⟩,(R u94 (R u82 Z1107 82) 94),(R (R Z2115 u97 97) u121 121),(R u127 Z3062 127)⟩,⟨⟨Z530,Z4116,Z530,Z530⟩,(R (R Z1364 u31 31) u59 59),Z2270,Z3521⟩,⟨Z671,(R u94 Z1545 94),(R (R Z2458 u47 47) u64 64),Z3794⟩,⟨Z822,Z1867,Z2753,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3963 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z910 82),(R u98 Z1943 98),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z353,Z4048,Z353,Z353⟩,Z1190,Z2166,(R (R (R Z3200 u30 30) u61 61) u64 64)⟩,⟨⟨Z571,Z4139,Z571,Z571⟩,Z1413,Z2331,Z3616⟩,⟨Z772,(R u34 (R u1 Z1669 1) 34),Z2511,Z3862⟩⟩,⟨⟨⟨Z159,Z3983,Z159,Z159⟩,(R u18 Z985 18),Z2020,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4068,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1231 u87 87),Z2223,Z3337⟩,⟨⟨Z619,Z4160,Z619,Z619⟩,Z1439,Z2358,Z3683⟩,⟨Z788,Z1769,Z2623,Z3899⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4009,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1057,Z2065,Z2991⟩,⟨⟨(R Z510 u66 66),(R Z4103 u103 103),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1303 18),Z2255,Z3458⟩,⟨Z651,(R u94 Z1529 94),(R u127 Z2411 127),Z3745⟩,⟨Z810,(R u98 Z1827 98),Z2696,Z3921⟩⟩,⟨⟨⟨Z300,(R Z4028 u87 87),Z300,Z300⟩,(R u82 Z1114 82),(R u34 Z2125 34),Z3087⟩,⟨⟨Z542,Z4120,Z542,Z542⟩,Z1375,Z2274,Z3546⟩,⟨Z704,(R u94 Z1550 94),Z2462,Z3816⟩,⟨(R u18 (R u1 Z833 1) 18),Z1898,Z2782,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3949 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R u65 Z862 65) 82),(R u34 Z1910 34),Z2794⟩,⟨⟨Z314,Z4034,Z314,Z314⟩,Z1130,(R u34 Z2137 34),Z3100⟩,⟨⟨Z547,Z4126,Z547,Z547⟩,Z1391,(R (R Z2300 u47 47) u61 61),Z3578⟩,⟨Z729,(R (R (R Z1628 u30 30) u31 31) u64 64),Z2470,Z3835⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3970,(R u65 Z115 65),(R u65 Z115 65)⟩,Z935,(R u55 Z1964 55),Z2859⟩,⟨⟨Z398,Z4055,Z398,Z398⟩,Z1202,(R (R Z2195 u47 47) u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z597,Z4145,Z597,Z597⟩,Z1425,Z2339,Z3632⟩,⟨Z777,(R u98 Z1737 98),(R u34 (R u18 Z2560 18) 34),Z3873⟩⟩,⟨⟨⟨Z187,Z3988,Z187,Z187⟩,(R u82 Z1007 82),Z2031,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨(R u65 Z434 65),Z4073,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1248 57),Z2230,Z3395⟩,⟨Z630,Z1464,Z2364,Z3706⟩,⟨Z793,Z1799,(R Z2645 u119 119),(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4016,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1076,(R u57 Z2083 57),(R Z3012 u121 121)⟩,⟨⟨Z518,(R Z4108 u103 103),Z518,Z518⟩,(R u94 (R u82 Z1325 82) 94),Z2261,Z3467⟩,⟨Z657,(R u94 Z1535 94),(R u127 Z2427 127),Z3762⟩,⟨Z815,(R u98 Z1839 98),Z2732,(R Z3928 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3954,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),Z2805⟩,⟨⟨Z320,Z4039,Z320,Z320⟩,(R u55 Z1142 55),(R u98 Z2152 98),(R Z3119 u128 128)⟩,⟨⟨Z555,Z4131,Z555,Z555⟩,Z1395,Z2317,Z3593⟩,⟨(R (R Z748 u31 31) u47 47),(R u94 Z1643 94),(R Z2482 u128 128),Z3841⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3975,(R u65 Z127 65),(R u65 Z127 65)⟩,Z963,(R u55 Z1974 55),(R u55 Z2866 55)⟩,⟨⟨Z402,Z4059,Z402,Z402⟩,Z1224,Z2214,Z3318⟩,⟨⟨Z612,Z4151,Z612,Z612⟩,Z1429,Z2344,Z3639⟩,⟨Z781,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2586 82) 98),Z3878⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3996,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1011 82),Z2054,Z2965⟩,⟨⟨(R u65 Z446 65),Z4078,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1264,Z2236,Z3432⟩,⟨Z634,(R (R Z1473 u31 31) u61 61),Z2369,Z3722⟩,⟨Z797,(R u34 Z1810 34),Z2678,Z3910⟩⟩,⟨⟨⟨Z244,(R Z4020 u87 87),Z244,Z244⟩,(R u18 Z1089 18),Z2097,(R u127 Z3050 127)⟩,⟨⟨Z524,(R Z4113 u103 103),Z524,Z524⟩,(R u94 (R u82 Z1332 82) 94),Z2267,Z3495⟩,⟨Z664,(R u94 Z1540 94),Z2450,Z3773⟩,⟨Z819,Z1852,(R (R Z2748 u119 119) u125 125),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3959,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z906 82),(R u98 Z1936 98),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z4043,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,Z1182,(R u98 Z2160 98),Z3177⟩,⟨⟨Z562,Z4135,Z562,Z562⟩,Z1404,(R Z2327 u125 125),Z3613⟩,⟨Z757,(R u34 (R u1 Z1663 1) 34),(R Z2487 u128 128),Z3859⟩⟩,⟨⟨⟨Z141,Z3980,Z141,Z141⟩,(R u18 Z972 18),Z2013,Z2898⟩,⟨⟨(R u1 Z408 1),Z4064,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1228,Z2220,Z3328⟩,⟨⟨Z616,Z4156,Z616,Z616⟩,Z1436,Z2354,Z3656⟩,⟨Z785,Z1755,(R u55 Z2606 55),Z3896⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4005,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1025,(R Z2059 u103 103),(R u57 Z2971 57)⟩,⟨⟨(R Z484 u2 2),Z4095,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1288,Z2252,Z3445⟩,⟨Z647,(R (R Z1499 u95 95) u125 125),Z2375,Z3737⟩,⟨Z807,(R u34 Z1815 34),Z2682,Z3917⟩⟩,⟨⟨⟨Z287,(R Z4025 u87 87),Z287,Z287⟩,(R u82 Z1108 82),(R (R Z2116 u97 97) u121 121),(R u127 Z3063 127)⟩,⟨⟨Z531,Z4117,Z531,Z531⟩,(R (R Z1366 u31 31) u59 59),Z2271,Z3524⟩,⟨(R Z694 u30 30),(R u94 Z1546 94),(R (R Z2459 u47 47) u64 64),Z3799⟩,⟨Z823,Z1875,Z2755,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3964,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z912 82),(R u98 Z1948 98),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z363,Z4049,Z363,Z363⟩,Z1191,Z2170,(R (R (R Z3201 u30 30) u61 61) u64 64)⟩,⟨⟨Z584,Z4140,Z584,Z584⟩,Z1414,Z2332,Z3617⟩,⟨(R Z773 u95 95),(R u34 Z1719 34),(R (R Z2538 u97 97) u121 121),Z3863⟩⟩,⟨⟨⟨Z172,Z3984,Z172,Z172⟩,(R u82 Z997 82),Z2021,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4069,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1232 u87 87),Z2224,Z3339⟩,⟨⟨Z620,Z4161,Z620,Z620⟩,Z1440,Z2359,Z3684⟩,⟨Z789,Z1780,Z2624,(R Z3900 u87 87)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4010,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1058,(R u57 Z2067 57),Z3003⟩,⟨⟨Z512,(R Z4104 u103 103),Z512,Z512⟩,(R u82 Z1316 82),Z2256,Z3460⟩,⟨Z652,(R u94 Z1530 94),(R u127 Z2414 127),Z3756⟩,⟨Z811,(R u98 Z1828 98),Z2697,(R Z3922 u87 87)⟩⟩,⟨⟨⟨Z305,(R Z4029 u87 87),Z305,Z305⟩,(R u82 Z1115 82),(R u34 Z2126 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z543,Z4122,Z543,Z543⟩,Z1381,Z2275,Z3559⟩,⟨Z715,(R u94 Z1551 94),Z2463,Z3823⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1900 u97 97) u103 103),Z2783,(R Z3943 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3950,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1916 34),Z2795⟩,⟨⟨Z315,Z4035,Z315,Z315⟩,(R u55 Z1133 55),(R u98 Z2145 98),Z3106⟩,⟨⟨Z548,Z4127,Z548,Z548⟩,(R Z1392 u95 95),(R (R Z2302 u47 47) u61 61),Z3579⟩,⟨Z735,(R (R (R Z1629 u30 30) u31 31) u64 64),Z2472,Z3837⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3971,(R u65 Z117 65),(R u65 Z117 65)⟩,Z940,(R u55 Z1968 55),(R u55 Z2862 55)⟩,⟨⟨Z399,Z4056,Z399,Z399⟩,Z1205,(R (R Z2196 u47 47) u59 59),(R u127 Z3258 127)⟩,⟨⟨Z598,Z4146,Z598,Z598⟩,Z1426,Z2341,Z3633⟩,⟨Z778,(R u98 Z1739 98),(R u34 (R u18 Z2561 18) 34),Z3874⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3993 u103 103),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1008 82),Z2051,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4074,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1251 57),Z2231,Z3399⟩,⟨Z631,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2365,Z3716⟩,⟨Z794,(R u34 Z1800 34),(R Z2646 u119 119),Z3907⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4017 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1077 18),Z2086,(R Z3015 u121 121)⟩,⟨⟨Z519,(R Z4109 u103 103),Z519,Z519⟩,(R u82 Z1328 82),Z2262,Z3488⟩,⟨Z658,(R u94 Z1536 94),(R Z2430 u103 103),Z3763⟩,⟨Z816,(R u98 Z1840 98),Z2733,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3955,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z901 82),(R u34 Z1923 34),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z328,Z4040,Z328,Z328⟩,(R u55 Z1145 55),(R u98 Z2154 98),(R Z3120 u128 128)⟩,⟨⟨Z556,Z4132,Z556,Z556⟩,Z1399,(R Z2323 u125 125),Z3594⟩,⟨(R (R Z749 u31 31) u47 47),(R u94 Z1646 94),(R Z2484 u128 128),Z3849⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3976,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z964 u87 87),(R u55 Z1977 55),(R u55 Z2869 55)⟩,⟨⟨Z403,Z4060,Z403,Z403⟩,Z1225,Z2217,Z3321⟩,⟨⟨Z613,Z4152,Z613,Z613⟩,Z1430,Z2345,Z3641⟩,⟨Z782,Z1746,(R u98 (R u82 Z2587 82) 98),Z3879⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3997,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1012 82),Z2055,(R u57 Z2966 57)⟩,⟨⟨(R u65 Z447 65),(R Z4079 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1273,Z2240,Z3434⟩,⟨Z643,(R u94 Z1478 94),Z2370,Z3724⟩,⟨Z804,(R u34 Z1811 34),Z2679,Z3911⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z4022 u87 87) u103 103),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1095 18),Z2103,(R u127 Z3051 127)⟩,⟨⟨Z525,Z4114,Z525,Z525⟩,Z1341,Z2268,Z3496⟩,⟨Z666,(R u94 Z1541 94),Z2453,Z3774⟩,⟨Z820,Z1854,(R (R Z2750 u119 119) u125 125),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3960,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z907 82),(R u98 Z1937 98),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z4044,(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,Z1184,(R u98 Z2161 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z564,Z4136,Z564,Z564⟩,Z1407,(R Z2328 u125 125),Z3614⟩,⟨Z759,(R u34 (R u1 Z1666 1) 34),Z2488,Z3860⟩⟩,⟨⟨⟨Z146,(R Z3981 u87 87),Z146,Z146⟩,(R u18 Z981 18),Z2016,Z2901⟩,⟨⟨(R u1 Z411 1),Z4065,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1229 u87 87),Z2221,Z3331⟩,⟨⟨Z617,Z4157,Z617,Z617⟩,Z1437,Z2356,Z3670⟩,⟨Z786,Z1763,(R u55 Z2613 55),Z3897⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4006,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1038,(R Z2060 u103 103),Z2977⟩,⟨⟨Z497,Z4099,Z497,Z497⟩,(R u18 Z1296 18),Z2253,Z3452⟩,⟨Z648,(R u94 Z1527 94),Z2377,Z3739⟩,⟨Z808,Z1824,Z2690,Z3918⟩⟩,⟨⟨⟨Z288,(R Z4026 u87 87),Z288,Z288⟩,(R u82 Z1109 82),Z2117,(R Z3068 u121 121)⟩,⟨⟨Z539,Z4118,Z539,Z539⟩,(R (R Z1367 u31 31) u59 59),Z2272,Z3525⟩,⟨(R Z695 u30 30),(R u94 Z1548 94),(R (R Z2460 u47 47) u64 64),Z3800⟩,⟨Z825,Z1886,Z2776,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3965,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z914 82),(R u98 Z1950 98),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z377,Z4050,Z377,Z377⟩,Z1192,Z2179,Z3220⟩,⟨⟨Z588,Z4141,Z588,Z588⟩,Z1421,Z2333,Z3618⟩,⟨(R Z774 u95 95),(R u34 (R Z1729 u2 2) 34),(R (R Z2539 u97 97) u121 121),Z3864⟩⟩,⟨⟨⟨Z176,Z3985,Z176,Z176⟩,(R u82 Z998 82),Z2025,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4070,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1233 u87 87),Z2226,Z3341⟩,⟨⟨Z621,Z4163,Z621,Z621⟩,Z1441,Z2361,Z3686⟩,⟨Z790,Z1792,Z2630,Z3901⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4013,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1069,(R u57 Z2070 57),Z3004⟩,⟨⟨Z513,(R Z4105 u103 103),Z513,Z513⟩,(R u94 (R u82 Z1319 82) 94),Z2257,Z3462⟩,⟨Z653,(R u94 Z1532 94),(R u127 Z2418 127),Z3758⟩,⟨Z812,(R u98 Z1836 98),Z2700,Z3923⟩⟩,⟨⟨⟨Z308,(R Z4030 u87 87),Z308,Z308⟩,(R u94 (R u82 Z1119 82) 94),(R u34 Z2128 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z544,Z4123,Z544,Z544⟩,Z1383,Z2276,Z3572⟩,⟨Z719,(R u94 Z1552 94),Z2465,Z3824⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1901 u97 97) u103 103),Z2787,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3951,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1917 34),Z2802⟩,⟨⟨Z317,Z4036,Z317,Z317⟩,(R u55 Z1136 55),(R u98 Z2148 98),Z3111⟩,⟨⟨Z550,Z4128,Z550,Z550⟩,(R Z1393 u95 95),Z2307,Z3589⟩,⟨(R Z746 u47 47),(R (R (R Z1630 u30 30) u31 31) u64 64),Z2476,Z3839⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3972,(R u65 Z125 65),(R u65 Z125 65)⟩,Z951,(R u55 Z1970 55),(R u55 Z2863 55)⟩,⟨⟨Z400,Z4057,Z400,Z400⟩,Z1222,Z2201,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨⟨Z599,Z4149,Z599,Z599⟩,Z1427,Z2342,Z3635⟩,⟨Z779,(R u98 Z1740 98),(R u98 (R u82 Z2577 82) 98),Z3875⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3994 u103 103),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1009 82),Z2052,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4075,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1256,Z2233,Z3412⟩,⟨Z632,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2367,Z3718⟩,⟨Z795,(R u34 Z1802 34),Z2647,Z3908⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4018 u87 87),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1082 18),Z2091,(R Z3016 u121 121)⟩,⟨⟨Z521,(R Z4110 u103 103),Z521,Z521⟩,(R u82 Z1329 82),Z2265,Z3489⟩,⟨Z659,(R u94 Z1538 94),Z2435,Z3764⟩,⟨Z817,(R u98 Z1841 98),Z2736,Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3956,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z902 82),(R u34 Z1924 34),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z331,Z4041,Z331,Z331⟩,(R u55 Z1148 55),(R u98 Z2157 98),(R Z3122 u128 128)⟩,⟨⟨Z557,Z4133,Z557,Z557⟩,Z1400,(R Z2325 u125 125),Z3595⟩,⟨(R (R Z750 u31 31) u47 47),Z1649,(R Z2485 u128 128),Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3977,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z966 u87 87),(R Z1980 u47 47),Z2878⟩,⟨⟨Z404,Z4061,Z404,Z404⟩,Z1226,Z2218,Z3325⟩,⟨⟨Z614,Z4153,Z614,Z614⟩,Z1432,Z2349,Z3642⟩,⟨Z783,Z1751,Z2594,Z3881⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3998,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1021,Z2056,(R u57 Z2968 57)⟩,⟨⟨(R u65 Z450 65),Z4081,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1285 u121 121),Z2242,Z3437⟩,⟨Z645,(R u94 Z1481 94),Z2371,Z3733⟩,⟨Z805,(R u34 Z1812 34),Z2680,Z3914⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4023 u87 87),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1103 82),(R (R Z2114 u97 97) u121 121),(R u127 Z3061 127)⟩,⟨⟨Z529,Z4115,Z529,Z529⟩,(R (R Z1363 u31 31) u59 59),Z2269,Z3505⟩,⟨Z669,(R u94 Z1542 94),(R (R Z2456 u47 47) u64 64),Z3793⟩,⟨Z821,Z1866,(R (R Z2752 u119 119) u125 125),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3962,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z909 82),(R u98 Z1942 98),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4046,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,Z1187,(R u98 Z2163 98),(R (R (R Z3199 u30 30) u61 61) u64 64)⟩,⟨⟨Z565,Z4137,Z565,Z565⟩,Z1412,Z2329,Z3615⟩,⟨(R Z771 u95 95),(R u34 (R u1 Z1668 1) 34),(R u57 Z2499 57),Z3861⟩⟩,⟨⟨⟨Z158,(R Z3982 u87 87),Z158,Z158⟩,(R u18 Z983 18),Z2019,Z2904⟩,⟨⟨(R u1 Z414 1),(R Z4067 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1230 u87 87),Z2222,Z3333⟩,⟨⟨Z618,Z4158,Z618,Z618⟩,Z1438,Z2357,Z3680⟩,⟨Z787,Z1764,Z2622,Z3898⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4008,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1046,Z2064,Z2978⟩,⟨⟨Z498,Z4101,Z498,Z498⟩,(R u18 Z1297 18),Z2254,Z3456⟩,⟨Z650,(R u94 Z1528 94),Z2380,Z3741⟩,⟨Z809,(R u98 Z1826 98),Z2691,Z3919⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4027 u87 87),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u94 (R u82 Z1113 82) 94),(R u34 Z2122 34),Z3071⟩,⟨⟨Z541,Z4119,Z541,Z541⟩,Z1370,Z2273,Z3536⟩,⟨(R u94 Z700 94),(R u94 Z1549 94),(R Z2461 u64 64),Z3813⟩,⟨Z827,Z1888,Z2781,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3966,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R Z916 u66 66) 82),Z1955,(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z378,(R Z4053 u103 103),Z378,Z378⟩,Z1196,(R (R Z2191 u47 47) u59 59),(R u94 Z3221 94)⟩,⟨⟨Z590,Z4142,Z590,Z590⟩,Z1423,Z2335,Z3619⟩,⟨(R Z775 u95 95),(R u98 Z1735 98),(R u34 (R u18 Z2551 18) 34),Z3866⟩⟩,⟨⟨⟨Z184,Z3986,Z184,Z184⟩,(R u82 Z999 82),Z2026,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4071,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1234,Z2228,Z3372⟩,⟨⟨Z622,Z4164,Z622,Z622⟩,Z1444,Z2362,Z3697⟩,⟨Z791,(R (R Z1794 u97 97) u103 103),(R Z2641 u119 119),Z3902⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4014,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1070 u87 87),(R u57 Z2076 57),Z3007⟩,⟨⟨Z516,(R Z4106 u103 103),Z516,Z516⟩,(R u82 Z1322 82),Z2258,Z3463⟩,⟨Z654,(R u94 Z1533 94),(R u127 Z2420 127),Z3759⟩,⟨Z813,(R u98 Z1837 98),(R u55 Z2701 55),Z3924⟩⟩,⟨⟨⟨Z309,(R Z4032 u87 87),Z309,Z309⟩,(R u94 (R u82 Z1120 82) 94),(R u34 Z2131 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z545,Z4124,Z545,Z545⟩,(R Z1389 u95 95),(R (R Z2297 u47 47) u61 61),Z3574⟩,⟨Z724,Z1606,Z2466,Z3830⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,Z2788,Z3945⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
