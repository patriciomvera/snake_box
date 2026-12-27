import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2521448 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 117659958689846) (lf 141838208024582) (lf 141838208024582)) (lf 15637749897) (lf 43435743043599) (lf 1657386792527921200)) (node (lf 114910844690577) (lf 132503030849681) (lf 14564368595) (lf 3350935)) (node (lf 1253401) (lf 136901614297257) (lf 14832853203) (lf 3342667)) (node (lf 10738720918) (lf 1035941177416278150) (lf 1612345848116297798) (lf 3391869))) (node (node (node (lf 13355901063) (lf 136351925076026) (lf 13355901063) (lf 13355901063)) (lf 102816082649227) (lf 62127843434569) (lf 203417436438578)) (node (lf 14161207443) (lf 102816619602099) (lf 119311441748167) (lf 3408159)) (node (lf 7969714099905612644488) (lf 12550824107) (lf 105180088500219139439820828) (lf 3440987)) (node (lf 123705863954589) (lf 15638143177) (lf 66527500754985) (lf 119856431841296))) (node (node (node (lf 1006739467) (lf 131955220676686) (lf 1006739467) (lf 1006739467)) (lf 11611234445) (lf 123709085573265) (lf 1693419988130267224)) (node (lf 17044108140551) (lf 12416622741) (lf 53332287348761) (lf 3244331)) (node (lf 12550660235) (lf 1135011022429913260) (lf 6510338139) (lf 3359079)) (node (lf 56628003282983) (lf 129206509478091) (lf 1630361895557480490) (lf 126454038577176))) (node (node (node (lf 43432789811215) (lf 136354475212896) (lf 43432789811215) (lf 43432789811215)) (lf 97318524510375) (lf 5839151123) (lf 778303)) (node (lf 100615985504407) (lf 828762948696850582) (lf 136903762043081) (lf 3440955)) (node (lf 10478164998020239958028) (lf 56630687948871) (lf 12986944728738600517664) (lf 3482023)) (node (lf 1035923583082487942) (lf 7315529805) (lf 13429734148749316948012) (lf 102265185058846)))) (node (node (node (node (lf 9799024774) (lf 128655075131446) (lf 9799024774) (lf 9799024774)) (lf 58827026571307) (lf 12322848423038629232654) (lf 16175177905)) (node (lf 936845490254913676) (lf 1080961229026328720) (lf 14832836821) (lf 3514795)) (node (lf 84628054252200188107210772) (lf 833265998702641304) (lf 1810525) (lf 3457359)) (node (lf 53328528793629) (lf 5973286983) (lf 128108608413863) (lf 3408255))) (node (node (node (lf 40133852274697) (lf 1785946) (lf 40133852274697) (lf 40133852274697)) (lf 837765199746654346) (lf 62128917192781) (lf 8121131093)) (node (lf 15944596496403) (lf 102266662445202) (lf 118761685926086) (lf 3522847)) (node (lf 7969822190145161560200) (lf 68723570860085) (lf 123709890977949) (lf 3342685)) (node (lf 88521223381137) (lf 1663051) (lf 132506789404873) (lf 131951059927056))) (node (node (node (lf 1155211) (lf 123159664394326) (lf 1155211) (lf 1155211)) (lf 15906250925) (lf 123709085524113) (lf 16712016089)) (node (lf 30238650327059) (lf 31339772698647) (lf 66526963769429) (lf 3522863)) (node (lf 14698373259) (lf 4228309039) (lf 6376087639) (lf 3506535)) (node (lf 56628540137479) (lf 129207314800843) (lf 129758144315562) (lf 100066027552796))) (node (node (node (lf 25840603750407) (lf 136354877866086) (lf 25840603750407) (lf 25840603750407)) (lf 11812593830) (lf 120410953375891) (lf 2072801)) (node (lf 118209782161559) (lf 100617260679318) (lf 136903762026649) (lf 3350935)) (node (lf 14832607389) (lf 12027736546106405347334) (lf 15101272273) (lf 3506547)) (node (lf 7046766631) (lf 14832738507) (lf 139104127639757) (lf 119857371365406)))) (node (node (node (node (lf 4764852231) (lf 1523770) (lf 4764852231) (lf 4764852231)) (lf 58827026554891) (lf 13960339658) (lf 132506789224625)) (node (lf 1543675923) (lf 32439284441139) (lf 1761367) (lf 3178773)) (node (lf 119307280507017) (lf 1116994424494424216) (lf 53332555816989) (lf 3408215)) (node (lf 18143888220177) (lf 7047159881) (lf 1044962122311188646) (lf 3539327))) (node (node (node (lf 92919001325703) (lf 1966192) (lf 92919001325703) (lf 92919001325703)) (lf 4094009387) (lf 101553901350691461298487368) (lf 68727597867093)) (node (lf 99516339658901) (lf 4094107701) (lf 118761685827734) (lf 3195173)) (node (lf 14698143901) (lf 68723570810909) (lf 121510733389981) (lf 3440993)) (node (lf 1008894837687255184) (lf 58829979639883) (lf 1080992019110232232) (lf 86871619387416))) (node (node (node (lf 13624500363) (lf 126458467762266) (lf 13624500363) (lf 13624500363)) (lf 1433647) (lf 8855378520966094717072) (lf 68727329366109)) (node (lf 47830836371463) (lf 11437260579666835947558) (lf 66526426767385) (lf 3359031)) (node (lf 981886983952629898) (lf 178126521466952) (lf 6376054815) (lf 3457387)) (node (lf 127005338443943) (lf 981897982156300426) (lf 68727060930667) (lf 117658213859356))) (node (node (node (lf 1187857) (lf 138554169589866) (lf 1187857) (lf 1187857)) (lf 62125695688745) (lf 119861130453138) (lf 138555110064352)) (node (lf 100615985488007) (lf 66524279136281) (lf 9150593986187843240136) (lf 3227973)) (node (lf 18144022421519) (lf 113812943986823) (lf 1013430876934635680) (lf 3408249)) (node (lf 12416524455) (lf 15906513101) (lf 139104396091565) (lf 131951999451166)))) (node (node (node (node (lf 10134560903) (lf 123157785346106) (lf 10134560903) (lf 10134560903)) (lf 102816082665643) (lf 53331750412365) (lf 7852417075)) (node (lf 1220755) (lf 3959873587) (lf 12617996333166656897094) (lf 3375389)) (node (lf 119307817394313) (lf 11584834534455804051498) (lf 68725987057749) (lf 3539287)) (node (lf 10625473221738958618640) (lf 13490512009) (lf 66528037642343) (lf 100065222246416))) (node (node (node (lf 900812294115631238) (lf 119860592590926) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315267629) (lf 123709085573321) (lf 138554908508340)) (node (lf 954862087519248530) (lf 12685058227) (lf 66526426882133) (lf 3162407)) (node (lf 14698127499) (lf 139100906021037) (lf 139103053717661) (lf 3162467)) (node (lf 1482925) (lf 12175256455500821782538) (lf 59930564976683) (lf 113259898847256))) (node (node (node (lf 918820095555379338) (lf 138553095848026) (lf 918820095555379338) (lf 918820095555379338)) (lf 11142112670088899674150) (lf 5839167571) (lf 1711436585663037500)) (node (lf 87421443301523) (lf 101717107957927) (lf 119311441764505) (lf 3211577)) (node (lf 51131384602653) (lf 14228750536) (lf 53332555800609) (lf 3375473)) (node (lf 127005875364007) (lf 5436448843) (lf 68726792478765) (lf 128653330300956))) (node (node (lf 114908697043081) (lf 97318524526737) (lf 6241853525) (lf 3227907)) (node (lf 6715326495144419672198) (lf 11511308765289616048152) (lf 1558297154291458130) (lf 3162439)) (node (lf 10551960982613844549646) (lf 118211393151111) (lf 1884387) (lf 3539321)) (node (lf 11879653513) (lf 15906480269) (lf 1135039063399170220) (lf 1425454))))) (node (node (node (node (node (lf 1138823) (lf 119858981978166) (lf 1138823) (lf 1138823)) (lf 8560118009301034123400) (lf 12322848423588720623686) (lf 1657386792527724592)) (node (lf 792721505079361672) (lf 132503030833297) (lf 14832804051) (lf 3416479)) (node (lf 48929945346069) (lf 136901614297241) (lf 14832853195) (lf 3359055)) (node (lf 1318945) (lf 1035945575462789254) (lf 1612345848116297766) (lf 3416479))) (node (node (node (lf 13356032135) (lf 138550948364346) (lf 13356032135) (lf 13356032135)) (lf 129205167055019) (lf 62128917192783) (lf 203416228479026)) (node (lf 1466515) (lf 100617462112403) (lf 119311441748119) (lf 3440927)) (node (lf 7969822190145161576596) (lf 103366643826858) (lf 123709890978005) (lf 3473755)) (node (lf 88521357598865) (lf 14564270217) (lf 66528037642313) (lf 123154966773776))) (node (node (node (lf 2885804043) (lf 136353267253326) (lf 2885804043) (lf 2885804043)) (lf 15906218155) (lf 132505178595473) (lf 1693419988130267192)) (node (lf 30238650343447) (lf 16443187381) (lf 66526426882121) (lf 3309867)) (node (lf 14698143883) (lf 4228341815) (lf 6510338135) (lf 3408231)) (node (lf 56628540153895) (lf 113813212455051) (lf 129758144512202) (lf 136349643374616))) (node (node (node (lf 43433863553039) (lf 138553498501216) (lf 43433863553039) (lf 43433863553039)) (lf 96768768688294) (lf 6107586579) (lf 25636356158)) (node (lf 118208171548823) (lf 101167352135846) (lf 119311441666201) (lf 3506491)) (node (lf 12684861589) (lf 47834057990151) (lf 12986944728738600452128) (lf 3506545)) (node (lf 1035927981128999046) (lf 5436448781) (lf 13429788191944845393964) (lf 1294366)))) (node (node (node (node (lf 1105927) (lf 131953610063926) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 114912858300615) (lf 132507057660081)) (node (lf 936845490254913672) (lf 1080961229026295952) (lf 14564368533) (lf 3547567)) (node (lf 84628054252200188107210760) (lf 1116994424628740264) (lf 53332555817045) (lf 3490127)) (node (lf 18144022437905) (lf 7047028807) (lf 127008828350631) (lf 3441023))) (node (node (node (lf 84122371432583) (lf 1835104) (lf 84122371432583) (lf 84122371432583)) (lf 1053944578930204810) (lf 53331750395921) (lf 8121131061)) (node (lf 10182981059645284720658) (lf 1482805) (lf 972895731106496662) (lf 3211553)) (node (lf 10671595667) (lf 33539064438813) (lf 139103053766869) (lf 3318163)) (node (lf 123705863938201) (lf 50033081294923) (lf 132506789404841) (lf 136349106503696))) (node (node (node (lf 13624254603) (lf 128657222615126) (lf 13624254603) (lf 13624254603)) (lf 15906349229) (lf 132505178546321) (lf 16711884985)) (node (lf 47830836371475) (lf 34638307680295) (lf 66526426865689) (lf 3244337)) (node (lf 837756402579685514) (lf 4228309023) (lf 6376087631) (lf 3342697)) (node (lf 10847144907794660253702) (lf 120410416439435) (lf 1062978719843958954) (lf 102265050841116))) (node (node (node (lf 43432789794823) (lf 138553901154406) (lf 43432789794823) (lf 43432789794823)) (lf 11745444006) (lf 981902380739747986) (lf 2040049)) (node (lf 100615985488019) (lf 1515577) (lf 123709622395033) (lf 3547567)) (node (lf 121506572181645) (lf 12027736550504451858438) (lf 123709622460577) (lf 3178869)) (node (lf 3825606697) (lf 15906480331) (lf 139104127639725) (lf 123155906297886)))) (node (node (node (node (lf 2617434119) (lf 113262180548666) (lf 2617434119) (lf 2617434119)) (lf 58827831861259) (lf 13960339654) (lf 16174948529)) (node (lf 3422724115) (lf 3691421747) (lf 48934106587159) (lf 3162391)) (node (lf 119307280490633) (lf 1531963) (lf 68725718605909) (lf 3424599)) (node (lf 53328528777241) (lf 14027399367) (lf 127558852591782) (lf 83572547584016))) (node (node (node (lf 110511187370119) (lf 2031736) (lf 110511187370119) (lf 110511187370119)) (lf 3020251149) (lf 123709085573325) (lf 68727597867061)) (node (lf 117108525703317) (lf 7852204085) (lf 118211594469526) (lf 3227941)) (node (lf 12550643859) (lf 68723570745373) (lf 139103053766813) (lf 3490145)) (node (lf 160532187676712) (lf 50033081278475) (lf 1117024664621220008) (lf 100065759117336))) (node (node (node (lf 86321394720907) (lf 128657491050586) (lf 86321394720907) (lf 86321394720907)) (lf 26941189349391) (lf 8855446076609772716176) (lf 68727329366077)) (node (lf 47832447049751) (lf 11437260579666835947542) (lf 103972048106303450790821912) (lf 3424567)) (node (lf 981886983818330250) (lf 1679561) (lf 6375989279) (lf 3244397)) (node (lf 100616656707719) (lf 1053955576194228362) (lf 62129722712141) (lf 119857237147676))) (node (node (node (lf 44531361898509) (lf 136355548954736) (lf 44531361898509) (lf 44531361898509)) (lf 62125695688721) (lf 1744981) (lf 3162371)) (node (lf 118208171532423) (lf 66524279119897) (lf 9150593986187708924056) (lf 3260741)) (node (lf 34636696838159) (lf 127008023060679) (lf 1859683) (lf 3424633)) (node (lf 11342766217) (lf 14027432077) (lf 1135039063399416012) (lf 136350046027806)))) (node (node (node (node (lf 11208302727) (lf 126456320278586) (lf 11208302727) (lf 11208302727)) (lf 96218878664843) (lf 62127843434573) (lf 6644457523)) (node (lf 12013707411) (lf 3691405331) (lf 12617996333166656897046) (lf 3490077)) (node (lf 119309428072601) (lf 1414164371881812018) (lf 68725987057741) (lf 3211609)) (node (lf 10625756950164750401552) (lf 14564335817) (lf 62129454243913) (lf 102264245534736))) (node (node (node (lf 900812294652502150) (lf 123159127523406) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315365933) (lf 132505178595529) (lf 2039929)) (node (lf 1237015) (lf 12148170901) (lf 48934106603545) (lf 3211559)) (node (lf 14698373277) (lf 139100906021021) (lf 139103053652125) (lf 3228003)) (node (lf 12081004712) (lf 12175328513094859710474) (lf 1630362445917470794) (lf 117657945423896))) (node (node (node (lf 918828892453707914) (lf 126458870415456) (lf 918828892453707914) (lf 918828892453707914)) (lf 11142112670088899674126) (lf 6107603027) (lf 1711436585662906428)) (node (lf 100615582834835) (lf 101717107957911) (lf 123709622509769) (lf 3277113)) (node (lf 10478020867438799912972) (lf 1630279) (lf 53332555735073) (lf 3408241)) (node (lf 127005338427527) (lf 6241755211) (lf 68727060930637) (lf 136349911810076))) (node (node (lf 114910844559501) (lf 132503030849709) (lf 7852499029) (lf 3260675)) (node (lf 7895918115861830975622) (lf 101717107974297) (lf 1558297154291458122) (lf 3211591)) (node (lf 86441664369572614550765582) (lf 127007486173319) (lf 1917155) (lf 3187075)) (node (lf 15637815465) (lf 8707854109071898132620) (lf 1974385) (lf 102266795671606))))) (node (node (node (node (node (lf 1204359) (lf 123157516910646) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 12322848423588720623630) (lf 1657386792259289136)) (node (lf 936836693155217544) (lf 132503030800529) (lf 16443416787) (lf 3449251)) (node (lf 48932092846103) (lf 136901614280857) (lf 14698569931) (lf 3408207)) (node (lf 18144022470681) (lf 1646665) (lf 1612345848116068390) (lf 3359103))) (node (node (node (lf 891803995751907463) (lf 1687630) (lf 891803995751907463) (lf 891803995751907463)) (lf 129204361715851) (lf 53331750412305) (lf 2007157)) (node (lf 1728659) (lf 102816619585683) (lf 119311441649815) (lf 3473695)) (node (lf 7969822186296669536392) (lf 1548349) (lf 123709890977997) (lf 3490139)) (node (lf 123705863954585) (lf 15638012041) (lf 66528037642281) (lf 126453501706256))) (node (node (node (lf 5033287691) (lf 138552290541646) (lf 5033287691) (lf 5033287691)) (lf 12685025453) (lf 123709085556881) (lf 1693419988130136120)) (node (lf 47830836387863) (lf 1499191) (lf 48934106505241) (lf 3440943)) (node (lf 14698373279) (lf 4228341807) (lf 6510338127) (lf 3424615)) (node (lf 30239724199943) (lf 129207314784459) (lf 129758144512170) (lf 138548666662936))) (node (node (node (lf 25840603750411) (lf 128658296356966) (lf 25840603750411) (lf 25840603750411)) (lf 96768768688294) (lf 120410953392339) (lf 2072825)) (node (lf 100615582834823) (lf 101167352135830) (lf 136903762043033) (lf 3522875)) (node (lf 14832345237) (lf 56630151012359) (lf 12986944728738332016672) (lf 3391859)) (node (lf 1035927981531652230) (lf 7315628109) (lf 132507057873101) (lf 113260301500446)))) (node (node (node (node (lf 1543626759) (lf 136351656640566) (lf 1543626759) (lf 1543626759)) (lf 32438747488267) (lf 114363102478534) (lf 16175145169)) (node (lf 7674638256168252833928) (lf 1080961228892078224) (lf 14832803989) (lf 3383707)) (node (lf 84122774184073) (lf 1116994424628740248) (lf 53332555817037) (lf 3211601)) (node (lf 53328528793625) (lf 5973352521) (lf 127558852821190) (lf 3473791))) (node (node (node (lf 92918464454791) (lf 1884262) (lf 92918464454791) (lf 92918464454791)) (lf 1417261) (lf 62128917192777) (lf 8389566549)) (node (lf 86321931657363) (lf 3825639475) (lf 118761685926038) (lf 3277089)) (node (lf 10671595659) (lf 68723570860077) (lf 121510733455517) (lf 3375457)) (node (lf 123705863905425) (lf 58829174317131) (lf 136904835915977) (lf 138548129792016))) (node (node (node (lf 1400971) (lf 138552827412566) (lf 1400971) (lf 1400971)) (lf 15906218125) (lf 132506252353681) (lf 1121530463204868280)) (node (lf 47832446984211) (lf 30239992635415) (lf 66526963769417) (lf 3277107)) (node (lf 981871590655541386) (lf 4228243487) (lf 6376087583) (lf 3359083)) (node (lf 10847144912192706764806) (lf 129206509461643) (lf 129207784521898) (lf 1277980))) (node (node (node (lf 43433863667727) (lf 131957099724906) (lf 43433863667727) (lf 43433863667727)) (lf 1450033) (lf 117661972979858) (lf 2040033)) (node (lf 118208171532435) (lf 66524279136309) (lf 136904298930329) (lf 3178821)) (node (lf 8117414157133615890572) (lf 118211393167559) (lf 15101272225) (lf 3252619)) (node (lf 7046897705) (lf 13758980237) (lf 130307900154029) (lf 126454441230366)))) (node (node (node (node (lf 4764917767) (lf 117660227125306) (lf 4764917767) (lf 4764917767)) (lf 10994520702001000833034) (lf 13893189830) (lf 1085497268139327664)) (node (lf 3422740499) (lf 3959857203) (lf 48934106488855) (lf 3277079)) (node (lf 119309428007061) (lf 33539064487979) (lf 68725718605901) (lf 3473751)) (node (lf 53328528777233) (lf 14564270279) (lf 127008761233574) (lf 85771570872336))) (node (node (node (lf 92919001391241) (lf 2064508) (lf 92919001391241) (lf 92919001391241)) (lf 7315234859) (lf 132505178595533) (lf 13724936103172250435636)) (node (lf 117110136316053) (lf 7852236853) (lf 1777753) (lf 3309861)) (node (lf 14698127507) (lf 139100906021045) (lf 123709890928797) (lf 3514795)) (node (lf 1417385) (lf 58829174300683) (lf 1925227) (lf 102264782405656))) (node (node (node (lf 95118293082253) (lf 131956025983066) (lf 95118293082253) (lf 95118293082253)) (lf 26941189316623) (lf 1728595) (lf 68727329235005)) (node (lf 47832446984199) (lf 11437260579666835849238) (lf 123709622509781) (lf 3473719)) (node (lf 981886983952547978) (lf 1745097) (lf 1843297) (lf 3309933)) (node (lf 127005875314855) (lf 1053962173263995018) (lf 62129722712109) (lf 123155772080156))) (node (node (node (lf 44532435656719) (lf 138554572243056) (lf 44532435656719) (lf 44532435656719)) (lf 62125695639569) (lf 5973385299) (lf 3187075)) (node (lf 118209782210711) (lf 66524279021593) (lf 1794139) (lf 3293509)) (node (lf 10551960966121102950414) (lf 118210990497927) (lf 7181492323) (lf 3449251)) (node (lf 15637749927) (lf 15906611405) (lf 1135039063399415980) (lf 138549069316126)))) (node (node (node (node (lf 13355786375) (lf 128655343566906) (lf 13355786375) (lf 13355786375)) (lf 129204361732267) (lf 44535523155985) (lf 203417436569682)) (node (lf 1237139) (lf 3959840787) (lf 12617996333166656798742) (lf 3522845)) (node (lf 119309428007049) (lf 1414164371881812010) (lf 68725987057693) (lf 3359067)) (node (lf 88521357631641) (lf 15638077641) (lf 62129454243881) (lf 1179664))) (node (node (node (lf 900812294652559497) (lf 126457662455886) (lf 900812294652559497) (lf 900812294652559497)) (lf 11879686315) (lf 114912858284177) (lf 66528306077785)) (node (lf 17044108140563) (lf 16443154611) (lf 53332287348809) (lf 3326247)) (node (lf 12550660243) (lf 139100905971869) (lf 9298167940976811344076) (lf 3309923)) (node (lf 1368103) (lf 12175328519691929477130) (lf 1630362445917470762) (lf 119856968712216))) (node (node (node (lf 17043571204107) (lf 128657893703776) (lf 17043571204107) (lf 17043571204107)) (lf 11142112670088899641358) (lf 6107619411) (lf 1711436585126035516)) (node (lf 118207768879251) (lf 101717107859607) (lf 136904298930391) (lf 3359035)) (node (lf 10478164982626875768844) (lf 47834058006599) (lf 53332287299617) (lf 3441009)) (node (lf 127005875298439) (lf 7315497035) (lf 68727060930605) (lf 138548935098396))) (node (node (lf 97317584773257) (lf 97318524493969) (lf 6241820693) (lf 3293443)) (node (lf 7896026202252887867526) (lf 136901614297269) (lf 1558297154224275530) (lf 3342663)) (node (lf 10551960982613777367054) (lf 127008023044231) (lf 1892455) (lf 3219847)) (node (lf 12416524425) (lf 1695823) (lf 62129722695729) (lf 1490998))))) (node (node (node (node (node (lf 1204363) (lf 126456051843126) (lf 1204363) (lf 1204363)) (lf 32438747504683) (lf 12322848423588720590862) (lf 16175177937)) (node (lf 936845489248239752) (lf 1080961229026328744) (lf 14295916693) (lf 3482023)) (node (lf 48932092911641) (lf 136901614182553) (lf 120960977617098) (lf 3440975)) (node (lf 18144022470673) (lf 5436416071) (lf 1612345298024710182) (lf 3383707))) (node (node (node (lf 13745036271623) (lf 1753174) (lf 13745036271623) (lf 13745036271623)) (lf 129205167022219) (lf 62127843434513) (lf 8389599349)) (node (lf 14161436819) (lf 100067639189650) (lf 118211661586583) (lf 3490079)) (node (lf 7969822190145161576584) (lf 33539064504349) (lf 139103322218715) (lf 3539291)) (node (lf 123705863954577) (lf 8560262142083443769480) (lf 13282160193960348811304) (lf 128652524994576))) (node (node (node (lf 5033517067) (lf 119861129461846) (lf 5033517067) (lf 5033517067)) (lf 11879686285) (lf 132505178579089) (lf 1693419987324829752)) (node (lf 47832447000599) (lf 31339772796951) (lf 66526426882073) (lf 3457327)) (node (lf 14698373267) (lf 4228341791) (lf 6510338079) (lf 3457383)) (node (lf 56628540203047) (lf 129206375243915) (lf 1062978719843958954) (lf 86871887822876))) (node (node (node (lf 43432789794827) (lf 131956831289446) (lf 43432789794827) (lf 43432789794827)) (lf 11812593834) (lf 118211795902611) (lf 2072817)) (node (lf 118207768879239) (lf 101167352037526) (lf 123709622493337) (lf 3162431)) (node (lf 14832345229) (lf 12027664488512367419398) (lf 12986944727638820388896) (lf 3424627)) (node (lf 3825541159) (lf 14027432139) (lf 132507057873069) (lf 117658348077086)))) (node (node (node (node (lf 2617368583) (lf 138550679928886) (lf 2617368583) (lf 2617368583)) (lf 58827831894059) (lf 114363102478534) (lf 16175145137)) (node (lf 1204243) (lf 1466419) (lf 16443416725) (lf 3244303)) (node (lf 101715631349911) (lf 1116994424628641944) (lf 68725987057755) (lf 3359063)) (node (lf 53328528793617) (lf 7047094345) (lf 127558852821158) (lf 3506559))) (node (node (node (lf 110510650499207) (lf 1917034) (lf 110510650499207) (lf 110510650499207)) (lf 3288703019) (lf 62128917192721) (lf 8389566517)) (node (lf 117110136283283) (lf 7852171315) (lf 972895731106496662) (lf 3178789)) (node (lf 12550660253) (lf 68723570860061) (lf 139103053766861) (lf 3408225)) (node (lf 1008894837821505680) (lf 58829979623499) (lf 136904835915945) (lf 85772107743256))) (node (node (node (lf 1663115) (lf 123159932829786) (lf 1663115) (lf 1663115)) (lf 8707709976289488486540) (lf 8855446076609906966728) (lf 2072701)) (node (lf 30238650327047) (lf 34638307581975) (lf 66526963769369) (lf 3309875)) (node (lf 981886983952629906) (lf 11732412989545260630046) (lf 6376054863) (lf 3391851)) (node (lf 100617059377319) (lf 129207314768011) (lf 1941613) (lf 113260167282716))) (node (node (node (lf 81605370723237347941498886) (lf 136355146301546) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 62125695688749) (lf 119860996235410) (lf 1974497)) (node (lf 118209782145171) (lf 66524279136297) (lf 136903761928345) (lf 3195205)) (node (lf 1302559) (lf 127007486189767) (lf 15101206689) (lf 3375481)) (node (lf 11879653543) (lf 14832771277) (lf 139104396091597) (lf 128653464518686)))) (node (node (node (node (lf 4765048839) (lf 119859250413626) (lf 4765048839) (lf 4765048839)) (lf 10994736874783114616842) (lf 1712209) (lf 7852548179)) (node (lf 5570224147) (lf 32439284424723) (lf 47834326425623) (lf 3522841)) (node (lf 101715631349897) (lf 34638576115755) (lf 68725718605853) (lf 3490135)) (node (lf 53328528744465) (lf 15638012103) (lf 1908841) (lf 86871082516496))) (node (node (node (lf 110511187435657) (lf 117661569302606) (lf 110511187435657) (lf 110511187435657)) (lf 4094042157) (lf 114912858316945) (lf 136355885252788)) (node (lf 954862087250813074) (lf 12416622771) (lf 53332287348821) (lf 3326245)) (node (lf 12550643851) (lf 103916399599773) (lf 123709890863261) (lf 3539297)) (node (lf 1482921) (lf 58829979607051) (lf 59930565173291) (lf 1245208))) (node (node (node (lf 112710479126669) (lf 136354072559706) (lf 112710479126669) (lf 112710479126669)) (lf 25841409253391) (lf 50033618231379) (lf 1711436585663037532)) (node (lf 84023517546404981246148614) (lf 11437260579116744491030) (lf 136903762043093) (lf 3522871)) (node (lf 1286173) (lf 1745101) (lf 53332555800657) (lf 3285391)) (node (lf 100617059360903) (lf 1053962173398212746) (lf 68726792478797) (lf 126454307012636))) (node (node (node (lf 44533509529617) (lf 138555109113976) (lf 44533509529617) (lf 44533509529617)) (lf 11215841098488869093392) (lf 6241820755) (lf 3195139)) (node (lf 118209782145159) (lf 11511025036863824265240) (lf 12765570287955625001034) (lf 3342661)) (node (lf 10551960982613844549654) (lf 127008023109831) (lf 194620672491619) (lf 3506553)) (node (lf 12416589993) (lf 14832738445) (lf 1135037413930401964) (lf 100067235512366)))) (node (node (node (node (lf 11208417415) (lf 131953878499386) (lf 11208417415) (lf 11208417415)) (lf 129205167038635) (lf 53331750412361) (lf 203417436569650)) (node (lf 12013723795) (lf 11289668611578937106450) (lf 12617996332616565440534) (lf 3359007)) (node (lf 6789122479188201341064) (lf 1414164371814629418) (lf 68725718556701) (lf 3391835)) (node (lf 88521357631633) (lf 14027399305) (lf 66527500755017) (lf 113259361976336))) (node (node (node (lf 1138699) (lf 128656685744206) (lf 1138699) (lf 1138699)) (lf 12684992683) (lf 132506252353743) (lf 66528305946681)) (node (lf 47830433718291) (lf 12685090997) (lf 66526963769431) (lf 3162411)) (node (lf 14698143891) (lf 139100905906333) (lf 9298154428528259072156) (lf 3342691)) (node (lf 30239724216359) (lf 120410416455883) (lf 1630362445917274154) (lf 123155503644696))) (node (node (node (lf 25840603766799) (lf 131956428636256) (lf 25840603766799) (lf 25840603766799)) (lf 11142112669538808283150) (lf 50033618214931) (lf 1139544861982818492)) (node (lf 87421443301511) (lf 100617327796375) (lf 123709622509721) (lf 3391803)) (node (lf 10478164998020239958036) (lf 56630151028807) (lf 12986944728738600517712) (lf 3457393)) (node (lf 819750800968704134) (lf 6241787981) (lf 68726792233005) (lf 100066161770526))) (node (node (lf 114910844559497) (lf 132503030849705) (lf 7852433429) (lf 3326211)) (node (lf 7896026205551422750854) (lf 101717107875993) (lf 121510733439179) (lf 3162443)) (node (lf 10805829783) (lf 963883583378350214) (lf 57731273482279) (lf 3375485)) (node (lf 15637881001) (lf 44535523139599) (lf 1657386792527921232) (lf 113261912113206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e7443cc2730ff1 0x108c2a2840290f7 0x21fe1cd835890fb 0x220620a83930821) (w 0x1d02441c87b0c09 0x1e1c34f48858f0e 0x216c2cc88608d3f 0x222621b8410910f)) (q (w 0x1d72445c7750ee5 0x1814446c7730eea 0x22462718358911f 0x1dcc449c7750e61) (w 0x190244bc565112b 0x1a7c39648998b32 0x1a343c286629137 0x227e3c3876e913b))) (q (q (w 0x1e12450c7870e59 0x198c39688a38f0e 0x1dba453c565114b 0x1e1c36e48a9910a) (w 0x1d1a456c72d1157 0x22c62c388af8d0e 0x198c451c8a30edd 0x227e44f86d09167)) (q (w 0xb9245ac3c90a0d 0x7d42d948b785d6 0x22ee1f3887e9173 0x1e1c3ac48bd8826) (w 0xd62460c785117f 0x1aa2461c437087a 0x1db43a948c58d16 0x178e1a885e30de2)))) (q (q (q (w 0x962378c22304d5 0x223c44c48c7838e 0x23263c78662911f 0x1aa4331868b0f21) (w 0x232e1ad84148d53 0x602466c09d0301 0x65c2b248cf81be 0xd143fc48d1885e)) (q (w 0x23561a587e291a7 0x3a407188d78ffa 0x133c41387b7095a 0x12c246cc4b5097e) (w 0x209c3db88db81ce 0x237625a84bf099e 0x237e2a08543108d 0x105245ec8bd0829))) (q (q (w 0x166444148e18796 0x238e107825a9107 0x1eec288819d0fa1 0x158c25f84cf108e) (w 0x164a472c1830aca 0x110420948e783b6 0x23ae0d3818091d3 0x23b631983290cb1)) (q (w 0x12c2477c01b0075 0x1d02478c3930736 0x22343004741917e 0x17442cc88f38c8e) (w 0xe0421a835891eb 0x6ac41548f78726 0x20ac293883491f3 0x120445d48fb9052))))) (q (q (q (q (w 0x23f633788309177 0x1e0c39748ff9056 0x38c0c049018f02 0x241617f811e9207) (w 0x1c22483c7350e65 0x1cd438547098ec2 0x242634286d28e17 0x22485c89b0ac5)) (q (w 0x243e09a890d8272 0x1cb4488c7870e39 0x245634486e29227 0x1a8436fc7830dbd) (w 0x245648a8724922f 0x2248cc90f102d 0x246448dc133026e 0x2476488877e9233))) (q (q (w 0x4ac48fc12d0011 0xd4434086f69243 0x10e41ac49238d6e 0x249e1bb840c924b) (w 0x198a492c5251249 0x1364448478b8f16 0x24a634386c69123 0x24ae4158543104d)) (q (w 0x53e0a88007029d 0x20940a8c43306b1 0x1f8c2a88826925b 0x24c60a18008925f) (w 0x1dd43894933827e 0x127449bc6a3126b 0x1c3e3c3870e9273 0x2424351493b8ede)))) (q (q (q (w 0x24fe1a387e2927b 0x198c36387610f19 0x1a2c36446c784ba 0x86e10d82668d93) (w 0xd624a0c1d905d1 0xa6416b452f8a5e 0x200425f880c9287 0x1c3c3964945900a)) (q (w 0x25263c18780928f 0x250a353c6890d4d 0x1df4358494b8686 0x5d24a6c1b30db2) (w 0x1bb41a8494f9272 0x6cc34086b692a3 0x1a0c3b286208d03 0x23224a9c7110d6f))) (q (q (w 0x129c20a46898d12 0x255e452856292ab 0x12b24acc2210011 0x4f4004495b88d2) (w 0x1fe24afc14112bb 0x1c0c20349618692 0x158a4b1c72d0d1a 0x1e0c38f49658a86)) (q (w 0x13e44b4c71112cf 0x1a9638486a492d7 0x1042383c7750e0d 0x241ac83c30866) (w 0x25be1e5850692db 0x21424b8c1d904d5 0x1664418497388ba 0x25d6336866f1066)))))) (q (q (q (q (q (w 0x1fe24bbc45d1051 0x25b24bcc7e3069a 0x16124b6c46508d2 0x59405c497b8b32) (w 0x1fba0b2c099091a 0x15d442e448d8aea 0x25fe15d80b892fb 0x12b24c0c22104cd)) (q (w 0x261626c898388ce 0x1e3a4c3c2bd0551 0x1aa40bd478f8e6a 0x262615282e482f7) (w 0x1a1c3af498b81b6 0x13c2e4857a8ebf 0x218c28b884e931b 0x92c2e4498f8faa))) (q (q (w 0xfc42fc4991847e 0xd541ab84529327 0x265e3138644932b 0x1d363b787870e99) (w 0x17fc3c3c88d0c8d 0x26661bd8412911b 0xc3618781b70619 0x1d9a187c76f132d)) (q (w 0x1b8637087678eea 0x196a4cbc3e707a9 0x1a0c3c0899b8c4e 0x26761bc80248d07) (w 0x191a1d3c1ff074d 0x3b4004499f8ede 0x104a4d1c0f31343 0x166444649a5882e)))) (q (q (q (w 0x25243b8488d8ba2 0x269e3bd86728ee3 0x26a60d980010d5e 0x1912104c2090422) (w 0x133c32242118c52 0x26b631387f29357 0x97a3b2c7830ec9 0x6f42c3425f841e)) (q (w 0x26b64d687f4935f 0x19ce33a86730001 0x2233ac3930705 0x26ce07889b181d6) (w 0x104a3adc9490eb5 0x189c31049b58042 0x105433a8410936f 0x26e62ba85c08ceb))) (q (q (w 0xb4a4ddc23d0455 0x10ec1ac49bd8532 0x270604e8008937f 0x26aa345c68b0dc9) (w 0x22ac3bf46e585e2 0x13402785cc9357 0x27161e484149387 0x159e2b388950c8d)) (q (w 0x271e21782730c09 0x9aa381c8bf0e05 0x8c13448bf840a 0x272e11182669393) (w 0x27360f781f91339 0x14ba3c3c7870c09 0x14be283852b8a56 0x99a3a8c7610ea1))))) (q (q (q (q (w 0x99a11fc23f048a 0x1e0c3a7476183de 0x273e2ba85868e9f 0x224e8c43b0825) (w 0x275606f89d381b2 0x159e21785990acd 0x249237fc77b0dfd 0x174432e49258a46)) (q (w 0x141c052893093af 0x276e20a882493b3 0x104a4eec8270a9e 0x8c0c089df8ade) (w 0x24bc4958933003e 0x1524414854f104a 0xbc441949e1904e 0xdb426a835893c7))) (q (q (w 0x11a44f2c4b3095a 0x20a41e583bf0012 0x20a24f3c7e30a9a 0x1f8c004854d0796) (w 0xe024f4c0f501de 0x27ae25984ad072a 0x27b63f189331051 0x20944f7c5530a96)) (q (w 0x27ce49987e293e3 0x27b62a0854713d9 0x27d602780a50011 0x136c4fbc36d0961) (w 0x15b44fa84ac93f3 0x27c44f489e70302 0x279e4f089ed1056 0xd6400283bf08dd)))) (q (q (q (w 0x12c4259848109b6 0x279c00f89e10046 0x27b6282882893d3 0x15044f649fb8a96) (w 0x27ec41289e91056 0x279c00f80230966 0x8c20a89e793c2 0x20ac2b6818093d3)) (q (w 0x20942a985450fc6 0x7c01184b113d2 0x174430149e993c2 0x27a42a989f293db) (w 0x1d124f9c54b1052 0x27a449947758eea 0x7840f882e493f7 0x279c2b7841093fb))) (q (q (w 0x3d44f98181104a 0x20a42a0882b13c2 0xddc20a49fb93f6 0x209421c892c93ff) (w 0x1194501c4111403 0xdb41ac4a05904a 0x281e4b78525081e 0x141a504c52506b1)) (q (w 0x14942834a0b8a46 0x2407789e5141b 0x2802503ca0b140e 0x20a45028a071416) (w 0x1f8c2a3854d1056 0x27a44f9882513f6 0x1f324f3c9e113ce 0x13413349e9865e))))))) (q (q (q (q (q (q (w 0x7940f181ef13e7 0x13544d184a906ee 0x27824fdc3fd1402 0x13544f389fb095a) (w 0x20a42a687e313c2 0x27ee1fe8a011416 0x27ec00f80230955 0xff44f08a0109aa)) (q (w 0x7c01184b293f7 0x281e2448358940b 0x20a43f18a051265 0x20ac2a085471417) (w 0x27ee20889e113f6 0x282a507c5751161 0x27ec41285530a96 0xdb420649fb93c2))) (q (q (w 0x602505c8251402 0x10542538a118ade 0x153441287e30822 0x278423288290a96) (w 0x280c41249fb93f6 0x27be4f789fb93f6 0x189c501c6691069 0x1b44346876f0c8a)) (q (w 0x514408829905a2 0x13743db883305e2 0x6f433084b509be 0x154c3f189e70ffa) (w 0x27844fd854b1052 0x27bc00f80230962 0x8c20a49ef93c2 0x27bc4158545104a)))) (q (q (q (w 0x151c41487e31266 0x27be4f7882b0a82 0x15044fdc9e51055 0x4fc11588290782) (w 0x244d189f512be 0x27bc4f0826700a2 0x284e04e84ac93eb 0xefc004835909aa)) (q (w 0x20ac414896d0796 0x27d43f185470a9a 0x7940f181b503de 0x279c4f0837706da) (w 0x8c4f8802313de 0x13541df835883cb 0x151c2a9882b104a 0x12cc25480ed0fc6))) (q (q (w 0x7944f789e108d2 0x12aa4b6c54d1052 0x104c500846709aa 0x152c2a088251056) (w 0x27844d1813f1052 0x1f8a4f3c00903ca 0x25b600489e712da 0x279e4128a010825)) (q (w 0x7942a385531056 0x27d6478841293e3 0x11a441584db0955 0x27d441283d10a8a) (w 0xd544f887e31346 0x2784004896d06a6 0x27ba4b6c1e513de 0xa324b6c96d009e))))) (q (q (q (q (w 0x135425849f18372 0x22ee45d84b093eb 0x7944f789e1140a 0x180250ac96d003e) (w 0x96612c85830b6e 0x7960f28a150825 0x27bc4f085051409 0x20942a5882912da)) (q (w 0x136c1ac41e583ca 0xb9c3fe45b789aa 0x12ca4b6c2eb05e2 0x24bc00489e186f2) (w 0x13c2828145028e 0x6041bc89de93df 0x209c41587e312be 0x20a42a485410a9a))) (q (q (w 0x2940a949df93de 0x6042b681a1095a 0x1534413882b0fc6 0x27be41485490a82) (w 0x23d4136826910f1 0xdec263896d105a 0x20d43ce84130f6e 0x15bc0d288331062)) (q (w 0x19b4337866911d6 0x6044f088271256 0x27ea43cc1e51266 0x21e43f1892f0a8e) (w 0x14141e483bf105e 0x21e602789df13de 0x6042b685050959 0x1f8c4158829104e)))) (q (q (q (w 0x154c2a2854b0a9e 0x20b243cc879104a 0xa3c17449df8b2a 0x27ee0da831093df) (w 0x20ba50ac20f1021 0x6043f14a178b92 0x15a420688250aa6 0x277443c84b10ada)) (q (w 0x15144ed456990f2 0x15a643c85691056 0x10424eeca010819 0x21e42834a1990f2) (w 0xc7445f88829437 0x1a3434286dd0eba 0xcbc321876f0ee6 0x1edc313896d084e))) (q (q (w 0x20cc41888350f3a 0x19a44758975034a 0x12842b8866d0cde 0x20440f286611436) (w 0x20b409887cd028a 0x154c3f1893306fa 0x153c41385691052 0x282236eca19104a)) (q (w 0xdd436e875d8a46 0x153c3f188271266 0x15a450c88250aa6 0x19b441946dd9052) (w 0x209245fc6270ee7 0x21e436e854b0822 0x21e626386448dbb 0x6d614581b50511)))))) (q (q (q (q (q (w 0x2792144ca110db9 0x2094500843308ca 0x24bc2a685531052 0xa2636e82890fc6) (w 0x151c3f183791265 0x151441285411052 0xa2449585691056 0x1f8c0a189a28513)) (q (w 0xa2441585470517 0x12a427f8a0a8ad3 0x148c1ac83fd06da 0x13fe2b485250b6e) (w 0x1b764168575105d 0x13fc41285530515 0xefc207428b8512 0x136c26a85b7125a))) (q (q (w 0x27400480210952 0x268c3f18553104a 0x141a27fc5690512 0xa2e14584ff009e) (w 0x1f8c2a989dd1049 0x129c2b4804f0286 0x13fe14584650512 0x268c3f1855313cd)) (q (w 0xa2c253846509fe 0x1042145c2890ad2 0xa244d184ff809e 0x15343f1854b104a) (w 0x9622b4c28b1052 0x1a1c3ac86c50e8e 0x1b4c36a868d0d0a 0xbc42cc82d50da2)))) (q (q (q (w 0x11ba12cc1c70cc2 0x13c20a46858906 0x15343f189a30d0f 0x20a42a588250512) (w 0x1d042c246c58516 0x19b441546d18c0a 0x96236ac5410da7 0x134135425984e6)) (q (w 0x20cc12c87f90e8f 0xa2405d81e50daa 0x20c4220879d0f6e 0x20ac2a58825087e) (w 0x89413542598a82 0x71c4ba86d08dab 0x20bc36a87f910f6 0xd6c1bb882d04b2))) (q (q (w 0x110421f88310d8a 0x38c3fe8569082e 0x20ac3f180f51346 0x152c2a0854d104a) (w 0xa240f2828b1052 0x16ec3a6864684b3 0x16542c985730b2e 0xbc42e8888d105a)) (q (w 0x19a44198835098e 0x105c21f88310cda 0xea449581e50826 0x27543db83c9105e) (w 0x20941e589b30ffa 0x20a449980210a9e 0x96449788270a92 0x1d442df41e58512))))) (q (q (q (q (w 0x276401089da8517 0x153c2a481e51052 0xa2412c892f104e 0x24cc010840e8ad3) (w 0xa242b485231402 0x153c412892f1256 0x96441385491052 0x10e40a841e583ca)) (q (w 0x9664fe82e882a3 0x1dfc32e42898146 0x269c37645698d1a 0x26a2346c3510002) (w 0x6ca14bc291052e 0x10bc2b246c59246 0x1bb639a87628da3 0x10323a6c89111b5))) (q (q (w 0x17c3cc488d8792 0x3140bb47f78fee 0x162c2bc48db8aa2 0x24ae15182e49247) (w 0x1912496c7830d41 0x189c451c6631146 0x22964528560925f 0x13dc4b6c9670f11)) (q (w 0x150428789a78cc6 0xeac1d9868c93ab 0x276e26e84ac93b3 0xf4e283804f07a5) (w 0x15a627b85690e39 0xea38ec5d10b75 0x7f44eec01d0732 0x12744a3856493cf)))) (q (q (q (w 0x28061a38176928f 0x1a3238fc92d0e3d 0xd6222bc45f08ae 0x13ea273c4eb09ce) (w 0x226c2b2492d8762 0x133c44b86469137 0x67c46648978b32 0xd6423283d09413)) (q (w 0x28661bb84b29417 0x9aa50dc50f09f5 0x1e2433147618ec2 0x13e44898560943b) (w 0x1a263448724943f 0xeec33f86e90e01 0x68c0c043bb8002 0x1bb637687329443))) (q (q (w 0x1cce2cd842d0bfd 0x1c4e38988930ac1 0x17fa449c89b02ed 0x24e40bb489b8846) (w 0x163a49cc34b01a6 0x1592511c1d50b56 0x133c2b04a25883e 0x198c3c78716944f)) (q (w 0xb9a514c49d0f1f 0x2292515c1d305fe 0x1e0c3c44a2d8a1e 0x195c3c0c6630f02) (w 0x1bde37b83508f07 0x157a3c4c77f0cb1 0x1c5a3c2c7851142 0xd2c51447178e6a)))))))) (q (q (q (q (q (q (q (w 0x1a2c3c848a181a6 0x28be331831f1453 0x1e4436bc6eb0dad 0xbc4518c66305a6) (w 0x842564a33818e 0x105c2064a358952 0xcbc18d4a3786b6 0x28ee21f84109473)) (q (w 0x12a251ec6d705ad 0x226251fca350702 0x7c0f048b39166 0x158a520c2e305ca) (w 0x34c0bb4a439226 0x23064608662948b 0xb9a523c5990b01 0x2841724a4983ee))) (q (q (w 0x29360ea858e9497 0x16342c7802306fd 0x29461bd8594949f 0x22e62c688b90b29) (w 0x1042529c30305cd 0xf145064a558782 0x16c60fa85b0941b 0x12a425980e909e5)) (q (w 0x1bd637a835094af 0x28fa2f1c2390bc5 0x1e143314a5989ba 0x258e4b185648f0b) (w 0x198a392c7350e49 0x34c1694a299452 0x170c02883d094b7 0x28a418d4a5d8b8a)))) (q (q (q (w 0x1c1e38387449453 0x1d16331896d09f1 0x100a291c5231169 0xd8443e496d86c2) (w 0x29861bb84a894bf 0x1262531c1bd0b05 0x1840bc4a659276 0x29a602783d094cf)) (q (w 0x25fa477c1f311dd 0x3744c2497f8136 0x29ae2a68a00930b 0x286a515c0e51455) (w 0xd2c5224a1b8a82 0x237e46f88e4948b 0x28b2472c543128d 0x151c44949478a82))) (q (q (w 0x287e2a08a1e9127 0x233ec67d0001 0x19dc000467f8cfe 0x19e633c80008cef) (w 0x6ca000c67b0001 0x1ac40d9467b8d5e 0x1ac635981b28d5f 0xd3a0d9c6b50365)) (q (w 0x1bbc1a8434f8dce 0xd4637983508d67 0x198a35ac7910cc5 0x1cd434d46638f1a) (w 0x1a5e37586968d37 0x1ce234ec6eb0d39 0x1dec37c46e78ef6 0x1a4e3bd86928dd7))))) (q (q (q (q (w 0x1afa35cc77b0d71 0x1dec1a746bf8ef6 0x19de3be8676869f 0x1aca357c77d0d5d) (w 0x1db439d46b38efa 0x19e63b686788ddf 0x2358c76d0d61 0x1d5c1a840018eae)) (q (w 0x19f6395867c86a3 0x1af2379c72b0de9 0x1ba433f46bd8dd2 0x1ba62a88a448cff) (w 0x228237ac04d1319 0x12e437946f98aa2 0xd6c206472b8986 0x28744b384fc8e6b))) (q (q (w 0x1cee53288988e73 0x25b23abc0230011 0x259c382476d8762 0x6e00d81e08ef7) (w 0x1b123bec38d0d89 0x9623c6c59f0b42 0x180a3c8c0050142 0xefc20848a19182)) (q (w 0x344065867e92db 0x28b648e84fa931b 0x29161b1835d0d19 0x1cfa532c5171259) (w 0x6f42c94a6d8cfe 0x2282537c35b0b2e 0x3a425648a18ba2 0x29ce1be84b294e3)))) (q (q (q (w 0x29d646486a702ed 0x276253bc9490cb5 0x1dec27b4a7988c6 0x247648e84f894f7) (w 0x29f627c89690935 0x29fe22e84c7018a 0x2a063b4872509f1 0x196a541c7250e91)) (q (w 0x287248ec32f123a 0x186427c4a7794ee 0x100a542c65b1472 0x17e2381c5ff0e06) (w 0x170c2e68a878486 0x2a2e063849a9513 0x2762546c5cf0bfd 0x2a461b18a8f86ba))) (q (q (w 0x8ec2f086f30ea9 0x29b653685768eab 0x253e1b08061129d 0x236a549c5050821) (w 0x69448148db8316 0x2a5607881809207 0x60248ec5171239 0x176c3624a978176)) (q (w 0x23042ff4a998bba 0x2a761e48a889537 0x2a1254fc4550959 0x145c27c4a858a2e) (w 0x1e4605387909543 0x2da551c7670e41 0x12ca05bc16d0132 0xec44d34aa586b6)))))) (q (q (q (q (q (w 0xdae008836a934f 0x169a3c2c4230f09 0x38c25645a783da 0x14e429d8358954f) (w 0x14ee2b986228a73 0x169430281eb0c85 0x2aae2e886569553 0x12c425480a108dd)) (q (w 0x2abe2b9861e955b 0x1632558c5770c3d 0x38c2584ab386e6 0x10141b58402956b) (w 0x2ade07484b086d7 0x100a55cc3730b25 0x19fa55dc3df07b6 0x101c2018045001a))) (q (q (w 0x19042d38644957b 0xb1e163829e8b4f 0x22557c28f155d 0xf142e14abf8142) (w 0x1141de4ac18bca 0x2121dec4070806 0x3dc5394ac387da 0x2b16234800894e7)) (q (w 0x17fc30283e50bc5 0xd6c25845e38b32 0xf941ed85ba958f 0x2aae3138aaa9593) (w 0x492565c0350405 0xe5c2c74acd92fe 0xdf42584acf8b2a 0x2b4e1ba84b095a3)))) (q (q (q (w 0x22485c90b02ed 0x11b256ac0e701ba 0xd5c506846d814a 0x2b6605182e495af) (w 0x17fa56dc3610931 0xdcc5564add8bb6 0x2ec54f4adf86aa 0x2b8e19c81ba95c3)) (q (w 0xd62572c6a50809 0x2a1a573c5310a5a 0x2a1e2e185cd07ea 0x1b0635886c1042d) (w 0x2542574c0f315a1 0x197237fc3bd0dfe 0x147419785631202 0xb9c15b82a895d7))) (q (q (w 0x2bbe0ee8aed85d2 0x11542834af181e2 0x1184065849e95e7 0x2bde2f285c295eb) (w 0x2be627084d706b1 0x2b422d6c5ad1565 0x12dc2af4ab381ee 0x13a41ac4afb8a32)) (q (w 0xfbc43f4afd89de 0x11b4283487f8912 0x2bfe2f4835888db 0x2c0619180a3054d) (w 0x2c0e0c680c511c9 0x19c035867f0e01 0xd8457a8407077a 0x19ec35f8214960b))))) (q (q (q (q (w 0x1e2c3b3861c960f 0x2c2e2cb858c9613 0x49a586c2a505d1 0x15e42e14b0f806a) (w 0x29e622d8a789623 0x2c4e2b0891309f5 0x1e3c56dc45d15b5 0x1bb637685628f1f)) (q (w 0x20a58ac0c302ed 0xea439a4b1780aa 0x2a161978a848e6b 0x244424c873509ed) (w 0xd5c23647358e1e 0x11b258cca9d150e 0xddc2c64b1b8902 0x2c7e24088b4963b))) (q (q (w 0xd62590c3bf08d9 0x3b44c14b238782 0x260e121822881db 0x2c961ad85750b01) (w 0x104a593c9850011 0xabc31a4b2986f2 0x2a2a31ac61d0c46 0xd5c5904a8b8982)) (q (w 0x2cb614d867e9657 0x2cbe21781950ac5 0x2c62598c3770825 0x541b44b198792) (w 0x2ab200ac49b0932 0x1042599c35506da 0x122458f4b35879a 0x2cde1b7840c963f)))) (q (q (q (w 0x22d257bc3c115ed 0x22542b04b399526 0x5c37d8366912b 0x1bea59dc5830d66) (w 0x70c2c14b3d8d66 0x117439a41c38b42 0x2cfe1d484108e6b 0x281a5a0c35b0b01)) (q (w 0xf044444b4387d2 0xf061e0840c9113 0x13c24dfc435137d 0xdb420944f18742) (w 0xa7e366829e968b 0x1052366c4bf0ac9 0x84c2e04b4786f6 0x2d2e0ee8a509693))) (q (q (w 0x2d360ee837b0b25 0x28645a7c48108dd 0x29404e8a1896a3 0x2d5626685e296a7) (w 0x2d5e2c683a11171 0xd625acc7170ed1 0x117424d4b5b87e2 0x2ad64488ab496bb)) (q (w 0x18125afc45d0931 0x25a424f4b618b32 0x1db25b1c45d09ee 0xc725b2c3b114f6) (w 0x1a0c3974b678d16 0x3840c046838ac2 0x223e2cc888e96d3 0x2dae1d081fb0b65))))))) (q (q (q (q (q (q (w 0x2db631986311531 0x12c25b7c01f157d 0x18241334b7186f2 0x137c2584b738b92) (w 0x1994334894496eb 0x2de6026800896ef 0x22f25bdc32f0cb9 0x27841bc84b10902)) (q (w 0x168c2d28a9896fb 0x16960798b7c8b47 0x196a5bfc6271019 0x14d41ac4b818566) (w 0x144450f4b838a6e 0x2e1e1408266970b 0x19025c4c60b04cd 0x9ec1334b8b8c4e))) (q (q (w 0x1cb43878b5e971b 0x9aa5c7c50f0abe 0x8945c8c76103c6 0x2d7c22e896a9727) (w 0xeee02283ba92d7 0x9aa5cac02304d5 0x141a4ddc2691376 0xa041344b97814a)) (q (w 0x2e6e0e8858e9733 0x12625cec70f133d 0xf424b4c4fd12d2 0x2e7e2e685c507d6) (w 0x21404481f913b9 0x191c45485849743 0x5b25d1c5991153 0x7d40f14ba58132)))) (q (q (q (w 0x2ea631e8656974f 0xc8a5d5c1d104c9 0x15340bc4bad8146 0x2ec62bd8594975f) (w 0x2ece08e81fd0079 0x225dac1950f8d 0x2ee60778bb781ee 0x19325ddc7750b05)) (q (w 0xf2c0044bbd8c4a 0x12a45b784b0977f 0x2f0e5a784b09783 0x104a5e2c09f0011) (w 0x6c24cbc415132e 0xbec0924bc78606 0x1344dd40b5816a 0x104a5e5c26b1793))) (q (q (w 0x176432c48bb9176 0x2f3e23489ea979b 0x6c25e8c1d905cd 0x7d40ef4bd38236) (w 0xb420efc58d0b2a 0x1204258458d8532 0x1e8a5eac37913c2 0x260c2e14bd78886)) (q (w 0xddc2ca49838b9a 0x77e1bb81de97b3 0xb925edc4550c45 0x7840db81f10552) (w 0x2f0c2594bdd95da 0x2f54002846e97bf 0x1b843104be193c2 0x2f8e14c86208dc3))))) (q (q (q (q (w 0xd9a5f2c5790b8d 0x22ec50c4b3d967a 0x22f245dc37713fe 0x12c2250c4810942) (w 0x2b1a5f3c3a1072e 0xa3c4db4ac7896a 0x13ce27984ac97d3 0x1652478c8f11689)) (q (w 0x1c07e4b458042 0x105c59f40fd8006 0xb8c0788bc497d7 0x1dc432c4bed85ce) (w 0x27461b889d08ee3 0xc6221dc43b0705 0xa461a182910652 0x10c6359870d0861))) (q (q (w 0x27ba153c2a70645 0xc84174470d837a 0xfac2e649ef84d6 0x1b43cb4bef8b8a) (w 0x17c3cf4bf180c6 0x101a5f8cbf10fca 0x109c3024bf386c2 0x25864b087fc97eb)) (q (w 0x126a5fbc06d02f5 0x63c3ce4bf981a6 0x15825fdc82b0fc6 0x108c2024bfd8a3a) (w 0x3006211882497ff 0x2fbc2e6850514d1 0x1b43f14c038642 0x290c27d4c05904a)))) (q (q (q (w 0x1b0a521c6610a22 0x1da2603c2150cfa 0x12fc50f4769920e 0x302e1d88a429813) (w 0x275a342c5010d09 0x28b633083b1145a 0x190a606c5790b89 0x8640dd47718ee2)) (q (w 0xc8c16c826a981f 0x25e417d82ff181e 0x304646b893f1022 0x20c2609c26b12f1) (w 0xce46084c15971a 0xbfc0dd893f1022 0xba260bc8d705f6 0x1dc260cc1d701ca))) (q (q (w 0x30543b8c5d10b32 0xbac41688330c4e 0x30344174c15906a 0x92c13281d9182a) (w 0x305c6088325048a 0xbfc4088c0f0376 0x25e446b82fb0606 0x99c3fc4c11927e)) (q (w 0x7dc0f88268982b 0x306e607826a982f 0x1ff41a1881112c2 0x7dc1348960983b) (w 0xac25a8120983f 0x20c414688f50346 0x3042610c0df04da 0x10945214c23919e)))))) (q (q (q (q (q (w 0x12fc4b54c258762 0x3094412899d104e 0x45c415802506b6 0x145c6118183034a) (w 0x51409788290f9a 0xa043ce80df0cc2 0x6e416088331842 0xc1413482eb105a)) (q (w 0x20446088c1f183a 0x244b087fd0686 0xd0c408826b0442 0x204409e89610ffa) (w 0x307660887fd0686 0xba260fc66f1055 0x9ec1344c2181c2 0x188428b8a809847))) (q (q (w 0x51409788290f9a 0x6744f44a818cc2 0x308c41881810ee2 0x6023b8c3450ff2) (w 0x209c611caa70236 0x2a04414845508ba 0x2a0660880e1028a 0x6ec54087711021)) (q (w 0x20cc17582ff05f6 0x189c60880e10606 0xc0c4198c21051e 0x1dc64168c11183a) (w 0x20a44cb8c251049 0x5143e6879d1056 0x60c0ce81a3034a 0x307600185b5119e)))) (q (q (q (w 0x78c1a180231022 0x7c46088c218ffa 0x22543224c278ee2 0x145c41384bf112b) (w 0x46c3e6882b154e 0x19840c1819d034a 0x1b1208dcc1105d6 0x196c2d0842b0662)) (q (w 0x1cb43bf86430ac6 0x244426684c91116 0x145c27c8a1f0e42 0x1f343ce882b08aa) (w 0x6740d181a50236 0xbac33081810306 0x6ec1168c1101c2 0x1dc461381f105f6))) (q (q (w 0x1fe208dc82d0c4e 0x241a28c2983ae 0x4fc0a281431022 0x30b625f88269857) (w 0x309c08d8c2b1051 0x309208dc7711822 0xc0c6104c27832a 0x1dc40f8811b1066)) (q (w 0xb64185411b9822 0x20423b8c1f1056e 0x7743fc895f068a 0x257c4084c2183b2) (w 0x1ff40ed8c2b8686 0x3044610cc2112c2 0x11744134c2f8236 0x244427c84551432))))) (q (q (q (q (w 0x209428e86610e5a 0x30ce46988109863 0x13fc4af8c359376 0xdec0124c379332) (w 0x4fc0a180091873 0x105c2b18c311052 0x16d43308825186e 0x50c61a4c318a3a)) (q (w 0x16d46128829028a 0x60c0d1879d1862 0x694415819d0f9a 0x46c608810f022e) (w 0x2b3c1bf410f985e 0xd0c1108810822f 0x25843fe800904d6 0x60407080df01b2))) (q (q (w 0x43e6088c2f021e 0x189c174828f1501 0x20cc3fc83451022 0x20aa08dc9610606) (w 0x1e341f0866f0abe 0x18f431986311062 0x160c32d865d0b32 0x2444457872d0efe)) (q (w 0xea42b984fb0e46 0x20cc33089910b8a 0x20b41258325045a 0x4bc41487cd0a2e) (w 0xb641918c21028a 0xc0c608811b037a 0xbfc17d81bb043e 0x25843fc83451022)))) (q (q (q (w 0x20a208dc10f105e 0x209a1bfc517027e 0x1ff231ec82d06c2 0x20440dd834305f6) (w 0x88c10e81f71323 0x13ea540c26b04d2 0x1c943e6882906fe 0x243a4812b027e)) (q (w 0x15cc1d4804f0b06 0x20c42e285c90b32 0x75c0dd827b0492 0x43c417866105f6) (w 0x308441681f1037a 0xdfe08d82611822 0xd0c15f83231021 0x9841bf87fd0616))) (q (q (w 0x1dc441981f10236 0x88c10e899086ff 0x6ec1248c0c8e93 0x30841bf83051323) (w 0x7c43a482671822 0x46c087882f1502 0x37c61587fc821f 0x43e608810f01c2)) (q (w 0xc140dd8339054d 0xa9e15f83228237 0x4f408d87710616 0x30443fe83431022) (w 0x7c43a4810f106a 0x7644c8411b9502 0x1d24133811b05f6 0x99208dca8103e2))))))))) (q (q (q (q (q (q (q (q (w 0x209a1bfc1f703e2 0x188c22a845d14e6 0x144427d87210ece 0x20ac2b985790752) (w 0x1f3433485c50b92 0x514097828f1052 0x17ac19c832312be 0xbfc40881bb043e)) (q (w 0x1fe44b0834505f6 0x20d460886610236 0x18dc32f411b821e 0xf541ab83e90e93) (w 0x20941f984108ee3 0x6541278c2500b2 0x1dc4510879d036a 0x51409788290f9a))) (q (q (w 0x199c19c882f0282 0x38419086691056 0xbfc0dd83031822 0x46c087883505f6) (w 0xbfc17d82d91836 0x14440c1856680b3 0x1f340c088dd0f3a 0x20b40118a211052)) (q (w 0x30844af8145025e 0x20ac418805905d2 0x38417586690cce 0x20d418188331822) (w 0xd6c2ca4059821e 0x180c28886ec836b 0x21ec415842f032a 0x1f3451086690f3a)))) (q (q (q (w 0x51409782671052 0x17c412182491062 0x20d433080590b9e 0x6ec60880e1021e) (w 0x160a02cc2fb05fe 0x9d40d94567910a 0x10bc1ee86050de6 0xc5c3ce85bd0b82)) (q (w 0x11540c086230346 0x236426684c90c56 0x1d643b786470c86 0x1d0c442874f0eca) (w 0x20b42cc85750b06 0xbac17481bd03b2 0x3044070811b105e 0x6ec11683031066))) (q (q (w 0xd143fc82fb05fe 0x199c41886691056 0x2f2a116c10f106a 0x1fe408d822d05b2) (w 0x16602c8811068a 0x1c8a116c45d1811 0xde441342759162 0x30941168c1d104a)) (q (w 0x20bc182883312be 0x1ff41a188110236 0x68c3ce818300b2 0x1f340d2882b0a22) (w 0x303a08dcc11033a 0xc5e135826903ee 0x303c1a2c3391601 0x46c18b81f10376))))) (q (q (q (q (w 0x1ff41a1881112c2 0x43e087883500b2 0x204460888cf12bd 0x43c02c87fd0686) (w 0xd0c40881451052 0x16660880590ffa 0x26ea019c0330241 0xa9a087c26b043a)) (q (w 0x10bc420411b856e 0x14443ee42a7884a 0x75c13545f18a1e 0x1d0e4af88188ddb) (w 0x308a3b8c1a50301 0x75c57647dd81c2 0x2646610825891bb 0x3d400480a305d2))) (q (q (w 0x6c426e83109503 0xba40c081f11813 0x2be2606c1b901ea 0x30340438311086e) (w 0x279c0f881b90482 0xba40ec838104c2 0x20c2120c39501ea 0x20cc20b8443112e)) (q (w 0x16c57c882b010e 0x22240d387b7105a 0x15ac52a4c0d8306 0x3d425681b113ca) (w 0xe04120822b181a 0x198454081d904c2 0x12b41ca812b05d6 0x60405284b313ce)))) (q (q (q (w 0x16400480a305d2 0x15b45e9424181ea 0x20c24f2c4ad0502 0xbf441989e51746) (w 0x4ac175882d0376 0x12b425a81f1037a 0x76405284b306b6 0x3d40c080a305d2)) (q (w 0x6e413c8c0893cb 0x4ac02c826713ca 0x12b405182e903e2 0x6041208009014a) (w 0x28c174899101ea 0x2642120c0f50012 0xd54237499181ea 0x27965a784b10702))) (q (q (w 0x27ac1208143000e 0x3d416c899103b2 0x2042b781b093cf 0x26444f384ff04ce) (w 0x604096804d00b2 0x264616c80f50482 0x279e3ed84cf0f5d 0x295642b84cf0f79)) (q (w 0x904003899115d9 0x10944b1424181ea 0x199441a49638cc2 0x2a0605382a89323) (w 0xba2578c00515e1 0x30cc18881d7056e 0x9a46194ba380b2 0x30ca5e9c1f703e2)))))) (q (q (q (q (q (w 0x3d4120800511ba 0x30261a187fc8483 0xec42014c0d9022 0x306e1208c0c9823) (w 0x30760c080f312bd 0x30960bf8c239836 0x28145e1c0231785 0x20bc2118c0a9857)) (q (w 0x20c441487cd104a 0x88c336866b1056 0x5140c185a50236 0x306c0a08009025e) (w 0xc3602c830d1846 0x1641868c170611 0xc360eb89ee8613 0x30940a083090012))) (q (q (w 0xc2660d813d1836 0xec421385d10e05 0x198441488351062 0x302e0eb82e88e07) (w 0x12c401283a31765 0x305e09e8c1a9767 0x20a44158b850f99 0x12c40c184b509ba)) (q (w 0x2814011818108aa 0x51409e812f0012 0x7c408d83110282 0x258407a80591836) (w 0xc040dd4c238612 0x30be0ff8310984b 0x19bc4ba8703105d 0x20b44128c030cd2)))) (q (q (q (w 0xde417481450f3a 0x241be857906b6 0x258407a8b0d0282 0x1c0c2b684ac8e07) (w 0x69c0a080091766 0x3d460d8b0d0302 0x1c0e611830912c2 0x191c27d859f14f1)) (q (w 0x1cc441989111116 0x2e142b0864b0e5a 0x1f34412882d0a22 0x278425a88291056) (w 0xbac33084ad14e6 0x20ba2cfc00b12c2 0x1d9c31185750b9a 0x20b428884f90e42))) (q (q (w 0x1984414882b0f9a 0x2f545058ab30af2 0x11bc1aa83570902 0x4bc004859f08aa) (w 0x6040c18141028a 0xba41478c1b161a 0xc244b080f51846 0x2814174459f8e06)) (q (w 0x3d40a083210012 0x2f0c174464b827a 0x5040a283210012 0x3d42cf864b182e) (w 0x167e1848c1b12c2 0x192e3308a7b0811 0x2162381c46f0959 0x17c62f887d30a3a))))) (q (q (q (q (w 0x1ffa3e9c66114f9 0x1c4c5ae4a7386c2 0x29ee2ba88068e27 0x1eda53ec45d1709) (w 0xeac22b4ab3919e 0xcd419144578766 0x2ace55988d69767 0x2ace559895f11ad)) (q (w 0x1dca5cfc223173d 0x2f0e5598773898e 0x20aa601c66116b9 0x24d460184c11786) (w 0x2acc33084fb0e42 0x19a44154bc38762 0x144460bc8351807 0x265c4128bc30a2e))) (q (q (w 0x16d40a081810042 0x5144148ab3018e 0x2ace3fe8c1d104e 0x1bc45e1c01f0301) (w 0x1f340048ab3105e 0x4f40a0812f12c2 0xd4c1aa853e9567 0x263e2f8898e8a7f)) (q (w 0x1fba187c70f061d 0x2acc46b4c1b8ba2 0x12b451a80f89567 0x308e0ed8268983b) (w 0x30c6222844906b1 0x6ea61ac01f04d1 0x1df261bc27f04f6 0x8dc0f582b107be)))) (q (q (q (w 0x180432c86570bfe 0x171402885c283d7 0x30ee21185628efb 0x6ea61ec5990c01) (w 0x48261fc283050a 0x2541634c41806e 0x1c2c20242ad855a 0xb1e2a583b11192)) (q (w 0xd62621c7670c45 0x141c04c458896 0x2a6a623c46f155a 0x83c2de4a9b8ba2) (w 0x312e28787e89893 0x5522d7c5af0b1d 0xf242084c4d809e 0x31462208410989f))) (q (q (w 0x22c62ba88b10cc5 0x1efa629c39d0b65 0x218262ac4bf098e 0x1f0e62a87c30982) (w 0x60262bc4cf0f61 0xaf45404c5981ea 0xd541ab84509503 0x31761d8887098b7)) (q (w 0x2a062568a8105c9 0xaa262fc0a50959 0x318617382e3013e 0x76432683970b61) (w 0x3d425882e71502 0x20cc413859f0cd6 0x1edc41584cf0982 0x2a0c27c4a81896a))))))) (q (q (q (q (q (q (w 0x25d441485850a2e 0x75c3e6882d1266 0xd6c22a81bd03b2 0x12c425682e70342) (w 0x209c07a824118b2 0x20d43db8833098e 0x1f8c54086690cda 0xd1c3308313096a)) (q (w 0x9061898c331812 0x2e3441985b10c99 0x121c247804d11b2 0x25fc0dd800906aa) (w 0x26e25a82bb0136 0x10bc32d890112c9 0x20c4312851d065e 0x1994335864d106a))) (q (q (w 0x2ad441384bf1066 0xe41a983a50732 0x1e743e6809b024a 0x60c0d1819d1056) (w 0x73c0ec81d70302 0x1ff407082e705ca 0x9046198059096a 0xe204dc3130686)) (q (w 0x3843b84343873e 0x904189809b181a 0x90625f87e68137 0x26e1a3809b0fc5) (w 0x99a1cfc0e90fcd 0x2d64311448f844a 0x9a246cc45d16ba 0x99a480c1fb03ea)))) (q (q (q (w 0x13fc540c04d0c26 0x20444881b09507 0xd4c1ea888096b3 0x2c560c28b14981b) (w 0x25ca472c36111c9 0x25ce24d849d06c2 0xec42ba827509f9 0x108c3ff42758cc2)) (q (w 0x2c40944c639016 0x1bdc032867e98cb 0x2bf41828c6498cf 0x1a16052868495fb) (w 0x2fe2634c54d09f5 0x15245ae4bf98aa2 0x31ae06f8a2096bb 0x24b2605c0f71815))) (q (q (w 0x152c3b6492d8a96 0x2a862a68aa08edb 0x2992533c55314cd 0x150c57d4a658a96) (w 0x2b6e2a58ada95f7 0x29fa57ac55115e9 0x13045814a7f8a92 0x1e3e2a5878e9607)) (q (w 0x253a4b4c54912d1 0x154c39c494f8a9e 0x2c162a98b048e73 0x2eba545c5431515) (w 0x15245af4347868e 0x13862708b3296bf 0x30ea599c54517fd 0x15143c24bff8a8a))))) (q (q (q (q (w 0x269e2a589a68f0b 0x2d924b5c54912d5 0x15245b14b658a9e 0x1cd62a4873496c7) (w 0x1be33c868f00dd 0x19e6027850307a9 0x52e00180050295 0x164a187c30f16bd)) (q (w 0x26c53e468f8042 0x31b62ba85829877 0x2e9e0118589174d 0x31be42284250f59) (w 0x31c63ca84250f9d 0x22639c0eb1255 0x9a413381d7044a 0x31de0c1818098eb))) (q (q (w 0x20d40c1850f0459 0x199c466882b1066 0x24cc414866f0cd6 0x2b6263cc93f000a) (w 0x3ac63c88270b3e 0x105263cc93f1812 0x2de221dc4110876 0x9a463dc26703ae)) (q (w 0xc4c6198c7918fb 0x29c4f54c799812 0x31fe2cf82e50012 0x782640c0a30551) (w 0x21aa641c2a9000a 0xb92642c84506c2 0x23443694c878572 0x20d42e885bc91a3)))) (q (q (q (w 0x30240758b789913 0x8740dd4c8b927e 0x9d4172882f05fa 0x2441480a308ba) (w 0x6f449f804d1266 0x20b41b081d7039e 0xc4c6198c0903b2 0x1c54507882e991b)) (q (w 0x2ec075849d18ea 0x26c3308361191a 0x20b40de8267127e 0x30cc604826903b2) (w 0x13463f4a0f8626 0xff4507882701ea 0x75c0ec8267127e 0xc4c6198c0904d2))) (q (q (w 0x265c6068382941f 0xbf40dd821d181b 0x2405182e50612 0x76449f804d1266) (w 0x30cc60481d7039e 0x14433a43098626 0xc2407580f50012 0x99c49f8a0f104a)) (q (w 0x302413481d703b2 0x2e8a184c3131866 0x75c0788bed17a6 0x30240a1813f0012) (w 0x283e1898c33127e 0x31ea5e9cb7904cd 0x167c17282e70146 0x31ee0518c7c98eb)))))) (q (q (q (q (q (w 0x105c46f856f1055 0xd8441284130302 0x2214483858506b6 0x1664323876f0eee) (w 0x6f461082eb105a 0x26c50782e905ca 0x31d44138c7b1066 0x30cc1848c791062)) (q (w 0xc26604893f0626 0x2f4a3bbc1930f99 0x302418480f101d6 0xc261898c33127e) (w 0x31d62c78acf0b65 0xd842cc8b9d0939 0x108c4724b9d8cc2 0x1abc36c82f691cb))) (q (q (w 0x21ac2cc887685ef 0x1204499846e8db3 0x75c07a89eb0962 0x7546304c7983b2) (w 0x170c028822898f7 0x1b9c55842298b8a 0x3c400446e78cf6 0x22558c181009e)) (q (w 0x2c4a63ecbed03ae 0xf2c4148b138a22 0x60c0cf87cd18fa 0x26c3308c731562) (w 0x6ec49f88251812 0xc24469827d04f2 0x3c45d14ab18752 0x2e8e49f8c090626)))) (q (q (q (w 0x1f3409f8c3b1051 0x244668a090306 0x167c41384ff1746 0x10440dd8ab105fa) (w 0x1e74412827d04f2 0x234c1848c09127e 0x282620b842f0846 0x54c0eb83c91375)) (q (w 0x19b41884ab18012 0x7c414681b91877 0x2ac405182e505d2 0x26cc0c087710342) (w 0x109c412882b0822 0xc2460483130f3a 0x282420b85fb11a6 0x2ac64d9818083e3))) (q (q (w 0x30240f8882b034e 0x19a429f41f19412 0x21401d83a30ae2 0x2094213879d04fa) (w 0x4b402480e10822 0x105c0c0804f0286 0x13fc4124c738006 0x69c3ce8427191b)) (q (w 0xc24604882b18e6 0x7c44698a09082e 0x1e8c213883a83e3 0x31ce22e89689413) (w 0xb8a647c2a905c1 0x7c449f4c91978a 0x324e15182e283e3 0x17e264ac32f1335))))) (q (q (q (q (w 0x223a64bc5c517de 0x7c4184826d0136 0x9b404d8786911f 0x2bb23c3c1f10612) (w 0xc4c00481d701e2 0x326649f88d31812 0x19843b1890711a1 0x1e7402c87b70136)) (q (w 0xbf40dd88d304f2 0x234618481f71812 0x27b4417804f17c9 0x7c41368665106a) (w 0x8f44b88c990492 0x302417e81bb11a6 0x2346468830903ee 0x285a08bc1170b29))) (q (q (w 0x2f1a50bc3a90762 0x3ac0c0812b0cda 0xbf40dd827911a2 0xc2460481f71066) (w 0x2b62468c93f11a6 0xf3433a4bc781d6 0x26cc56c4c998006 0x13945664c9b98fa)) (q (w 0x2040d889950072 0x60427f812d1422 0x1d8407a82e511e2 0x23c664d8003009a) (w 0x23c4508c04f0ce9 0x30244128c9b0006 0x24fc2fd88d30612 0x1f345c286d291e3)))) (q (q (q (w 0x27ac0c1812d08aa 0xb9c0eb818118fe 0x234c604809b01ea 0x2e3c41a4acd927e) (w 0x198433686651056 0x209c1b081f10136 0x15f447883fd159a 0x322c4b848f19052)) (q (w 0x23c44168bd101e2 0x23c649f88d31812 0x50c499800518f9 0x234c604883311e2) (w 0x13f2468c8d1127e 0x20bc22a88f18762 0x9244138be50966 0x69c412828d06c2))) (q (q (w 0x1594027882b082a 0x2f1c0c1882918fa 0x25ec1ad8181141e 0x1d8c4888885120e) (w 0x9842cc86050eb2 0xb9c41681bd039e 0x302404d866117a2 0x17ec469830904da)) (q (w 0x234431d893f03e2 0xba40ec882c8ec7 0xc443c382b70b32 0x1d8c175805903ee) (w 0x18ec46983091812 0x6dc154476391a2 0x243a388d28f0f 0x30243b180eb01e2)))))))) (q (q (q (q (q (q (q (w 0x185c2c14a0f927e 0x1d6438788850936 0x20b444785990c0a 0x209c50781bd03b2) (w 0xc24136809b0cc2 0x2ec46881f111a6 0x24fc604876301ea 0xba45d189b083e3)) (q (w 0x30245f682b705fa 0x20c413f827b0376 0x185e18488d303e2 0x185a3b1c3b10b81) (w 0x234c60481d90e8e 0x1f340c18a428e8f 0x4fc09581811052 0x10fc00489b31056))) (q (q (w 0x104c1d4804f082e 0x7c44188c09082a 0x6c45ac8124911f 0x326c0c082bb025a) (w 0xe42cf80f505ca 0x102c1c984350876 0xa043a38c09087e 0x20c413f827b0376)) (q (w 0x223c18488d303e2 0xe4e3308b128613 0x307a21ac59f05c9 0x20a43e681830726) (w 0xea409f812b0302 0x13fc20880091366 0x302404d88250612 0x20d2184c1f11062)))) (q (q (q (w 0x25ac28b843b8cce 0xd840f888310136 0x7c641487cd0137 0x31fc09f812b104e) (w 0x1d1c4168c090012 0xe02447c30907fa 0x11c42378c7906aa 0x209a468c8d31812)) (q (w 0x1f34468809b13d6 0x50c096826b1052 0x234c4478007009a 0xc241fe8747105a) (w 0x50c09681f08137 0x26c07a89b3104e 0x1d1c4168c090612 0xc0eb86168137))) (q (q (w 0x24fc4698c090136 0x7c604e814c8137 0x17da184c09d01f1 0xec457243eb87d6) (w 0xbd436245f782ea 0x2740f082e085eb 0x3a41724617800a 0xe7e1cf87b08e8f)) (q (w 0x29fa29bc5370b6d 0xa840dd488f8a2e 0x1216242863891a3 0x18e63ed851710ad) (w 0x234e5d6804f0299 0x19fa49fc5990c85 0x198459749b18182 0x29c622a8a70941f))))) (q (q (q (q (w 0x1d6e4eb875b13d9 0xb924ebc9710af1 0x29fe00f81d311a2 0x25e2566cc350011) (w 0x19845134ae586fe 0x12cc1ca8a068cc3 0x145c5164a07895a 0x28b60108bb0944f)) (q (w 0x234a589c4c716b9 0x8fc1914b2f8a06 0x2b8e19a8ae296b3 0x17125c7c7650c3d) (w 0xb925d1cc970492 0x7641714bc781de 0x1e063c0899a9813 0x1f9263cc0f705cd))) (q (q (w 0x130c3204c7f86c2 0x309254cca990b46 0x1c2c2044c2585fa 0x1b8418f4c8b9192) (w 0x1b8604d850708aa 0x327641e81c70ffd 0x327e41d83b1109d 0x1eee06980c30f75)) (q (w 0x32863fd820f1011 0x1632651c0bb0959 0x314400458d8136 0x16323d9c7bb0f66) (w 0xea42df47bb838e 0x200604d86628b7f 0x2e8a514c09b1451 0x17e2652c5c50c12)))) (q (q (q (w 0x39c00443f987f2 0x32a6036883a994f 0x1f8a5f1c45d17c5 0x21ec4184cab869a) (w 0x20240e38864995b 0xa1a657c25d11c6 0x7e41434cb183ee 0x27ea659c089010a)) (q (w 0x92404449fb8372 0x14643794cb5849a 0x2b762148adc996f 0x88c65ccca504cd) (w 0x146c28c86f69977 0x32fe1e785cc997b 0x32da512c4cd1449 0x3941734cb78a36))) (q (q (w 0x76c5284cc183ba 0x4e00981ca94a3 0x330e2c7890118e9 0x1a025d4cba90abd) (w 0x1774662c2ef05da 0x2d661108b58998f 0x255a664cc9318c1 0x1d442de4ccb8a22)) (q (w 0x333e2878562999b 0x2cf2668c3c9172d 0x9a259ec4c9099a 0xf2c5b74cd383ae) (w 0x335e1e5841099ab 0x16ba66cc3c91475 0x333440045af83a2 0x2d9c35a4cdb8ba2)))))) (q (q (q (q (q (w 0x17941e285c896cf 0x19742dc84fa8bcb 0x25b6219896c8b73 0x14961ab85251641) (w 0x333a590c1bd04c5 0x33c3394ccf885e 0x341c6868c99bb 0xf8c020847f0122)) (q (w 0x5dc2b085630cb6 0x1dfc0b0815f02f2 0x22ac34d86a7120e 0xcbc28e831b0dc6) (w 0x13e2020c5470136 0x1ae433d40918a22 0x2ae23e80aa82bf 0x299a1f1c2991451))) (q (q (w 0x26c665447d8d52 0xbbc0df82d088ff 0x1aa604d8a2e8d37 0x157a35cc0c919b9) (w 0x1ecc3f348ab899a 0x332e02685cc945f 0x134e359871b09a5 0xc62359c4471889)) (q (w 0x764134471b841e 0x33762ba8622988b 0x492526c1ff1499 0x1d3c2e04cdf806e) (w 0x3182670c575143a 0x26c44e4ce3839e 0x20d44a3882899cb 0x21dc287885699cf)))) (q (q (q (w 0x12fc212884299d3 0x1fe2675c5610ac6 0x6f412a8ced84d2 0x12d450f425584da) (w 0x33c6287865a99df 0x4922f6c5ed0b91 0x87c2f64cf3806a 0x33de5c3883099eb)) (q (w 0x33ac2b084bf0f55 0x1f6c63886cc99d7 0x21dc63786cc99f3 0x1b366758cf90a3a) (w 0xa9c3cf84230f51 0x1e7e26087b6854f 0x159428784251071 0x143c53b4ceb8ac2))) (q (q (w 0x33e613c826694ef 0x278c3db4cfb8432 0x1ecc06387b093c7 0x73c1344cfd8922) (w 0x13e2680c27d19ff 0x170a681c7250926 0x23043024b239646 0x2bfe57f8b229a0b)) (q (w 0x319a363c1c70d8d 0x118c23a83d900d2 0x231427c84fb175e 0x1ad44528967071a) (w 0x11d62888a1d12ae 0x1f622b3c5670e59 0x340c53a4b2388ea 0x1e72633c8a51192))))) (q (q (q (q (w 0x1e82681c82500c6 0x1fd2683c7ad0a1e 0xec43d34c4b9896 0x211c06988029a13) (w 0x196c1f087549a17 0xf6427d465b8cae 0x143450e895712ce 0x211c23a87d09a1b)) (q (w 0x3940ee8c389a1f 0x140aa4c398056 0x2e946264d118006 0x2c408f4d1387f6) (w 0x2c3e17f8b0e9a2b 0x14e268bc0b10245 0xe8e091811f0746 0x93a68cc0530109))) (q (q (w 0x87e02a821f0bce 0x93e27d8a7909f1 0x21022f3c41f1155 0x48a455c83f0ba2) (w 0x188a274c4e90166 0x22253cc29908ba 0x142c37b4d1b84da 0x6e0f9801a9a3b)) (q (w 0x7ce438850f10a5 0x226a68fc0530011 0xbe2585c35b1616 0x1164346494d929a) (w 0x348e0c487cc9a43 0x24b2692c5110f99 0x117427c4d278a22 0x34ae1db84fc9a53)))) (q (q (q (w 0x31b2696c23d0375 0x24fc4374d2f838e 0x2082698c86510da 0x34ce40d881f127e) (w 0x34d60c4818f0f29 0x1e5a69bc01f0241 0x1f823cbcd35176a 0x28025dac81300da)) (q (w 0x61c3ea4d358312 0x6360c687b69a73 0x210a69dc33d0375 0x229a69ec7b9099e) (w 0x133c4104d3f8846 0x1eac26787929a83 0x15842b18d3d084a 0x34f653e87cc8f27))) (q (q (w 0x350e3e284cf10ed 0x1f6a3dacd410f69 0x143c6374d418a3a 0x350a6a2c5650ac2) (w 0x21326a3c7930a1e 0x21da6a4c7c50982 0x351c6a24d419a82 0x22ae45588449a8b)) (q (w 0x27aa6a3c98f1149 0x352e17384b30046 0x341c42c8a5519d5 0x12c2675c7931a8a) (w 0x15546a34d0796ae 0x351e49788749a8b 0x1052683c3771a0d 0x33544934d4d879a))))))) (q (q (q (q (q (q (w 0x22e46298a6115be 0x31d41bb8b1d16ae 0x2bb40118bdc9173 0x6dc63d4cd58f22) (w 0x353e4c985c898f7 0x267a6a8c3770961 0x354e2cc899f913a 0x24aa6aac1ed05ed)) (q (w 0x121c4bf492b81b6 0x3a43a384ad0246 0x9cc4608bf492ff 0x23062cc89c684e7) (w 0x260a0f0c02303c1 0x166468249c78792 0x29046418c609a0b 0xea410789b89483))) (q (q (w 0x320e2e887829373 0x31be637851d18e1 0x31c63d784c10fa1 0x355e00481dd17d9) (w 0x17d42f983f11969 0x17d63968cea8be7 0xfe233cc3e90cf1 0x3d421a424d849a)) (q (w 0x10d61288cac87f3 0x33f210dc2790435 0x26c18d4cad858a 0xc7604d831c8637) (w 0xc6218fc09b063d 0x26c1a743198136 0x28e604d8a38869f 0x2fca471c09b11c5)))) (q (q (q (w 0x152c608454f8a9e 0x2462a0809097e7 0x34aa608c5471a69 0xd2c58a454d8a9a) (w 0x28962a28a24962b 0x87a65ac541199d 0xafc643421f8506 0x185e0518616990f)) (q (w 0x1b1a2a8c5511271 0x151c48546c78692 0x242e04d8cae8a8f 0x2fda020c1890081) (w 0x26c5b349398aa6 0x1c4e2a0871296cf 0x322a542c09b1509 0x154c23e4bf78a96))) (q (q (w 0x150e2a186cc88fb 0x11d22a9c5491a51 0x26c4de44758a82 0x1a6e1a4869a8d9b) (w 0x296a2a2c5450bcd 0xcdc10f45e78696 0xcde04d871a843f 0x29da2a4c54911b1)) (q (w 0xd3449c45418a82 0x93e2a5824e869b 0x1e9a23ac18908e9 0x30ac4af454b9556) (w 0x215238dc0f5028a 0x90c0dd48d9987a 0x24e62e8885c8487 0x17024decc7f0fd9))))) (q (q (q (q (w 0x145c3e54a5b8c36 0x24bc36c4a77902e 0x263c3c046d9933e 0x153a615c86110c6) (w 0x92c64b4c7f884e 0x325e15280089917 0x31d236cc6d91a8d 0x12fc40c4caf83b2)) (q (w 0x414f4815902a 0x21ac64288b0853f 0x1faa426c84d10e2 0x1e5e3cb87a31a72) (w 0xd6c4f687410b0d 0x1d062088415082e 0x1f5237ec6fd06cd 0x6dc67149e793ce))) (q (q (w 0x341c0fa88b8990b 0x2a7a0facb1d17b2 0x145c64a48b9896a 0x214446c8856953f) (w 0x205640a882091b3 0x25ea64ac51110ad 0x161a667c35b037a 0x11541ad86230e1a)) (q (w 0x26ea386c4ad0962 0xa945e34ce3837a 0x63e0c786d099fb 0x2cd2683c35b148d) (w 0x1c32694c3cd1a9e 0x3bc4ad470d8aea 0x34ae211854e92b7 0x257c69ac18d0fc5)))) (q (q (q (w 0xa9407782589a73 0x353e2aa86709a8f 0x2f9420882491325 0x264e11283cd04ce) (w 0x1c326acc18316d1 0x29c576470d81d2 0x27f45864d5b85d2 0x257c4bc49fd854a)) (q (w 0x2214531826a9abb 0x20bc33085750e5a 0x1f3441485cd0a22 0x88409b8149009e) (w 0x2d02531c9c10b32 0x15d439684b3110a 0x20bc330882708aa 0x17342888a7d170a))) (q (q (w 0x52402787cd1052 0x19862cc8221026e 0x105c21184131049 0xbac454889706b6) (w 0xa9458682e5037a 0x166453186610012 0x2092330cd390f6e 0x34f441448979422)) (q (w 0x20b2531c1470266 0x239444b46618cc2 0x3a406d88270012 0x159a44bc82d0176) (w 0x144441785610aea 0x13c3e688290b9a 0x8840de81370292 0x298c413456785ce)))))) (q (q (q (q (q (w 0x225c2b3800919fa 0x16643308059105a 0x86c0dd4567905a 0xa8400481cf035e) (w 0xb94173898b12fe 0x1edc4af80e900b2 0x12d425f84cf104e 0x1f8a0d7c91b0aaa)) (q (w 0x19842b38d590312 0x15e448d87cd035e 0x1edc02c8746835f 0x159e25f84cf104e) (w 0x26c40881af1ab9 0x10f420741af9062 0x1f3423a88288cc3 0x225e09b81490e8f))) (q (q (w 0x240a381330e8d 0x1fe44af87e3112e 0x225e17f8cf28e8f 0x1f8c0c4891b0f99) (w 0x6bc3a348e592be 0x1ebc23a87bc8e8f 0x11d44284a638f62 0x1f9a23ac7ed0fae)) (q (w 0x10b468e4b0d9a1e 0x15942b0867f1683 0x1592679c4cf017a 0x35c25f8c671682) (w 0x33cc33f80010d2a 0x1a9c1a3806900ca 0x22744648d0d0e5a 0x6a408f469594ea)))) (q (q (q (w 0x2c944174b41815a 0x105c4128b35081e 0x1dd42cc88a71a7e 0x3a45ee4b258f16) (w 0x12fc26788270f6e 0x13c003882d164a 0x1f8c09587cc99e7 0x1a5604786950a22)) (q (w 0x22d45cb89b9105d 0x142441286951052 0x1d3c05288a51a7e 0x12b44134695943a) (w 0x343e25a84bf1373 0x2404e80a50d2a 0x20443fc82c519e6 0x64c3db4695905a))) (q (q (w 0x4b40c087cd01c2 0x14e432f4cf38306 0x2146598245006e 0x30f420b85cf0112) (w 0x341644e87591a0a 0x3414138826f05ed 0x267c45982b30c4a 0x1e740808599058a)) (q (w 0x1fe444e87591182 0x29c427c4d05905a 0x12d425f8559104e 0x60c46487251a0a) (w 0x4e441481890f9a 0x34d43f181890f9a 0x29c634a804919e6 0x1f34413845d0121))))) (q (q (q (q (w 0x185a682c12b18b2 0x34d40a78b41006a 0x2740c188291a0a 0x341669187e28c2f) (w 0x1e7268ec13f026a 0x1c9417588c10c2e 0x2274464899f0eb2 0x2740528d0f1a3a)) (q (w 0x166434a8a710012 0x6bc3a387f9105a 0x2bb230bc8311a9e 0x295234ac4b1199e) (w 0x3a43d887b514d6 0x89465f47478176 0x2306592882c8f6b 0x1f3441486890121))) (q (q (w 0x209c07a8d0f08aa 0x4b40a188c1097e 0x108c6464091809e 0x20a42888957082e) (w 0x1a260a481370f9a 0xe7e05d8a75073d 0x12d425f8695104d 0x29d43ba80bb164a)) (q (w 0x1c41687e30f16 0x13c0d780910d12 0x43c64981ba8123 0x104c1ad897b037a) (w 0x105c412879d1a02 0x229c69f86d105d6 0x1dd444e872d1aa6 0x333c6ad46898f16)))) (q (q (q (w 0x209c0778d0f0962 0x2434484b5097e 0x1a26416878b0eea 0x229434acd251051) (w 0x3434980d69183 0x34345d78a7512a2 0x232435388470fce 0x133c26484cd095a)) (q (w 0xb1446084b5097e 0x23c0a38133027a 0x24400480a5013a 0x185c0d78689035e) (w 0x25dc24d408f8122 0x4dc6824091897e 0x24206bcd391ab2 0x209c46487170176))) (q (q (w 0xaec1d1816c8123 0x60c17282a90572 0x2446828d35000e 0x209c25f8d5305d6) (w 0x20a447888248123 0x173422a82b9905e 0xd6c2b984b3082a 0xb9c0de85850b06)) (q (w 0xe8e69a80e905d6 0xd6c1368b210b09 0x12d42ae84b10c0a 0x24407483a31aa6) (w 0x1e2c3ac87250eea 0x34d42cc889d1192 0x33cc6828139105a 0x13c024804d01ae)))))))))) (q (q (q (q (w 0x20b445b8d528123 0x28c04e80a51a1e 0x6bc6a780910012 0x212047c08f0c2e) (w 0x23c4184091806e 0x229445c84f8811f 0x29d405d88c90e4a 0x6be25a8ca281af)) (q (w 0x17c2047c08f1065 0x12fc53e43a38cce 0x298a30bc8270f9a 0x229425a84cf0e1a) (w 0x2c8c3ba87670746 0x25e43fc878b08ea 0x3a43db43a382de 0x20bc38687b688eb))) (q (q (w 0x351c0044689905a 0x1c3622e8cdc8d27 0x22de41688b1105d 0x20d245cc09b1021) (w 0x3d43a348c1928e 0x23c62678bdd0e8f 0x2ec07a8a750fe9 0x27aa52ac66717ba)) (q (w 0x251c52a49e593ca 0x232435388f1000e 0x6ea478c007011e 0x2e242e34a5585f6) (w 0x171e11283cd0822 0x123c208860b0b91 0x33fa247c225079a 0x89465c4a6384fe)))) (q (w 0x2c8625f88c094e3 0x292a591c8b91181 0x1e445ee40a7814e 0x2c9631e88249497) (w 0x12b25c4c9bf0819 0x12fc2678b0d073e 0x17c43fc88a5096a 0xe7e0a0813712f2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,10847144907794660253719),(10,6937391252185562137352696987500616),(13,126455515504777),(25,65289410570967669760229511),(32,4612122900030191558685),(44,12416393279),(55,23575750664013640577925126),(71,74962256289190918019096670),(72,7674750846159474008204),(77,516155),(83,116010826260627),(85,10183021592041931055122),(90,65289853396423623583121544),(91,544757697290793403921059741836),(107,532343536812241440019163906079),(118,972895731307503763),(126,963870386017198219),(135,837765749569536138),(139,8523413693231168536710),(141,102816753819818),(165,102265185861767),(167,119859250970780),(168,123709286916303),(175,162181455118376),(178,14832533653),(189,3468267126628559273998),(198,83569393541151),(199,106389641527148872540086289),(215,118211593576471),(217,222104838832168),(218,127008760971335),(225,13208413748962376736809),(239,69823804979453883109982342),(240,1035937327380496551),(242,95),(245,63145794036037720617211347521329856569),(248,981871590655582346),(249,9298212975316300472413),(250,9150666051479267893455),(260,32340684347767820887670790),(264,1693419986251063352),(269,96218878451851),(271,8892389092256384262289),(276,8707921672960638042284),(278,4464548965585208926240),(287,12685009069),(288,7895918098815776399390),(289,130304208887976),(294,138554573168781),(295,12765561280205809057798),(298,3288653839),(300,8486326530506415587462),(303,91277847263391892178780174),(313,34155991750262405615443985),(314,264950301604603215549651476518),(324,8486326528305781694598),(325,1914089222441615402),(328,11585118260682304167978),(331,17833685210871661313736710),(335,17531416866987303042629638),(339,1080977169931051089),(342,1378133375638200343),(348,12766200861180407038034),(355,3948013103325701980174),(378,299606879753503323454850826265),(379,2103172047373022330904),(388,819742003801809030),(390,842273747377504391),(391,37783396384898949862441016),(395,842274847224881318),(396,1414163272303001642),(397,172627352576050),(398,172627352576042),(399,172627285393450),(411,11585037196439035723823),(417,941344690761965702),(418,9334894774494990540970),(419,10551947470165694996494),(422,355810211233259542),(423,1751934893287653406),(424,220457719136328),(437,6775131975356348764950071230414920),(447,101716571013289),(457,29319808829433625991970845),(463,343040851578960171784938094659160874139680),(465,180358987059863197119859025913322316816459350872948767),(467,65289669010057027776749704),(477,32039412254177976394047494),(478,6775141880085588885621298107613254),(480,1058460275534569670),(489,8634067138824709456076),(497,51681073520695),(501,1135037413930393772),(508,968374537145278527),(536,33853465102418673280843848),(538,131951059410991),(541,1974396),(555,27506272503543844001349638),(566,990912328907784394),(570,118209782145048),(574,355818457570467857),(575,29319919523412165397839901),(578,138554908500148),(582,1053929181136314398),(583,1085496716705521803),(592,119311441748175),(617,36271058496239748084465688),(624,1121516168412782793),(627,123709622419609),(628,75263491412736369298186390),(632,9150634522432981614804),(633,614085967264501865862002835606),(639,13960339595),(657,8670983144970466771151),(658,1013430327044595917),(661,139103053766856),(663,1139531116342493384),(667,1013431426757615773),(668,139103053611165),(669,203424885522482),(671,1135028616763613340),(672,4612208489316584243260),(673,7140032177226189398194071995605024),(674,12987052816778924777545),(675,29319845686886377241960470),(676,3615971714397513334806),(677,940905157330561774439864434704),(678,12765628834200420605963),(679,12322888959833724805134),(680,3247018808627060539423),(681,190221686366295),(691,6752310038238331609151),(692,309517654286876930768894509116),(710,1396148323836420134),(719,118209916428351),(721,37783396483989687744757812),(722,118211392823431),(723,931039717331005828323848421448),(726,1121523315976626377),(727,1121523315976298665),(728,1080992019110232231),(731,123709622509772),(732,7708172341677700133828069851365419),(735,1630414672786972714),(739,8892389113699142852747),(753,61147003124512628533347499552801423432),(754,1085496717511073962),(755,11437373169657520209951),(758,1058458625931321514),(760,1135026963334570077),(761,9298240007368015610001),(762,68460353564227441218953696634792034336),(763,2170450587824128617940609004650510),(779,7895909091616521674784),(794,112443752373287389384835154),(796,9150566931049000927325),(798,126458199138375),(805,227808473316528056540720521230),(813,7707625169460437423097580949741640),(816,932356187030601873),(817,28454928446),(825,213856219643910),(826,1035945575932575878),(827,216055242899462),(828,15705284811),(829,213308745809960),(830,222652312666118),(831,224851335921670),(832,224853617901608),(833,309521583406480150505382707232),(834,1810643),(835,13893157003),(836,916183836566149085908539203608),(837,3547451),(838,3099395317538511470598),(839,1044962118284271751),(841,69521167570066619963097222),(842,119857237205085),(843,3547417),(845,11437526291494759424041),(846,3547421),(847,3383583),(850,2744607),(851,3514655),(852,51681006338090),(855,216057524879400),(856,218256548134952),(857,132505379938449),(858,28991799358),(859,229255959691314),(860,1751930493697449994),(862,3350823),(863,3186987),(864,32038452888361113923944458),(866,3099395317540793450536),(867,3800452647788931833870),(868,3547439),(870,1396148323836420118),(872,106389641527148872540094481),(873,2039904),(874,129204361674891),(875,3547447),(876,5111781310923741719589952030228536),(878,15705358435),(879,3416379),(880,66499000662499789755531306),(882,13872496542762679066649),(883,916110691831119367050493263912),(884,1288077325875019807),(885,3187015),(886,100617059385479),(887,3252579),(888,129205167055014),(889,222656742391880),(890,15839551627),(891,224306009833544),(892,396364600662482975),(894,15052930516600733884422),(895,55497418992198156086805039802011418694),(897,8043753311868604825746),(899,2941263),(900,3481935),(901,3514703),(902,13651072556336153288754),(903,3383639),(905,29319845736440270485192726),(907,3514711),(909,7932942225441947902098),(910,13356005721448725102666),(911,2842911),(914,3514715),(917,1824024375511933004),(921,13577312604388663763017),(922,124829265653040831970082903),(924,3357676760020258635807),(925,2454458798286921186300601679102022),(928,4198958953514868380447751885160486),(929,1008893736698773562),(930,423388948615282750),(931,389324238247520598628920235367629267927064),(932,76473708738656327804879028),(934,968386083359498375),(935,3416427),(936,3481963),(938,33853944816845430664527933),(939,109412615340170),(941,37783101309053563100954672),(942,123709890977992),(943,3481969),(944,11745444009),(945,13355924648408021327914),(946,3416435),(947,3449203),(948,3039585),(950,100949254004974105169363023),(952,123705729687702),(953,123701031526425),(954,3449191),(955,85768416796697),(957,2842959),(958,129758144512139),(960,4612231005665520762940),(961,4612208495364099768382),(962,4169401060405654708286),(963,102266595254418),(964,1855551773738893372),(965,28186492990),(966,36573880323514957748928556),(967,3800439155134609088574),(968,1035943925054292115),(969,7140022261010161706769271583637536),(971,1008893188419747873),(975,83569393999959),(985,963870386016215063),(986,1058470171944280203),(989,11437445228900892729391),(993,1117015863091470423),(1001,27808651554922487624491030),(1006,7933045809333962793113),(1019,6715398548333900587023),(1024,28454928443),(1034,9150593984536695742522),(1062,5111746645579737266917784615895078),(1084,13872496542762007986201),(1085,95667176218673),(1086,12322934001327489499206),(1087,14832836817),(1088,13893189833),(1089,111227595520068409375907920),(1090,3383655),(1091,9150621011627119288416),(1092,129206509478033),(1093,3449209),(1094,1058466322915647686),(1095,37783396384898396348194841),(1096,119311441690777),(1097,29319698112933787565547542),(1098,299616551934922590019721297952),(1099,65288746528713412862705809),(1100,13872496542763753201752),(1101,13577312604388730871887),(1102,27716730942),(1103,3088695),(1104,37783101309054662612598832),(1105,4464634535077439062072),(1106,3579091739248066805792),(1107,3579091737048506679328),(1108,36573843430029008950460454),(1109,9298240005716868702286),(1110,2892091),(1111,3481959),(1112,3948067154217207840806),(1113,36574286196931022201487422),(1114,1058466873409683663),(1115,8634112106092110004262),(1116,1523775),(1117,127008023109782),(1118,119311240388806),(1119,15100518517),(1120,9297595912347154104352),(1121,116562259992721),(1122,3547423),(1123,91277699689437103546294314),(1124,28723363902),(1125,13893189703),(1126,10738720915),(1127,87971601784967),(1128,842273747646120104),(1129,65893947393870761792094364),(1130,10603716663),(1131,12215107647),(1132,911198831170329092483483123760),(1133,10551929457416385798161),(1134,6863013050369096958087),(1135,871575682010008341325995057232),(1136,120410416398475),(1137,11142315338119512449038),(1138,102813330579489),(1139,1044962120431952007),(1140,123708951281809),(1141,123705729663121),(1142,14020088512500382261301),(1143,109962371203209),(1144,1520407702887131226562012828437183952246727789241583517728),(1145,36574175493949131160223792),(1146,309521583996834513706558095408),(1147,8892366588004559020166),(1148,88521223381088),(1149,121504357154906),(1150,1843312),(1151,917600),(1152,15637799081),(1153,123709487833241),(1154,55314591967526261657600136),(1155,3514721),(1156,3449143),(1157,747786514375139103323181146126),(1158,120407060529286),(1159,14698127494),(1160,3383643),(1161,2892123),(1162,2842939),(1163,2580767),(1164,86320656105530),(1165,12550643846),(1166,37783211930970660580843549),(1167,87421711696006),(1168,10671595654),(1169,15235342503),(1170,1013431426891784399),(1171,1040449725382910154),(1172,3481903),(1173,828762948898070675),(1174,1558304301117038671),(1175,4612231005665252327480),(1176,120407194747014),(1177,14698143878),(1178,3449175),(1179,2810143),(1180,8634085101539662078048),(1181,3088727),(1182,2547999),(1183,13872496542763753201720),(1184,1040432131183337622),(1185,11437260581316103290902),(1186,9150593984536427307062),(1187,4612122917624927993888),(1188,3416445),(1189,1396148323769171990),(1190,4427475311459307946008),(1191,255042247670909129261353975825),(1192,213310893555784),(1193,188574029463602),(1194,968389932254576791),(1195,3579091739247529934880),(1196,842269349062525062),(1197,986407080079843475),(1198,102815008637062),(1199,12550660230),(1200,12215238719),(1201,240186966904296145429062623246),(1202,12986944727638753280032),(1203,3416411),(1204,3357703786016606339142),(1205,414381199403442246),(1206,123709756661965),(1207,990912328639307915),(1208,127005875364010),(1209,846820508149031752095234646038),(1210,15100354663),(1211,14630445139),(1212,11678236735),(1213,13208413754460270542886),(1214,1053965465020031072),(1215,65289927187904618030137497),(1216,102816149790859),(1217,8670987639222433071242),(1218,118211795427475),(1219,134702658117778),(1220,842274297670189203),(1221,842274297670213779),(1222,1842020078430904330),(1223,1135030266030686301),(1224,2039932),(1225,76171182131349388753494155),(1226,1080987070167130256),(1227,1053962173465280650),(1228,127007553347719),(1229,1711436585998450748),(1230,7933032288087505436807),(1231,4464580491881910616120),(1232,968361341193633926),(1233,118208171532426),(1234,13893156945),(1235,3948017612972844769342),(1236,1918659564040838266886),(1237,3121467),(1238,1135043456143368222),(1239,1612380482732572742),(1240,15089576277628300705802),(1241,100615985488010),(1242,114363102060679),(1243,1666400589724663858),(1244,118761349890134),(1245,1053944579131490442),(1246,8486430102296889712670),(1247,132505379938511),(1248,10134569094),(1249,15772434571),(1250,129207314800838),(1251,71032730817082911062605962),(1252,109413219557511),(1253,129205167063215),(1254,7933032294136094572679),(1255,1612347497383510054),(1256,132505044328583),(1257,716156463526002822),(1258,4612122917624525439038),(1259,124806852108458),(1260,27506161805062804009533446),(1261,1121520016703504534),(1262,109412682498185),(1263,124258102853734),(1264,968389382498336903),(1265,136349642858551),(1266,69521278376644494559953030),(1267,9150593952648576835612),(1268,85770296074299),(1269,8486470663288824971398),(1270,13577366650333239574576),(1271,842273747377635478),(1272,1080963428250878096),(1273,11812593803),(1274,1013428127954157718),(1275,972895730905194646),(1276,1013428127551529110),(1277,136351858401432),(1278,69520134534379144305860742),(1279,127008023109834),(1280,10551960980964577107990),(1281,1843324),(1282,118211594215559),(1283,995413729243398294),(1284,8265069165717538734161),(1285,64987548258139110620332170),(1286,1058469622188753101),(1287,106389641527147771350720529),(1288,1035945575932059782),(1289,118761685926035),(1290,102261762416683),(1291,1062942976655351883),(1292,1040449725517127830),(1293,1558314197057232970),(1294,27918057534),(1295,3579082731499056414752),(1296,87421443293329),(1297,1085494518957400233),(1298,12987052816778052313120),(1299,309519165923762284773838913565),(1300,51681073520690),(1301,100616656593031),(1302,1053969317539012743),(1303,7896026205551489368087),(1304,3468267139824309649430),(1305,36573474423075646063656985),(1306,118761685926023),(1307,113813010128967),(1308,1414199006430904349),(1309,132506252337354),(1310,15975159621249294188566),(1311,8486475169637500305608),(1312,69520097645399546329940136),(1313,29319808793404828973006877),(1314,26297235985448724523532298),(1315,13208413754460270772294),(1316,824256049930616982),(1317,69521019991610430659412102),(1318,1040455771153162409),(1319,8560329705974331457736),(1320,1040455772629491847),(1321,1121496923670519958),(1322,833266547921584281),(1323,614085967264501865862003212471),(1324,75264118786712700272099528),(1325,13355924640160543039530),(1326,8707921672962785788108),(1327,100949475365906288218857546),(1328,1040450275608510671),(1329,132503433502889),(1330,12765709907790410670109),(1331,10551893428619433992209),(1332,119860593524939),(1333,10551947470165694996502),(1334,3911169165215450349574),(1335,127000640020519),(1336,1135036313881665675),(1337,7600878270131204579382),(1338,423372451981025302),(1339,8043618171438351753274),(1340,13651032017342168522807),(1341,1035927977034801206),(1342,3579078226250094084125),(1343,6899911046515666509959),(1344,132505178333323),(1345,132505044115595),(1346,940939013525403954273120116765),(1347,9298240006267967611082),(1348,9298240006267967471818),(1349,12618009843415447429145),(1350,1657454962584387664),(1351,225331384385924658206408327174),(1352,27506272508047443628711954),(1353,120410684915919),(1354,100616052662407),(1355,10738720791),(1356,62476251402708055010567876863376916520),(1357,37783101309060161110409278),(1358,76171182131347190535807180),(1359,14020088512499241410589),(1360,12765709898993713274909),(1361,3039579),(1362,118211594076231),(1363,972895731106177177),(1364,113652604392412726822567977),(1365,14020088512500718198876),(1366,981903480452710598),(1367,203424886317172),(1368,100616052662410),(1369,102816552321087),(1370,968386083359547545),(1371,972895730301067417),(1372,1044962121573015718),(1373,12322848430735546228806),(1374,1012735900909727103666564030482),(1375,116008611299462),(1376,1085496717980950733),(1377,7674768884197953249416),(1378,986406530055225478),(1379,118207567044679),(1380,1630361895557636173),(1381,70124486732194071539032209),(1382,792729751819272330),(1383,127008761258150),(1384,1040450275608019079),(1385,972895730502123655),(1386,118207768879242),(1387,1058469622188785869),(1388,101167351906451),(1389,12618036867212637823055),(1390,13577366650333038387277),(1391,1040451375187288265),(1392,118761684885527),(1393,139100906021032),(1394,833259400894595135),(1395,121510733349021),(1396,1040450275608092807),(1397,309517654397566396361548759069),(1398,837770147146154130),(1399,8523233532199885226119),(1400,1040433780786192519),(1401,120960977551443),(1402,1540278906014392339),(1403,1085496717980852429),(1404,136903762043084),(1405,12987070831177098764368),(1406,75263159357832243644145800),(1407,9335110971468507898056),(1408,846779546498138282),(1409,3579060207452397232153),(1410,56831271407087194713720835609845137439),(1411,17531343052985563827470346),(1412,522471439153643582),(1413,911193692718559914615343013959),(1415,65288746528717261354746001),(1416,129758144544970),(1417,12618117932005862875158),(1418,10551960978765486727193),(1419,6494033124652764766344),(1420,76171182131347190535864527),(1421,8117553800061971488970),(1422,1044962122311327951),(1423,1058466323519676623),(1424,76166791184686673190961184),(1425,9297996736012726501408),(1426,126458200178759),(1427,968391028141801606),(1428,118211460325511),(1429,990912328907743437),(1430,1842002487586930694),(1431,66800641758581733673123996),(1432,127008023118031),(1433,12322934001327489499150),(1434,129206576603275),(1435,1040445877025063113),(1436,1058466873409667279),(1437,59485062437019035034756677438475403335),(1438,299610809242095478857383075846),(1439,13960339531),(1440,55616380669045303061651592),(1441,121510599155912),(1442,1040455769877831815),(1443,127007486197895),(1444,13355924648406880313355),(1445,1040455772629557383),(1446,1044962121035997319),(1447,119861331779730),(1448,69823509840560302735933586),(1449,127008023109779),(1450,500916249596007452945182734355896176640080),(1451,9150666051479267909830),(1452,842270998598623371),(1453,130306356682952),(1454,1540281106246066198),(1455,1540281106246066246),(1456,13577348635934461657136),(1457,3394610784962370650134),(1458,264950301641537240492568870991),(1459,51681073520682),(1460,100616052662425),(1461,1117024664621359281),(1462,37783396502006285545832488),(1463,116009685147786),(1464,972895730904776839),(1465,1085496716369977514),(1466,1013428126947156118),(1467,1139528365683449910),(1468,11476811910),(1469,14020088505352482938909),(1470,118211392749703),(1471,1116992771535577142),(1472,14020088496554242416693),(1473,123709890822301),(1474,3579078226249758539805),(1475,132502896590993),(1476,1085484072322023622),(1477,1693422187489067096),(1478,132502896615594),(1479,229255959822386),(1480,1035927981598785670),(1481,8671005642625087791238),(1482,109413152407687),(1483,120960977551507),(1484,132502896558225),(1485,1044962122311000233),(1486,2454451367623817491130021256298518),(1487,71032730812578761746538634),(1488,7674741838960152158348),(1489,9298240006267967250602),(1490,8117414157133615882380),(1491,128106460790951),(1492,63145469517485573163278127267844948048),(1493,1040428282691272873),(1494,103366643761299),(1495,10551947471814962438158),(1496,128658364219558),(1497,1139513522210095274),(1498,7600896314764337471503),(1499,968374535333232778),(1500,118209782145162),(1501,1896072624640639014),(1502,1121523865061097589),(1503,986402131471908998),(1504,972895730300936330),(1505,91819959640199),(1506,98416425255046),(1507,968375087236792467),(1508,1053944579131531430),(1509,128655344132262),(1510,14020088509751536091181),(1511,69521315270132641979064454),(1512,1040432681274695830),(1513,96768768491654),(1514,968391031765778567),(1515,8892339564757392293904),(1516,1040455773166624934),(1517,203423811911730),(1518,69520097640890996886749318),(1519,981902929555538066),(1520,981902930159517831),(1521,13651113082135461191735),(1522,1062978720112394410),(1523,128107534688406),(1524,1666430276807368786),(1525,13892198475),(1526,828762947891486858),(1527,129207784546474),(1528,927828394320977935),(1529,12322906976431257542726),(1530,13577312602188029493265),(1531,3357663246472329019406),(1532,12617969311018801094687),(1533,123155906691105),(1534,106390084249006641569333277),(1535,12987016787981905813536),(1536,113257281757265),(1537,2072672),(1538,113260301246479),(1539,17531121683048928624328710),(1540,1040432681274720431),(1541,968374537145409671),(1542,70730646931632093517660294),(1543,842272098110234792),(1544,10551974491763392094230),(1545,93469629726783),(1546,11812552750),(1547,1015904),(1548,824256600088977543),(1549,8633787863964255625246),(1550,65289927304997658451706002),(1551,1974368),(1552,127004801491007),(1553,127005405601927),(1554,136901614297260),(1555,32342344752912631104512017),(1556,100616522227758),(1557,5111781306087595876900753174413372),(1558,117655865139289),(1559,1117020813109133464),(1560,123709286916241),(1561,12483674175),(1562,96768768532615),(1563,132503232192687),(1564,8523328107792261324935),(1565,1013411633064902808),(1566,13577348635934797389872),(1567,132503232192657),(1568,65289410570967669760229521),(1569,231453774987314),(1570,127005875372207),(1571,569518312498405754068423786696),(1572,13355929156955920621615),(1573,9298140884736309698590),(1574,981896331680530578),(1575,129207314809039),(1576,123708951314577),(1577,1117024664621293736),(1578,1008889887535603799),(1579,5829855740962542395422),(1580,118209782218911),(1581,1080981022584717456),(1582,9298212923638247186507),(1583,118761685434515),(1584,837770698043064486),(1585,8855364996965891448886),(1586,65288783476248604570755208),(1587,240188780772735502077600727071),(1588,1558296054712582175),(1589,87421443252359),(1590,1612347497450889254),(1591,76169927396920719559073873),(1592,7895909108658951888924),(1593,409875950441414726),(1594,9150666051479267508390),(1595,10671538209),(1596,968375087236694151),(1597,1040433780853498025),(1598,6789226074074862731402),(1599,100949475365900790123339790),(1600,12483723443),(1601,37783212016547850399481918),(1602,837770698043023529),(1603,103916131229846),(1604,13356577678601401155626),(1605,76171182140359338062487722),(1607,56221839838157080735432850),(1608,6789226069126523469958),(1610,9150566911255912357917),(1611,842273747645841542),(1612,1058472370632253579),(1613,828762948495466634),(1614,8486430115490425069607),(1615,8265123242997524987979),(1616,8633913996085943459883),(1617,118761685925911),(1618,1135036313881682090),(1619,968358042658816138),(1620,8265069139324829949967),(1621,10603716655),(1622,711652309847171095),(1623,74962256293718160435437736),(1624,1080965627274182828),(1625,72543223806133317556904076),(1626,106390084321065885076029457),(1627,1824026575072108616),(1629,1135036313881764015),(1630,1837537373954220104),(1632,1040432681274515591),(1633,9150666051479267565734),(1634,1842038771873669164),(1635,123617277286611945135743031),(1636,837770698042949779),(1637,129207784521867),(1638,1914089222441812010),(1640,1058466873409659027),(1641,100617126535303),(1642,69521020050158875686846614),(1643,120410483581067),(1644,1085496717913841871),(1645,37783101309056862575353898),(1647,65289410679054060817121425),(1648,3948067154217476276266),(1649,1053944579131260967),(1650,27716730939),(1651,9298140851200600817696),(1652,9298276025712023183453),(1653,58491143595840572172175143682689450016),(1654,11812519982),(1655,8006323827737442795552),(1656,14020088509750865256508),(1657,824246152312135713),(1658,1058458625931436205),(1659,96218677125232),(1660,96218878656657),(1661,102816082665617),(1662,968376736571383955),(1664,100617059377297),(1665,113259361722383),(1666,86871888371745),(1667,13208765039629923311714),(1668,8633724794875492786192),(1669,8043744286519219970071),(1670,3579091738697572794400),(1671,945838393240854617),(1672,119859250970759),(1673,321263112565330333312722423503567937839244),(1674,55617266144289887205113992),(1675,65288783476248604570755222),(1676,7674566196924947456136),(1677,936836693155217457),(1679,707145415577936006),(1680,26297199078447575642226694),(1683,12765628837499559862301),(1684,76171182131336742020923531),(1685,100949475365906288218857486),(1686,98967926169768),(1687,13208350699117684908079),(1688,931005871798913197877985361976),(1689,931005871798895159290219675704),(1690,86871619936289),(1691,65288156192370657376403591),(1693,1139514621117661341),(1694,5755821050194920398880),(1695,34155733495850322625019936),(1696,9298275991627162722397),(1697,9298275989428407902297),(1698,623987672012821707683367731232),(1699,69521167570066619963170950),(1700,9298122867041077305433),(1701,69521167673662056447795350),(1702,129206509420683),(1704,1040450275608486038),(1705,36574175471425635465281592),(1706,3874072990348069928984),(1707,8523224525001234464906),(1709,950361788238839958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521448,get4 s2521448 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521448 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f409989791a89 0x2c363498c2d0012 0x11c43f183a31051 0x1c0a08137073e) (w 0x209a1cfc08f161a 0x12fc2678d0f0e8e 0x209c3a38a4a8747 0x339c25f84cf0746)) (q (w 0xe7c61988c90d4e 0xe8e30b8828873f 0xccc22d83af0f19 0x287c27d82ab0c82) (w 0x6ec3e686271336 0x20b44148835105e 0x1cbc4a4872d1222 0x17c42b087311116))) (q (q (w 0x4dc5318b8d0667 0x185e047839f009a 0xe8e00481330745 0x229402c89fb0665) (w 0x33f417485f1039e 0x24051809d0266 0xcce1cf86170746 0x12d461684750959)) (q (w 0x20a223ac333099e 0x23443f1856701ae 0x4dc5318b8d0be2 0x11c4004804d0282) (w 0xe7c1998475014a 0x251c42640d7811e 0x35c41486751172 0xe7c13581bd009e)))) (q (q (q (w 0x23043f44333809a 0x1cdc46288b902ee 0x2ec07a80e919d6 0x35c1998a8313ca) (w 0x1341cf8b87000e 0x1a7c2fa4333811e 0x11d64f2874701d2 0x12fc26788271506)) (q (w 0x1c0268b870666 0xcce06b808f073e 0x35e41480d71645 0x244e080a51a1d) (w 0x35e19980d7073f 0xcce0a381490011 0x159e41a851d0f99 0x4e445c85f1914a))) (q (q (w 0x2409a85f08beb 0xccc2fa85f19172 0x1dd43b386888beb 0x209c26784b50f16) (w 0xccc2fa88b9097e 0x32ec34940d781ae 0x35c4e183a31386 0x51c00443338af2)) (q (w 0x15e44e183330747 0x2c84414433381ae 0x17d619988b9104e 0xccc45c88f11051) (w 0x22e467345f58bea 0x171c23a46178666 0x133c41385f5170e 0x1c0268617097e))))) (q (q (q (q (w 0xccc04780d70af2 0x11d41cf861688eb 0x11d6456831c873f 0x171e2bc89c30be1) (w 0x12fc413895b0011 0xe7c4e185c7096a 0x35e2bc80d70666 0xcce416878f1049)) (q (w 0x35e047866701ad 0xe7e027804d16e5 0x171e3f7892d0fc9 0x154a199c3331051) (w 0x259c41488350a1e 0x17c64138667143a 0x222faccf30011 0x35c67989b30512))) (q (q (w 0x17c64bc85f08c2f 0x244f2844309fd 0x34d4074855517f6 0x34d42f880e90512) (w 0xa2606b808f0c2e 0x34122f8c13f0be9 0xa242f8c5f1121e 0x15d43b1428981ae)) (q (w 0x20bc30bc8250beb 0x1e3432046899052 0x1f340ca879c8d27 0x1cde46680088d3f) (w 0x22a3a3c18319e6 0x12b44c288f7023a 0x21361408bc70966 0x104c04580370705)))) (q (q (q (w 0x60c41383330886 0x15545fd82811a6a 0x294687884d1172 0xa045e980a3013a) (w 0x1d1c69a8bfb11ca 0xa2406b81830aaa 0x35e06b85f1011e 0x20ca144c4611a41)) (q (w 0x110c66b433381ae 0x17c625a84ac8707 0x15e23a3c00515d9 0xf244e2898306f6) (w 0x19a454e484d8006 0x22e60eb89ba915b 0x482460c575148d 0x3bc5e748f1890e))) (q (q (w 0xf4c1e7850691ef 0x292e2328150943f 0x2f52531ca4d18f5 0x32b45174b0d986a) (w 0x2c860798180945f 0x16a591c0e31441 0x2140458b73848e 0x2f561108b90979f)) (q (w 0x48409382c10171 0x30b61f885c28173 0x1ff244ec1e51139 0x24b442c49e393c6) (w 0x13e2619c871108a 0x1843d644f983ca 0x1c7e38f84f88f5b 0x6143f14c7b94d6)))))) (q (q (q (q (q (w 0x24b20c2c7cd0f6e 0x79404d88c90e4a 0xd4c1aa853c991b 0x32b665a879c9927) (w 0x217a60dcc1b0fe1 0x108c42a49399272 0xec438e4cb99072 0x333e1ba874c997f)) (q (w 0x7944f18a310ff9 0x3376682882a99af 0x33ce05680dd0241 0x33fe3f284230fe1) (w 0x20c2569c0f715a5 0x1022682c8250f0a 0x20bc3ce83b100c6 0x1f92031c1e5104a))) (q (q (w 0x1e62550c7cf1542 0x32fa3ccc7a5038e 0x239a68ec7230ea2 0x76c2ca48e786fa) (w 0x24e44314d2186fa 0x120c2448a3e9273 0xebe1d7868c8913 0x1d4a553caa70f6d)) (q (w 0x7943a246ef8dde 0x28fc2448c468e8b 0x2a7c4d58a388ea7 0x2e0c29b8ade9357) (w 0x22560f28894988f 0xba460580ef0011 0x5de0f281769a47 0x159224cc1e50931)))) (q (q (q (w 0x7942b0456583ca 0x5e60f281788ac3 0x5f20bac1e502e9 0x79427d417d83ca) (w 0x13de0f284f689f7 0x157a2b1c1e50ac5 0x79424e455f83ca 0x127e0f2849e893b)) (q (w 0x13f224dc1e50935 0x79420244fd83ca 0x101e0f28406880b 0x1022201c1e50805) (w 0x7940bd440983ca 0x15a60f2856882f7 0x1b42452c1e51149 0x79449746d183ca))) (q (q (w 0x28060f28a00925f 0x28ca518c1e51461 0x79448e4a3383ca 0x1cee0f2873a923b) (w 0x1ad2451c1e51145 0x7943c546b583ca 0x28760f28a1c8f17 0x198a464c1e51191)) (q (w 0x7941de466383ca 0xdae0f2836a877b 0x1aa255ec1e51579 0x79453a46a983ca) (w 0x2a160f28a8494eb 0x2baa55dc1e51575 0x79437f4aeb83ca 0x33960f28ce48dff))))) (q (q (q (q (w 0x229a00ac1e50029 0x79454d48a783ca 0x22c60f288b09537 0x255a584c1e51611) (w 0x794459495783ca 0x2c560f28b149167 0x1e023c1c1e50f05 0x794514478183ca)) (q (w 0x20060f288009453 0x16e266dc1e519b5 0x79445045b983ca 0x2ea60f28ba89143) (w 0x338223fc1e508fd 0x7946334ce183ca 0x1b1e0f286c698cf 0x2d9a686c1e51a19))) (q (q (w 0x7943c94b6783ca 0xf8e0f283e28f27 0x354a36cc1e50db1 0x7946414d2583ca) (w 0x9ce0f282729907 0x30aa2fbc1e50bed 0x7944b94c2b83ca 0x2ff60f28bfc92e7)) (q (w 0x267a675c1e519d5 0x794341499f83ca 0x35e0f280d68d07 0xae245bc1e5116d) (w 0x79404742b983ca 0x34e60f28d3e811f 0xcca0c7c1e5031d 0x1c9446441e583ca)))) (q (q (q (w 0x34fe3ae87528667 0x1f7a6a2c7170939 0x1f323d9c7b3145e 0x24dc24f4a2f8342) (w 0x353e1b0849e926f 0x2a826a9c91509f1 0x20dc422883908ba 0x88c46985cc9ab3)) (q (w 0x357e1df89269abb 0x101a623c529188d 0x3dc5b84d6186b6 0x358e036840696e3) (w 0x359620c850d0ac5 0xb9425682bd0909 0x7dc64242bd8cca 0xc00380fa890b))) (q (q (w 0x359e396856481f7 0x2b2a50cc4691431 0x7560ea85ab05fe 0x16ae002879113d5) (w 0x157a15ec2bd0c99 0x1e4625f88c9120e 0x1ad203dc07b02d9 0x35a60be8acb918a)) (q (w 0x5b26b5c3f10b91 0x9362fc824d0496 0x35b632f86650c6d 0x22326b7c20f0d51) (w 0x20c2446c39b072a 0x24443968a0f0cd6 0x1e74413845d09f2 0xb9c0c081a30e36))))))) (q (q (q (q (q (q (w 0x1f3404d88111316 0x1022507c0e100b2 0xff40b982b90ef6 0x1c444b382b882e7) (w 0xff40b98d71893e 0x16d41fe8d7082e7 0xd3a6b8c36109ea 0x1c8c4a8870900c6)) (q (w 0xae44b480c7098a 0x2ec27a87710f6e 0x145c50140638fc6 0x25a609787cc869f) (w 0x1f8c04d8811069e 0x1a226b9c4f502e6 0x14444b44689840a 0x26c4088d731056))) (q (q (w 0x16d41d881730fc6 0x20aa4b4c36109ea 0x6040d381a30f3e 0x13d42da81730fc6) (w 0x24d424c8d710176 0xec44b484f70e42 0x12ec3db479f86c2 0x1094415877100c6)) (q (w 0x12643cf879d083a 0x13dc5b28721126a 0x1f8c6b880bb12d2 0xff42da83b102e6) (w 0x100a031c4f506c2 0x27640ae864b00e6 0x24d424f80bf0206 0x1c8c390869d0e12)))) (q (q (q (w 0x131425d84f90e4e 0x1304369883280e7 0x3c44af40bf898e 0x1edc2608a7c8207) (w 0x20cc50787b682bb 0x144453e822d0982 0x514414812f0f9a 0x8b60c18a9482e7)) (q (w 0x209c2cf871b17d9 0x8b40a0813d02e6 0x75c378417392be 0x24d40398ada845b) (w 0x2c9422e84f90e42 0x10764138825105a 0x1ce22e807312d5 0xba40fe82a11875))) (q (q (w 0x1f4c06387fd1aae 0x1cc1ad80250ee6 0x4040d8841d1842 0x204441281830016) (w 0xc0a6817f0136 0x209c22e8157000a 0x158a039c0711052 0x1edc0d2882b084a)) (q (w 0x534412818300e6 0x1cb40ab80050006 0x209c22e84f91222 0x57441540739052) (w 0x1cc3ce81a70346 0x53441488270306 0x1ce0ab80050006 0x10542e786790cbd))))) (q (q (q (q (w 0x1664412883511e6 0x5764178b9d11ea 0x840ae8bb11059 0x131c00480c505d2) (w 0x348c4198147104e 0xbf416182bf1062 0x884136828111a2 0x33ec1348d01062e)) (q (w 0x1bc446b87e304d6 0x1643db82eb12f2 0x20a20aec09b1022 0x1c3c0ae82c396ba) (w 0x191c134876f051a 0xbac4bc88310b32 0x1f8c02c87b7018a 0x9c04983ae82bb))) (q (q (w 0x17042a682110052 0x259c3b7810b0212 0x1c4438786970ea2 0x2d742a487190e2a) (w 0x9e0c580c508ba 0xa405483dd0d19 0x17042de821100ba 0x1dbc0ba810b0212)) (q (w 0x1c3c46286970ea2 0xa60c587190e2a 0x12741ad86130825 0x24412800b0052) (w 0x4ec0a3894f0f9a 0x1e740c580271052 0x9a410282210502 0x20cc2ba815d04d6)))) (q (q (q (w 0x235c0db81b905fa 0x1bc441682eb105e 0x31404d881112f2 0xc5c3f180590f6e) (w 0x9e4bc809b1022 0x131c41982fd062d 0x25e404d8811004e 0x9e02c87b711ae)) (q (w 0x25e40eb8c5f0011 0x12d462f402991ae 0x235c4bc81d70012 0x15d455285868127) (w 0x1cb467a8885105e 0x14441c985610752 0xa457c84dd1056 0x76441681bd13f6))) (q (q (w 0x1f340a388290126 0x33f402c8133030a 0x24052809b1022 0xa64bc88d703ae) (w 0x12cc1ad89751151 0x24c0ec882d037a 0xbf441980a505d6 0x33f40e780290376)) (q (w 0x235c4bc81d70012 0x20aa049c09b1022 0xbf4419809301ae 0x2467e80290376) (w 0x7640eb809b1022 0xa646b8979039e 0x18a049c18b0f6d 0x42641780a988ba)))))) (q (q (q (q (q (w 0x20ca085c77b0809 0xc84171415d8cca 0x204446b8979039e 0x73c13543af8136) (w 0xebe4bc88d7075e 0x2e1c0ba80610f39 0x289c3938831118a 0x204411087e314ca)) (q (w 0x20d21eec9790136 0x204419283dd15c6 0x109c2fb43dd8136 0x9e4418879d00c2) (w 0xb7c4688263171a 0x1f340c283dd0646 0x88446b87e3026e 0x2ec4bc809b1022))) (q (q (w 0xf740a4882887bb 0x20441d788d701d2 0x25c441643dd8136 0x524414845d00c6) (w 0x88446b83dd104e 0xf764bc809b1022 0x107604d81371021 0x26c4088ae30645)) (q (w 0x88416f826a8977 0x20bc4eb89c2898b 0x204411088d707ba 0x29921eec9790136) (w 0x352c41345499a3a 0x13f22c3c45508ba 0xec42c386231546 0x20a42e6882f0aea)))) (q (q (q (w 0x20b41fe8149009e 0xb941478bd10af2 0x26c408822107ba 0x20ca1eec8d712f2) (w 0x42441345878cd6 0x20b42bc8cfd173e 0x20440eb81d90012 0xff446b89790136)) (q (w 0x2eda084c4f507ba 0x17de04d881119fa 0x20bc2bd80a913bd 0x26c40880210de2) (w 0x17dc4138c9112f2 0x2a61ee88d70212 0x235c054810905cd 0x75c4c480088153))) (q (q (w 0x17de19086ec8213 0x25e446b81470012 0x75c171809b1022 0x2a441481470012) (w 0x25e404d881107ba 0x234417140a991ae 0xebc0eb826b0432 0x26c408897911ae)) (q (w 0x18ec06b8c1e87bb 0x192e62285878b0e 0x264a1eec3dd1381 0x123e1108971091e) (w 0x105c41885170eb5 0x13fc1928a831052 0x9b411083230292 0x204441289791302))))) (q (q (q (q (w 0x1f34247882f0136 0xb7c25d841d106a 0x20441ee822104d6 0xebc46b89790136) (w 0x20aa16fc0a9104a 0x199433483dd811e 0x20bc2ba8741106a 0x92441885c5009e)) (q (w 0xb942bc88d1171a 0x2604136826b037a 0x26c40880030442 0x20b40548825075e) (w 0x235c4bc82df17a2 0x2a408482e68153 0x25e404d881105be 0x223c41440a991ae))) (q (q (w 0x19a40a387cd106a 0x1f8c04d88110266 0xbf441980590f6e 0x35c41580a911ae) (w 0x204460782fd1066 0x73c0eb80a90136 0x42646b897903b2 0x204431d811b0621)) (q (w 0xb7e05480590136 0x3143e984c10da5 0x2a402c87b7104e 0x20a422e85170fc6) (w 0x20cc09987cd028e 0x42425d883505be 0x73c0148009104e 0x26c40882e903ae)))) (q (q (q (w 0x21e2014c8d712f2 0xc5c4bc41099276 0x235c01482d90542 0xa6054809b1022) (w 0x11740318b9f105d 0x209404d881109ea 0xb7e21d883080c7 0x20921d7c6271069)) (q (w 0x13c2ba85490e82 0x25c44168b8d1062 0x1f34133826d037a 0xb6425d8835083a) (w 0x2a41bf88d704d6 0x26c40880290442 0x10fc418448f92f2 0x209c4f2874109fe))) (q (q (w 0x35c44785751056 0x6ec17e8833009e 0x1edc3f18829091e 0x20b4003800300b2) (w 0x99c13681bd12e2 0x12ec41a841d0f9a 0xdfc46b826b05b2 0x204401482210152)) (q (w 0xa40a489790136 0x6ea20ec09b1022 0x1bc408d82d916b2 0x8841bf841d105e) (w 0x25e404d88110052 0x6ea014c0a911ae 0xc8c5728265048a 0x26c40882230236)))))))) (q (q (q (q (q (q (q (w 0xa416d82dd12f2 0x304a16cc0a911ae 0x2a446b802905ba 0x107604e802886ff) (w 0x42658986270211 0x9c20e8a2d0011 0xdfc1108d23104e 0x25e404d881105b2)) (q (w 0x235c01482db05ba 0x88c5c840278152 0x20ac28b8a2e8053 0x5fc55940a98a1e) (w 0x40c013809b1022 0x40e013809b1022 0x26c40881451051 0x109447f42d9804e))) (q (q (w 0x259c27e42db884e 0x1174202870506ff 0x1f3220ec2db05b2 0x204409784f9069e) (w 0xb6422e80270136 0x5cc559434f92ce 0x123e013809b1022 0x9c04d81731021)) (q (w 0x1b3c156862082e7 0x276433e82110c52 0x1ff2108c3b30136 0x2d7410880cd02e6) (w 0xd741b1870f1116 0x237c4b1872d0e62 0x20ac25f848f0306 0x13d42488027069e)))) (q (q (q (w 0x107416d82d908ba 0x31c58942118eca 0x237c41581a50f6e 0x26c40887fd1566) (w 0xb6427a8491004e 0x16415b8c2e855b 0x30846ab82e90b26 0x2c94156813d0282)) (q (w 0x1c14388840706b6 0x204416d82110e5e 0x40c24880270136 0x257a02cc3fd0c76) (w 0x9c04d8811152a 0xab60ec85948423 0x67c4158c551a79 0x9c0c181a70346))) (q (q (w 0x84455942db85b2 0x84604d881105b6 0x20b42bc814100c5 0xb64013809b1022) (w 0x76c4af406387fa 0x24043078c7485b7 0x1bc4134857b0b1e 0x340c3fc806305b6)) (q (w 0xff4108879d00b2 0x18ec013809b1022 0xdec378899680b3 0x2e12108c14105b6) (w 0xd6c39d434f897e 0x266420984c7105a 0x6043b8856f0f6e 0x40c04d881112be))))) (q (q (q (q (w 0x19bc4188027104a 0x117433488350c4e 0x1f3202cc05905b2 0x6040c1812f069e) (w 0xb64081809b1022 0x117402c882b004e 0x5cc415405985b2 0x27bc559417392c2)) (q (w 0xff4031807305b6 0xb6427a81030922 0x204409787cd12be 0x20ba031c0270136) (w 0x2d8c37882cf139e 0xd6c01183a90ffa 0x1edc2098411141e 0x29f44b284c1082e))) (q (q (w 0x6041088183105a 0x22bc3968063104a 0x144427c87231222 0x20444af812f0f9a) (w 0x13d408180270136 0x5cc41582d908ba 0x20cc33680591066 0xe4c3e6405980b2)) (q (w 0x9c04d8811025e 0x3cc5be882480c7 0x209c04d881112be 0x12c2039c02700b2) (w 0x209c4af80f30ada 0x9c04d881100b2 0x84638d82e682e7 0x310a167c0f3027a)))) (q (q (q (w 0xae413a87210596 0x204401381451052 0x20bc2ba83fd0136 0x291c3838bf284eb) (w 0x296441988fd084e 0x1e742ba827508aa 0xd6c3fe83fd034e 0x20bc1be882d06ea)) (q (w 0x25840b980230de2 0x209c2cf895f059e 0x9c0a2882900b2 0x5ce039809b1022) (w 0x5cc13acc591565 0x20440138059104e 0x115467741738136 0xb2e0118a050962))) (q (q (w 0x167c67e81030421 0x164413809b1022 0x108c67b4103804e 0xec46138a430f3a) (w 0x25840b9882b0306 0x16441382750206 0x20a409787cd0642 0x26c4088027028a)) (q (w 0x1bc461085788423 0xff4108882f173e 0x51408189610282 0x40e013809b1022) (w 0x105420b83a91485 0x40c41283791652 0x4bc0a287cd1052 0x209c13a818312be)))))) (q (q (q (q (q (w 0x26c408802700b2 0x2e1a081c1731056 0x2ba4418882d0d12 0x1c8c25a84230ea2) (w 0x24b43ce80631486 0x60c2da8c270762 0xff408183f912c2 0x209c13a895f00e6)) (q (w 0x4bc3e6851100b2 0x204401381451052 0x18e0b9882b0136 0x18c41782cb0de1) (w 0x5fc3e688290a22 0x25844af812f028a 0x5cc415810307f2 0x16441382750306))) (q (q (w 0x9e04d8811004e 0x100a02cc45d0e89 0x1842024063882e 0x40e22e84fc80e7) (w 0xf420b9c57510dd 0xc140dd421187d2 0xea40814275860e 0x1edc06387fc8597)) (q (w 0x8ec11a831c859f 0xb6e22e849e85b3 0x5e2183caa309f1 0x1b1c3fd434f80be) (w 0x229a1c9c90b1036 0xf9c52e43d18982 0x1d9c3c543f98b86 0x1d62247c61f083b)))) (q (q (q (w 0x5225dc605113a 0x1e0200ac6eb08ba 0x31424d45498a2e 0x87467c456f898e) (w 0x5f424b84088b3f 0x1adc50e46218e16 0x287234bc45d0d13 0xec439c437f86fe)) (q (w 0x1b40be469d88ba 0x5f4200849e8d6f 0xa2c33146cf89fa 0xc407289048517) (w 0x1b4e28785608063 0x1c160db81b9050d 0x1e22383c7510cc5 0x158a387c5d1113a))) (q (q (w 0x108c2b24715885e 0x186e30d84fc8e37 0x2322391c1db04d5 0xac012472f8e16) (w 0xa2e1d8828a8e73 0xae239dc50f12ad 0xec427e474192ee 0x20243b9c45d0eb7)) (q (w 0x1fba3bdc8030ffe 0x1dce3f287e90ee6 0x2fe4366863f17c5 0x24d439386d701a6) (w 0x18fe22e87210ece 0x1bda390ca471059 0x1db23c4c4b7097a 0x106c37b476d8e5e))))) (q (q (q (q (w 0x14744ab441b8842 0x1e7e313891c8843 0x1f4e1b08d451191 0x2d0a43cc6270f05) (w 0xe562088413072a 0x2872442c5751611 0x1c5c464488f804e 0x237e22e84991153)) (q (w 0x23ce43885170fb1 0x48a2e0c7070b81 0x222411184e70236 0x137c63988268237) (w 0x46c33c8571096a 0x53c0f881bb0132 0x31441d4814d1052 0x110427f841306b6))) (q (q (w 0x60463589d28133 0xefc27385708237 0x342c3f441f18a06 0x22a433ccb5f093a) (w 0x7408e80091256 0x139c4138057010a 0x104c1ad84b509be 0x31440f8802709fe)) (q (w 0x2445c147078882 0x6ec383857102ce 0x13fc08d81f10132 0x9f413c8c510882) (w 0x46e33782868133 0x139c2b881650251 0x7dc0fc808507da 0x264220811b036e)))) (q (q (q (w 0xac02787368237 0x110408d8247010a 0x5b45d6814e8237 0x8f412280090226) (w 0x104c6598085003a 0x2d0c33783ed0882 0x46c04c84eb09ce 0x91c5c1805a82cb)) (q (w 0xac209808506e2 0x2cbc0a741678882 0x2dcc659823d048a 0x7c62b883e91706) (w 0x21409482471961 0x7c429f8037015a 0x59c004811b0132 0x5942b883e90cde))) (q (q (w 0x20a204cc6690882 0x9c50e896709f6 0xf0c27385710a12 0x2661d484410132) (w 0x14a43ae8b730121 0xefc1e584e70ae2 0x24662884410132 0xf8a04cc18d1055)) (q (w 0x28f435a411b865e 0x59e14c86a882cb 0x17320c6c9171471 0x16fa0f8c3cd044a) (w 0xf24665423d8ba2 0xfb61f38ac28787 0x16fe3858d610961 0x482383c1a91881))))))) (q (q (q (q (q (q (w 0xf2444047378056 0x99c0f786f091eb 0x20403d48fd8446 0x23fe036840880f7) (w 0xa8617d82a105c9 0x123a482cbbb0f15 0x108c450448f8aea 0x245e4a9849a9217)) (q (w 0x247669a80990fd5 0x223a49dc97d10b5 0x26943f2494f92ce 0x1fc42608d39114e) (w 0x34d453a8cab0f62 0x39405d866b104e 0x3c4655802101ee 0x1fe23d8c82b192e))) (q (q (w 0x17de64b87b10bee 0x1fc43fa8c1b0c01 0xb6e1b082da8f63 0x35aa161c2c3104d) (w 0x19b42fb495387ce 0x258601388c88bef 0x5042fb49639a8a 0x25a65c7888e92cb)) (q (w 0x20924bbcc4b0fd5 0x2ec4bcc7e3069a 0x2ec53a497d92ca 0x26263f18981804e) (w 0x17da4d2c13719b9 0x26944be44c5898a 0x13143fc866d0bee 0x282442f44c592ca)))) (q (q (q (w 0x20c5fd42a7854e 0x255c415497d8306 0x274e4bb8956939f 0x9c4e7841709fd) (w 0x159c09d8828939f 0x273c41a882b0a1e 0x13142fb86650cda 0x25942fb866d134a)) (q (w 0x17de53a87ea898b 0x25963f6848d12d1 0xd1a4b4c2230b89 0x26c53a43479596) (w 0x273e2878c66934b 0x229a4ebc427080d 0x35a24efc413082e 0x127246ac16f11aa))) (q (q (w 0x25c24f7c4c1018e 0x3d44d98c99044a 0x28260018a109367 0x283e02689711421) (w 0x28464f9808109fd 0x289e20a83e70825 0x104a0c6c18d1401 0x16242d841e183c2)) (q (w 0x131626282e68b13 0x2fea2d8c4550931 0x28b60c180031562 0x20a2517c4410f39) (w 0x20bc41688270e1a 0x290e1d48ce0947b 0x123e417848f1059 0x22621a2c1b90689))))) (q (q (q (q (w 0xefc20a4a59897e 0x12fc2b04a6586f2 0x2a8e25f856494fb 0x16c2262c4c505c5) (w 0xbfc17045b186c2 0x1312552c0e503a6 0xf4a558c1d30602 0x1e721e9c4ab06f2)) (q (w 0x61e3e687e3030e 0x24aa04cc1010131 0x146a3492b85f6 0x23de00288f69567) (w 0x231a0eac28503a9 0x26c0bc48c78692 0x27f600289fc8137 0x333a4b7c96f143d))) (q (q (w 0x6b40484a1f86a6 0x22de01388b68123 0x5e2244c3550911 0x124433c434b8696) (w 0x123e013848e8cf3 0x283a06bc63b01ad 0x3bc2d54a0f8006 0x2b0e0138cd68b57)) (q (w 0x225236cc63b0db1 0x34c6a74895897e 0x2ba41be8b5695b7 0x22045ad841095cb) (w 0x2cbe1968bcc9627 0x13ea031c3a900c5 0xe5c2c4410b8216 0x16263d687f4872f)))) (q (q (q (w 0x31c23d6c5d115d5 0x2d5e4538d490842 0x24125acc72f18fd 0x2292482c85b1276) (w 0x200a5adc8a718de 0x5b25b1c7bd0186 0x2d960aa814f0092 0x2eaa5b9c2f11145)) (q (w 0x29225c2cb9b03f6 0x235c4e94a4983de 0x274e62e885891af 0x20ec42e89390515) (w 0x10944ab4939909e 0x2e3e2878c82971b 0x1faa5cdc89119e5 0x11f43ce48d791ae))) (q (q (w 0x2e7601387e3104a 0x21125d5cca90fd5 0x12625d8c8390a1e 0x67c54a4bbb86c2) (w 0x180421188aa979b 0x23e43e64be38c0a 0x20ac28485170ae2 0x76436a8bc4981f)) (q (w 0x1732609cbd11812 0xbd2121c5c30486 0xbce26584d105e6 0x15c43be82110b85) (w 0xea460784fa8423 0x20bc17985c30f6e 0x173c2e885db0bba 0x144c0f542f38aaa)))))) (q (q (q (q (q (w 0x22cc49f82f310f2 0x20a42be85790c4e 0x22743bf876f0eb2 0x16640138a1d12ce) (w 0x20aa0f5ca031066 0x13044dc42f383ca 0x104c20b88a7096a 0x51449989bb0046)) (q (w 0x1edc0c1802702fe 0x31c4a142f59056 0xbd42b583d3104e 0x6f40bf88110f6e) (w 0x10542818a270826 0x1ff43c589090046 0x9c0a289bb03ae 0x209c25f815c85eb))) (q (q (w 0x229c2b384b50956 0xbd40d2882b0ac6 0x104c44e84170e5a 0x51401389bb0046) (w 0x5760bf81830262 0xcbc10284750ac5 0x249441a826b1056 0x14bc20b80230a12)) (q (w 0x313c4e288b51102 0x20440c1815d0792 0x57609887cd028a 0x840bfc9c51375) (w 0x5740c082f5803e 0x22b20aec933028a 0xf4e66c84330af2 0x2c42229cb2b08a5)))) (q (q (q (w 0x2041e984530c16 0xdec01182691376 0x2a4c440841506f2 0x50c0ae85050a02) (w 0xbd20aec1451266 0x6040a289330286 0x245418f415d82ba 0x204422e829909fa)) (q (w 0x9ac3788827040a 0xea4004801f01e6 0x57441484150d0e 0x6044d987fd119a) (w 0x2e442c585cc85eb 0x24027804d0daa 0x23344d982f50042 0x143c21d42f58302))) (q (q (w 0x2fec516892087a7 0x20ac3ce81950f9a 0x1bc409e8756832b 0x2f94124828c88a7) (w 0x320417044758ec2 0x98414681b703ee 0x6040408475043a 0x201c06987ec88eb)) (q (w 0x134634f882a8997 0x12b2280cc011061 0xf6c37f451389ca 0x29cc265456b8806) (w 0x26f424d849917f2 0x107c65e44cb8932 0x26a2305c5610aca 0x1a7e17780d5019a))))) (q (q (q (q (w 0x9f613c827d0375 0x24ba37fc66919b9 0x189c387475785d6 0x22b614c89aa8e1f) (w 0x265a4a1c4b516bd 0x2d8441949ab8006 0x24b24dec831105a 0x1c242044a2d8666)) (q (w 0xec42024a738cc6 0x23061b088c09527 0xb0609382c10241 0x1d0238fc71f02ed) (w 0x1a9c31043338666 0x1d061078b668c43 0x214c42388c110a1 0x2cec2c04b1190ae))) (q (q (w 0x2d861818cc09677 0xf661ec83e10b75 0x7b60f681e70b05 0x20aa600ca4d18e9) (w 0x206a3bbc7b70eee 0x2022607c81d0aea 0x12fc4534a7b94f6 0x2e4401189aa9843)) (q (w 0x83c46349ab84d6 0x2c7c4468358918f 0x30be01386b4984f 0x26461dc02714e9) (w 0x1ff43db80c30aaa 0x310e013889c9883 0x2e1c46780d916f1 0x23944084a219442)))) (q (q (q (w 0x2de6385840891cb 0x18f6013863d14e5 0x29ce220843f0869 0x3156268813117f5) (w 0x5da62ec5991a5d 0x143c3c84c67804e 0x31c66218d6698df 0x31fe4198c73897e)) (q (w 0x31fa640c41718e5 0x19bc415841717f6 0x32044194c7f8cd6 0x3246337882b0cd6) (w 0x4ac654c8cf0011 0x65c4f987b71957 0x1e74415818309a2 0x184c63f8c911983))) (q (q (w 0x2b340c04c7f8cde 0x32440c189f3119a 0x1d5c08f4acd8c26 0x20cc013802b186a) (w 0x31bc41447578166 0x105c0138135199f 0x20ac4198acd19ba 0x19ac33388350cde)) (q (w 0x2409c8cce99af 0x337448e875719ae 0x184c20b80270306 0x20cc25f8667106a) (w 0x1acc337882b0cd6 0x12fc6388acd18fe 0x19bc415866b1066 0x31043f14757882e))))))))) (q (q (q (q (q (q (q (q (w 0x19bc638882a959b 0x27243a64c7f882e 0x1edc4e4c98517a6 0x1acc2238c7f099e) (w 0x20cc337882b0c26 0x2f4e3ab88270cd6 0x105c63fc0270e75 0x1f8c0308406999f)) (q (w 0x2b54258813106b6 0x1f3428787b71052 0x255c38584b5099e 0x9c46488a70842) (w 0x4d42b34cd7904a 0x20d466b879c99b3 0x2a0420b882b1066 0x199c335866f17a6))) (q (q (w 0x1ff2540c757104e 0x1cc444586e50c96 0x19ac41984cf0aca 0x1edc313866f1056) (w 0x20cc20b8009130a 0x2c343358667106a 0x1d5c4138a81137e 0x192e30989f30c26)) (q (w 0x602398ccc117f5 0x2472540c9f31346 0x1acc2238a811392 0x209c32581830e62) (w 0x111e309866f0eae 0x143c0268a170215 0x42e09c88251052 0x42c56a87370011)))) (q (q (q (w 0x42e05984d9130a 0x243c309c02b1a6d 0xea42c985070902 0x358c202835b164a) (w 0x20a429686630e12 0x2cc085882718de 0x1f8c6028cdd123a 0x60c4158417004e)) (q (w 0x31bc413410b904a 0x4c40c088291346 0x1e02296c12d004e 0x31ac472864b865e) (w 0x1f342b381930f6e 0x110c359810b0a5a 0x20ac3068607082e 0x20d433588330cde))) (q (q (w 0x9c22387f90cce 0x4b4654410b8306 0x65c3db81938256 0x42c3ce8bfb09a2) (w 0x42e337882b0306 0x1194414452d9922 0x255c25a850f095a 0x105c306c027114e)) (q (w 0x199c41a866f1056 0x133c67347318216 0x268c07181390f6e 0x20ac33380270e62) (w 0x42c33588330cde 0x1edc26788a68e6f 0x1d5e419802701c6 0x229c4b084b50b7d))))) (q (q (q (q (w 0x209468187570b7f 0x20ac20b8737137e 0x111c3fc866b0cde 0x209a39bc10b004e) (w 0x9c39b88e59842 0x20cc337882b082e 0x16fa39bc10b0cd6 0x31cc413834d0176)) (q (w 0x20ac20b8825069b 0x42c33588330cde 0x111c3fc879d00be 0x2ec0bd45bf804e) (w 0x26fc29688270e62 0x111c3fc805f0b7e 0x14b63ce810b004e 0x105c2dfc0270841))) (q (q (w 0x1f34085866f1056 0x20d429687e30e6e 0x9c472452d8cce 0x1cc43ab860c8e63) (w 0xd32306c8351066 0x209430687e3180a 0x42c29684430d66 0x20ac41984470ff2)) (q (w 0x9c337866b0cce 0x65c453410b882e 0x24741e84197884a 0x5bc01380e50f6e) (w 0x2641e8434d9056 0x17f433289bc87a3 0x1c742dd8583106a 0x20b40128575037a)))) (q (q (q (w 0xf443db8c390056 0x198c3ac88af0ea2 0x20ac1d48027113a 0xdfa1a6c831069a) (w 0xf241bfc82908ba 0xea4013834d105e 0x104c20b84430882 0x1eda1a6c009082a)) (q (w 0x127c25a80c5016a 0x117446487170932 0x222462783591052 0x2bd410440b5804e) (w 0x338446481c10e2e 0xaac05a882f116e 0x2d64168827004e 0x165c2e78c3f0c29))) (q (q (w 0x22bc3a885810b76 0xdfa0e0c5750cc6 0x2d40e0882f189e 0x10441d48b990ff2) (w 0x20b400588270886 0xea41bf40b5804e 0x7060138411189e 0x17ac092889714a9)) (q (w 0x309c29785c3090e 0x20ca092c3591632 0x20a446f84bf14a6 0x20ac58187b7024a) (w 0x70420b84410816 0x9c2bc88271112 0x8c00e8021016a 0x4961ad837b06e2)))))) (q (q (q (q (q (w 0x1edc06280bf0939 0x291c41982e70606 0x23243318717115e 0x20c4092882f0aea) (w 0x74010882d016a 0xd6c1bd83710046 0x209c0048027069a 0x83c5218410816b)) (q (w 0x271c453882f082e 0x5740a287f91022 0x1a544b540bf804e 0x20b42bc80bf1052) (w 0x1edc260835b06f6 0x13044ef882718d6 0x60c0d387b71056 0x1f8c54a8bcd18d6))) (q (q (w 0x209c0048027016a 0x2fe1478d6e816b 0x26f2092c0f105d2 0x20c421a89ed1322) (w 0x27b20e0c4170216 0x1fe2104c831086a 0x24c0bd434d9172 0x17c57680bb01ca)) (q (w 0x9c40881250fc6 0x7040f04093905e 0x1d6404981dd03a6 0x1e740138251113a) (w 0x24e004834d105e 0x1cb436986d105bd 0x20ac26081031222 0x54c0ce81a10f6e)))) (q (q (q (w 0xea43ce8a950306 0x49600483c91052 0x2a9417082fb1a59 0xc7c3db828f01ca) (w 0x814462868b11b6 0x70439381028383 0xf2441481250fc6 0x20443ce80270752)) (q (w 0x240eb826b04d2 0xbec17341258126 0x1edc07287871a5a 0xc7c37186a711b6) (w 0x20443ce8027051e 0x75c135820504d2 0x70435a41e18012 0x9a4408879d004e))) (q (q (w 0x70600481d704d6 0x20ac26083d312d5 0x11d40ce81a10f6e 0x10441ad837b02a6) (w 0x9a40788a95082a 0xb7e414800903ae 0x24c16f81c10fc5 0x7841744125824a)) (q (w 0x5744e287e30042 0x24c00481d7024a 0x165c5a68578824b 0x10d444e87590c0a) (w 0x104420b810b1062 0x9c3fc89c70792 0x8c0108aec8383 0x117427e83a9082a))))) (q (q (q (q (w 0x20a401388c90e4a 0x42e085899883c3 0x24c09281c103c1 0x10d425d40938012) (w 0x42c2cb84171062 0x42e0138b4d1332 0xd6c336894303d5 0x105c21784131056)) (q (w 0x1cec41a41259052 0x19b4332882b032a 0x20a43ce8125137a 0x1c5c44e8759105a) (w 0x10d441880271192 0xe342184125904e 0x13dc5af89d50a2a 0x199c1d4835b106a))) (q (q (w 0x117420b84110826 0x9c46487250e2e 0x255a0e0c5fb07fa 0x307c2aa819507a6) (w 0x2bdc1ac84730382 0x42c2bc812513a2 0x2d400480270ff2 0x5e2085c829104e)) (q (w 0x1f8c02f81259596 0x42c09d8145030e 0x24013822d0ff2 0x209c05a80930f3a) (w 0x61c1a787e28217 0x1a9c3ce813b028a 0x24c01387f912c2 0x305a0e0c827016a)))) (q (q (q (w 0x1643e686950a2e 0x17c3f181e1825e 0x7ae4138829004e 0x786414802703c1) (w 0x153414f80cb02f9 0xabc0f581e10fc6 0x28f4414845d1612 0x2d2c41685750382)) (q (w 0x287435387250eca 0x9c3fc857b12c2 0x1e74004800b058a 0x209c05a80930626) (w 0x127a0e0c10b105e 0x1c5c14f80951196 0x338446483a9076e 0x9c2bd8b4b105a))) (q (q (w 0xc4c0058827058a 0x8141578829105e 0x28f20f0c1d704d6 0x7842bd8b4b083a) (w 0x221441641e1804e 0x20bc013857b1696 0x209c414845d03c2 0x1edc17d831683c3)) (q (w 0xc8401088db05c2 0x23241d486a7082a 0x15ec5a5882d19c2 0x8140f0815d0fc6) (w 0x20bc0e081d704d6 0x2d43ce80930216 0x24e01388270012 0xb82085c4810241))))))) (q (q (q (q (q (q (w 0x70669688d105f6 0x78600180050125 0x23720f5c7170935 0x3dc5be422d800a) (w 0xc157c093053f 0xbec68a42df800a 0x1e74368883085c3 0x121c08543179056)) (q (w 0xd3600188b88217 0x2f521b8c0f713c1 0x9ec132437f8006 0x2a821dbc1d70432) (w 0x232438587251ac6 0x20d40dd821b0ff2 0x20a400e87e30012 0xd644c284650216))) (q (q (w 0x105c2208449088a 0x2c3c5ba835b004e 0x19a42568455030e 0x60c074897f05f6) (w 0xf460c28cdd09be 0x3a41e9c6850959 0x61426f83d10ae2 0x2f3a1e8ccdd0306)) (q (w 0x13ac01b80b9000e 0x33740c1835306aa 0x26da205c187030a 0x9c02c4307860e) (w 0x20a42848827083b 0x60c66e85710eba 0x53a218c3d10816 0xfdc046811d1316)))) (q (q (q (w 0x10c420584e70eba 0x24406d84410306 0x4760c3818519ba 0xbac3b28be905c9) (w 0x11745af830f0e22 0xd6c4138b2b1052 0x20cc474818501b6 0x47425a84e709da)) (q (w 0x36c33488350862 0x337422083d1030a 0x244045411d830e 0x10420a7c4410056) (w 0x2d404880890096 0x33740c18441023a 0x12e1e88187030a 0x127a05ac0f10295))) (q (q (w 0x6dc4f8411d9152 0xc3e51a88268297 0x76c134860f0b1d 0x102e00f8b4487ef) (w 0xb9a218c1db1985 0x16ca223c1dd1802 0xc3a100c3a50402 0x8b2187c4b5097e)) (q (w 0x322c2e243a581ca 0x2c74308841288eb 0x289c1ac448186ee 0x13b60618a6a89d7) (w 0x13da275c37709d5 0x15dc584452d9226 0x19f44ec873d0c5a 0x34b22a6c3b30762))))) (q (q (q (q (w 0x31f41748a49056e 0x28b441d426184c2 0x12fc5fe45eb90ba 0x183e1e189c68c1b) (w 0x1c9453a809709f9 0x12fc24e46119192 0x7c37846d186c2 0x1c4617882d4803f)) (q (w 0x1b3a210c4230841 0x101a22fc45f0196 0x125669c8423092a 0x265a367c2b71281) (w 0x35a398c41500a2 0x104a0ebc1d703b2 0x173239bc269174e 0x164a39dc4151246))) (q (q (w 0xf020f7c1fb03de 0x76c37841fb8866 0x1d5e0ec86f08783 0x25044b882251381) (w 0x20cc263899e8f0f 0x1edc4138597184a 0x394605810f0b26 0xbac3c380030042)) (q (w 0x76401389411812 0x9c4cf47878eae 0x1bb410286a8910b 0xa3c40886ed8012) (w 0x9a244bc7570f0e 0x3184188c3111492 0x1d5c0ec82a3013e 0x225a04fc1010f0e)))) (q (q (q (w 0x5bc04f8aed01f6 0x18ec080875703b2 0x2fb415b8310813f 0x1f8c57886d5178a) (w 0x1e1c0ec863b013e 0x6ea04fc1010eae 0xa8c6308301021e 0x1d5c3c381d9000e)) (q (w 0x1bb204fc09f1066 0x20440ec809f0daa 0x27e3ab8787051e 0x1e1c1518d2d12e1) (w 0x3ee3fc8757090a 0x76407d86d50011 0x1d5c04f87b7074a 0x27e3fc8c450ff2))) (q (q (w 0x34b41518bb715d9 0x7642428971044a 0x27c62287870eae 0x105c208409f8ff2) (w 0x27c0ec8bc881f7 0x2702151c3210ff2 0x36c4fd42b78442 0x9a2115c22b0012)) (q (w 0x29340ec82fd1a5a 0x27c2bd82a31812 0x13411543118ff2 0x302401082b70622) (w 0x15ec15682a31282 0x1fe44b887f9013e 0xa8e01388b28457 0x3072156c72f17e5)))))) (q (q (q (q (q (w 0x15d465f42b788de 0xe961978a288623 0x12f42ae84570805 0x1c2c1b087d3093e) (w 0x13ea22bc8c90e2e 0x2542201c4030ab6 0x2e82242c50b0a1a 0x143621b8a2700ae)) (q (w 0xf8a2aec2991add 0x18442146ed864a 0x131c42b472f8f56 0x127424f845d0f7a) (w 0x1e1e06187b68eaf 0xc9e19382950635 0x8aa3d5c4b1104d 0x1944584489784a2))) (q (q (w 0x198c3a885bb134e 0x20c2459c3b1004e 0x22e641a882f0e1e 0x2aa246dc66f19b9) (w 0x139c54c8571082e 0x2b5c32c85090a3e 0x20cc45c86271336 0xf4441488270cda)) (q (w 0x259c14a87fd150a 0x222c3ac877f0dbe 0x227450e8a2907c6 0x9c46d88310f16) (w 0x19a441a832f0306 0xf463e68cdd030a 0x8042d981ff0251 0x49603681248253)))) (q (q (q (w 0x2042100c44514d1 0x1ba43bd43d187a2 0x91c12280b68a3f 0x11743138b08816f) (w 0x14542ed8782848f 0xece1d984fc8a2b 0x10122edc7211061 0x95c0b247219522)) (q (w 0x5961a481670532 0x337a1a4cc570fe5 0x19245b544ef89de 0x1dee10281668c93) (w 0x8c5e08b4f1409 0x14445c0030f07 0x12b422a874491b7 0x22944ab84b51972))) (q (q (w 0x1f44ce88dd9272 0x8140138183051a 0x237c4e688dc91bf 0x9a437882050432) (w 0x3cc0c0818304d6 0x19b4097898f0cd6 0x1e0c0a28665004e 0x23760a280050006)) (q (w 0x218246dc14511b5 0x1a5441548df992a 0x1d1422a830e91cb 0x20ac4148833114a) (w 0xc1bc8996921f 0x9c472890e9227 0x12b422a82b891cb 0x232439288e50ada))))) (q (q (q (q (w 0x9c46d86f11226 0x60c0a2812f11ba 0x20a22b6c0f30302 0x24b230bc82d0c2e) (w 0x9c61548db8d2a 0x9c28b8a2c91bb 0x15b62b6895e91cb 0xc72326c4b50c99)) (q (w 0x16e628b832f0b72 0x28e2487ca850f99 0x1b4c41549139aa6 0x1b8c419890713b6) (w 0x12b451c88ad096a 0x4ac05287cd0532 0x204441a813f1052 0xf2371c9a30ada))) (q (q (w 0xe840f7811900fa 0x60413480250b26 0x240ed837d15d2 0x1f32012c9a30dc6) (w 0x15b4408812d0236 0x2e4a012c025106a 0x2e34412403d8006 0x46614c8a3080fb)) (q (w 0x46e33185751999 0x7be013883d107e 0xe8642784bf10ad 0x1b8e05d89411a15) (w 0xa5419b82b50d11 0x55219bc6b50d16 0x1664636492d974a 0x206c69787fa9287)))) (q (q (q (w 0xa64247496b903a 0x2c8448f497f8ffa 0x20bc69787fc9317 0x1ac0be4991905a) (w 0x241c2a2824e933b 0x192a127c8c90e4a 0x2c6c28345458a3a 0x27060d289e2933f)) (q (w 0x40a454c8a916b9 0x44c04249c7808a 0x273661885709393 0xc2a4edc2450681) (w 0x44c4e6430b857e 0x44e01b8b830166 0x18523d5c35b0f55 0x110c208873707d6))) (q (q (w 0x308446f87da87d7 0x864133473792ae 0x177e2ef865c84cf 0x4e169801305a1) (w 0x23614180550119 0x2352168c4bf1a49 0x4ac4c547db82ca 0x6fc138825c91bf)) (q (w 0x262e0b886b90cf6 0x11ee22c847b1611 0x24e200ac0150909 0xbc44974939804e) (w 0x31c454885910ae 0x277e2b98ace939b 0x2a2a4f0c3c10011 0x33a443049f188ba)))))))) (q (q (q (q (q (q (q (w 0x15ec528895e940b 0x504391895c943b 0x287650e8a2d8446 0x20d441485490f99) (w 0x22e645c88328a93 0x178234fc0450d3d 0xcca2f0c5770dde 0x28b40138827028a)) (q (w 0x20d2377c7f9143a 0x145c2a949e993d2 0x16432a8688943b 0x16614c845d07c6) (w 0x35a516c5d10235 0x3dc1164a43869a 0x2f82526c08f1493 0xf2c2384a5381ee))) (q (q (w 0x14b6296856294ab 0x220bdc02702f5 0x2842518b710d0e 0x29a4050809294d3) (w 0x284534847094d7 0x319a470ca6b11c2 0x4e40254a698176 0x127c38c88c514d2)) (q (w 0x1f8c22a80bb104e 0x1c6647084a706b6 0x29a622081ad0ae1 0x129c050871908e1) (w 0x9c08e471991c2 0x8438c800894d7 0x26f238cc0a111c2 0x1d6421f841714e6)))) (q (q (q (w 0x2386013889d913a 0x29d64158c211065 0x29d24f4c9e91021 0x141420a4a75804e) (w 0x1c6405080ff0042 0x105c1d4852c9503 0x14b601089b5082a 0x26d60508a8108e1)) (q (w 0x1fac3f48c4b0a59 0x26d40508ca68a5b 0x3e44c0852c9503 0x115405087191502) (w 0x229c62083488a5b 0x14b4332882b004e 0x2a0407c8b29082e 0xd264da80a10e32))) (q (q (w 0x35341a48a811239 0x129c4e289b5094e 0x25544da4349936a 0x320c3fa452d8a0a) (w 0x129c4cb49559896 0x10524c0c9b50a5a 0x1cc41354a818752 0x26d425386869517)) (q (w 0x1a1c1ea84148d0f 0x128c2538aad06ae 0xd261a489b50a5a 0x552251ca4b0825) (w 0x20c20aac9c50de2 0x105c0138a730976 0x14b62c98597087e 0x1fe4296866d1139))))) (q (q (q (q (w 0x2dbc4c0841302aa 0x26d425380a1004e 0x77c47041558692 0x104c6a687f90af6) (w 0xd244da84a70cda 0x77e38c81550006 0x15ec33681f51721 0x10542098051087e)) (q (w 0x55400181df1a9a 0x1c644da84a70692 0x14407a882680a3 0x20443d6883482ab) (w 0x77e415882f1062 0x29aa1a4ca550829 0xd6c0aa84550176 0x3c407a80090692))) (q (q (w 0x2afa0aac0510142 0x1fe21a4c05101e6 0x13c1a4452d9722 0x3f428283d48693) (w 0x11aa07ec1550692 0x11c20aac357077e 0xd240aa80fd0792 0x38c23840fd8142)) (q (w 0x2efc050805101fa 0x14407e80a101be 0x4744134051882a 0x9c028835b094e) (w 0x22f2028c4550176 0x12a2050c4a509b2 0x327412e40fd80a2 0x1ad438586c9080e)))) (q (q (q (w 0x14c4237411d9192 0xf14236415586ae 0x31c388434986ae 0x11ae390840687ab) (w 0x6e417e8a7f0989 0x29840288d5088e3 0x2e22253caf9094b 0xf242528377163e)) (q (w 0x1a1e3328cba8a63 0x249a0fdc1fb0b6d 0x22f235ac4a510fe 0x1c461bb84a509aa) (w 0x11c62388ab10375 0x5e238cc4c10585 0x2f44d8472180ce 0x9c36e85c08f5b))) (q (q (w 0x2f3448f489d8b6a 0xccc41348bd8256 0x98e13c82628667 0x188c1ad8455095d) (w 0x16a42c948e18b02 0xdf45688b6f1416 0x14a42b84593946a 0xf246168c4e8b53)) (q (w 0xd6c5ba491f953a 0x26c650f83589303 0x120e29e8483140d 0x1edc3ce818b0fc5) (w 0x20bc3138b8e8317 0x14f64198829106a 0xd6c1bb86f9104d 0x3be0778a18936b)))))) (q (q (q (q (q (w 0x32e2503cbef06b1 0x282e45288a70a22 0x3212525c0bb1175 0x276427e4a558602) (w 0x117426184b914c3 0x29ce38b82da8987 0x1a0a53fc4c10ac9 0x2b2a548c51d065e)) (q (w 0x1ae42424a99804e 0x1a9c20f87211543 0x9c46488a7114a 0x12141c482ac914f) (w 0x5da2abc0270aae 0x5de01382d3127a 0xb4e0dd88d11765 0x7d2464cbe71571))) (q (q (w 0x258249ec4a509ca 0x48a552cd630e16 0x137c0d58cf303fa 0xb3424f41ab815a) (w 0x22920fec0271162 0x115429d42cd804e 0x9c0e383d48a77 0xe41cc8b7487ab)) (q (w 0x12b201cccf30356 0x9c12e48a581ba 0x96e013825a84bb 0x5f20bcc02702f1) (w 0x9c16a417d804e 0xb5e01382d685ab 0x24ba4eac02713a9 0x9c4a3492f804e)))) (q (q (q (w 0x28c60138a30928f 0x224a519c0271465 0x9c4514893804e 0x1e1601387849147) (w 0x198a3c5c0270f15 0x9c4d34663804e 0x299e0138a66934f 0x2eba3c7c0270f1d)) (q (w 0x9c1634aa9804e 0x2a6e0138a9a858f 0x2c22458c0271161 0x9c4ab4ab1804e) (w 0x151e013854692af 0x2fda3c0c0270f01 0x9c4504ab9804e 0x11f6013847c9143))) (q (q (w 0x150255fc02719c1 0x9c6864541804e 0x1b6601386d89597 0x320a567c0271a49) (w 0x9c1394af7804e 0x2c0e0138d3884e7 0x3412584c02719cd 0x9c3a24b0d804e)) (q (w 0x1e4601387908e8b 0x1f4a43cc02710f1 0x9c34e47d3804e 0x170601385c08d3b) (w 0x1db2145c0270515 0x9c2fb476d804e 0x273e01389ce8bef 0x241258dc02716ad))))) (q (q (q (q (w 0x9c5ad4905804e 0x1a260138688963f 0x2dca5a2c02716b1 0x9c38f4b57804e) (w 0xd1e01383468e3f 0x17aa310c0270c41 0x9c1a745eb804e 0x12ee01384ba869f)) (q (w 0x65a2a6c0270a99 0x9c3084197804e 0x108601384208c23 0x115a35bc0270d6d) (w 0x9c4854457804e 0x145601385149217 0xab2092c0270249 0x9c12342ad804e))) (q (q (w 0x12560138494848f 0x1c3a22fc02708bd 0x9c2a4470f804e 0x1cde01387368a93) (w 0x151208ec0270239 0x9c1684545804e 0x1f6013807c85a3 0x2552516c0271459)) (q (w 0x9c3254955804e 0x46601381188c97 0x2672454c0271151 0x9c127499d804e) (w 0x46e013811a849f 0xcda12fc02704bd 0x9c4c54337804e 0x22e601388b89317)))) (q (q (q (w 0x2732009c0270025 0x9c02c49cd804e 0x11ee013847a80b3 0xcca390c0270e41) (w 0x9c29e4333804e 0x282e0138a0a8a7b 0x12a013c0270d2d 0x3c4186404b82de)) (q (w 0x2de0dc80b6861b 0x129205ac0b50e8d 0x8b43fc469796a2 0x6dc0ff8c8e845b) (w 0x19ac53a41b798a6 0x27fc20b882718aa 0xe0c1e58a3b0822 0x1d1e2488a0883ff))) (q (q (w 0x20aa5a8c66f17f5 0x35025acc4b50aca 0xc06b89570cd6 0x2d6c07a85f696b7) (w 0x241c5ac84ad0176 0x4e4268846512c2 0x28ec2088417137e 0x7fc3a388270706)) (q (w 0x6f445b41ff8796 0x25c4135835b1326 0x1340ff83cb082a 0x105c12986028bef) (w 0x1724627809b0b9e 0x25843af882f0d4e 0x1f8c4008b670e82 0x17dc3fc88311022))))))) (q (q (q (q (q (w 0x1344f481ff0796 0x24404441ff8286 0x33740c381850882 0x1240a181ff0306) (w 0x7fe0288bdc8093 0x1260a481390091 0xdb4209839b0951 0x141a1cdc6850a56)) (q (w 0xc4ff839b03fe 0x52402483cb000e 0x19a466e8a7483ff 0x4e40a184170cca) (w 0x13fc0ff8049104e 0x6f41e188b68093 0x1344b8826b0af2 0xf2c024841506b6))) (q (q (w 0x7fe1f187fc8093 0x1345c8439b9022 0xc1e589ff0092 0xd641f78b2a8bef) (w 0xf2c2fb84111102 0x1ecc3e1896287df 0x209c338852f0216 0x1a1433281de8d0b)) (q (w 0x2654508807f19ba 0x105c1ad888107de 0x50c07f81490822 0x1f345418049000e) (w 0x162c1e189f30272 0x19d420a804d04d6 0x77e1e580030bee 0x19a41f7c9e91171)))) (q (q (q (w 0x162c1e181df0cda 0x19d420a826b1506 0x52409c804d0796 0x1ba20efc5f70006) (w 0x12622c5c0d3126e 0x15e41e145f7928a 0x1f1c2df87f48d0b 0x22c43d245bf8fd6)) (q (w 0x16fc1a787a70f32 0x119429789610d4e 0x19d41ad8417137e 0x28ec3cb88810822) (w 0xf2c0018383082a 0x1a140a181390092 0x1e6a1c1c1df0ff2 0xd3c3fb87a70aba))) (q (q (w 0x1fe44b086a702f2 0x1c042e983b88e8f 0x1fec33f8c490b82 0x29ec404880b1942) (w 0x223c3a780d30196 0x1e5e02487fc8773 0x19fc2cd86fd1161 0x207c40d896b038e)) (q (w 0x324417859b8aba 0x5e400683b90f2e 0x1e2c61d86a70eea 0xfc27a83fd12c2) (w 0x1a141c181df0ff2 0x1f821dcc0490292 0x1bf63ef87ef0aba 0x71c2cd829b05ad))))) (q (q (q (w 0x235440d881d00d2 0x1dd461786d70fb6 0xc9c4c540698f16 0xe4c40e87d904de) (w 0x32406781710b36 0x1dd4504849100d2 0x30bc3c586c90d16 0x1bf41dc87fd1062)) (q (w 0xfc1fe86850706 0x4e40ef87f90092 0x2062034c1430292 0x1f2c3cd81890882) (w 0x52446a816500be 0x77c3fc81390822 0x27fc41387fd01a6 0x62602483cb00d2))) (q (w 0x1fd42b98bdb0a5d 0x1fbc1d287670786 0x1f842ae82990f16 0x1fe43fe81890f8e) (w 0x50c0a4813903be 0x62602483cb1102 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(9,767611684168065468537604784168),(10,6936836653536768132494457265832008),(13,126455515504777),(15,1058448728514551943),(18,76170849999853829642182688),(19,63777782030386),(20,8671005645374336917638),(24,6752269527285920596103),(25,65289410570967669760229511),(28,37388918914287727404696021911299293318),(30,1058472368484507787),(32,4612122900030191558685),(36,120410416275595),(37,932345738648887327),(40,14161666199),(44,562999987039330359),(49,1504317188130594886),(52,126458535731339),(55,23575750664013640577925126),(57,12322785372643845726225),(61,66498631664601462463430801),(62,927794855726546961),(70,72845455256526777952116872),(71,9150666050926625734753),(72,1013423727491358865),(73,963884131992879242),(76,123147517157401),(77,1288061931168718862),(79,129208119910446),(80,977399330532171927),(83,116010826260627),(84,725166959570427995),(85,10183021592041931055122),(90,837770147146203271),(91,66498742295524109997809816),(92,534854175943384603354314457224),(95,98413471817775),(107,1035928528602734689),(118,972895731307503763),(119,8523382168583600005267),(125,13893189713),(126,972895730905170071),(129,190221619224650),(132,37783396384898398025883670),(133,7859263322892843270280),(135,837765749569536138),(137,68007981018575742270840969),(139,8523413693231168536710),(140,32439351566358),(141,59380809392170),(142,569514684465960249142689521678),(146,43433863675935),(148,614090803631881119930512515220),(165,131953543487632),(167,8301967166263362986119),(168,123709286916303),(170,995411529884213394),(174,120410416210079),(175,162181455118376),(178,265742617738919951),(179,3959873578),(185,1117021358502240355),(186,1288047087694561294),(187,2066283061724913590294),(188,157232310509582),(189,17594266599438),(190,157232243326990),(191,66196326467762455615684746),(194,86871888822305),(195,86871888756769),(196,120410415915041),(197,86871620321313),(198,37781108803955435071840278),(199,12987016787981636984849),(201,87971601817753),(202,123157584412705),(203,436897547668365329),(213,68010010214469245141696659),(215,118211593576471),(217,222104838832168),(218,127008760971335),(219,5030631863352111817015977063923858),(224,3793263735438554786575352534868118),(225,13208413748962376736809),(234,8892371075658583056529),(235,824254950284402785),(239,120410416210059),(240,117661637206151),(242,1117019163707097185),(245,1932092624492707862),(246,1612345298024603689),(247,8634112167667311427626),(248,1058470171138973835),(249,9298212975316300472413),(250,9150666051479267893455),(253,8670983143871089336518),(254,846783329437295936797848035379),(255,12214304827),(256,8302016732800856187025),(260,111230030490288337657135151),(264,4787230566592869173743951543910560),(269,96218878451851),(271,8892389092256384262289),(276,8707921672960638042284),(277,15503646766),(278,837770146072289326),(286,13356357008817132494890),(287,12685009069),(288,7895918098815776399390),(289,1058470170803470504),(291,563016480452206679),(294,623994324093756131316914692244),(295,4464548965585208860678),(298,3288653839),(300,8486326530506415587462),(301,1360113478899417102),(302,1360113478899384334),(303,11142315338119445266446),(304,453139555803097756709925568650),(305,788225053955506321),(307,102816149790893),(313,508963937799495697),(314,136901614207129),(318,98967926202513),(324,3210107309380807507974),(325,486447589735653418),(328,11585118260682304167978),(331,17833685210871661313736710),(335,118211393020039),(336,842273747780182166),(337,544999334170386520),(339,1080987069696835665),(342,481935193277063238),(343,932345737978658951),(347,539807147055739804713724608658),(348,1558374128562061394),(350,75264192533156596718952598),(352,7969808679346279465096),(353,1540350933690155030),(355,481935193277063182),(357,190229135450199),(358,53332488683552),(359,100065759387671),(360,4464621029226963460152),(361,9334894775044209459368),(362,1396146674501730326),(363,1396146124410372118),(364,172630640910381),(365,12618036867212570648598),(367,13893034119),(368,55315034689386229911437448),(377,1117019166458962054),(378,1058459723630903455),(379,2103172047373022330904),(387,4612231004565942190130),(388,819742003801809030),(389,1116996623853338792),(390,842273747377578119),(391,945830146903646297),(392,109412398870107956376723535),(395,12987588814957059964960),(396,1414163272303001642),(397,172627352576050),(398,172627352576042),(399,172627285393450),(403,172627285418013),(409,128657491935438),(411,481930244065239087),(417,941344690761965702),(418,1139513522277163178),(419,409860003831472142),(420,1058466873409716429),(421,1288059732145463310),(422,1053944579668435079),(423,1288055334098952209),(424,220457719136328),(437,827042477460455760500823244872),(440,968389382498607239),(447,1035930730847658123),(458,121510599196879),(459,131957033328807),(461,12483739708),(463,132506923163787),(464,9150593986729276547159),(465,120409073729670),(466,68723436568605),(467,65289669010057027776749704),(471,16912425077),(473,1558295504352829451),(475,8892172917275381571719),(477,32039412254177976394047494),(478,827043686533867342118183862342),(480,1058472918575865991),(481,1058470171944542347),(488,102265185861665),(489,121510532145302),(490,93696215596118192817561625),(492,1630361895557537869),(494,9150666050929377599622),(497,4027015223),(501,5111763977948954719381432126767249),(502,923349534779777160),(503,9298276037814302228636),(507,1085494518957334663),(508,8707921672962785812686),(513,856755456070499193067701583905),(514,1504246261309063182),(515,1504246261309030414),(516,1504245711217672206),(517,127008760848519),(525,1837530776011939919),(526,6174761047),(528,4612194978516896579613),(536,9150666051479267565703),(538,131951059410991),(541,1974396),(547,74962256293718160435232903),(553,8670866033785418539146),(555,255044967901613269402349912070),(559,856757880895007686586643243027),(565,826971452515142071626267508750),(566,990912328907784394),(568,1121499123834781831),(570,9298240006267967348906),(573,53882311598165),(574,43432857034769),(575,3579078221850168524829),(576,8892371099301170503857),(577,76170591772482038731997334),(578,1747449987975569480),(580,1035949424760234190),(582,1053929181136314398),(583,128658296438834),(586,826978101976098343806891646990),(588,1540279456911474758),(589,1540279456911474710),(590,1540279456911376406),(591,1540278906820018198),(592,119311441748175),(593,8302021239699354017990),(594,127008090284239),(595,1121523315238363340),(605,62129386946608),(609,856691080549234782378760749062),(610,1121499123901980838),(613,846820507706706249576388157522),(616,123155772473377),(617,36271058496239748084465688),(624,1121516168412782793),(627,123709622419609),(628,75263491412736369298186390),(629,1040449725651345608),(630,86441553675610017862246425),(631,75263048690874751508447377),(632,9150634522432981614804),(633,614085967264501865862002835606),(635,1558296054712647754),(636,190221686366290),(637,190221686366282),(638,190221619183690),(639,13960339595),(640,131955220553809),(646,7637875372410832879761),(649,1121514518809354390),(650,563013732679770189),(655,7018421895296153359916519964016671),(657,8670983144970466771151),(658,1013430327044595917),(661,139103053766856),(662,1035927981262946350),(663,1139531116342493384),(664,8892389116448727556303),(667,1013431426757615773),(668,139103053611165),(669,203424886579250),(670,9298276034514693005409),(671,1135028616763613340),(672,563013731606028348),(673,7140032177226189398194071995605024),(674,563016480384835613),(675,3579082725447983947798),(676,1135026963334766652),(677,940905157330561774439864434704),(678,2535553767730561038655995003420678),(679,12322888959833724805134),(680,3247018808627060539423),(681,190221686366295),(683,117269752542751101043810383),(686,58827831959599),(687,1585320401323098192),(688,1585320401323098144),(689,1585320401323032608),(690,1585320401054597152),(691,138548934877277),(692,37782916774058281973399612),(693,6774587279018832520536411041497158),(694,118210050777247),(695,12618117929806504124441),(707,132506587684998),(708,9297870661063897899023),(709,3210102802481504583711),(710,1396148323836420134),(713,4888632708068129704853648545235079),(719,129204361732241),(721,37783396483989687744757812),(722,118211392823431),(723,931039717331005828323848421448),(724,8302021240248908120221),(725,8486470661088258408595),(726,1121523315976626377),(727,1121523315976298665),(728,12618523262569463603279),(731,123709622509772),(732,940939013525403961419945697309),(735,76170591488721168286089246),(736,58830449360938),(739,104580717400720310513917982),(749,13208949747138566045766),(751,14020088496555383291949),(752,33853944816855327812714540),(753,61147003124512628533347499552801423432),(754,1085496717511073962),(755,11437373169657520209951),(757,8634085146068742013019),(758,1058458625931321514),(760,118211594076249),(761,9298240007368015610001),(762,13355924651156800397354),(763,6937198170416098758192057817808950),(773,123323420671523352985853984),(774,106390084357094681826557981),(775,8670987648569691291822),(776,409868250168680467),(777,65288156192370657376477319),(779,13356478657140603314218),(781,1558299903003279411),(784,129660504260980009196576782),(794,112443752373287389384835154),(796,9150566931049000927325),(798,1035945567341592590),(799,104878779373510317423648799),(804,131957033476273),(805,563016480049291293),(806,1121530463204606041),(813,7707625169460437423097580949741640),(816,932356187030601873),(817,424),(825,213856219643910),(826,1035945575932575878),(827,216055242899462),(828,103371201177208931308200006),(829,213308745809960),(830,222652312666118),(831,224851335921670),(832,224853617901608),(833,37783396411922746716946464),(835,1121525514999652527),(836,7785300018),(837,3547451),(838,3099395317538511470598),(839,1044962118284271751),(841,7626485627525184335897074103386156),(842,119857237205085),(843,8523377664983972364434),(845,11437526291494759424041),(846,481935193746825247),(847,2454386986278150071790719528525839),(850,2744607),(851,3514655),(852,3959832618),(855,216057524879400),(856,218256548134952),(857,132505379938449),(858,1040453024387555530),(859,1288072927291629590),(860,1751930493697449994),(862,3350823),(863,3186987),(864,32038452888361113923944458),(866,3099395317540793450536),(867,463901001410535438),(868,3547439),(870,1396148323836420118),(871,8523229028602338467990),(872,103367622153040725921095702),(873,12987070831177367224352),(874,129204361674891),(875,3547447),(876,9298240003512141021240),(878,15705358435),(879,3416379),(880,66499000662499789755531306),(881,571994192503022884788084400151),(882,13872496542762679066649),(883,916110691831119367050493263912),(884,1288077325875019807),(885,3187015),(886,12684058679),(887,1040449174217416750),(888,129205167055014),(889,222656742391880),(890,15839551627),(891,224306009833544),(892,396364600662482975),(895,139098825392161),(897,8043753311868604825746),(898,131953543487662),(899,65289410557456870878118033),(900,3481935),(901,3514703),(902,13651072556336153288754),(903,563016481458970684),(904,127008694264015),(905,29319845736440270485192726),(906,12987016787981905428497),(907,3514711),(908,103371201321290584211791894),(909,12987016787981637378080),(910,13356005721448725102666),(911,3394610782210772688918),(912,1288072926284996619),(913,127005338452103),(914,3514715),(917,1824024375511933004),(919,9150512881256066441231),(920,1053962173465280683),(921,13577312604388663763017),(922,124829265653040831970082903),(923,614085967374930066595136536608),(924,7305658334849832984711),(925,1058459725442924711),(928,58827899101231),(929,1008893736698773562),(930,6174761042),(931,70729023456002026030497823),(932,76473708738656327804879028),(934,968386083359498375),(935,3416427),(936,3481963),(937,69521389070625237620080840),(938,33853944816845430664527933),(939,103372308143979641864503318),(941,1558304301049856079),(942,123709890977992),(943,3481969),(944,11745444009),(945,13355924648408021327914),(946,3416435),(947,3449203),(948,3039585),(950,3948067152569081397327),(952,123705729687702),(953,104580717454789898750582814),(954,3449191),(955,123155772538913),(957,11476099127),(958,129758144512139),(960,68727597662268),(961,8043748781876269105287),(962,508960090381549647),(963,83566574952471),(964,1837521980254511180),(965,420),(966,36573880323514957748928556),(967,463920795304517711),(968,544988887400505424),(969,871584748658467005220858331168),(975,4612231004015582208029),(981,118757322833991),(982,1841989291702673418),(984,911200040096166688525549699102),(986,1058470171944280203),(989,11437445228900892729391),(993,1117015863091470423),(1001,463919145969901590),(1005,265742617738993686),(1006,7933045809333962793113),(1019,6715398548333900587023),(1024,3473467),(1034,9150593984536695742522),(1062,8670956116773820547207),(1084,68727597793372),(1085,95667176218673),(1086,12322934001327489499206),(1087,14832836817),(1088,13893189833),(1089,111227595520068409375907920),(1090,66527433523256),(1091,9150621011627119288416),(1092,129206509478033),(1093,981902927475130503),(1094,1058466323519627465),(1095,416),(1096,119311441690777),(1097,3579064711049474465814),(1098,36574286124867380379582496),(1099,15503646895),(1100,13872496542763753201752),(1101,13577312604388730871887),(1102,126451018448938),(1103,3088695),(1104,563012083009585200),(1105,66528238829624),(1106,972895731106128019),(1107,240187873930742777726315520023),(1108,50033685356566),(1109,9298240005716868702286),(1110,4612231004014038671389),(1111,3481959),(1112,58830784872486),(1113,4612167957469693886543),(1114,1058466873409683663),(1115,128658296061990),(1116,1135043461647253564),(1117,127008023109782),(1118,100615985537169),(1119,15100518517),(1120,108203325476540737525571663),(1121,116562259992721),(1122,3547423),(1123,91277847448039477437923375),(1124,1040449724912812182),(1125,13893189703),(1126,10738720915),(1127,87971601784967),(1128,842273747646120104),(1129,65893947393870761792094364),(1130,30238650318862),(1131,623989487689330235919275655198),(1132,911198831170329092483483123760),(1133,104580126879701933228777551),(1134,76171477229708371712278588),(1135,118208238706845),(1136,7505377983709173423876106913333298),(1137,11142315338119512449038),(1138,563008783400951837),(1139,1044962121572802695),(1140,123708951281809),(1141,123705729663121),(1142,14020088512500382261301),(1143,109962371203209),(1144,65289853522512868277403784),(1145,9298212941231439978587),(1146,129207314800841),(1147,8486488680436113793171),(1148,88521223381088),(1149,121504357154906),(1150,129205167055017),(1151,12322780866295170981919),(1152,15637799081),(1153,123709487833241),(1154,8634112177562647789606),(1155,3514721),(1156,3449143),(1157,4612194984015663063088),(1158,120407060529286),(1159,114860719424504831897460795),(1160,3383643),(1161,37782326473739374294351901),(1162,2842939),(1163,4280040989702083723286),(1164,86320656105530),(1165,12550643846),(1166,123155906756641),(1167,9298240006267967594703),(1168,10671595654),(1169,15235342503),(1170,1013431426891784399),(1171,1040449725382910154),(1172,3481903),(1173,100617461899411),(1174,4462669911486872350414054800588938),(1175,68727597629496),(1176,120407194747014),(1177,14698143878),(1178,3449175),(1180,623994323983093688972834766890),(1181,1053968771675086944),(1182,8855477611153751400601),(1183,13872496542763753201720),(1184,1040432131183337622),(1185,13208413754460539248678),(1186,9150593984536427307062),(1187,563003285842886688),(1188,3416445),(1189,1396148323769171990),(1190,4427475311459307946008),(1191,347),(1192,213310893555784),(1193,129206643695786),(1194,623987672086694262817761796126),(1195,53332488618016),(1196,842269349062525062),(1197,986407080079843475),(1198,102815008637062),(1199,12550660230),(1200,428),(1202,8634112141279569002526),(1203,3416411),(1204,1062978719843836079),(1206,123709756661965),(1207,990912328639283339),(1208,127005875364010),(1209,103371644061157803948630038),(1210,15100354663),(1211,9298167939323516395550),(1212,927828387811295254),(1213,13208413754460270542886),(1214,8264934065427111280673),(1215,1053968768856653883),(1216,1013428123927232583),(1217,8670987639222433071242),(1218,118211795427475),(1219,134702658117778),(1220,10604437536),(1222,1842020078430904330),(1223,1135030266030686301),(1224,13208922725544895512623),(1225,76171182131349388753494155),(1227,1053962173465280650),(1228,127007553347719),(1229,1711436585998450748),(1230,1288072926217814023),(1231,990912329109127370),(1232,968361341193633926),(1233,118208171532426),(1234,32437740757014),(1235,481935743771099215),(1236,1918659564040838266886),(1237,70730646931628243549544618),(1238,1135043456143368222),(1239,1612380482732572742),(1240,968390481808662663),(1241,8670902060383414247575),(1242,8523328116583991533599),(1243,1666400589724663858),(1244,118761349890134),(1245,1053944579131490442),(1246,13577920662914648899632),(1248,9150598470542459920441),(1249,15772434571),(1250,129207314800838),(1251,1558295504687849483),(1252,65591900280288358920495244),(1253,129205167063215),(1254,76171477202615301061402649),(1255,4612122917624860639263),(1256,132505044328583),(1257,9298212975317508284491),(1258,563003285842837578),(1259,12322933991431280402446),(1260,27506161805062804009533446),(1261,1135011022429913265),(1262,109412682498185),(1263,127007083249763),(1264,8671010148973494288522),(1265,136351656902713),(1266,69521278376644494559953030),(1267,9150593952648576835612),(1268,138550948626493),(1269,8486470663288824971398),(1270,13577366650333239574576),(1271,12618009843414642122777),(1272,12618009845614806229017),(1273,11812593803),(1274,1013428127954157718),(1275,972895730905194646),(1276,1013428127551529110),(1277,136351858401432),(1278,8486344547653704138899),(1279,127008023109834),(1280,1288061931168718870),(1281,1843324),(1282,9298276029017134923869),(1283,1058470171474722986),(1284,126458200187019),(1285,72543592885088743304986653),(1286,1058469622188753101),(1287,963884131993116811),(1289,118761685926035),(1290,102261762416683),(1291,1062942976655351883),(1292,8523382168583599734931),(1293,1558314197057232970),(1294,1558314196654546973),(1295,118210990121095),(1296,8892118861434395500689),(1297,1085494518957400233),(1298,12987052816778052313120),(1299,13893214406),(1300,4027015218),(1301,100616656593031),(1302,563012083009773610),(1303,123709085573136),(1304,30790016974870),(1305,544983387359035417),(1306,118761685926023),(1307,113813010128967),(1308,1414199006430904349),(1310,13651644583316341571634),(1311,8486475169637500305608),(1312,69520097645399546329940136),(1313,70730646787499860863950945),(1314,26297235985448724523532298),(1315,13208413754460270772294),(1316,968376186748395655),(1317,127008023109655),(1318,614090803521196144193590124641),(1319,8560329705974331457736),(1320,1040455772629491847),(1321,981902930159788167),(1322,1121498574078992553),(1323,614085967264501865862003212471),(1324,113643491678320666228826199),(1325,13355924640160543039530),(1326,8707921672962785788108),(1327,100949475365906288218857546),(1328,856682013347301726032108863494),(1329,1040455771220271273),(1330,986406529787338887),(1331,1288072926284996625),(1332,8302025743848468324497),(1333,47834259308566),(1334,3911169165215450349574),(1335,127000640020519),(1336,1135036313881665675),(1337,15827770336038032629782),(1338,1117015858729320480),(1339,8043618171438351753274),(1340,13651032017342168522807),(1341,1053968768856514614),(1342,12987052816778924843040),(1343,12986944724889504055321),(1344,13893156939),(1345,132505044115595),(1346,114860719424487787185266717),(1347,9298240006267967611082),(1348,9298240006267967471818),(1349,8634058125027579388070),(1350,1657454962584387664),(1351,225331384385924658206408327174),(1352,37783396411920545747304477),(1353,12322906976431257542670),(1354,100616052662407),(1355,10738720791),(1356,287),(1357,563012083009781840),(1358,76171182131347190535807180),(1359,14020088512499241410589),(1360,240188478504301524285701414922),(1361,12987052816778589241376),(1362,360331405596942367),(1363,972895731106177048),(1364,1288079523354763278),(1365,14020088512500718198876),(1366,981903480452710598),(1367,203424886317172),(1368,7785431122),(1369,8486470650642897944723),(1370,968386083359547545),(1371,972895730301067417),(1372,409871001766641678),(1373,1504253408134668358),(1374,123624987840968476690931730),(1375,58830784905258),(1376,1085496717980950733),(1377,1116992773346967574),(1378,986406530055225478),(1379,118207567044679),(1380,1630361895557636173),(1381,53332421484576),(1382,100066162573409),(1383,544997684231733304),(1384,1040450275608019079),(1385,972895730502393991),(1386,118207768879242),(1387,1058469622188785869),(1388,101167351906451),(1389,103366957998188231465033759),(1390,13577366650333038387277),(1391,1040451375187288265),(1392,118761684885527),(1393,139100906021032),(1394,74962256293718162582790279),(1395,121510733349021),(1396,1040450275608092807),(1397,37782916796570231252451357),(1398,837770147146154130),(1399,8523233532199885226119),(1400,1040433780786192519),(1401,120960977551443),(1402,1540278906014392339),(1403,563013732679901276),(1404,136903762043084),(1405,12987070831177098764368),(1406,75263159357832243644145800),(1407,9335110971468507898056),(1408,846779546498138282),(1409,508960090113040416),(1410,56831271407087194713720835609845137439),(1411,17531343052985563827470346),(1412,1135026959375073312),(1413,911193692718559914615343013959),(1414,1080977166776893528),(1415,65288746528717261354746001),(1416,7261716727097430492021553135042639),(1417,130306356666570),(1418,1288059732078338073),(1419,6494033124652764766344),(1420,76171182131347190535864527),(1421,76170222544830296958304288),(1422,1044962122311327951),(1423,76169927396920719559032864),(1424,118208238706823),(1425,118208171548817),(1426,126458200178759),(1427,968391028141801606),(1428,118211460325511),(1430,1842002487586930694),(1431,14020088509751536082989),(1432,127008023118031),(1433,12322934001327489499150),(1434,129206576603275),(1435,1040445877025063113),(1436,1058466873409667279),(1437,7261360160768925175141195976376392),(1438,299610809242095478857383075846),(1439,13960339531),(1440,55616380669045303061651592),(1441,121510599155912),(1442,4169428079254035374094),(1443,127007486197895),(1444,13355924648406880313355),(1445,1040455772629557383),(1446,1044962121035997319),(1447,119861331779730),(1448,132501755527201),(1449,127008023109779),(1450,500916249596007452945182734355896176640080),(1451,544999332492271641),(1454,1540281106246066198),(1455,1540281106246066246),(1456,1121523313090437255),(1457,8043600154838469697559),(1458,544759510679549847462653100178),(1459,4027015210),(1460,100616052662425),(1462,37783396502006285545832488),(1464,972895730905047175),(1466,1013428126947156118),(1467,1139528365683449910),(1468,1932087675817869326),(1469,14020088505352482938909),(1470,118211392749703),(1471,1116992771535577142),(1472,14020088496554242416693),(1473,123709890822301),(1474,1040455770481967273),(1475,132502896590993),(1477,1693422187489067096),(1480,1035927981598785670),(1482,109413152407687),(1483,120960977551507),(1484,132502896558225),(1485,64987289796530653948436616),(1486,113260302041120),(1487,71032730812578761746538634),(1489,9298240006267967250602),(1492,7708187196958688130282974519984208),(1493,8265069173412978876431),(1494,103366643761299),(1496,9298140911124588765262),(1498,7600896314764337471503),(1500,118209782145162),(1501,12618036865563303231567),(1502,1121523865061097589),(1503,986402131471908998),(1505,91819959640199),(1507,968375087236792467),(1509,128655344132262),(1510,824246153520488583),(1512,1040432681274695830),(1515,8892339564757392293904),(1516,1040455773166624934),(1517,203423811911730),(1518,69520097640890996886749318),(1519,981902929555538066),(1520,981902930159517831),(1521,7464550728467797728579036809797680),(1522,1062978720112394410),(1525,13892198475),(1528,927828394320977935),(1529,12322906976431257542726),(1530,13577312602188029493265),(1532,12617969311018801094687),(1533,123155906691105),(1535,12987016787981905813536),(1537,2072672),(1538,113260301246479),(1539,17531121683048928624328710),(1541,968374537145409671),(1542,70730646931632093517660294),(1543,1053968769124950074),(1544,10551974491763392094230),(1545,8671010147324763955334),(1546,11812552750),(1548,824256600088977543),(1549,8855491084563197567006),(1550,65289927304997658451706002),(1551,1974368),(1553,127005405601927),(1556,100616522227758),(1559,432),(1560,123709286916241),(1561,104581381609640746623664220),(1562,96768768532615),(1563,132503232192687),(1565,2147737622),(1566,13577348635934797389872),(1569,413),(1571,1040455223813529757),(1572,13355929156955920621615),(1573,9298140884736309698590),(1574,981896331680530578),(1575,129207314809039),(1576,123708951314577),(1580,118209782218911),(1581,1080981022584717456),(1582,108203325476540737525309487),(1583,118761685434515),(1585,8855364996965891448886),(1586,65288783476248604570755208),(1587,157232310509590),(1588,1558296054712582175),(1589,87421443252359),(1592,53332220182560),(1593,544988887064903712),(1594,9150666051479267508390),(1595,10671538209),(1596,968375087236694151),(1597,27808651527885493341773846),(1599,563003285842821152),(1600,941318849084186656),(1603,103916131229846),(1604,13356577678601401155626),(1606,481935743771074619),(1607,56221839838157080735432850),(1609,1135030266232520905),(1611,842273747645841542),(1612,1058472370632253579),(1613,828762948495466634),(1615,8265123242997524987979),(1616,8633913996085943459883),(1617,118761685925911),(1618,1135036313881682090),(1620,720663361822539914),(1621,720663362091032714),(1622,106390785351392678063595552),(1623,74962256293718160435437736),(1624,1080965627274182828),(1625,72543223806133317556904076),(1626,106390084321065885076029457),(1627,1824026575072108616),(1628,8855419053355559501905),(1629,1135036313881764015),(1630,1837537373954220104),(1631,109412398870107956041179215),(1634,1842038771873669164),(1635,123617277286611945135743031),(1636,837770698042949779),(1637,129207784521867),(1639,941321048107474976),(1640,1058466873409659027),(1641,100617126535303),(1642,69521020050158875686846614),(1644,1135027512486404189),(1645,4612194984015730008106),(1646,123155906789409),(1649,1053944579131260967),(1650,3383355),(1653,7140032177226632345236223594078240),(1654,11812519982),(1656,14020088509750865256508),(1657,65289927079803932852248712),(1661,102816082665617),(1663,8855364983771751915550),(1664,100617059377297),(1665,113259361722383),(1667,13208765039629923311714),(1668,8633724794875492786192),(1669,8043744286519219970071),(1671,945838393240854617),(1672,119859250970759),(1673,321263112565330333312722423503567937839244),(1675,65288783476248604570755222),(1676,7674566196924947456136),(1677,936836693155217457),(1679,707145415577936006),(1680,1040455773166362759),(1681,7932924208295196278922),(1683,12765628837499559862301),(1684,76171182131336742020923531),(1685,100949475365906288218857486),(1686,98967926169768),(1687,13208350699117684908079),(1688,931005871798913197877985361976),(1689,931005871798895159290219675704),(1693,1139514621117661341),(1695,69521536658088626178605256),(1697,9298275989428407902297),(1702,129206509420683),(1706,3874072990348069928984),(1708,856730677555863171586124382286),(1709,950361788238839958),(1710,581900130816564151434351984796),(1711,8523382168583667310797),(1713,12322785372643577421855),(1714,12986944727088460570656),(1718,9335115471769600229556),(1719,58827831918639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521448 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1faa14dc765111d 0x14bc29187f515d6 0x2c4c14d862308aa 0xf0c2e485730b9e) (w 0x1fe42ae82990fde 0x105c440804d03be 0x1243ef81890822 0x1f8409c87c70796)) (q (w 0x17da14dc1490286 0x258422087170cca 0x14bc22a858b0e8e 0xd6c208888103be) (w 0x209c14d8189082a 0x1241e5806913fe 0xcbc5b343838292 0x32843e487fb101e))) (q (q (w 0x34c61d43938ff2 0x77c1c183930773 0xa6c0c481490272 0xf2c03489ff104e) (w 0xa640c643838092 0x151c3ea881910c6 0x14bc45a85230a12 0x4e4069858b08aa)) (q (w 0x10541ad88810292 0xa6c0c48411082e 0x172458989ff104e 0x1a41e58383009a) (w 0xe4e54c8178831b 0x31c21e1c4410fee 0x2014575880f16ee 0x6343e487fb0786)))) (q (q (q (w 0xa6c1c185c90b9e 0x27fc20884170312 0x13409c814900d2 0x1261e5804903be) (w 0x1a60248cd10011 0x101a0c4c0670cfd 0x2b1c4bd418d958e 0x8d460341df959e)) (q (w 0x8d61d887630b76 0x28c44b0861903d5 0x7ae17880c716ae 0x99214dc0e515dd) (w 0x7dc0dd42659746 0x9aa1c1c269191e 0x8945388573135e 0x101e1da8b488787))) (q (q (w 0x148e19682d90cb9 0x222a3ca15105d 0xa04418458b9786 0x15419f816c8b37) (w 0xc7448a85528bef 0x1866284841c863b 0xb6a342c0bb095d 0x156420e46fd8176)) (q (w 0x1d8e0b88b5d0e8f 0x319408f84df01fd 0x2de44b040ff8162 0x2f443fc479786c2) (w 0x15fe2bf861e8f33 0x5de17880c302ed 0x5da178c6cf17a1 0x289455041778532))))) (q (q (q (q (w 0x1b3e35389070e42 0x19f23cdc4b50599 0xd9420440bd817a 0x143c43c47b380d6) (w 0x229c26489508f97 0x258435387210d72 0x9e613c8bfa8fef 0x206e073802b0581)) (q (w 0x26a2440c62716ad 0x208a48ac207041a 0xa5a410c8211102 0xc6c5b38207041a) (w 0x1f3214bcc2f0d16 0x1f32440c7810a2e 0x19dc37d48ad915a 0x1f6c5da88d48df7))) (q (q (w 0x24de35c88d48fb7 0x23c605c88f10959 0x6be49781af0d99 0x19ea373c69b0dcd) (w 0x83410381bf126e 0x30bc364825b04ba 0x22ec05084a484b7 0x138c07380328143)) (q (w 0x24de1b983588067 0x20a08ecbf10239 0x1f32041c08b07e6 0x31da045c79d0322) (w 0x26ec3fc419181e6 0x337450f8ae692c7 0x2dd24b5c191123a 0x1d740c2837501ce)))) (q (q (q (w 0x25ae0c8896b0a52 0x16dc4c5c0570109 0x137c0c289958316 0x6440c1896b0ae2) (w 0x1ff40b38820935f 0x277400c84b31ab6 0xa1c13582050276 0xb44778089016e)) (q (w 0x6140c58057135e 0x1edc26a84db0b6e 0x19b42b884b509be 0x6440c186690cde) (w 0x262c448482192d6 0x2fec0158cdd0306 0x644410891d12d7 0x6ec1ba83a69317))) (q (q (w 0x15602b805506b2 0x48409380b3010a 0x39c015898b1036 0x208448e8cdd17f6) (w 0x2121bac1910306 0x2e0a1d3c1830056 0xe9c5fd8571143e 0x2121d3c1910306)) (q (w 0x62c2b88b83005e 0x6440c183a7123a 0x2e0c56982b6805f 0x60c48e85710a6a) (w 0xade1ba8191000a 0x15c45c1816b0065 0x48405980548067 0x2fec015881b024e)))))) (q (q (q (q (q (w 0xbc15b80e70066 0x23c2017c1910306 0x6140c380e70056 0x6440028183005e) (w 0xbc26f896a805f 0x265401740338322 0xcc0c28183123a 0x17cc1fd40558322)) (q (w 0xa1c68886f107ae 0xb44778089016e 0x15c3378b2900aa 0x135426d85b70a6e) (w 0x24740c2818b0cd2 0x60c1ba802f0066 0x2fea016c1910006 0x740c8818b16ea))) (q (q (w 0x27d4618402f8032 0x64017802b123a 0x660168191003a 0x29744b087250571) (w 0x28d422a8ad10af2 0x20bc36e88b2805f 0xce2bd840b1052 0x15cc55886271065)) (q (w 0x934017803307f2 0x28d422a8465090e 0x13543348825106a 0x1114220844d1706) (w 0x62c33684491862 0xb40c88183030a 0x1fe443d811c805f 0x4ec2e189bb15da)))) (q (q (q (w 0x34b2019c46f0af2 0x156134826b03ee 0xd641f383f10065 0x287c51a835b0046) (w 0x105c002800316ea 0x30c44188ad102a2 0x137c07381210166 0x19bc01680190306)) (q (w 0x137c4788191005e 0x140c1802f01ce 0x2284418402f8032 0x17b44178d6d106a) (w 0x7dc6588d2d048a 0xfc4041805504da 0xd640aa83ed0046 0x1acc50f8a350962))) (q (q (w 0x206c09381210166 0xb420b80050306 0x39c5fd8cdd0032 0xce0c8802f123a) (w 0xcec0dd82ff0735 0x17dc0b68325057e 0x21fc66e8183022a 0x1acc338889107e6)) (q (w 0x13940168bfb09b2 0xbc0c8891d0066 0x60c0b1811e8107 0x2c43a4891d19ba) (w 0x640c18083023e 0xfc443f80e719ba 0x136435986711122 0xcc272802d17f6))))) (q (q (q (q (w 0x660178191123a 0x4d466e402d921a 0x337400c890d005f 0x20e00c80088067) (w 0xf4205bc3251171 0x137c452402d805a 0xb409a8469030a 0x4fc041402d8066)) (q (w 0xb60168143005a 0x31da019c9e907c5 0x1042041c77701c6 0x12d425240e79186) (w 0x4760c188de822b 0x7e401d40838106 0x1eda01dc0850112 0x20c08e89030116))) (q (q (w 0x15c44d183d28117 0x2e1c3fc411d8306 0x20cc440883482ab 0x19a409589e91052) (w 0x20cc325883482c7 0x58a0b5c8110f9a 0x6408e800909ba 0x30c40768008823b)) (q (w 0x47422285b70032 0x22e0458083005a 0x4b4076c9e90735 0x22c334818318b2) (w 0xfe445c40838106 0x2d9412683250dea 0xb40c18c1d090e 0x22e0418185000e)))) (q (q (q (w 0xc9437a85cb1171 0x60c2438b65049a 0x20c0168c4d030a 0x358a08ec04d000e) (w 0x1fe43f186b70d4a 0x12a405d897106b6 0x13408e84ad147e 0x19b40458083104a)) (q (w 0x20c0c286690a6a 0x30c4224844d082e 0x20fa045c4450b6e 0x2ed4163411d954a) (w 0x58e3a089191026 0x1fe40b1811d0fdd 0x12c41ad838112e2 0x2d94192801901d2))) (q (q (w 0x14d404181830166 0xd4185411d805a 0x1f820b1c1230242 0x3fa0c8c3e30fb6) (w 0x27cc1a0807f057e 0x1fe33480070436 0x2ec03f81910ff1 0x172408e87fd02c6)) (q (w 0x2d941268325009a 0x14d433680b30402 0x20c01680190306 0x1c224844d082e) (w 0x19a422285b71862 0x1e04183d10116 0x30c42db84671425 0x1c00c84450012))))))) (q (q (q (q (q (q (w 0x33cc0d58342800f 0x137c00c818301ba 0x2ec4c089d680ff 0x1844b088d50e16) (w 0x19bc41887e30f3a 0x20c00388250316 0x1ff407487028117 0x1fc3378c5b0116)) (q (w 0x1c0c5818709be 0x34ea003c083005a 0x37462f408b867e 0xe6c552822a81ff) (w 0x105c00c835b0702 0xc9427187e3104a 0x22441f9887f02da 0x337448e80ad0306))) (q (q (w 0xe6a08ec083000e 0xc94052811d14ae 0x224443f83f302da 0x2b407f84e309ca) (w 0x1c66e891d0306 0x2c431b411d8106 0x20d41928b650cbe 0x1e1452b850f0736)) (q (w 0x20a466e8183169e 0x138c25a802d1056 0x20c4041891d09ca 0x2fec08e88250d66) (w 0x247444883f110fe 0x254a0b1c083000e 0x2a9441787f9044a 0x22440b1835b055a)))) (q (q (q (w 0xb4414891d082e 0x47400487e3104a 0x58e00c8083000e 0x1b5c36081e705ad) (w 0x8c461782ad0562 0xa643ed81670232 0x2ec07487fd0736 0x1f8c016846f095a)) (q (w 0x247420b835b0106 0xb441288291022 0x1c08e8009007e 0x2ab40b180190106) (w 0x276208cc02d02c6 0x2ec23184cd133a 0x13e427d855f1066 0x1424333866b0906))) (q (q (w 0x47648386a71052 0x115425680e90735 0x25f20b1c91d09f2 0x20d40458035050a) (w 0x2d9419281630a1e 0x20ac414891d0306 0x640048053005a 0x58e0418bfb19ba)) (q (w 0x20ac0b1811d12c1 0x253c04187e3005a 0x11cc1ab8825130a 0x337448e80b309b2) (w 0xd541ab844f0106 0x1e20b80070232 0x22dc0b281c900dd 0xd6c2e6817d0ffa))))) (q (q (q (q (w 0x12b425480bb01d2 0xea422a8463009a 0x143c50d803f0e8a 0x19944c288350012) (w 0x1c441488110032 0xb4415891d17f6 0x1c9435385790fc6 0x466041882d12c2)) (q (w 0x14f450d83a917c9 0x4764158829106a 0x2d940b680791735 0x173c102811d0a72) (w 0xe6c2ff8167064a 0x20cc04785990ffa 0x25843ac87250232 0x60c41588311886))) (q (q (w 0xff420b802d0032 0x2cc21e84431022 0x12944168cdd1186 0x24745fd84371122) (w 0x20ba03cc083000e 0x25d41028a9b17ca 0x2044416883516ce 0x2d94126804f064a)) (q (w 0x5443348b830166 0x137c03f84a50012 0x10e40c581871062 0x1e4220843f0866) (w 0x640c18417000e 0x3f2003c083005a 0x2e0c03cc9f906da 0x61c26f807f8ae2)))) (q (q (q (w 0x4660c1818b17f6 0x15c403c8b8307a1 0x1e604180070306 0x25843928b3f18d1) (w 0x1c28487e3023b 0x546041802d1052 0x18942e786ed0cbd 0x20c42cc88990bfe)) (q (w 0x143c2ac88350cce 0x4743ac876f0ab6 0x20ac0f287fd1886 0x204400380190fc6) (w 0x20b4419802d1052 0x1e60a8808300f2 0x20cc00c80d71055 0x231a08ec07909be))) (q (q (w 0x1ff4444882f1a36 0x1fe461786c9023a 0x15c41688110306 0x46427184d906b2) (w 0x1e426f8cdd000e 0xcf4338411d8106 0xa0413c892d0376 0x2140448395006a)) (q (w 0xb40c184ff023a 0x138c26c835900ae 0x137c66e80070232 0x1fa03cc08300f2) (w 0x24740c2850d0b6e 0x20c0c1811900f2 0x25d44164079800e 0x20a203fc6270c82)))))) (q (q (q (q (q (w 0x34cc6988509191a 0x1fc25a81070ae2 0x60c3138c430ede 0x20d4412802d0cde) (w 0x247400386690f6e 0x41e041883300f2 0x142408cc5cf10f1 0x1fc25a85710422)) (q (w 0x41c2bc8c430ede 0x247433488351066 0x1c041802d0306 0x347c042407f80f2) (w 0x275c6848408820f 0x1cbc030854a823b 0x1fe2030cc33023a 0x2a1c53883a911fe))) (q (q (w 0x20c43f1800900c2 0x2e6c0838829104a 0xe6438587251292 0x2ab44b0888f06b6) (w 0x34fc24483530a7e 0x15c433786690a12 0xb400c818309be 0x1fc03c80070106)) (q (w 0x1f2c41540618af2 0xd5c1c08aac820f 0x15e400c8a5d06a6 0x1e441a81070b9e) (w 0x18401688291066 0xc542a0882a823b 0x20bc2ba85f50c3e 0x189c44787650e9e)))) (q (q (q (w 0xa0c11441519066 0x165c33886150502 0x1c08e84b50c82 0x173c3138bfb0af2) (w 0x20d4419810702a2 0x20944168c430ede 0x2044016882900f2 0x1b1208ec08300c2)) (q (w 0x70c30f862b0c52 0xd7c55b87fd0532 0x174c2ea8a4706b6 0x5463c587750aea) (w 0x2b541c080a50955 0x29741e383530012 0x16ea0b1c0190b86 0x5462ba83b102a2))) (q (q (w 0x58c2e7889b1055 0x15e42cc8151105e 0x310c3ac88331052 0x20b444787650e9e) (w 0x1fc0308811104a 0x546418802d00f2 0x344c19e827d0111 0x16ec10785cf0ff2)) (q (w 0x20bc2ba83b10bea 0x209441488110306 0x58e66e8bfb00ae 0x2456a80a513d5) (w 0x14e40b185e90efa 0x199c0a884e31122 0x20b4447874f023a 0x642bc806119ba))))) (q (q (q (q (w 0x1e40038083005a 0x276c044406180fe 0x1c1403cc05316ca 0x12c40f1810d04d6) (w 0x13fc0268381156e 0x346401a80370112 0x19ac48e84e5005a 0x6400480530cca)) (q (w 0x1843368bfb19ba 0x1fe0418183000e 0x1fc64984ff0ea5 0x139401680190012) (w 0x20c003866d123a 0x139407f80610cca 0x20c030866d123a 0x1904621876e80c3))) (q (q (w 0xa0425a86150b2e 0x20cc41a86270ce2 0x190412d8d5480ff 0xca43b787e3180a) (w 0x1e04621826d0476 0x1fe4044892f10f2 0x1394419862700fe 0xfa435a80ff096a)) (q (w 0x204441a805707ea 0x60c5c1853906b2 0x261408080070106 0x1c1a044c50900c2) (w 0x17bc659411d89c6 0x1ff44a08107106a 0x60c2e7824b07c6 0x100c5d54151864a)))) (q (q (q (w 0x258455c870b0e4a 0x1fe44a081fe82c7 0x5441fd83a902c6 0x20cc259882506b6) (w 0x2d4c19288111052 0x137c27280a50146 0x22402b80ff02da 0xb40c1811d06b2)) (q (w 0x261406e80070106 0xe2044c0ad00c2 0x60c0448bfb09be 0xf4406e80830032) (w 0x311c1e840398106 0x1c04181830ae2 0xe5c576408980c2 0x3a455b8303057a))) (q (q (w 0x173c1c885fe81bb 0x13ec1d58a1709a6 0x814392875908b6 0x258462187450f0a) (w 0x18ec06e87fd02ce 0x40433888310a02 0x142441288291022 0x33742488adf0a72)) (q (w 0x2244158083005a 0x37603084a50072 0x1a9c22a8ca302f9 0x93c4b0874500d6) (w 0x47641587e31066 0x142408e866b01b9 0x224412802d1052 0x3760418061094a)))))))) (q (q (q (q (q (q (q (w 0x1e208ec27d0ff1 0x48c5b282bf0116 0x2c3c256846f0166 0x1c016818301d2) (w 0x2240048bfb19ba 0x37400c80830072 0x3a63768b6480f3 0x11bc256810d0109)) (q (w 0x14c00381830166 0x337400c80390012 0xb4041808917f6 0x60c03c87fd01d2) (w 0x20c01c8811005a 0xa043fc407981ba 0x60c4e4816c81bb 0x196a074cbfb19ba))) (q (q (w 0x20ac5528423083e 0xec44a4845b0fc6 0x1fe40b1888f0e8a 0x444259807f06b6) (w 0xd641fa850917f6 0x2d0c35a882509b2 0x138c29c88350c4e 0x137c272883319ba)) (q (w 0x60c074846f010a 0x20a426c8061000e 0xe40048053005a 0x137c5fd8cdd0032) (w 0x41a030c08300f2 0x13c1fd407f8b9e 0x5a45fd8cdd00a6 0xd4045883500fe)))) (q (q (q (w 0x20cc0298061010a 0x2fec414800906b2 0x136427184e519ba 0x60c01c807909be) (w 0x1c041802d0032 0x136c02b803a805b 0x6140c580890b6e 0x20c003802d123a)) (q (w 0x246a003c0190306 0xb666e80070032 0x3fa01cc137000d 0xb400c800909be) (w 0x61409980068077 0xee00c80090076 0x1c08081370309 0xe401d40578076))) (q (q (w 0x270c08c86f48073 0x20c43138af7105e 0x20d4336866f1066 0x1424016803b0cd2) (w 0x21e42e78a1680c3 0x524414851709f6 0x22e40ac8af680f3 0x1c9403c8227105e)) (q (w 0x2094419862712c2 0x19bc534866d1062 0x20d401c87cd00c2 0x137c01d80070cd2) (w 0xb601680570f6e 0x1c0168137030d 0x1c0a0802d8076 0x1c4ae802c8073))))) (q (q (q (q (w 0x237a003c0390032 0xdf45ef4019833e 0x14040c68b02805b 0x1c2c003882b104a) (w 0x1284259403992c2 0x8dc32e403b8962 0x17fc30081b30ab6 0x18c456e8b6d0de6)) (q (w 0x1e4432885fe80af 0xbb43208057085a 0x25243ac876f05de 0x12fc4478c43110a) (w 0x18606c815280af 0x1e661d8ae10e89 0x19ec361869b042d 0x10c19586b90cfa))) (q (q (w 0x3240b383e3064e 0xa64608809b019e 0x20e22a868880ff 0x1cb44d28d650fed) (w 0x177c1a840859886 0xbe44a686db065a 0x2241588b808113 0x18b425b89168113)) (q (w 0x1bac1b4408b88b2 0x338c16b40e992a2 0x22c2086cc2f0dae 0x1fe2007c00f0022) (w 0xedc3fc41118432 0x54647e87f88233 0x201a0a9c41d1051 0x58e3ff88030f1e)))) (q (q (q (w 0x1fe20b2cacd1055 0x143c63d41698862 0x6f416a418b88ba 0x2d7c1c38014831b) (w 0x25841668c710e2e 0x1f943c787e8802b 0xb320c8c7e70fda 0x25cc41c41ab8a12)) (q (w 0x1e2c06389351152 0x1c8414440c782c6 0x1c2455d841f1776 0x31c406888c5126a) (w 0x30bc3c58663059a 0x1f120b1c3610fa6 0x19c46a41e3928e 0xbbc0e586bb0cee))) (q (q (w 0x1b5c14c86cd05ae 0xc1468b41f7985e 0x7fe49a82c283f3 0x1632100ca63195d) (w 0x8462cb8647113e 0x2c1210bc0d31295 0x2ffc21183611576 0x20544a388228433)) (q (w 0x26343c4421b902e 0x89e00a8c3b1596 0x219a114c27b04cd 0x1a3211bc83d1606) (w 0x2bd41da854f00d6 0x297c21182191576 0x31c211dcbff06c2 0x1a74401424b885a)))))) (q (q (q (q (q (w 0x18642b8424d9012 0x1c5c0c18b5f096a 0x271c1a3424f92c2 0x1c9440287fb044e) (w 0x258435386e912c2 0x11743cf425b904e 0x15602a8bd084cf 0x1db202bc59900ad)) (q (w 0x21cc434886f0846 0x16fa134c84310ae 0x29f4421427b99fe 0xbc402a427d97fe) (w 0xffc27d405583b2 0x2ec02a428192ae 0x1b3c40742839876 0x30ec1408a050a1e))) (q (q (w 0x20ac4b086a702f2 0x225c44789670cce 0xb642f042879052 0x199c41a8107048e) (w 0x11743ad84fd0756 0x209c41488111066 0x17ec2be8287000e 0x41e44789670dbe)) (q (w 0xa1e08381250ff1 0x1cfc2bb82470875 0x1d6c1d980d10cfe 0x20cc22e845f0d6e) (w 0x15f41438007104e 0x1c5c353888f12ce 0x20a408387f912c2 0x2f5c20841078cde)))) (q (q (q (w 0x209c08183a9044e 0x2ec032805f1176 0x223c4d2834712ce 0x41c41242878afa) (w 0xf842648754856f 0x251c3e58cf1071a 0x45441342b998fe 0x1fe41438810822b)) (q (w 0x19bc15b81070506 0x204452589a4850f 0xadc337825a856f 0x41c2be8287104a) (w 0x12d40de8210850f 0x8462528bd9163a 0x3552143c2871051 0x1a2c32286410a46))) (q (q (w 0x1c9c3b7877f052a 0x12fc2a98735060e 0x117404c882b0a1e 0x19bc3138007104e) (w 0x20444198667106a 0x5bc5a884431052 0xa1c0838825058a 0xade59f81028133)) (q (w 0x20a440888330c7e 0x2d4408388250886 0x209c04c87fd02de 0x1fe204cc287000e) (w 0x19ea083c1250506 0x133445342878d72 0x121c5b24085810a 0x6a425680ff08de))))) (q (q (q (q (w 0x22ec113882681ff 0x6a63fc80bb00ca 0x22ec4ff83cd1771 0x269414181a8857b) (w 0x6a61fe857d068e 0x12d425f84a5104d 0x12941bb81fa8507 0x1044165882683f7)) (q (w 0xafe4b087250e22 0xe2400884b901d1 0x1adc53588a902fa 0x13f41ed8c2f118a) (w 0x107422e89610e4a 0x27a45c180fe81d3 0x20ac33484df15be 0x21419287b7104e))) (q (q (w 0x1ff41cd84ed01a6 0x41c5ce88c50176 0x5bc4128c2f134a 0x96a042c8111052) (w 0x1edc1fe857d0142 0x20ac0d487fd02ee 0x3fe04288111052 0xd1c15f805f145d)) (q (w 0x209a0bbc8110456 0x1ff44d280d30e22 0x20a404280ff02ee 0x142c23540859022) (w 0x1c41384230ec6 0x109c23d846a81ff 0x1ab439e819b0aee 0x1adc06880010cfa)))) (q (q (q (w 0x3fc22e83b300da 0x1c9461788c508be 0x1c2c38b8007104e 0x26740fb400192c2) (w 0x411587fd01a6 0x1c5c392845f0ade 0x30bc4b08153118a 0x15f441283330b6a)) (q (w 0x1c413845d1022 0x2141e881571052 0x232c5af400182de 0x209c419882b097e) (w 0x97c4174157800e 0x298c17d81bd0486 0xa3c2b982e505d2 0x19a441a89b7048e))) (q (q (w 0x40c3db83a902ae 0x5c406286c90eca 0x223c38b87250176 0x8ac4b080e9185e) (w 0x209c22e88110afa 0x44148085000e 0x641980991062 0x209c41584bf1151)) (q (w 0x16441a4099800e 0x1ff406980990cd2 0x21400388270002 0x641488111066) (w 0x7644dd804d12e1 0x106428d8562809b 0x26610087f8810b 0x12a2074c1251049))))))) (q (q (q (q (q (q (w 0x2b9c27183730106 0x20d431380410f9a 0x20443fe82990cce 0x17944d880088107) (w 0x1b843e682050272 0x199c41a86270082 0x20c5cb850708ca 0x1ff414c88330002)) (q (w 0xee441340839022 0x1ff40b2808302af 0x20ac0b780e90456 0x164c56284ac8107) (w 0x5940ab889115aa 0xf3c074822b0ffa 0x40b78083078a 0x2adc1ad8aa48107))) (q (q (w 0x2b4456241778456 0x1f3409c8ad5095a 0x1edc0bb87fd00fe 0x1a9c48488270d16) (w 0x29d461784b5099e 0x458189610f16 0x140441988110b6a 0x209404188311056)) (q (w 0x12fc0d58cd080ff 0x20cc15e88270126 0x403f80491056 0x224c51b85508107) (w 0x28441384bf01a6 0x5bc04187fd02ca 0x1fc1e4882b1066 0x249459b407f8002)))) (q (q (q (w 0x19bc0db40838eba 0x22d40288b3919a2 0x20c03481dd169a 0x27a44cd40a18792) (w 0x1424294852711f6 0x220b2c55509ea 0x28344b781351a42 0x187c22a87cd0ae6)) (q (w 0x20d431389b71472 0x1d9c34581650cd2 0x33943c58c2f0efe 0xa64419800100fe) (w 0x1ff40ab88110ffa 0x55e07487f90456 0x24c0bbc3b90ff9 0x7ec0418b97104e))) (q (q (w 0x1fc0ab83c90092 0x1a9c35b407f8002 0xdbc330415792c2 0x66e015810a82fb) (w 0x22d4034846d00a2 0x5f61e4817d15ce 0x4e409a829b0011 0x184c34781208357)) (q (w 0x4d409480090056 0x15c42248c310166 0x486294813909ce 0x196c05d84590935) (w 0x1e44170877f0e2e 0x7540dd8ce512c2 0x4a631384bf0f0a 0x33943c8877f0cb5))))) (q (q (q (q (w 0x34c14c808b0c4e 0x112c04681290ffa 0xe1401b88351062 0x142457385330f0a) (w 0x5bc5fd891d0306 0x1c413882b097e 0xea43104129904a 0x15cc0918ab1133e)) (q (w 0x25841ac8a4f0166 0x6ec225808c836f 0x2ec0db803705c2 0x1904175859702ae) (w 0x20d43b78627125e 0x754602866719ca 0x2fec48e81830456 0x2094413882b097e))) (q (q (w 0x5bc1e881290692 0x42da88111066 0x7da01bc07f000e 0x1a241b1846102ae) (w 0xa6406984bf0df2 0x1ff433388350c4e 0x1c413857d006e 0x204441988251056)) (q (w 0x66c004403780fe 0xea42368b970a0e 0x30140ab84050176 0x5bc5fd891d0306) (w 0x1c41289610e16 0xd8c23081f68337 0x1ff406986f917f2 0x258438b819b0456)))) (q (q (q (w 0x4a409c80370a02 0x42da857d104a 0x20ac25f83d11022 0x5bc4198007104e) (w 0x60c000817d00fe 0x2fec48e83d1000e 0x1eda01bc16f00fe 0x8ac0ab80c50356)) (q (w 0x5bc00083d1104a 0x31603f8007104e 0x15c430f89df08a1 0x20d409084e70c4e) (w 0x85c3348ac3037a 0x3143fe80d30532 0x60c3c589090ece 0x19bc41388331022))) (q (q (w 0x2b5c0b783d10a52 0xdc000807f000e 0xf245a38068818b 0x5bc1e88529018a) (w 0xde000807f006e 0x1fe53e827d10e5 0x3161f28b0b1575 0x182a083c1071049)) (q (w 0x21451286f70992 0x16340f480128243 0x48435e8cc50c86 0xa643138b2f1ade) (w 0x242408387fd0876 0x1cb43b7877f0f16 0x20cc41788251886 0x4e2be80371022)))))) (q (q (q (q (q (w 0x26c50080670d71 0x1324062809b92a2 0x4c4188b0317fe 0x15ec51281070ffa) (w 0x209441588331022 0x1a9c62187590e5a 0x4e01b89610e16 0x7458b82e10375)) (q (w 0x6f42ca811701ca 0x3014471825f04da 0x20442bd822b1446 0x7661786c9105e) (w 0x11841b1855d03ed 0x1c5c0698bf90df2 0x316003882712c2 0xa240e6833702bd))) (q (q (w 0xeb41da835d06c6 0x97c552827104de 0x20c428088e31666 0x1ff4115801d180a) (w 0x33745fd84bf018a 0x60c0038827123a 0x30bc38586c90026 0x20bc415882512c2)) (q (w 0x15f40b788111066 0x3bc0044013806e 0x35ba00ecb4b0092 0x83c29783a914b6) (w 0xdbc24c8cd908aa 0x105c166841306b6 0x31cc25f87170e9e 0x244138961111e)))) (q (q (q (w 0x15ec1158b4b003a 0x31641788110092 0x31c444884171abd 0x129410884b513c6) (w 0x105c4da841281df 0x3bc4138a75097e 0x4c01b857b0002 0x1ff441588331022)) (q (w 0x286456a89e281df 0x1ff441980490422 0x4c06280ee820f 0x20ac01b88330002) (w 0x3be09a8008818b 0x33745fd84431332 0x4c024816f018a 0x1940bc40c58002))) (q (q (w 0x127424c80d10512 0x10b4214841306b6 0x20ac25f8a75082e 0x8ac4b087171066) (w 0x1240b78093005e 0x30bc462857b03ea 0x6f42ca402f9062 0xbc3fe89b5042e)) (q (w 0x209c61784bf0dae 0x20cc41580c503ea 0x42bd80131022 0x33c0ba4013806e) (w 0x33c064867e805f 0x19bc00940c59876 0x55e33480128253 0x97c0de8a6318e9))))) (q (q (q (q (w 0x1b246028811105e 0x19bc1008c2f0ff2 0x4c01b816f0af6 0x22e409a89e882bf) (w 0x55c09481f50126 0xdc2bd80010092 0x1cc13b415782be 0x1b2c290860307b6)) (q (w 0x331435887290836 0x12d44dc407385de 0x1b3449785e70176 0xcb423b845500e6) (w 0x2aac51c89b70652 0x20d445c855d0ba2 0x427a82990cd2 0x20cc40880130aaa))) (q (q (w 0x1d643fe8825105e 0x25843858c430efe 0x1a2c3c587671212 0x20c40ab8037185e) (w 0x34c08640138252 0x29440048107104e 0x15ec14c8d6f0ff2 0x204400080130092)) (q (w 0x55c3fe8037105e 0x4e2f5884e8003 0x77a039ca4901ad 0x356c05381bd05d6) (w 0x29e52489eb13ca 0x40c06583db0775 0x2d52083c00d083a 0x178a094c7590992)))) (q (q (q (w 0x2c0c5ff8a250992 0x320441341578846 0x15e43078073189e 0xea4308806e82bf) (w 0x9444cb8415007e 0x2a2c3fc403f87fa 0x310c3bf82b882eb 0x66e072822c82fb)) (q (w 0x6ae10585d90b79 0x32f20dbca430ff1 0x174c2ff41cd8e66 0xa1c17b41df87b2) (w 0x46c02382311876 0x1e2c3ba81ed0b76 0x30405e41e98562 0x11c1188c3b0366))) (q (q (w 0x7b42dd811b03d2 0x11e158878b0eea 0x31c42ff83e51679 0x104c20b8a7512ae) (w 0x176c2c1835b002e 0x20b441988310b32 0x1e2c3ba8c430eb2 0x1aa205ec8251056)) (q (w 0xf2410288290c36 0x20442e185c50752 0x5e2060c9610e4a 0x104c1ad897b04aa) (w 0x173c61e85ff082e 0x55c41280bd0182 0x20c42cc85791056 0x1d64396882d1066))))))))) (q (q (q (q (q (q (q (q (w 0x1dd44b086a71886 0x16d4000843b0f16 0x1ff205ec8350cd2 0x28943fb87f900e6) (w 0x5bc4128c05164a 0x63a0f4cc430e5a 0x19cc242806f099a 0x1844634820f0426)) (q (w 0x1c94621872d113a 0x7a41fe8a8112c2 0x1d3c41781df1022 0xd6c6218759111e) (w 0x166436e8583002e 0x5e3c58775105a 0x1cc264809b0ff9 0x2c945818a250ff2))) (q (q (w 0x20440b78825180a 0x26e540889c80e7 0x12404d820f12c5 0x204400b882900e6) (w 0x223c3a781df0e5a 0x176c1ad8c430eb2 0x20c42cc8583037a 0x30ec3c58775105a)) (q (w 0x1a9c36e882f02f2 0x10ec05e8c0312c2 0x5e0008833106a 0x343c41281890c15) (w 0x25c14c87fd02be 0x2044558861f08aa 0x1d9c621872d0c4e 0x1ce00680bb0f16)))) (q (q (q (w 0x1ff42c2835b156d 0x1edc0d98cc503ce 0x133c4138cb7197a 0x190425a84bf099a) (w 0x1464196878d0c86 0x21e432c88ed0a36 0x1dfc3b786271022 0x26e3c587751886)) (q (w 0x19c05ec29d0cfd 0x81441286a90242 0x26c2e785c50182 0x30ec0bc800d00e6) (w 0x20442bc817d1052 0x20cc00b8627105a 0x25843538c430e5a 0x307c2fd85b50002))) (q (q (w 0x2dc407487f880cf 0x33143fe80d7149a 0x133441385dd0dee 0x296404d8add0992) (w 0x1dbc49f85990eb2 0x20c415184b51886 0x5c3138001105a 0x41c4dc40739066)) (q (w 0x44c237879d14ce 0x48c09380ad0166 0x20a454287cd11f2 0x1c94621877f1022) (w 0x5e44158c2f0d16 0x30ec05d89610d4e 0x6ec05780088167 0x167c01a802b1862))))) (q (q (q (q (w 0x6b409181270ae2 0x299c3fc879d0f6a 0x5e40b78825180a 0x2a742198c4e806b) (w 0x1edc0598165006a 0x20ac61d80bb020a 0x24fc25a82eb00e6 0x16d403388310546)) (q (w 0x189c327882d0af2 0x1dfc3b78833002e 0x44b086a71886 0x190428c878c806b) (w 0x30ec05d8d0f0ac2 0x1cb4416809b0bae 0x1dfc3138b2f0ede 0x115440882951886))) (q (q (w 0x1b74558882f183e 0x5c3138035091e 0x11a033c0011066 0x20c445c893f0ba2) (w 0xd436e882f00ce 0x310c447876f0e9e 0x189c3278001105a 0x35a00bc833002e)) (q (w 0xd343fc403581ee 0x142420b8b38808f 0x1fe2033ca7d1546 0x12d403c407399a6) (w 0x26e287894700f3 0x2be44889f706b1 0xd1c4b087250501 0x4a44ab40b3904a)))) (q (q (q (w 0x130a074cc431606 0x1e3c22f82db01a2 0x258439287170d4e 0x16a4031850681ef) (w 0x127424f84b508aa 0x12d42d840638a52 0x105c1d485a90a0e 0x18c0b8854f0f2e)) (q (w 0x1c413818306c2 0x14a44b087170e16 0x1c07b882680c7 0x44e16f81e4820f) (w 0x34c0ff41239056 0x209409187fd0253 0x20b4414878b020e 0x20cc41584bf0002))) (q (q (w 0x41e00b8007104e 0x2c3c24584f10405 0xc414282ff03a6 0xac04682e10376) (w 0x153c0f284170a02 0x1c2c05d81710ffa 0x60c4b087d30df2 0x5bc5fd891d105a)) (q (w 0x209c419882b097e 0xf440038b25104a 0xc600b816f0002 0x6f40e3817f0ff1) (w 0x209c4168811042e 0x48c3fe8049000e 0x24241ad8001002e 0x20ac25f878b0df2)))))) (q (q (q (q (q (w 0x41c00388271066 0x5c01881230ffa 0x3dc41440318002 0x20944168833104e) (w 0x2360008017000e 0x20b2083c6dd0bb5 0x4412808d00c6 0xc40b7801707a2)) (q (w 0x1b7454680c080c7 0x20d42088247082e 0x19bc33489751062 0x209c2bc81030752) (w 0x18c018882d1066 0x1c9462187591052 0x400b800712c2 0x123c18a8cda811b))) (q (q (w 0x22e431386dd105e 0x20c441985791632 0x2343378669106a 0x2044003803100c6) (w 0x199400bc001002e 0x205c63f88228063 0xbe035802e80c7 0x2362cf8d010375)) (q (w 0x5ea060c78902c5 0x57e4b0870b092a 0x58e26987ad1875 0x5962b286d31971) (w 0x13945b181e30f7d 0x119449b4171896a 0x31c20bfc4ad0962 0x22ec4134189882e)))) (q (q (q (w 0x13aa0d9c0bb01a6 0x220e9c4a509ae 0x5fa0f1c0491432 0xd6c33c417f9122) (w 0x7b626f878683d3 0x1184159891502cd 0x188c30f81c5037e 0x28c44848767042e)) (q (w 0x6fe06982990f16 0x275a0fbc5171225 0x80612e8bf514de 0x80e20a8b951721) (w 0x25c15a859d1351 0xc6c311861f11c2 0x1a2c3c587670eea 0x21aa105c0bb185e))) (q (q (w 0xb32108c8510136 0x12d40b881c3140a 0x1ae415a820b0cf6 0x15d411882130c3e) (w 0x1dd41f1829902ce 0x30c067878b0ece 0xea455f41719876 0x84e2648b3a8417)) (q (w 0x7240bd801112f5 0x7263c58775019e 0x209a121c4cd0495 0xd9a02bc00700ae) (w 0x34c06780c90df6 0x224407e80ae8497 0x29e2057c35906da 0x255207ec0d514da))))) (q (q (q (q (w 0x29f408a425b935a 0x4564b08907059a 0x97e466858b1795 0x220bec62702f9) (w 0x15aa137c8cd007a 0x12dc2118bff06c2 0x12fc5814271897a 0x9f625f8a9084ef)) (q (w 0xa0667f897712ad 0x12fc0b28b0310e9 0x1fe03f8bb1140a 0x15dc39f8cc5035d) (w 0x187c1968455104e 0x189c1f189b7004e 0x30bc36b82990afa 0x2292013c78b0ece))) (q (q (w 0x1bac1b5416588d2 0x2ec453e41af8aae 0x31fc40142859086 0xa2627081d2850f) (w 0xa562e8851d16f5 0xa6e3e289f110b1 0x1e544f381970f9d 0x14743c941978f5e)) (q (w 0x65e58f81971a86 0x189c2c6857f0c85 0x131c0f5429d8532 0x50c09f8ca883d7) (w 0xace01081808563 0x1fe20e7c1cf0ff1 0x8743fc4225844a 0x88e11187f8843b)))) (q (q (q (w 0x1fe20edc1db0ff1 0x9ac3fc427f84fe 0x88611087f884d7 0x1fe20ecc1d90ff1) (w 0x94444141d183a2 0x8fe11f87f8856b 0x1fe215cc6d50ff1 0x9444c142bf8ec2)) (q (w 0xb661288bdc858f 0x1fe212cc25104b1 0x43c3fc42f1986e 0xbde5cf87f8821f) (w 0x1fe217ccc190ff1 0x302c3fc42ff8de2 0xc1e64d87f8860b 0x1fe2185ca830ff1))) (q (q (w 0x24043fc4315986a 0xc9e1288cb28637 0x1fe2194cd010ff1 0x944520432b99f6) (w 0xcf61288cd4866f 0x183a19fc2511565 0x264c3fc434184a2 0xd1e12889fc8687)) (q (w 0x1fe21a4c2511099 0x1ed43fc434d873e 0x6e128801a86a3 0x1fe21a9c5af0ff1) (w 0x308c3fc43559a42 0xd9e47387f886bf 0x16aa1b4cd230ff1 0x35743fc425184a2))))))) (q (q (q (q (q (q (w 0xdbe4b487f886d7 0x1fe20f8c1f10ff1 0x1c8c3fc43739396 0xe0650787f886eb) (w 0x1fe21c2c9b30ff1 0x304c3fc415d82ba 0xbd617a87f8870f 0x1fe21cac4530ff1)) (q (w 0x26ac3fc4397970a 0x98613087f88733 0x1fe21cdca210ff1 0x32ec3fc437f86fe) (w 0xc3618687f8873f 0x1fe21d3c3f70ff1 0xf043fc401f803e 0x75e0eb87f88757))) (q (q (w 0x1fe21d6c9590ff1 0x29443fc43b58dc6 0x8a611487f8876f 0x1fe21ddc9e10ff1) (w 0x943fc43c187d6 0xf601e87f8804b 0x1fe21e3c56d0ff1 0x1a1c3fc43cf9796)) (q (w 0x98e13187f887a3 0x1fe2014c0290ff1 0x4343fc43838706 0x9e613c87f8821b) (w 0x1fe21e1c3c30ff1 0x166c3fc43d39732 0x99613287f887af 0x1fe21ecca4d0ff1)))) (q (q (q (w 0x29543fc408d811a 0x29e05387f887b7 0x1fe201fc03f0ff1 0x97c3fc405580aa) (w 0x9be13787f884bf 0x1fe2101c2030ff1 0x29243fc43e18b3e 0x13602687f887cb)) (q (w 0x9721f3c007104d 0x1f0a03ac07700ea 0x27400487d301be 0xf9c0c181810176) (w 0xd0429d88b480ef 0x5660ac8a2884bb 0x1b9c103832d0631 0x1b5c345876705da))) (q (q (w 0xa64617878b125e 0xc6626089cc840f 0x3a21f4c553104d 0x1f8a168c2d107ce) (w 0xd6c4bd43eb802e 0x9b460a8413038e 0x173c2ff8601082e 0x1dd43bd85990b8a)) (q (w 0x20c4672878b0eb2 0xfb62bc8811105a 0x20ca1f8c19d0325 0x1a7c69543ed87da) (w 0xbb411c8a5f0da2 0x1c2c38b889b07ce 0x3a425d82d10eb2 0x209467289610b32))))) (q (q (q (q (w 0x20b441588310a02 0xfb432785b51022 0x1eda074c6671066 0x133c3ce88271646) (w 0x20a45848cb5097e 0x20a211cc83502ba 0x271420982d1999e 0x8e40e3858506b6)) (q (w 0x16644578c430e5a 0x20ac41888351002 0xfac0748811105a 0x17fc663829c8473) (w 0x1dbc36b8767197a 0x1e2c12189570ebe 0x16644008c43185e 0x20ac4188501106a))) (q (q (w 0x8e40748811105a 0x20c402b88348473 0x8e4074882d1056 0x4c441440579066) (w 0x15140be87cd0473 0x20ac02b85fb0b6a 0xfac40880e9106a 0xbd403b882480af)) (q (w 0x20b40c182c5007a 0x1aac215819880ef 0x19543c686af1752 0xa5c196832f0ca6) (w 0x1684318863301aa 0x12fc44288a305aa 0x310c3bf872d038e 0xf9c61786d707aa)))) (q (q (q (w 0xb561f18810852f 0x2bec28d86550d25 0x1aac0cc80750f22 0x12fc196832f0d5e) (w 0x310c3b7872d07ce 0xbb416a8c2f0d92 0x1b5c1ea829705de 0x20d403b81c7185e)) (q (w 0xfac00b8811105a 0x20ac02b83e701d2 0xf2430385c280af 0x15c4194075989e) (w 0x9aa03bc66900af 0x69415840e9837a 0x310c3b7829c8333 0x1e2c3b38c2f0dae))) (q (q (w 0x20a214bc8351022 0x27040cc8cab115a 0x20b441a829713c6 0xfac01e80571022) (w 0x209a0ccc077058a 0x2ec24b84b5095e 0x26dc16b82a308aa 0x30bc36b82990c4e)) (q (w 0x1dd44bd835b0ece 0x20b441a81c70f16 0x1de0cc80771022 0x1dc418866f00ad) (w 0x1de33280579066 0x30120ccc6e90fc5 0x71c69582d7152e 0x20ac41888250532)))))) (q (q (q (q (q (w 0x30bc36b8811105a 0x2ef214bc9610e16 0x11542c286890b2e 0x2ec25884ad06b6) (w 0x1dd461786d705ae 0x1dec132429d8f16 0x16340de857900ee 0x1eda132cc2f0dae)) (q (w 0xb24061829d09ca 0xa640cc88271876 0x20b402b8c2f118a 0x994151c2eb0fc6) (w 0x67c3ce42659022 0x20a45428cb50f9a 0x20ac418883505ea 0x9942bc8077123e))) (q (q (w 0x1a2c621877f0e5a 0x20444b08725185e 0x31fc11c85668593 0x20d4412850117fe) (w 0x310c396882b1062 0x99613280770592 0x1b5c41682a30f75 0xa8e1328811185e)) (q (w 0x1edc093802b0011 0x4140cf812d0256 0x1f343ce82eb0176 0x12d465a858d05ae) (w 0x2c2441481c7150a 0xa644168831106a 0x20442bc80770682 0x1b5c621877f0e5a)))) (q (q (q (w 0x25843928c2f0d16 0xbac14e8826820b 0x31fc2c684b504e2 0x209428081c71606) (w 0xa644168831106a 0x30bc36b8c430e5a 0xa8c08289610e16 0x16d4132882b1022)) (q (w 0x20a2082c07700ae 0x20d41f3805980b2 0x29ac5438af284cb 0x1f8c43e80d30752) (w 0x2584385882b1062 0x99458c882506c2 0x20b440883e7000e 0x9c6082857900ee))) (q (q (w 0x60465582b100c1 0x258438b89ef0f6e 0xf441582f5164a 0x1c0c18271058a) (w 0x162030c10507ce 0xa5c40885790682 0xf9c0c18077106a 0x243a030c061020a)) (q (w 0x247c17a88290342 0x18203bc8351022 0x1faa030c0570cda 0x31fc41441058502) (w 0x115a138c8350a02 0x1f8c69580d300d6 0x1c2c1f3882b1062 0x4c43bb429792c2))))) (q (q (q (q (w 0x59a14ec1830562 0xde43a642a3841a 0x20ac0c588288563 0xea42e785688317) (w 0x62a164c5cd0b8a 0x1c4a0c5c7e301a6 0xfc43db82cf0982 0xac57e42d58f9a)) (q (w 0x184335805685db 0x12f40f3808880af 0x85c2f3808b0ab2 0x20ac3f180d30df2) (w 0x1dfc48e810107ce 0xa6461786d71886 0x20d428780b280c3 0x22e41587e31052))) (q (q (w 0x1f62b3807d0f39 0x1f8a059c1a30735 0x4fc00442ef82ba 0xf245a387e3065b) (w 0x268445d432f8092 0xddc6a687e30b4a 0x20a425f80148737 0x15f41eac8331056)) (q (w 0xcbc41383fd00ae 0xdc1cd8057006e 0xdc3f1432f80ae 0x1924676439b80ae) (w 0x2457481db06ce 0x32aa1b3c13f0286 0xfc43db419d833a 0x133c1f6c7cd07c7)))) (q (q (q (w 0x20944148b0308fe 0x20cc41588310a02 0x20441cd836707e7 0x20921b3c057065e) (w 0x20cc415883104ee 0xd9c197882704ef 0xe6c3348024865f 0x1dc21b3c32f00ae)) (q (w 0x3643b843f58176 0xb5c0de82b90012 0x1edc0d288cf07ea 0x209c6178a330dae) (w 0x204406cc8330532 0xcbe1b3832f0736 0x1edc0ac81930f99 0xbd42808a330f22))) (q (q (w 0xf9c0c188331056 0x89439d82b88327 0xa640c9404f809e 0x64e197839b1022) (w 0xe6c197800701b1 0xb3a06cc8110326 0x1b5c0a186cd033a 0x191428787791052)) (q (w 0x209c31384bf112a 0xb143338025106a 0x64c1f889e28327 0x209a0c9c833058a) (w 0x199c012883504fa 0x20cc41581930f9a 0xe6c40880d900ae 0xfc41678ac28327)))))))) (q (q (q (q (q (w 0x1dda0cec3e7058a 0xa640ce84d10166 0xe6c06c81931022 0x64c33780d88327) (w 0x1edc071803881b3 0xc5c14184cf1a06 0x66418882b0032 0x9dc581806707a9)) (q (w 0x20c44158833097e 0x340c1be87388327 0x9740a180390012 0x1e2c3b3813f0a56) (w 0x140209fc8c91062 0x20a434a847f022a 0x133c63841158f9a 0x4fc12e87b70a02))) (q (q (w 0x2ec0de88c90a56 0x1b5c14c8a310b1a 0x20d43c58767185e 0x6408a87cd0a8a) (w 0x15c4158ce50e5a 0xf143bd85c8827f 0x278c071817f0bd2 0x151441a8115027e)) (q (w 0x64c41380190f9a 0x20cc4158ce50e5a 0x3643f1857d058a 0x664088057006e) (w 0x19a441a80270471 0x20cc00c87e30b6a 0x9e02b80371022 0x1f3433483a51069)))) (q (q (q (w 0x644088299004e 0x33415180fc8033 0xf9c00388290586 0x2c3420b8c4e804f) (w 0x12fc3e681590f22 0x81a071c3e71056 0x38a07ec8350c4e 0x20ac25f80270262)) (q (w 0x1c5c14c83e70b6a 0x9e3c5876712c2 0x1cf410681c50cf9 0x124c2bb816705ae) (w 0x26dc103861f08c2 0x9c33488350c4e 0x30bc3c586d70ece 0x16d440888330532))) (q (q (w 0xdc06c87e30afa 0x6600c83e700ae 0x1b9422a84b5154d 0x20d431389b7040e) (w 0x15c2be85b50cce 0x2044672876f0532 0x3f2013c78b0ece 0x9c41384bf0cce)) (q (w 0x6406c857d0b6a 0xdc3f188331022 0x62013c82b00ae 0x199400cc0270cde) (w 0xde0c58834804f 0x15a06cc2711055 0x362071c0190512 0x143c0a940fd804e))))) (q (q (q (w 0x9c13241159056 0x16602c8834827f 0x30ea09fc13f1021 0x50e02b87e30366) (w 0x2cd44cc812b0011 0x28e463f87cd082e 0x30bc34588351052 0x20ac0a188110532)) (q (w 0x20420a1c02700ae 0x50e013814304ca 0x59e0128059104d 0x10409ac1350f99) (w 0x20ac41a82ef0532 0x2d1c00480271022 0x10602480570792 0x7dc16a40e381c6))) (q (q (w 0x38c413803708ba 0x20d441482990a1e 0x9c16288111056 0x1da42b240378082) (w 0x1ad425a841704ba 0x1061e484a5124e 0x6fc3f183491265 0x209c071c3410ae6)) (w 0x20ac40882990082 0xde02b80370286 0x1c0437b83890779 0x83))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(3,1761313),(7,58830784421895),(9,8634085152673193787484),(10,30831187478399294049468448),(11,16644522015),(12,136355213951031),(13,126455045496879),(14,8523413695980551921847),(15,1058448726903808046),(18,76170849999845026569764896),(19,139103993020471),(20,8671005645374336581678),(22,8523377664980147126407),(23,10551893424771143294983),(24,16980066335),(25,1135009371148214327),(26,8486470648441726771297),(27,8670978634771956424736),(28,72543814286609952011067406),(29,118211393142934),(30,1058472368484212782),(31,318540521099832580475467690464295337975814),(32,8276050094275979201581603682377804),(35,1053944579668107310),(36,14698537099),(37,932345738648887327),(38,1053969318881452078),(39,129206508937262),(40,14161666199),(42,127005875159086),(43,129208052826167),(44,1135026958703747127),(48,554644894781951629876747755553),(49,76170370253860637745037344),(51,871580820129416288927610495008),(52,1058466873409659014),(55,23575750664013640577925126),(57,100617126207534),(58,1085496717980950735),(59,4237612590693947571785539602507772537074868270),(60,7932514332894577295391),(61,66498631664601462463430801),(62,9298086840444423774240),(63,58491143595847221928563082456961048608),(65,8523409193480704614602),(66,12987070831176561827872),(68,63140865398117378243453527212329074712),(69,76170591758964638953725984),(70,1058446529826791470),(71,9150666050926625734753),(72,1013423727491358865),(73,963884131992879242),(76,74962256293718160636829742),(77,7932662954980949622815),(79,129208119910446),(80,614089292400860168194367111351),(83,3992146486540372919012540509585475952893026350),(84,725166959570427995),(85,10183021592041931055122),(87,968390482010407065),(89,1085454931639541806),(90,837770147146203271),(91,1135043461647253693),(92,534854175943384603354314457224),(94,1842004686610186246),(95,98413471817775),(96,1010190205475785587921978130463),(98,1842002486312034314),(99,69521278336098899612852249),(107,1035928528602734689),(108,9298240000220116664352),(110,132503030603822),(113,581898014790542394029064511535),(115,116562125734033),(116,11408883751),(118,138550948839580),(119,120407060463750),(123,4464575986632948834335),(125,13893189713),(126,594282251514008134418419867680),(127,56831271424416541985685215802594418706),(129,190221619224650),(130,623994323614131779300587995166),(131,13208949749344904355910),(132,37783396384898398025883670),(133,7859263322892843270280),(134,70729023257778215176224790),(135,837764649587916846),(136,102815948431406),(137,1117019165318111329),(138,1008926171687772247),(139,8523413693231168536710),(140,8892172917275247042606),(141,59380809392170),(142,98967925956654),(144,123323420671536547729367072),(145,1117019166459158711),(146,43433863675935),(148,127247486258674562610159647),(154,14698045468),(159,1058465771682193441),(165,131953543487632),(167,8301967166263362986119),(168,129205167005742),(169,14630486103),(170,132502560841774),(171,61151627521332319459823603763085172768),(172,418867204294189085),(174,120410416078894),(175,34155733464320174276730894),(177,67959215394035584199972730625738399754),(178,986407080079597715),(179,623991603309410924301398687776),(180,9150666051479267237934),(181,1135043458022735964),(184,23021148768185907040623302525923595623961188368415),(185,1117021358502240355),(186,8634058125027579314222),(187,100061396860959),(188,157232310509582),(189,17594266599438),(190,37783396479484438313132064),(194,86871888822305),(195,86871888756769),(196,114905475383328),(198,1396207697464320022),(199,12987016787981636984849),(200,69521278372140895468978206),(201,871584749913219444982980206624),(202,123157584412705),(203,58491143595842385560922584426161643552),(204,1288116360685477920),(205,837770146273615918),(212,571990866812955974236476014623),(213,13356005718149585920045),(215,3724370105957280796572412520803682689225408584),(218,127008760971335),(219,70730646787499857239875630),(224,3793263735438554786575352534868118),(225,13208413748962376736809),(228,36574175471404191230189575),(230,1010270297844469834767580012637),(231,100616656707630),(232,127004935774254),(233,1121523315238363336),(234,8892371075658583056529),(235,824250549150687278),(236,127005875298350),(237,127004801294382),(239,111234531356220838533414989),(240,117661637206151),(241,8523382168583599734918),(242,1117019163707097185),(244,103371201253783323810660439),(245,66526292402201),(246,8302012232489628852247),(247,8634112167667311427626),(248,1058470171138678830),(249,9298212975316300472413),(250,9150666051479267893455),(252,75263602079690012673384598),(253,1058472921126330575),(254,846783329437295936797848035379),(255,1896135304252424214),(256,61151262878699353175269125449089949710),(257,8486434630092149047342),(260,111230030490288337657135151),(261,111607611711530),(264,623991301078208245865556213791),(265,487304456113845770582258270127587676749896),(267,11437373171306787553311),(268,3925396716716898515508176392370346170102579231),(269,5111781306087596138159009786445856),(270,129204227498030),(271,8892389092256384262289),(272,102815813951534),(273,129205167022126),(275,252569087823042508302728814602),(276,132503701921838),(277,15503646766),(278,837770146072289326),(282,60149737269758787654810196241998233606),(283,72544035606949261717733408),(285,32156849903344832578180894799140561689500274917407),(286,13356357008817132494890),(287,12684992558),(288,7895918098815776399390),(289,544997683828957216),(291,563016480452206679),(293,23576710133417695275835402),(294,70730204047574910324097055),(295,8301971631925409398817),(296,8486470661088258187311),(298,3288653839),(300,8486326530504804843567),(301,623996741244139812566067847198),(303,8633913983998362730542),(304,453139555655469755976649883694),(305,779216205164716078),(307,4612231004015917752349),(308,5030631863655118179298559530901591),(309,11409866798),(311,71032878224376474190790702),(313,508963937799495697),(314,136901614207129),(315,9150666047629633970208),(316,8264938577274283081761),(317,5111761499046524597998770563842078),(319,132503030800430),(320,5111761499046967536030421218492446),(321,1040445321497026649),(322,7140032177226632345205983198953504),(323,65893172346843405402685472),(325,486447589735653418),(328,11585118260682304167978),(330,114852565058373787259985949),(331,594278924532515999272281759777),(333,846827157241300861125963472951),(334,123160000454689),(335,118211393020039),(336,842273747780182166),(339,1080987069696835665),(342,481935193277063238),(343,932345737978658951),(344,968387733029593223),(345,109412145684615),(346,111226488611836796655501359),(347,1558359834171760727),(348,129203757473838),(350,1058472920455176375),(351,11409891374),(352,7969808679346279465096),(355,8670987639222432776239),(356,581900129045392941349270601788),(357,190229135450199),(358,53332488683552),(359,100065759387671),(360,981899626121273376),(361,9334894775044209459368),(364,69520097640877802478682159),(365,12618036867212570648598),(367,13893034119),(368,55315034689386229911437448),(374,616555801459361739932842467463),(375,120410415153182),(376,132503232192558),(377,1117019166458962054),(378,1058459722624262190),(379,71032730812578761746235438),(380,824256598612434990),(383,129205166981166),(386,968374537145081902),(387,828762947421552686),(388,819742003801809030),(389,132505043820590),(390,842273746303639598),(391,945830146903646297),(392,109412398870107956376723535),(394,96767157788718),(396,76171477202620248863727641),(397,15637749806),(398,3394610784961431035946),(399,172627285393450),(403,72543223797119520225722415),(404,100616656527406),(405,102815948218414),(406,120407194681478),(409,128657491935438),(411,69520097645399546329890863),(414,69521020050158875686649903),(415,8486470650642897723439),(416,8670987648569691291695),(417,76171182131349388753199150),(418,1139513522277163178),(419,8486344547652093501487),(421,1288059732145463310),(422,132506922868782),(423,1288055334098952209),(424,1058470171943985198),(425,1121523315976249390),(426,1040455773166034990),(431,127005405274158),(436,7932924208294592069678),(437,581900130816564151433211117614),(439,1062978719843835950),(440,968389382498607239),(441,129205167063086),(442,127005002620974),(447,1035930730847363118),(448,963884131992821806),(449,460569009612011408488095957038),(450,8670902060382340440110),(451,8671010147324763619374),(457,2147737614),(458,8670866033784344625198),(459,1040455770146414638),(460,70730646931628243549503534),(463,1135036313881763886),(464,9150593986729276547159),(465,120409073729670),(467,1085494518957006894),(469,1058472918575538222),(470,842267148361449518),(471,16912425077),(473,1558295504352829451),(474,571994192503022838055887429655),(475,1040455772629164078),(476,47832447057951),(477,8671010148971548065838),(480,5111763977948954719381431925219374),(481,108208159072944796153200686),(483,118210050646062),(487,128655344058414),(488,1121525514999652398),(489,132502292406318),(490,74961665939292830409801760),(491,97316510761006),(492,614090803521196144193589485614),(493,1121498574078943278),(494,9150666050929377599622),(496,129204227285038),(497,10671595544),(498,968376186748067886),(499,704545),(500,190229873655899),(501,16644522142),(502,10670538776),(503,9298276037814302228636),(504,10671595673),(505,614090803299848737101462331424),(515,13355924648407215857675),(517,127008760848519),(526,6174761047),(528,4612194978516896579613),(538,131951059410991),(547,74962256293718160435232903),(559,856757880895007686586643243027),(565,826971452515142071626267508750),(568,1121499123834781831),(570,9298240006267967348906),(573,53882311598165),(574,43432857034769),(576,8892371099301170503857),(578,1747449987975569480),(582,1053929181136314398),(583,128658296438834),(593,8302021239699354017990),(594,127008090284239),(595,1121523315238363340),(605,62129386946608),(610,1121499123901980838),(613,846820507706706249576388157522),(616,123155772473377),(627,123709622419609),(628,75263491412736369298186390),(631,75263048690874751508447377),(633,614085967264501865862002835606),(635,1558296054712647754),(637,190221686366282),(638,190221619183690),(639,13960339595),(640,131955220553809),(649,1121514518809354390),(650,563013732679770189),(655,7018421895296153359916519964016671),(658,1013430327044595917),(661,139103053766856),(662,1035927981262946350),(664,8892389116448727556303),(673,7140032177226189398194071995605024),(675,128655343083563),(676,1135026963334766652),(678,2535553767730561038655995003420678),(681,190221686366295),(683,117269752542751101043810383),(686,58827831959599),(689,1585320401323032608),(691,138548934877277),(695,12618117929806504124441),(707,132506587684998),(708,9297870661063897899023),(721,37783396483989687744757812),(722,118211392823431),(723,931039717331005828323848421448),(726,1121523315976626377),(732,940939013525403961419945697309),(735,76170591488721168286089246),(736,58830449360938),(739,104580717400720310513917982),(749,13208949747138566045766),(755,11437373169657520209951),(760,118211594076249),(762,13355924651156800397354),(774,106390084357094681826557981),(776,409868250168680467),(779,13356478657140603314218),(794,112443752373287389384835154),(796,9150566931049000927325),(798,1035945567341592590),(806,1121530463204606041),(817,424),(825,213856219643910),(826,1035945575932575878),(828,103371201177208931308200006),(830,222652312666118),(831,224851335921670),(832,224853617901608),(833,37783396411922746716946464),(834,972895731106496535),(837,3547451),(842,119857237205085),(843,8523377664983972364434),(845,11437526291494759424041),(846,481935193746825247),(851,3514655),(859,1288072927291629590),(860,1751930493697449994),(862,3350823),(863,3186987),(866,3099395317540793450536),(867,463901001410535438),(868,3547439),(875,3547447),(876,9298240003512141021240),(878,15705358435),(879,3416379),(884,1288077325875019807),(887,1040449174217416750),(890,15839551627),(891,224306009833544),(892,396364600662482975),(894,12618253046592022700111),(895,139098825392161),(900,3481935),(901,3514703),(902,13651072556336153288754),(903,563016481458970684),(906,12987016787981905428497),(907,3514711),(908,103371201321290584211791894),(909,12987016787981637378080),(910,13356005721448725102666),(911,3394610782210772688918),(912,1288072926284996619),(914,3514715),(917,1824024375511933004),(920,1053962173465280683),(921,13577312604388663763017),(923,614085967374930066595136536608),(929,1008893736698773562),(930,6174761042),(931,436899197607403553),(935,3416427),(936,3481963),(939,103372308143979641864503318),(943,3481969),(946,3416435),(947,3449203),(952,123705729687702),(953,104580717454789898750582814),(954,3449191),(955,123155772538913),(957,11476099127),(960,68727597662268),(961,8043748781876269105287),(963,83566574952471),(964,1837521980254511180),(965,420),(967,463920795304517711),(972,1040432681274490926),(973,119303521927200),(975,4612231004015582208029),(981,118757322833991),(984,911200040096166688525549699102),(985,12322888955435275247623),(997,563016481123344475),(1001,463919145969901590),(1006,7933045809333962793113),(1084,68727597793372),(1087,14832836817),(1091,9150621011627119288416),(1092,129206509478033),(1093,981902927475130503),(1094,1058466323519627465),(1095,416),(1101,13577312604388730871887),(1102,126451018448938),(1108,50033685356566),(1109,9298240005716868702286),(1111,3481959),(1112,58830784872486),(1115,128658296061990),(1116,1135043461647253564),(1117,127008023109782),(1118,100615985537169),(1119,15100518517),(1120,108203325476540737525571663),(1122,3547423),(1123,91277847448039477437923375),(1127,87971601784967),(1128,842273747646120104),(1129,65893947393870761792094364),(1130,30238650318862),(1131,623989487689330235919275655198),(1132,911198831170329092483483123760),(1133,104580126879701933228777551),(1134,76171477229708371712278588),(1136,7505377983709173423876106913333298),(1138,563008783400951837),(1140,123708951281809),(1141,123705729663121),(1143,109962371203209),(1145,9298212941231439978587),(1146,129207314800841),(1147,8486488680436113793171),(1149,121504357154906),(1154,8634112177562647789606),(1155,3514721),(1157,4612194984015663063088),(1160,3383643),(1165,12550643846),(1166,123155906756641),(1167,9298240006267967594703),(1168,10671595654),(1169,15235342503),(1172,3481903),(1173,100617461899411),(1176,120407194747014),(1177,14698143878),(1178,3449175),(1180,623994323983093688972834766890),(1181,1053968771675086944),(1182,8855477611153751400601),(1185,13208413754460539248678),(1186,9150593984536427307062),(1188,3416445),(1190,4427475311459307946008),(1192,213310893555784),(1195,53332488618016),(1197,986407080079843475),(1199,12550660230),(1200,428),(1201,1053944578527281198),(1202,8634112141279569002526),(1203,3416411),(1206,123709756661965),(1212,927828387811295254),(1215,1053968768856653883),(1218,118211795427475),(1219,134702658117778),(1220,10604437536),(1223,1135030266030686301),(1224,13208922725544895512623),(1227,1053962173465280650),(1235,481935743771099215),(1238,1135043456143368222),(1246,13577920662914648899632),(1249,15772434571),(1255,4612122917624860639263),(1256,132505044328583),(1257,9298212975317508284491),(1258,563003285842837578),(1265,136351656902713),(1266,69521278376644494559953030),(1268,138550948626493),(1270,13577366650333239574576),(1277,136351858401432),(1281,1843324),(1283,1058470171474722986),(1284,126458200187019),(1285,72543592885088743304986653),(1294,1558314196654546973),(1298,12987052816778052313120),(1299,13893214406),(1301,100616656593031),(1302,563012083009773610),(1305,544983387359035417),(1306,118761685926023),(1307,113813010128967),(1310,13651644583316341571634),(1314,26297235985448724523532298),(1321,981902930159788167),(1328,856682013347301726032108863494),(1330,986406529787338887),(1331,1288072926284996625),(1332,8302025743848468324497),(1333,47834259308566),(1337,15827770336038032629782),(1338,1117015858729320480),(1339,8043618171438351753274),(1341,1053968768856514614),(1342,12987052816778924843040),(1343,12986944724889504055321),(1344,13893156939),(1346,114860719424487787185266717),(1348,9298240006267967471818),(1351,225331384385924658206408327174),(1353,12322906976431257542670),(1354,100616052662407),(1359,14020088512499241410589),(1362,360331405596942367),(1364,1288079523354763278),(1366,981903480452710598),(1367,203424886317172),(1370,968386083359547545),(1372,409871001766641678),(1374,123624987840968476690931730),(1375,58830784905258),(1376,1085496717980950733),(1380,1630361895557636173),(1381,53332421484576),(1383,544997684231733304),(1387,1058469622188785869),(1388,101167351906451),(1389,103366957998188231465033759),(1393,139100906021032),(1394,74962256293718162582790279),(1398,837770147146154130),(1400,1040433780786192519),(1403,563013732679901276),(1404,136903762043084),(1405,12987070831177098764368),(1407,9335110971468507898056),(1408,846779546498138282),(1409,508960090113040416),(1411,17531343052985563827470346),(1412,1135026959375073312),(1416,7261716727097430492021553135042639),(1418,1288059732078338073),(1421,76170222544830296958304288),(1422,1044962122311327951),(1423,76169927396920719559032864),(1424,118208238706823),(1426,126458200178759),(1427,968391028141801606),(1430,1842002487586930694),(1431,14020088509751536082989),(1432,127008023118031),(1434,129206576603275),(1439,13960339531),(1440,55616380669045303061651592),(1442,4169428079254035374094),(1443,127007486197895),(1445,1040455772629557383),(1448,132501755527201),(1449,127008023109779),(1456,1121523313090437255),(1460,100616052662425),(1464,972895730905047175),(1470,118211392749703),(1471,1116992771535577142),(1477,1693422187489067096),(1494,103366643761299),(1496,9298140911124588765262),(1503,986402131471908998),(1507,968375087236792467),(1510,824246153520488583),(1517,203423811911730),(1519,981902929555538066),(1520,981902930159517831),(1521,7464550728467797728579036809797680),(1525,13892198475),(1529,12322906976431257542726),(1533,123155906691105),(1535,12987016787981905813536),(1537,2072672),(1538,113260301246479),(1539,17531121683048928624328710),(1542,70730646931632093517660294),(1543,1053968769124950074),(1546,11812552750),(1549,8855491084563197567006),(1556,100616522227758),(1559,432),(1561,104581381609640746623664220),(1565,2147737622),(1566,13577348635934797389872),(1569,413),(1572,13355929156955920621615),(1573,9298140884736309698590),(1576,123708951314577),(1582,108203325476540737525309487),(1583,118761685434515),(1585,8855364996965891448886),(1587,157232310509590),(1589,87421443252359),(1592,53332220182560),(1593,544988887064903712),(1596,968375087236694151),(1599,563003285842821152),(1603,103916131229846),(1604,13356577678601401155626),(1611,842273747645841542),(1612,1058472370632253579),(1615,8265123242997524987979),(1618,1135036313881682090),(1622,106390785351392678063595552),(1628,8855419053355559501905),(1630,1837537373954220104),(1631,109412398870107956041179215),(1636,837770698042949779),(1637,129207784521867),(1646,123155906789409),(1650,3383355),(1653,7140032177226632345236223594078240),(1654,11812519982),(1665,113259361722383),(1667,13208765039629923311714),(1669,8043744286519219970071),(1671,945838393240854617),(1683,12765628837499559862301),(1684,76171182131336742020923531),(1687,13208350699117684908079),(1708,856730677555863171586124382286),(1714,12986944727088460570656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521448 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30bc46287210189 0x50c09887e28287 0x11e4385851b0082 0x2c0c4b089570f9a) (w 0x20c441285010842 0x13d42da882b106a 0xdc07e8037004e 0x337201bc0190cd6)) (q (w 0x38c17a8b4701de 0xdc1f381831022 0x10602b83c90092 0x72c04486bd1979) (w 0x179c1b1835d03ce 0x1f8c0308101042e 0x20ac1f3829d123a 0x310c3bf8299106a))) (q (q (w 0x2352044cc2f0dae 0x4c43f18c0501a6 0x3b401b83e70082 0x310c3968afb0112) (w 0x20ac41a88250a02 0x18ec2be82c51022 0xdc1f380270032 0x64335804100ae)) (q (w 0x9c09f8036804f 0x12a200cc0190cda 0xde4532805115f2 0x13940b2402796fa) (w 0xbbc061810c806f 0xa6400480370f6e 0xfac00c80271022 0x19941f540378092)))) (q (q (q (w 0x231437482ee8083 0xde01b8827185e 0x17440a181cd17fd 0x20c441287e3105e) (w 0x1cb4416882b106a 0xdc0208c430eb2 0x2fac38e40378032 0x1994411806300a3)) (q (w 0x303c40e881f1032 0xfac00c888f0e9e 0x5c451e4057806e 0x20b44158831105e) (w 0x643c58767058a 0x10402b80370532 0x10404540578fc6 0xde01b80571022))) (q (q (w 0x85c2f381e71299 0xa641f38c2f0dae 0x189c0d5862f0fc6 0x15d430f888f0e9e) (w 0x15e14c878b0ece 0x40402b80411069 0x20bc4168811123a 0xe6201bc019006e)) (q (w 0xb140ae80578ef6 0xc3c41940638032 0x188c22a89330cca 0x20ac28086dd18e2) (w 0x2192044c78b0ece 0x21b4437883f02ae 0x310c3ac872d10ba 0xa6403180888117))))) (q (q (q (q (w 0x22600c80371022 0x18c044866507e5 0xca031c811006e 0x204401b80338262) (w 0xb1402b408980c6 0x36404488110032 0x28f202bc0630112 0xa64003878b0ece)) (q (w 0xdc02b8811053a 0x15e33480378032 0x15c41a88bf12fd 0x204401b8019058a) (w 0x20a4188882e806f 0x20b441a8831104a 0x231c2fe8c4880af 0x20c441786dd1322))) (q (q (w 0x1b2440882c5105a 0x1d3c3c58775185e 0xde01b8019111e 0xbbc0fa83d5104d) (w 0x24ca031c57d07fa 0x9dc1f9882715ca 0x433487e300c6 0x6440880370af6)) (q (w 0x19a414e40638cca 0x1f340ac841d1052 0x1f8c51987b707e2 0x204414c80011066) (w 0xdc031866507ce 0x3141c88cbc80c7 0x226c38d8bff0e42 0x1cb441581d3104a)))) (q (q (q (w 0x30bc4628c430eb2 0x209c2d6866d1062 0x1f8c2e880170dd2 0x15ec41a8831105e) (w 0x30bc4628063006e 0x29fc3db40898032 0xbbc3e6850107e2 0x20ac0b38827052a)) (q (w 0x20d44188025105e 0x1cb4031803702de 0x22400c8c430efe 0xf8c4f440c59022) (w 0x6441988b91466 0x94413866d00c6 0xa640448063006e 0x182044c0c51022))) (q (q (w 0x85c31d81bd036a 0xf9c2bd87e3002e 0x20d400c8c2f0dae 0x2244088063006e) (w 0xdc00087e280c3 0x162000c0610cda 0x41f388110066 0x20ba000c0630112)) (q (w 0x440880338aba 0x10bc10440018032 0x129a01bc8310f3a 0xf3a02cc377144e) (w 0x640c080bb031a 0x4b412f40618306 0x199c00040638342 0x2ce05984d08113)))))) (q (q (q (q (q (w 0x31641983af091d 0x6404488110532 0x231402e817881c7 0x19ac071405d985e) (w 0x19bc00040e38002 0x133c2dc83ec81db 0x3f641a8b091052 0x29f4080c1310acd)) (q (w 0x1dfc396882b01fa 0x1c94617868b1886 0x209c337883312c2 0x38c40887e3004a) (w 0x224000882f002e 0xe3c2d340258032 0x20941418c710c82 0x2cbc340874b0242))) (q (q (w 0x17ec14c86270d36 0x1cb4071857d0002 0x1b5c621877f0ede 0x30bc345820f0522) (w 0x22604488351022 0x20cc04480ed1055 0x960128019105e 0x1844f183f10165)) (q (w 0x5c3f18001058a 0x461786d70cde 0x204400c8033004a 0xf72000c0010cd6) (w 0xfac3fe8385045a 0x43fe40198002 0x43c0a58382804b 0x4ac0048c2900e6)))) (q (q (q (w 0x1faa019c181033e 0x43ef87f3036e 0xf2c0ba4061802e 0x6f41ad8963082a) (w 0x217444389430b02 0x217c42d88611276 0x1dd40128047011e 0x9aa00cc0190f16)) (q (w 0x14614807304c2 0x4b401940738006 0x941c280548067 0x1ff202ac01907d6) (w 0x402a857b0132 0x273c41340198032 0x15641a88290136 0x19942bc891f0fc6))) (q (q (w 0x6c2044c82b0032 0xc1c18182fd011a 0x19940c080330686 0x640448025070a) (w 0x22633280188067 0x2664b087250205 0xefc20881891055 0x244ad84b515f2)) (q (w 0x9400c82df0092 0x15602a882a8167 0x1c72059c0890166 0x20c441788350dba) (w 0xea4447874f01c7 0x9404482df0cea 0x2263f180b30066 0xec0de835b116d))))) (q (q (q (q (w 0x38a059c0f5079e 0x1d3c05986750752 0x2240198665111e 0x66012801905be) (w 0x64019c22b0049 0x24495808c8033 0x22616f8bfb123a 0x224076c3850301)) (q (w 0x1ff400381831932 0x6ea044c0010032 0x2efc60a892b04f2 0x26455f8829040a) (w 0x247441686750752 0x3f61f382df000e 0x1c0c18a0904bd 0x2fec19480fc821b))) (q (q (w 0x1ff4044882f021a 0xe1a044c0010032 0x2fec48e808d05f6 0x1340c180ed05be) (w 0x224026c0010ffa 0x22633680198032 0x19a403b408d87d6 0x1dfc2bc808d0032)) (q (w 0x2584621868b0e4a 0x19a400c4077985e 0x234031808907de 0x6601980770032) (w 0xfaa019c2050591 0x182031c0190cd6 0x26442740618cde 0x209c33a83a903ca)))) (q (q (q (w 0x199c00c4077808e 0x1d603a80188113 0x16c06e8443010d 0xba447789fb0362) (w 0x2405189850256 0xdb41ac80ed060e 0x13c52983850076 0x21e10d881880b7)) (q (w 0x218c42782670fa9 0xcc18e408d90c2 0x35c43b885708ba 0x4ac4f4898f011a) (w 0x21c413804f0012 0x2242bc806300ea 0x18c1c28073004a 0x1f742794033804a))) (q (q (w 0xc1c1b680a506ae 0x294c01d800900b6 0x15e403a80190066 0x940318385009e) (w 0x1da019c0190cde 0x11c33789330166 0x18c01280190066 0x9411580190cd6)) (q (w 0xb7c06b87ea8067 0x60c07687f30cde 0xec08680608077 0x401987fd0032) (w 0x19bc026403b802e 0x19ac01980190076 0x28c16c40198032 0x19d2019c0f504b2))))))) (q (q (q (q (q (q (w 0x20a401988270596 0xce00c85790682 0xc0028a530125 0x15e41a080330077) (w 0x6401289610e4a 0x124196404787d6 0x103c20b82b4809b 0x176c1d4835b18a2)) (q (w 0x20cc36e820f157e 0x2044418882f105a 0x1dd46218759008e 0x23c41580190f16) (w 0x6f405a404f804a 0x20cc01d89430262 0x11c418882f105a 0x13c012878b0eea))) (q (q (w 0x2fc12c403b87d6 0xea027c0f5008f 0x9201dc0250b0e 0xec0028003055e) (w 0xfac57889328077 0x186012805b8076 0x31c441384171661 0x15f41fe8829002a)) (q (w 0x20cc030803b0506 0x24843e640639056 0x20a441a845d0f3e 0x1ce01d83eb15e2) (w 0x7ec05088271022 0x9401d80630cd2 0x16c334807280eb 0xec2bd81f5104e)))) (q (q (q (w 0x9403a80631022 0xee41980630cde 0x16e45e8b690eed 0x2482031c183032a) (w 0x29dc3c04075952a 0xf9c03989e91046 0x19a40c1807500c2 0xec3fe83eb00c6)) (q (w 0x18e420e40738002 0x1d4039885710ee 0x18433483e70306 0xec00087fd00c6) (w 0x199402a403b87d6 0x15e41a0803b0fc6 0x199401d40618032 0x1a447a852a80e7))) (q (q (w 0x20ac0d4882880ef 0x21e01288110fc6 0x142441580fb12ad 0x9416f83c900d2) (w 0x22404380608113 0xea030c03b0cda 0x12407740898cda 0x2360128cdd05be)) (q (w 0xf9c03981151069 0x18404680999052 0x962030c03b0cda 0xc7c61d828f0176) (w 0x1f8c2a3888f0dbe 0xb7c00c80611022 0xa5409a408d804a 0x1243328093106a))))) (q (q (q (q (w 0x942bd8087003a 0x20bc4188811011a 0x18444789491056 0x7601d866d0076) (w 0x2406d84e901cd 0x2fec0c182df0092 0x72043c91d0606 0x8f4418408d8132)) (q (w 0x1cc41a808d010e 0x12c01d888f0e9e 0x184417820f004a 0x19b400e88110032) (w 0xec33587e30076 0x7416f8032803b 0xce01289610e4a 0x243db80490e31))) (q (q (w 0x209c05d80eb01c2 0x20bc415804f008e 0x258438b82df003a 0x204401980250032) (w 0xdc45e87cc8067 0x20c44178835052a 0x6600e80191022 0x2402682d11669)) (q (w 0x20ac16f801d106a 0xde01d80250cca 0x12940f184b51611 0xb7c026801c808f) (w 0x20a4287841c809b 0x20d40238827009a 0x3ac01d866505be 0x74012882b006e)))) (q (q (q (w 0x1dfc00c40338066 0x1cc4158c430eb2 0xec3358033004a 0x19b403140198112) (w 0x64019c0010ffa 0x2200cc03b003a 0x12d4413895b07ca 0x31c438587170432)) (q (w 0x33944b084f50e5a 0x15e4416805506a2 0x1f8c412882b0a02 0x64408809f1062) (w 0x7601280410b6a 0x57c05d84b50f55 0x1f8c4bc8b03154a 0xde00c8c05104a))) (q (q (w 0x74418882b0a02 0x58c65e401d8032 0x174463f87330476 0x11e43908031106a) (w 0x1c2c38b874f1592 0x1d6444789570d4e 0x33944b08c710e5a 0x20c4115882d0dba)) (q (w 0x64280882f104a 0xdc3f180170c76 0x94418882b0a02 0x5e00c801d1022) (w 0x140453a83d9104d 0x43fe822b0032 0x199408080d8803b 0x7400c80170063)))))) (q (q (q (q (q (w 0x7600c850112ae 0x279201bc287101d 0x3d457681d91266 0x20aa01dc01907ca) (w 0x68c3db401d803a 0x2c0c68184cf0302 0x7441280391066 0x9400b80f50032)) (q (w 0x22f433285668083 0x209401c8bff1a06 0x241c012801701ea 0x6400e804112c2) (w 0x9dc0188956803b 0x209c00b80190a02 0x5e4158831003a 0x7600c88f70075))) (q (q (w 0x22bc30282550b09 0x16642138b450eb2 0x1e745928ce50cc6 0x2044412882d1066) (w 0x74018c8270032 0x24c201cc02507d6 0xee47580f101d6 0xfac01280170072)) (q (w 0x20b405388328073 0xfac01280f50032 0x10601c8663115e 0xc441486fd11d5) (w 0x1c5c00c8825105a 0x104023c82712c2 0x20c41f580170072 0x5a01cc0170cda)))) (q (q (q (w 0x1361f580418cda 0x166401d82730f39 0x20c4412882d1066 0xe4012804d0032) (w 0x13e00b866d002e 0x1f344088a851405 0x1b7c4a4879d117a 0x258444782730e4a)) (q (w 0x20b441988290b32 0x15600c8831104a 0x2f7c4f2802315d9 0x18600c80f504a2) (w 0x9401c8055002d 0xe6020804f009a 0x280a026c0250456 0xec3e68829153e))) (q (q (w 0x13e4198811117a 0x1563ce8d030401 0x9400b804f086a 0x1c2c412803907d6) (w 0x198c494875f12c2 0x64026888f1292 0xf7200bc0411062 0x43fe8183152a)) (q (w 0x11a01cc01707d6 0x43fe80070076 0xe601c83eb002e 0x5c01c80070061) (w 0xe60c1805a8063 0x20ac41486950839 0x1ff401c83ea8077 0x13a01cc001002e))))) (q (q (q (q (w 0xfac01c888f1292 0x209201cc0010ffa 0x24a4384801900aa 0x8ac21a86630ebe) (w 0xe400087fd0062 0xd841e140319062 0xe633283e7105a 0x13a4277821d140d)) (q (w 0x36c056892b0376 0x20940c180390012 0x198c457830319ba 0x66c1ed85790032) (w 0x247400087fd0062 0x19343e94039802e 0x33242cb80bb130e 0x6f42c082e705c6))) (q (q (w 0xe441788b10aea 0x20941b0891d0606 0xf9c4168663115e 0x5c3fe80310032) (w 0x30a417340398002 0x4e4414404181ca 0xb6400480bb05b6 0x209466e80010ffa)) (q (w 0x20b44b087170032 0xb8419b404787ce 0x60c072802b1456 0x2d02026c0010ffa) (w 0x11c66480db0036 0x24741818cdd009a 0xc400b80010ffa 0xe6018866d0072)))) (q (q (q (w 0x5c018866d17f5 0x2415c857a808f 0x1e64020811701b6 0xe4003801903b2) (w 0x1ff448e8303008e 0x1060188001002e 0x7e40b6887f064d 0xaa40dc8c870162)) (q (w 0x1ff4181818305ca 0x14c0188001002e 0x209435b87e2809b 0x2402680bb0032) (w 0x2d844b086a719ba 0xe400087fd123a 0x5c0208031008e 0x10606d8ad88073))) (q (q (w 0x1ff448e83030072 0x19b40188001002e 0x5c01880330062 0xc60eb83d2802f) (w 0x5a019c667002d 0x19ac00b40398cde 0x30a4499404787d6 0x11c00b80dd19da)) (q (w 0x1340f288dc809b 0x30a4019892113d2 0x11c06e8ced004a 0x150c415404d802e) (w 0x13e00c8c430e5a 0x9400e8131104e 0x209c1f281e4803b 0xfc44f4804f11ba)))))))) (q (q (q (q (q (q (q (w 0x20aa029c025003a 0x15600c872d19d6 0xcc029801d1886 0x31ca00ec047009a) (w 0x20fc3d3804d884a 0x159c166405390de 0x2f3416385051a1e 0x199c06b800301e2)) (q (w 0x16e4198579002e 0x12d455a833d0959 0x4c40278b1f104e 0x20ac02d8ac101c2) (w 0x642bc80170cce 0x13e023801d004a 0x16c0278131032d 0x199c4b089071056))) (q (q (w 0x740128019002e 0x101c05e404f808e 0x1b74062882f0242 0x644088825106a) (w 0xcc00586630ea2 0x241c415883301ae 0xce012804f12c2 0x35c53e8bcd131d)) (q (w 0x5c33388271066 0x944b0890700c2 0x1541f88542809f 0x18441380170cce) (w 0x25844838c43004a 0xcc415804f0032 0x5aa00cc047003a 0x248400ec82b0ace)))) (q (q (q (w 0x94023866715e2 0x7200cc0170032 0x6200ec0170cce 0x1ff200cc0170cde) (w 0x60c023800100ea 0x263c0a940018032 0x400e40198cce 0xb6c3e040018072)) (q (w 0x200ec7b90f7a 0xc4c000c0170cd6 0x960148000802f 0x9b44188c3d1065) (w 0xdbc2e78223182a 0x1d6441680010af2 0x15e41e840299886 0x31c2014c0010052))) (q (q (w 0x103420b8a750426 0x16641d4835b03be 0x1b7444e85db0486 0x20cc418882b105a) (w 0x22bc6218759105e 0xce1fe86630ea2 0xca01cc13b0001 0xd2a023c2050052)) (q (w 0x227441285db0802 0x20cc3fe87e30dba 0x198c4578c2f118a 0xa4023864f0116) (w 0xe466e404f840a 0x250a027c04f00ab 0x20bc418882d01d2 0x13c33188af1066))))) (q (q (q (q (w 0x28b443b404f8052 0x13c338405b90d2 0x20f421087d6809f 0x1ae43b54061945a) (w 0x141c22a8c3b0c6a 0x142423c85c10752 0x2c0c5ff87210aea 0x1cb4407884510d6)) (q (w 0x1d9c61788c51886 0x13a030c0610f16 0x28b43fa40638cca 0x20b4516883480e7) (w 0x18c03ac831105e 0x2031c2050052 0x88c0004087866a 0x2360a480008113))) (q (q (w 0x2049c1470001 0x5040004099828a 0x2861908000813f 0x2051c1370001) (w 0x4f400040a7825e 0x2ce0998000815b 0x205ac3230001 0x5c10a40bd8676)) (q (w 0x3660888000817f 0x2070c2210001 0xce400040e5854a 0x3a64af800081cf) (w 0x301a075cbad0001 0x5c3a140ed802e 0x3d617b800081df 0x207dc2ff0001)))) (q (q (q (w 0x234c00040fd91a2 0x43600b8b068203 0x2087cae30001 0x87c00041118656) (w 0x45e48d8000822b 0x2095c33f0001 0x2c04000412d868e 0x4c61b58000825f)) (q (w 0x2099c36f0001 0x544000413586e6 0x4e62628000826f 0x209dc2a10001) (w 0xe54000413d868a 0x5061bf8000827f 0x20a1c3a30001 0x7040004145873e))) (q (q (w 0x5261868000828f 0x208cc1190001 0xeac000401f803e 0x54e1d6800082a3) (w 0x20abc2290001 0xf1c00041598776 0x57e377800082bb 0x20b1cc970001)) (q (w 0xb4c000416588e2 0x5e00b82348003 0x6ea030c03900c1 0x14043014167857e) (w 0x310c3ac85d5045e 0x25c53d862282d7 0x3b204ac0c9012a 0x5ae021809782d6)))))) (q (q (q (q (q (w 0x1ff2013c0270a59 0x9c0b6c8270dd2 0x13c0318c2f118a 0x108441f40278fc6) (w 0x182031c8710fb2 0x18ec415806302d6 0x5e400680390cca 0x30ec04a8c2f118a)) (q (w 0x1faa030c78b0ece 0xe4418806104f6 0xa40278665004e 0x18343e4402780aa) (w 0xca027c80d101e 0x26241744061840a 0x18e0478c290142 0x6f442480a106d1))) (q (q (w 0x216c07089051182 0x221c33188af10ba 0x18403188611076 0xa601388310052) (w 0x18602482df0285 0x9aa000c0e70001 0x20ac04780639852 0x4e2014c0270052)) (q (w 0x54a073c301039e 0xa406c81650126 0xa9c58d416b804e 0xc1417c800104c6) (w 0x39c00481651852 0xe405a808d0126 0x9c014816b00c2 0x23403181628003)))) (q (q (q (w 0x6013800102d6 0x1e8c0b28c2904c5 0x234049847d0012 0x18400087eb1076) (w 0x154013802902d6 0x21a456d88428003 0x132c4a284bf0fe6 0x37403e4027904e)) (q (w 0x203c5bf861c8053 0x1a1461d406194f6 0x105c63885bf096a 0xde41ac841308ca) (w 0x664027407d94ca 0x1cb4462807d104e 0x44e88c43185e 0x4333882b009f))) (q (q (w 0x596333800080fb 0x17040bc83ff12ad 0x20bc3f188250ace 0x59461788c50dba) (w 0x24c004807d040a 0x20ac044803901c2 0x199c14780c480fb 0x5be0b9886882d7)) (q (w 0x30520b8c0291055 0x42bc81330c12 0x6643fe417380fa 0x13c0044175918a) (w 0x23401c82f1010e 0x403e8c150126 0x21c0dd404f9056 0x55c415804f0052))))) (q (q (q (q (w 0x1f460a827f0072 0x5ac05a40298002 0x5cc03e80010052 0x37433383c08053) (w 0xa602a8028809f 0xa6014866b0001 0x2203ec175185d 0xc54174416b85be)) (q (w 0x305405081531852 0x2d20b9c0290126 0x5940b8417f864a 0x5ac01c8cdd02e6) (w 0xa4000808d0126 0xa601189968003 0x185c045416599da 0x1e0c676416b8c9e))) (q (q (w 0x185c4174005800a 0x201c516880e82e3 0x198c3a8805682e7 0x114064806e8313) (w 0x1c5455484fb1876 0x1f8c41686950392 0x30bc46287fd1052 0x25843928c430e5a)) (q (w 0x1a545ff40c9817a 0x1cb405e80c90317 0xda05ec8311886 0x22449c403798c6) (w 0x341c4cb40c9840a 0x198c45782110aea 0x7a20c6c141104e 0x96c0c68997097e)))) (q (q (q (w 0x6364b087170282 0xd6c33c87470741 0x1c5c0a08001132e 0x11c1f3808912c2) (w 0x104c284807a808f 0xaec46c802309f6 0x9b413580090296 0x4c405a80eb025e)) (q (w 0x2f43ac8725026a 0x20cc0a08c4312c2 0x17341d485c50b9e 0x22011c579028a) (w 0x2f4075826b0052 0x20c2014c8330282 0x8c014882f031a 0x8e02388330002))) (q (q (w 0x20a43f180d31151 0xf9c25f87fd07ce 0x8e00080231066 0x814044816b0311) (w 0x8c00086630ea2 0x11e4e180f48053 0x2ec4f2888b04d5 0x231428f8c3b104e)) (q (w 0x1ee4b08725185e 0x2f605e80eb0fc6 0x33c3908095002d 0x210c0b788571876) (w 0x22c05e87f3101a 0x1d4461788c50c9e 0xa43c587670cc6 0x40118579008e))))))) (q (q (q (q (q (q (w 0x42bc80470312 0x2c4442a40298046 0x117402380bd9072 0x258438b80270af2) (w 0x1c1f38663115e 0x20ac00080230052 0x9e25a82c08047 0x30ec39281031a15)) (q (w 0x63a014c82712c2 0x1bc33f8acb0f12 0x342c06580d11016 0x319c3748179008a) (w 0x30bc46288270052 0x8a014cc430e5a 0xea410140458cca 0x15d4516871d040a))) (q (q (w 0x2154428885310b2 0x15e40a286630ea2 0x105c59f85ba80df 0x235c3f78c1b091a) (w 0x198c3a887ed0fea 0x144a065c579028a 0x30c00487c5014a 0x26c05d880f16fa)) (q (w 0x32c037802918ce 0x8c0008c2f118a 0xa60a083fd008a 0xbc037c611002d) (w 0x21144e985750e42 0x51442c886b10e2 0x1d4461788c50af2 0x1afc05f40cb8cc6)))) (q (q (q (w 0x1464399822f12a2 0x1c8451685d11216 0x2144429808517fe 0x30bc462883910aa) (w 0x21662187590e5a 0x209a05fc8ab03dd 0x32c042809b0a3e 0x258401b88c50e4a)) (q (w 0x15e41408145185e 0xa600080450052 0x222401282ed02cd 0x209201bc3e10112) (w 0x33745fd8037052e 0x44168829123a 0xa43fe81830046 0x47401386f88047))) (q (q (w 0x594015835b0042 0x20940a08c0d132e 0x20a448e8bfb052e 0x1ff43f18023105a) (w 0xa40c1800707ce 0x13ea010c82b0002 0x195c3bf89110752 0x20a441a86270a1e)) (q (w 0x15e42e285cd0b9e 0x8404488330cce 0x20ac010866b0002 0x9e2bc80468047) (w 0x1b12014c6670041 0x133426485d90bae 0x2c2408d81c30526 0x20bc36e80c5106a))))) (q (q (q (q (w 0xde33188af105a 0x1f2c02e85d90219 0x1e7401b81c30526 0x20bc36e80c5106a) (w 0x20a433188af105a 0x1f8c4198157009e 0x401180290042 0x20ac010866b0ffa)) (q (w 0x840ab804f17f6 0x1c8459640378046 0x20940628121005e 0x231441a88330ffa) (w 0x1f8c621872d185e 0x20ac01180370052 0x274c2ba806e8047 0x198c3a8886b10e2))) (q (q (w 0xa661788c50e42 0x86010866b0045 0x1f8c4b080d314e5 0x1ff44168829104a) (w 0x401b802107ce 0x51409b810e8043 0x7c40b180b50af2 0x15e4044802105be)) (q (w 0x8e0008579008e 0x2382017c1230041 0xd418284b5051e 0x2c4458185750b32) (w 0x22bc41c885710a2 0x20c43c587670cc6 0x184404b4035811e 0x20941d885f50e42)))) (q (q (q (w 0x198c3a88c2f118a 0xde047800b1062 0x2ffc21184bf035d 0xdc41e82370762) (w 0x2584385872d0486 0x1ba01bcc431062 0x210c0b783b10e42 0x1d4461788c5006e)) (q (w 0xd4047800b0cc6 0x193c04587e3006b 0x20fc0f98bfe806f 0xdc1408035008b) (w 0xd64188c430e5a 0x20b441288c11065 0x20c401a83e7105e 0x212a01ac663115e))) (q (q (w 0x134423403780a6 0x269a026c8390f42 0x19cc37b848508b6 0x1c8451286110cfe) (w 0x13441283b11aca 0x1cb461788c5006e 0x9fc07e40379886 0x4640018305000a)) (q (w 0xdc12081908007 0x35c018800b0006 0xd4419803117f6 0xbc01180210002) (w 0x1ac1b28ab88007 0xf9c3088721002e 0x24ec64f883b01ee 0x216c427885d10c2)))))) (q (q (q (q (q (w 0x23143a880030fd6 0x8c0178c2f0cc6 0x19940a240038002 0x2e2bc882f000b) (w 0x5ec1ad800f007d 0xb940de80bb1162 0x6ec07e82fd0272 0x3e07380710222)) (q (w 0x310c3968cad1069 0x3032007c665001e 0x20a2011c2df0702 0x15e40028831001e) (w 0x158a007c82d0016 0x123462587f500a2 0x3c39687510fda 0x199462186630016))) (q (q (w 0x2e2bc80051062 0x2a007c0070045 0x15e4002800f0cd6 0x20ac00080210006) (w 0x30422f8abc8017 0x108c6b2836105b6 0x2194429883f1096 0x1c2c3968c2f118a)) (q (w 0x310c4b087250e2e 0x860428858801f 0xa2011c09b1089 0x108c65f82ad06ca) (w 0x198c3a885750046 0x310c39680450042 0x154a011c2810422 0x19ca017c8371762)))) (q (q (q (w 0x2a4c2ab86110022 0xec4156872117fe 0x1c9401784231606 0x84462872d0e16) (w 0x310c4b08023001e 0x20c43328281185e 0x15e4002800b0002 0x1ecc00b400f8006)) (q (w 0x3a008c3b10aea 0x1f8a007c0030cd6 0x20bc41488250d3a 0x1c84008401787ce) (w 0x198c353870b0ea2 0x327c41d89610c22 0x1fac42d884f10ba 0x140058017001e))) (q (q (w 0x600180010af2 0x2040c040038132 0x4dc209801f051a 0x924304813f004a) (w 0xf40998027182a 0x1072005c5790112 0x64019400f8a22 0x29c1cc8205104e)) (q (w 0x40ae80030016 0x209c33382768023 0x5f4438401782ba 0xfc414d401990de) (w 0xec44d389d5131e 0x20a422e80610032 0x5c142807f0bf6 0x310c3968935104e))))) (q (q (q (q (w 0x574005878b0ece 0x1c3422e81fc802f 0x217400cc83b06c2 0x5c402885b109e) (w 0x443c589350ece 0x574001800b104e 0xacc60640118002 0x5e0ae8141132e)) (q (w 0x209441484bf0f1d 0x863338269105a 0xc643db88cf01d1 0x5740c188270ffa) (w 0x60c00b88270042 0xc0ae800b0022 0x6442740218002 0x24d43b3802110b6))) (q (q (w 0x60c3fe80170f16 0xc0058011105e 0x46000815d104e 0x60400b801f04dd) (w 0xb7c08980ee802f 0x20dc69387d08033 0x1f3a00fc84b108e 0x51a010c839001e)) (q (w 0x9ac67681b104fe 0x108c418811907a6 0x1c9400f87370042 0x30a454a80fb12c2) (w 0x27c056800901e2 0x6600c815d014e 0xc00c814901dd 0x3a200cc0110002)))) (q (q (q (w 0x4400c8183152a 0x6633280118002 0x7400fc4c1018d 0x214c1058410803b) (w 0x255c20e841710a2 0xe64102815d104e 0xc0058019131e 0x72011c001014e)) (q (w 0x1e8200ec0bb01be 0x107421287bd18d6 0x3a400c898f12ae 0xc4138021003e) (w 0x40ae8023014e 0x644c7841c803f 0x7c427815d104e 0x660008003014e))) (q (q (w 0x3341c6847b14c1 0xab44d3872501aa 0x21744b0893b14d6 0x2014013845d0f1e) (w 0x216c41d8361109e 0x3a400e8180803f 0x209c00f89610e2e 0xc0c1801702ba)) (q (w 0x3032001c0010032 0xccc0ae801985be 0x27c0ae8579000a 0x400880030132) (w 0x15e433481448003 0x1633480008007 0x463f680730fdd 0x1f943f48c1b0515))))))))) (q (q (q (q (q (q (q (q (w 0x202a00ec7ef0fea 0x12ba00fc80902e6 0x209c26f83790946 0x30ec05d86e90f0e) (w 0x1fc2010c9610d4e 0x7c01080118022 0x404981530cd2 0x54a011c089040a)) (q (w 0x265c26f837918be 0x1ba405d8787104e 0x1a9c07080011876 0x814044801f12c2) (w 0x81401180050022 0x8e000866f0112 0x1ea43d38a2d0f49 0x42c51a40258b12))) (q (q (w 0x9401581ad0172 0x299c05d878709be 0x258435381791876 0x2fc00886e9104e) (w 0x25843538669003e 0x24c0a9866f003f 0x8c10280010072 0x1d440b840258112)) (q (w 0x22401180250cc6 0x146524023840a 0x202a012c579182a 0x6f440388091286) (w 0x22bc296826b0042 0x16643d840218cc6 0x1d6401087ed0fe2 0x3054136866f1886)))) (q (q (q (w 0x8c01280011066 0x1c3c4054021800a 0xbe4068809101e 0x5840ad8b150155) (w 0x1a441188233005e 0x7c021867301da 0x2dc09782ab0012 0x5e461d8095001a)) (q (w 0x1a64049808d0002 0x1d9c4b086a71886 0x8c01280210f16 0x1f8c01c80050f9a) (w 0x200fc0010cde 0x8c1cc80038006 0x29403d4021803e 0x1a9c28f8827095a))) (q (q (w 0x30ec05d89610e4a 0x209c3c384df004e 0x428f87fd1876 0x258439286a70046) (w 0x1f8c00f8021004e 0x19bc1028074803f 0x400186690043 0x31442818a688047)) (q (w 0xe40c2818709ce 0xe62012c00112da 0x19a400180250042 0x41a010c001003e) (w 0x1c012c833164a 0x198c457866f004f 0xc010801f0002 0x200fc0010cda))))) (q (q (q (q (w 0x26400f40218cda 0xd6c1678756805f 0x209c00b8997034a 0x5744b087170016) (w 0x27c331875100ae 0xbc005866f0cd2 0x4336801f0002 0x40c1d888f28017)) (q (w 0x239441a4017883a 0x20bc41288290f9a 0x24c0468008803f 0xc66148008805f) (w 0xce1828bc70011 0x1a9c0bc800d1875 0x2ec174400d92c2 0x30a416f80271876))) (q (q (w 0x44050809302a6 0x198c4578205000a 0x21ba008c0030016 0x17c436c403580b6) (w 0x54c17582dd014a 0x2c18283690066 0x2a019c0a101c2 0x5c407080030032)) (q (w 0x1d4400880350066 0xc41882050cc6 0x46000866f000a 0x2427f84171379) (w 0x2c16f8c1504da 0x140bf88b88033 0x62019c0110006 0x39462187590022)))) (q (q (q (w 0x259200cc00b0066 0x23944254035935a 0x2f46ac8029002e 0x23405187cd13ca) (w 0x3405d806302c6 0x258439280111876 0x640728663115e 0x14019828f006a)) (q (w 0x64013800b0006 0x19bc0018663115e 0x9aa000c0210002 0x27c05680310046) (w 0x16ca000c0010016 0x104c2c8839d0636 0x20ba001c1db06f6 0x5a40a940059912))) (q (q (w 0x159c25f86828017 0x1cc2006c8351056 0x1ffa008c08906ee 0x23943e44017849a) (w 0x202440787ff1006 0x861d381528033 0x36413866f0019 0x200c40289450029)) (q (w 0x15f433488270772 0x1f8c2bd81f507fa 0xc0a98093002b 0x8e00080890af6) (w 0x1fd4013c5170839 0x1f340bb80298fd2 0x2cc04980230063 0x7d4413800302a6)))))) (q (q (q (q (q (w 0x8e044857b0002 0x15ec00080930015 0x7b461d400b8112 0x282c601801d0192) (w 0x1f3425684b50ffa 0x54c04e80b3014a 0x15ec102800106aa 0xce00580890046)) (q (w 0xcc413851f0ee5 0x258435387250016 0x20d2011c0890046 0x9e3e68829004e) (w 0x54c04980b30dfe 0x2242bd80010006 0xe437f400387ce 0xd600383330067))) (q (q (w 0x1c001800b0665 0x82001c0890046 0xc044857b0126 0x3c402400b8002) (w 0x30ec06983b50f92 0x199c001400f904e 0x259c2a983a08043 0x34c35086a303fe)) (q (w 0x209c4c787fd0dd2 0x2cc010866f0fc6 0x41db801102a6 0x2c00180890af6) (w 0x12b43cd80128023 0x27405980a5131e 0x4337835502a6 0x2c00180890af6)))) (q (q (q (w 0x5a010c0210022 0x8441387e30772 0x2e044800b0022 0x2cc06e835f02a5) (w 0x2c3378cdd17f6 0x59a001c0010006 0x2e001813d010e 0x40413589230829)) (q (w 0x45c00580118262 0xc0008375005e 0x241228d288017 0x5e0008375182a) (w 0x4d411f88e90519 0x20d450e88288043 0x74449180208047 0x2c23a867104d6))) (q (q (w 0xdd401781170022 0xdd2005c0030002 0x8601780010006 0x2ec3b28bdb0965) (w 0x1f8c0b68c3b111e 0x3ec49189610d4e 0x43c01bc0b5051e 0x4dc01080470ae6)) (q (w 0x12ca01ec0030016 0xc2201fc09d014a 0x11bc55684b309be 0x91437a85f906ae) (w 0x248c01f8c15029a 0x2c023867104d6 0xf40108003022e 0xf40bb8826807b))))) (q (q (q (q (w 0x15cc00180370fc6 0xdd40058021008e 0x22005c0030002 0x5a4004403786ea) (w 0x15ec0008093011a 0x28c01b403d8016 0xf400a40438166 0x21e200ac0010016)) (q (w 0x203c40185d10a2e 0xa41dc880b1012 0x209c02180150f9a 0xc000883303ea) (w 0x5601e800b0af6 0x20944158d271051 0x28c3e689610e4a 0x21c41780eb0012))) (q (q (w 0xd5433483970376 0x1a9c2bd851f104e 0x4f400089610e4a 0x5401e80030fc6) (w 0x45c00f40458016 0x428f882706aa 0x1c94353803d0af6 0x114005801512c2)) (q (w 0xd5408b87c6809b 0x1dcc3fa882711ca 0x1343f787e90fca 0x544b08725008a) (w 0x4005857b007a 0x2d4c1a680088017 0x10c00040158002 0x36192800c807b)))) (q (q (q (w 0x199c00a803d0022 0x2c1ba8833005e 0xda00ac0010006 0x9aa01bc093011a) (w 0xd340a6803f1246 0x154a01ec047022e 0x1c9a021c829131e 0x19bc021c04302ea)) (q (w 0x8408b803d104e 0xc0058667002a 0x56000800306ea 0x305201bc0370001) (w 0xc2c0a6403d8006 0x120408b800d01d6 0x20cc01b8667007a 0x4001800b06ea))) (q (q (w 0x2a006c0150af6 0xd54199400b8cce 0x7c05980a30012 0x15ec00680210016) (w 0x3052005c001002a 0x33740c281870122 0xc0008375022e 0x28c0ac400d8016)) (q (w 0x20a200ac0010166 0x15cc123801f805e 0x5440a288351066 0x400a8cdd0cd2) (w 0x7a00ac00b07ce 0x45c3e68835143a 0x2584392803507ce 0x3400a857b02d2))))))) (q (q (q (q (q (q (w 0x2d42006c00b0002 0xc005800d02aa 0x32e2001c0010456 0x3244ab8a0b00f2) (w 0x2e0448205003a 0x21545f983d7054d 0x1d645f1886d1082 0x258462180c90e16)) (q (w 0x209a006c08904da 0x24c0a9835500fa 0x5600080890af6 0x16542cb835b0019) (w 0x76c1db835f0b1e 0x36044857b0cca 0x3e413800f0051 0x263c0078b530015))) (q (q (w 0x340a981170f9a 0x19b40508665002a 0x47a005c0030002 0x9d401580b10816) (w 0x337448e8bfb022e 0x6ec336800b0306 0x22406c857b06a6 0x3e2005c0030002)) (q (w 0x365a98697127a 0x209c332866d0085 0x1994008801716a6 0x45c00580010006) (w 0xc4413400f805e 0xbc007857b001a 0x40018665022e 0x1f1c28b85c6801b)))) (q (q (q (w 0x2f7a007c7f50fd2 0x2ec07d8923007e 0xfa468540119876 0x223c61d801112ce) (w 0x19b44c78145020a 0x26c65c40118cca 0x263c619801312ae 0x209c33689610e4a)) (q (w 0x1a9c392800f0dd2 0x45c008801912c2 0xc332800d005e 0x45c3368cdc801b) (w 0xc0058375001a 0x8ac001866b0002 0x5740af40038002 0x4a2000c0010006))) (q (q (w 0x209c41987fd097e 0x317441740039056 0x2e41688330ffa 0x2ba006c38b0495) (w 0x1edc44482b1164e 0x30c1a789c30f3a 0x1a9c37488271876 0x5e4602800112c2)) (q (w 0x44b086a70af2 0x22c2007c7fd0fc6 0x22bc4178d2f001a 0x19441681c70cc6) (w 0x231461d812502f2 0x3c3f18001185e 0x22ec412400d8ffa 0x30ec37480bb104e))))) (q (q (q (q (w 0x3461788c500da 0x1ff43f183930002 0x1f8c0928000801b 0x143c38f400f904a) (w 0xea4544401188ba 0x5602481428027 0x209c00a82271051 0x15f41c9806500b2)) (q (w 0x20ac00082df07fa 0x2ec00840178cda 0x24095812d104e 0x15e448f89c31052) (w 0x19ac000882b002e 0xb7c33288350cda 0x27b2008c00d001e 0x95c12988b7146e))) (q (q (w 0x20b41d48a2d0726 0x4418801701c6 0x223c3a78c430eb2 0x44335882f106a) (w 0x46332800d001e 0x1dc03480830ce1 0x110415b40178792 0x64c41480198f3a)) (q (w 0x5c4b089070e4a 0x17c15e81e1104e 0x15f400880010726 0xf5200ec00f001a) (w 0xff441388290032 0x17c00a89610e4a 0x15ec5a581f50726 0x3c000857d003a)))) (q (q (q (w 0x23ea00cc011001a 0x13d448f80690c9e 0x7e1e68cca803b 0x86000812b0011) (w 0x15bc3db80db04b1 0x209c414800908ba 0x258438b80011066 0x23c00e802102c6)) (q (w 0x247a00ec579003e 0x294c232888d15fe 0x740f0837116e2 0x95c1c9401d8af2) (w 0x20ac4a18669000a 0x20bc41688310dba 0x1d3c3c587751066 0x74000808f111e))) (q (q (w 0x3400780110032 0x6f41758c78800b 0x20b44188943159e 0x2dc425a8833105e) (w 0x1dd400e800503c2 0x3400780190f16 0x19c41340058022 0x20ac0be88290a62)) (q (w 0x16d42fd8833106a 0x19bc3338961120e 0x20cc5c588348033 0x129458e84b50b2e) (w 0x1dbc00c857b0cce 0x19bc1ea401d9886 0x15f41fe8827002a 0x7400c857b1696)))))) (q (q (q (q (q (w 0x3c0028011001a 0x12414f8008802b 0x19bc17940198256 0x14000801914a6) (w 0x340078011002a 0x19bc0f082f28033 0x3400280150032 0x163f18011001e)) (q (w 0x34c0008c0511a9 0x363fe800507ce 0x12001c0070005 0xf7c27b400f8066) (w 0xd8c5228a8f08d6 0x111c55782e88023 0x24c046800903ba 0x20cc31386b70176))) (q (q (w 0x258435380010cda 0x3c41a878b0ece 0x34002882500aa 0xf9c07f8552802b) (w 0x22a200cc831104a 0x1cf433e872b01a2 0x189c12385770a2a 0x20cc33488350d3a)) (q (w 0xecc00c882b0cda 0x20c4414845d08be 0x1c2c353857d104a 0xf9c4b087250e2e) (w 0x4e200ac005002a 0x11e427b40198606 0xe241b180110a9a 0x1c9438588a914d6)))) (q (q (q (w 0x152008c45d12c2 0x4ec0dd401d8cde 0x4441780bb022a 0x247441a81d50d3a) (w 0xecc333857d19ba 0x2094353845f08ba 0x258438b87251052 0x19bc5a8801d07ce)) (q (w 0x400a882500da 0x4a008c00d000a 0x1b4012863d15ae 0x15e400388250cda) (w 0x3c02a878b0eea 0x4e0008011000a 0xc0c00c801b024d 0x1e3c41980bb096a))) (q (q (w 0x247441480f705b6 0x1c5c0c1882d104a 0x20ca00ac3e712c2 0x19b4414882d01ee) (w 0x4400983e7002a 0x20940008005001a 0x52009c005003a 0x20a45528417049e)) (q (w 0x20b441283610026 0xf9c000800d0022 0x154002400d800a 0x20bc2848af68023) (w 0x20cc00b8a690c4e 0x20c4336814f09ce 0x20d40c18185030e 0x1400880070a4a))))) (q (q (q (q (w 0x4e01c800f001a 0x20c4025866d0015 0x1e2c3ba8579123e 0x1400880010026) (w 0x2e01c800f001a 0x25843928a8109f9 0x1ff40698a6b06b6 0xf9c414845d001a)) (q (w 0x22007c00b000a 0xb7c18180410146 0x247466e800d001e 0xc3c54009800a) (w 0xb7c08b8cdc8007 0x1400480030027 0xf9a004c00d0016 0x14334800b004e))) (q (q (w 0x3c0f08009022e 0x1e0028007001a 0x1c008866b0005 0x140068013000a) (w 0xe3f180070cde 0x20c4412818b1055 0x1e0798be0800b 0x1c004c03b104d)) (q (w 0x1ddc63580e88017 0x12006c0a709a2 0x3a2002c961120e 0x26405380050016) (w 0x3400140058006 0x20d2002c0050017 0x20ac419882902fa 0x2b404c802c801b)))) (q (q (q (w 0x19ac333800c801f 0xc00280990bf6 0x3cc00740058b6a 0x20a446d882e801b) (w 0x2584392882b104a 0xc04c80a7000a 0x3e0748002800b 0x1600280030b4a)) (q (w 0xc04c80a70011 0x19a4002c00b000a 0x1edc0f588328013 0x20a408488328017) (w 0x278c3db8835059e 0x4e33680048023 0x42005c00b0ff9 0x2a5459088270012))) (q (q (w 0x140d38099001e 0x20b2008c0130006 0x340c3638827001a 0x19bc21a87fd0016) (w 0x12ec22d85a28017 0x109c3a288790662 0x20c40c080a90a92 0x20a441a88330f3a)) (q (w 0x2643e68435104a 0x1f32006c0f1014e 0x19bc00640158046 0x3c00980090016) (w 0xc00280010022 0x2e00a88268003 0x400780df0ee1 0x2a000c0050006)))))))) (w 0x3a44b08725000e 0x40018099014e 0x12 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h32 h55 h57 h59 h61 h71 h77 h95 h96 h97 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2521448 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4039,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1012 82),Z1971,(R (R Z2881 u55 55) u64 64)⟩,⟨Z399,Z1218,(R u98 Z2145 98),Z3328⟩,⟨Z565,Z1429,(R u77 Z2309 77),Z3670⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R Z1795 u97 97),(R (R Z2615 u55 55) u59 59),Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4063,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1063,Z2017,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨(R u65 Z447 65),Z1262,Z2198,Z3462⟩,⟨Z613,(R u77 Z1490 77),Z2351,Z3737⟩,⟨Z807,(R u98 Z1839 98),Z2656,Z3908⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4110,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1108 82),Z2046,(R (R Z3092 u59 59) u64 64)⟩,⟨Z517,(R u82 Z1328 82),Z2230,Z3521⟩,⟨(R u77 Z658 77),(R Z1548 u96 96),(R u63 Z2385 63),Z3784⟩,⟨Z924,Z1881,(R (R Z2726 u55 55) u61 61),Z3934⟩⟩,⟨⟨⟨Z309,Z4139,Z309,Z309⟩,Z1156,(R u57 Z2080 57),(R u63 Z3246 63)⟩,⟨Z544,(R Z1388 u95 95),Z2257,Z3593⟩,⟨(R Z695 u13 13),Z1763,(R Z2458 u64 64),Z3830⟩,⟨(R Z966 u81 81),(R u34 Z1917 34),(R Z2776 u50 50),Z3965⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4045,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1027,(R Z1984 u55 55),(R u128 Z2900 128)⟩,⟨(R Z403 u71 71),(R Z1232 u96 96),(R u98 Z2154 98),Z3337⟩,⟨Z588,(R Z1441 u96 96),Z2329,Z3684⟩,⟨Z781,(R u34 Z1801 34),Z2630,Z3882⟩⟩,⟨⟨⟨Z159,(R (R Z4069 u32 32) u96 96),Z159,Z159⟩,(R Z1070 u81 81),Z2025,(R u57 Z2968 57)⟩,⟨Z460,(R (R Z1286 u81 81) u121 121),(R (R Z2217 u111 111) u123 123),Z3467⟩,⟨Z617,Z1507,Z2359,Z3749⟩,⟨Z814,Z1852,Z2679,Z3914⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4115,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,(R u82 Z1115 82),Z2055,(R u128 Z3114 128)⟩,⟨Z524,Z1349,Z2235,Z3543⟩,⟨(R u77 Z664 77),(R u63 Z1571 63),(R u63 Z2394 63),Z3791⟩,⟨Z937,Z1892,(R (R Z2750 u119 119) u125 125),Z3944⟩⟩,⟨⟨⟨Z317,Z4156,Z317,Z317⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2103,(R u128 (R u127 Z3293 127) 128)⟩,⟨Z548,(R (R Z1393 u95 95) u123 123),Z2265,Z3613⟩,⟨(R u77 Z707 77),(R Z1769 u33 33),(R u128 Z2478 128),Z3840⟩,⟨(R u18 Z974 18),(R u98 Z1936 98),Z2787,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z4050 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1039,(R (R (R Z2008 u71 71) u111 111) u119 119),Z2904⟩,⟨(R u1 Z408 1),Z1236,Z2170,Z3412⟩,⟨Z600,(R Z1446 u96 96),Z2333,Z3718⟩,⟨Z788,(R u34 Z1813 34),(R Z2643 u119 119),Z3886⟩⟩,⟨⟨⟨Z175,(R (R Z4075 u32 32) u96 96),Z175,Z175⟩,(R u18 Z1081 18),Z2032,Z2977⟩,⟨Z497,(R u18 Z1299 18),(R (R Z2221 u111 111) u123 123),Z3489⟩,⟨(R u77 Z648 77),Z1519,Z2364,Z3760⟩,⟨(R Z829 u96 96),Z1866,(R Z2696 u114 114),Z3919⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4127,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1129,Z2060,Z3194⟩,⟨Z530,(R Z1363 u59 59),Z2243,Z3572⟩,⟨(R u77 Z668 77),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2401 63),Z3806⟩,⟨Z950,(R Z1900 u97 97),Z2755,Z3950⟩⟩,⟨⟨⟨Z353,Z4161,Z353,Z353⟩,Z1189,(R (R Z2116 u97 97) u121 121),(R u128 (R Z3316 u96 96) 128)⟩,⟨Z555,Z1404,Z2270,Z3635⟩,⟨Z729,Z1779,(R Z2483 u111 111),Z3859⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),Z2794,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1051,Z2013,(R u57 Z2922 57)⟩,⟨(R u77 (R u65 Z437 65) 77),(R u57 Z1248 57),(R Z2191 u59 59),Z3451⟩,⟨Z609,(R Z1469 u61 61),Z2341,Z3724⟩,⟨(R Z798 u32 32),(R u98 Z1829 98),Z2652,Z3901⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4104,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1089 18),Z2042,(R (R Z3016 u114 114) u121 121)⟩,⟨(R Z510 u66 66),(R u82 Z1319 82),Z2226,Z3498⟩,⟨(R u77 Z653 77),Z1535,Z2374,Z3765⟩,⟨(R u82 Z910 82),(R Z1874 u33 33),Z2710,Z3928⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4132,(R Z295 u66 66),(R Z295 u66 66)⟩,(R Z1151 u55 55),(R u57 Z2067 57),(R (R Z3199 u61 61) u64 64)⟩,⟨Z539,Z1369,Z2253,Z3582⟩,⟨Z687,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2448,Z3826⟩,⟨Z961,(R u34 Z1906 34),Z2762,Z3956⟩⟩,⟨⟨Z392,Z1211,(R u34 Z2128 34),Z3321⟩,⟨Z559,(R Z1420 u32 32),(R (R Z2299 u13 13) u61 61),Z3642⟩,⟨(R Z748 u13 13),Z1790,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3864⟩,⟨(R u82 Z1008 82),(R u98 Z1950 98),(R Z2805 u114 114),(R (R Z4019 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4040,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1021,(R Z1979 u55 55),(R (R Z2883 u55 55) u64 64)⟩,⟨(R Z400 u71 71),Z1224,(R u98 Z2148 98),Z3331⟩,⟨Z569,Z1430,(R u77 Z2311 77),Z3680⟩,⟨Z777,(R Z1796 u97 97),(R (R Z2616 u55 55) u59 59),Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4064,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1064,Z2019,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨(R u77 (R u65 Z449 65) 77),Z1264,Z2200,Z3463⟩,⟨Z614,(R (R Z1495 u95 95) u125 125),Z2356,Z3738⟩,⟨Z808,(R u98 Z1840 98),Z2664,Z3909⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4112,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1109 82),Z2047,(R (R Z3093 u59 59) u64 64)⟩,⟨Z518,(R u82 Z1329 82),Z2231,Z3524⟩,⟨(R u77 Z659 77),(R u63 Z1566 63),(R u63 Z2388 63),Z3786⟩,⟨Z926,Z1882,(R (R Z2747 u119 119) u125 125),Z3938⟩⟩,⟨⟨⟨Z310,Z4140,Z310,Z310⟩,(R (R Z1176 u71 71) u95 95),(R u57 Z2083 57),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z545,(R (R Z1389 u95 95) u123 123),Z2258,Z3595⟩,⟨(R u77 Z703 77),Z1764,(R Z2459 u64 64),Z3831⟩,⟨(R Z967 u81 81),(R u34 Z1918 34),(R Z2778 u50 50),(R (R Z3966 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4046,Z88,Z88⟩,Z1032,Z1985,Z2901⟩,⟨(R Z404 u71 71),(R Z1233 u96 96),(R u98 Z2158 98),Z3339⟩,⟨Z590,(R Z1442 u96 96),Z2330,Z3686⟩,⟨Z782,(R u34 Z1802 34),Z2636,Z3883⟩⟩,⟨⟨⟨Z172,(R (R Z4070 u32 32) u96 96),Z172,Z172⟩,(R Z1074 u81 81),Z2026,(R u57 Z2969 57)⟩,⟨(R Z483 u2 2),Z1288,(R Z2218 u111 111),Z3470⟩,⟨(R u77 Z645 77),Z1508,Z2361,Z3756⟩,⟨Z816,Z1854,Z2680,Z3916⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4119,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1120 82),Z2056,(R u128 Z3116 128)⟩,⟨Z525,Z1352,Z2239,Z3547⟩,⟨(R u77 Z665 77),(R u63 Z1572 63),(R u63 Z2396 63),Z3800⟩,⟨(R Z940 u17 17),Z1893,(R Z2751 u125 125),Z3945⟩⟩,⟨⟨⟨Z318,Z4157,Z318,Z318⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2112 u97 97),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z550,Z1394,Z2267,Z3620⟩,⟨Z715,(R Z1770 u33 33),Z2479,Z3842⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),Z2788,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4053,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1043,(R (R (R Z2009 u71 71) u111 111) u119 119),(R u128 Z2905 128)⟩,⟨(R u1 Z414 1),(R u57 Z1239 57),Z2174,Z3422⟩,⟨Z606,Z1447,Z2335,Z3719⟩,⟨Z790,(R u98 Z1826 98),(R (R Z2645 u119 119) u123 123),Z3895⟩⟩,⟨⟨⟨Z176,(R (R Z4077 u32 32) u96 96),Z176,Z176⟩,(R u18 Z1082 18),Z2039,Z2978⟩,⟨Z498,(R u18 Z1303 18),(R (R Z2222 u111 111) u123 123),Z3491⟩,⟨(R u77 Z650 77),Z1520,Z2365,Z3762⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1867,(R Z2699 u114 114),Z3923⟩⟩,⟨⟨⟨Z275,Z4128,Z275,Z275⟩,Z1132,Z2063,Z3195⟩,⟨Z531,(R Z1364 u59 59),Z2247,Z3575⟩,⟨(R u77 Z669 77),(R u98 Z1735 98),(R u63 Z2402 63),Z3813⟩,⟨Z951,(R Z1901 u97 97),Z2756,Z3951⟩⟩,⟨⟨⟨Z357,Z4163,Z357,Z357⟩,Z1192,Z2117,Z3317⟩,⟨Z556,Z1410,Z2275,Z3637⟩,⟨Z741,Z1780,Z2488,Z3860⟩,⟨(R u82 Z999 82),(R u98 Z1944 98),(R Z2800 u114 114),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4059,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1052,Z2014,(R u57 Z2932 57)⟩,⟨(R u65 Z440 65),(R u57 Z1251 57),(R Z2193 u59 59),Z3456⟩,⟨Z610,(R (R Z1470 u13 13) u61 61),Z2343,Z3726⟩,⟨(R Z803 u32 32),(R u98 Z1836 98),Z2653,Z3902⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4105,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1094 18),Z2043,Z3071⟩,⟨Z512,(R u82 Z1322 82),Z2227,Z3500⟩,⟨(R u77 Z654 77),Z1536,Z2375,Z3769⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1875 u33 33),(R (R Z2721 u55 55) u61 61),Z3929⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4135,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1153 u55 55),(R u57 Z2070 57),(R (R Z3200 u61 61) u64 64)⟩,⟨Z541,Z1370,Z2254,Z3585⟩,⟨(R Z692 u13 13),Z1746,Z2450,Z3827⟩,⟨Z962,(R u34 Z1910 34),Z2767,Z3959⟩⟩,⟨⟨Z395,Z1212,(R u34 Z2134 34),Z3323⟩,⟨Z560,Z1423,(R (R Z2300 u13 13) u61 61),Z3644⟩,⟨Z749,Z1791,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3866⟩,⟨(R u82 Z1009 82),Z1955,Z2859,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4041,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R Z1982 u55 55),(R (R Z2884 u55 55) u64 64)⟩,⟨(R Z401 u71 71),Z1227,(R u98 Z2151 98),Z3333⟩,⟨Z575,Z1436,(R u77 Z2320 77),Z3682⟩,⟨Z778,Z1799,(R (R Z2619 u55 55) u59 59),Z3880⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R Z4067 u32 32) u96 96),(R Z139 u71 71),(R Z139 u71 71)⟩,Z1065,Z2020,Z2965⟩,⟨(R u77 (R u65 Z450 65) 77),Z1273,Z2205,Z3464⟩,⟨Z615,Z1500,Z2357,Z3739⟩,⟨Z810,(R u98 Z1841 98),Z2665,Z3912⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4113,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1113 82),Z2052,(R (R Z3094 u59 59) u64 64)⟩,⟨Z519,Z1341,Z2232,Z3539⟩,⟨(R u77 Z660 77),(R u63 Z1568 63),(R u63 Z2390 63),Z3787⟩,⟨Z934,Z1886,(R (R Z2748 u119 119) u125 125),Z3939⟩⟩,⟨⟨⟨Z314,Z4153,Z314,Z314⟩,(R (R Z1177 u95 95) u119 119),Z2091,(R u128 (R u127 Z3291 127) 128)⟩,⟨Z546,(R (R Z1390 u95 95) u123 123),Z2259,Z3596⟩,⟨(R u77 Z704 77),Z1765,(R Z2460 u64 64),Z3835⟩,⟨(R Z969 u81 81),(R u34 Z1922 34),Z2782,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4048,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1037,(R (R Z2005 u111 111) u119 119),(R u128 Z2902 128)⟩,⟨Z405,(R Z1234 u96 96),(R u98 Z2161 98),Z3341⟩,⟨Z593,(R Z1443 u96 96),Z2331,Z3690⟩,⟨Z784,(R u34 Z1810 34),(R (R Z2641 u119 119) u123 123),Z3884⟩⟩,⟨⟨⟨Z173,(R (R Z4073 u32 32) u96 96),Z173,Z173⟩,Z1076,Z2028,(R u57 Z2971 57)⟩,⟨Z486,(R u18 Z1290 18),(R (R Z2219 u111 111) u123 123),Z3472⟩,⟨(R u77 Z646 77),Z1509,Z2362,Z3758⟩,⟨Z821,Z1855,Z2681,Z3917⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4123,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,(R u82 Z1121 82),Z2057,(R Z3121 u123 123)⟩,⟨Z528,Z1355,Z2240,Z3559⟩,⟨(R u77 Z666 77),(R u63 Z1573 63),(R u63 Z2398 63),Z3801⟩,⟨(R Z941 u17 17),Z1894,(R (R Z2752 u119 119) u125 125),(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨⟨Z320,Z4158,Z320,Z320⟩,Z1182,(R (R Z2114 u97 97) u121 121),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z551,Z1398,Z2268,Z3632⟩,⟨Z723,Z1777,(R u128 Z2480 128),Z3854⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),Z2789,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4054,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1044 u17 17),(R (R (R Z2010 u71 71) u111 111) u119 119),(R Z2908 u119 119)⟩,⟨(R u1 Z420 1),(R u57 Z1242 57),Z2179,Z3427⟩,⟨Z607,Z1452,Z2337,Z3721⟩,⟨Z792,(R u98 Z1827 98),(R (R Z2646 u119 119) u123 123),Z3896⟩⟩,⟨⟨⟨Z184,(R (R Z4078 u32 32) u96 96),Z184,Z184⟩,(R u18 Z1083 18),Z2040,(R Z2991 u50 50)⟩,⟨Z501,(R u18 Z1306 18),Z2223,Z3495⟩,⟨(R u77 Z651 77),Z1533,Z2368,Z3763⟩,⟨(R u82 Z906 82),Z1868,Z2700,Z3924⟩⟩,⟨⟨⟨Z287,Z4129,Z287,Z287⟩,Z1135,Z2064,Z3196⟩,⟨Z532,(R Z1366 u59 59),Z2250,Z3577⟩,⟨(R u77 Z670 77),(R u98 Z1736 98),Z2435,Z3816⟩,⟨Z952,(R Z1903 u97 97),Z2757,Z3952⟩⟩,⟨⟨⟨Z362,Z4164,Z362,Z362⟩,Z1201,(R u34 Z2119 34),Z3318⟩,⟨Z557,Z1414,Z2276,Z3639⟩,⟨(R Z746 u13 13),Z1781,(R u57 Z2499 57),Z3861⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),(R Z2801 u114 114),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4060,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1053,Z2015,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨(R u77 (R u65 Z443 65) 77),(R u57 Z1254 57),(R Z2195 u59 59),Z3458⟩,⟨Z611,(R (R Z1471 u13 13) u61 61),Z2345,Z3733⟩,⟨Z804,(R u98 Z1837 98),Z2654,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4108,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1103 82),Z2044,Z3085⟩,⟨Z513,(R u82 Z1323 82),Z2228,Z3506⟩,⟨(R u77 Z656 77),Z1545,Z2376,Z3773⟩,⟨Z917,(R Z1877 u33 33),(R (R Z2722 u55 55) u61 61),Z3930⟩⟩,⟨⟨⟨Z302,Z4136,Z302,Z302⟩,(R Z1154 u55 55),(R u57 Z2076 57),(R (R Z3201 u61 61) u64 64)⟩,⟨Z542,Z1375,Z2255,Z3589⟩,⟨(R Z693 u13 13),Z1751,Z2453,Z3828⟩,⟨Z963,(R u34 Z1911 34),Z2768,Z3960⟩⟩,⟨⟨Z396,Z1214,(R u34 Z2135 34),Z3325⟩,⟨Z562,Z1424,(R (R Z2302 u13 13) u61 61),Z3651⟩,⟨(R Z750 u13 13),Z1792,Z2594,Z3868⟩,⟨(R u82 Z1010 82),Z1958,Z2872,(R (R Z4035 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4044,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1025,(R Z1983 u55 55),(R u128 Z2899 128)⟩,⟨(R Z402 u71 71),(R Z1230 u96 96),(R u98 Z2152 98),Z3335⟩,⟨Z584,Z1440,(R (R Z2323 u111 111) u125 125),Z3683⟩,⟨Z779,(R u34 Z1800 34),(R (R Z2620 u55 55) u59 59),Z3881⟩⟩,⟨⟨⟨Z146,(R (R Z4068 u32 32) u96 96),Z146,Z146⟩,Z1069,Z2021,(R u57 Z2966 57)⟩,⟨(R u65 Z452 65),(R (R Z1285 u81 81) u121 121),Z2211,Z3465⟩,⟨Z616,Z1506,Z2358,Z3741⟩,⟨Z812,Z1850,(R Z2670 u50 50),Z3913⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4114,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1114 82),Z2053,(R (R Z3096 u59 59) u64 64)⟩,⟨Z522,Z1344,Z2233,Z3540⟩,⟨(R u77 Z663 77),(R u63 Z1569 63),(R u63 Z2392 63),Z3789⟩,⟨Z935,Z1888,(R Z2749 u119 119),Z3940⟩⟩,⟨⟨⟨Z315,Z4154,Z315,Z315⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2094,(R u128 (R u127 Z3292 127) 128)⟩,⟨Z547,(R (R Z1392 u95 95) u123 123),Z2262,Z3606⟩,⟨(R u77 Z706 77),(R Z1768 u33 33),(R Z2461 u64 64),Z3837⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),Z2783,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4049,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1038,(R (R Z2006 u71 71) u111 111),(R u128 Z2903 128)⟩,⟨Z406,Z1235,(R u98 Z2163 98),Z3385⟩,⟨Z597,(R Z1445 u96 96),Z2332,Z3716⟩,⟨Z786,(R u34 Z1811 34),(R (R Z2642 u119 119) u123 123),Z3885⟩⟩,⟨⟨⟨Z174,(R (R Z4074 u32 32) u96 96),Z174,Z174⟩,(R u18 Z1077 18),Z2031,(R u57 Z2972 57)⟩,⟨Z495,(R u18 Z1297 18),(R Z2220 u123 123),Z3488⟩,⟨(R u77 Z647 77),Z1510,Z2363,Z3759⟩,⟨(R Z827 u96 96),Z1860,Z2682,Z3918⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4124,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,Z1126,Z2058,Z3177⟩,⟨Z529,Z1358,Z2242,Z3560⟩,⟨(R u77 Z667 77),(R Z1574 u32 32),(R u63 Z2399 63),Z3803⟩,⟨Z948,Z1898,Z2753,Z3949⟩⟩,⟨⟨⟨Z323,Z4160,Z323,Z323⟩,Z1186,(R (R Z2115 u97 97) u121 121),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z554,Z1403,Z2269,Z3633⟩,⟨Z724,Z1778,(R u128 Z2481 128),Z3858⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),Z2793,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4055,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1046 u17 17),Z2011,(R u57 Z2920 57)⟩,⟨(R u1 Z421 1),Z1247,Z2185,Z3439⟩,⟨Z608,Z1458,Z2339,Z3722⟩,⟨Z795,(R u98 Z1828 98),Z2647,Z3897⟩⟩,⟨⟨⟨Z185,Z4103,Z185,Z185⟩,(R u18 Z1087 18),Z2041,(R (R Z3015 u114 114) u121 121)⟩,⟨(R Z509 u66 66),(R u82 Z1316 82),Z2224,Z3496⟩,⟨(R u77 Z652 77),Z1534,Z2370,Z3764⟩,⟨(R u82 Z907 82),Z1872,Z2707,(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨Z288,Z4131,Z288,Z288⟩,Z1141,Z2065,(R (R Z3198 u61 61) u64 64)⟩,⟨Z536,(R Z1367 u59 59),Z2252,Z3579⟩,⟨Z671,(R u98 Z1739 98),Z2446,Z3823⟩,⟨Z960,(R Z1904 u97 97),Z2761,Z3955⟩⟩,⟨⟨⟨Z373,Z4167,Z373,Z373⟩,(R Z1203 u32 32),(R u34 Z2122 34),Z3319⟩,⟨Z558,(R Z1415 u32 32),(R Z2297 u61 61),Z3641⟩,⟨(R Z747 u13 13),Z1789,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3863⟩,⟨(R u82 Z1007 82),(R u98 Z1949 98),(R Z2804 u114 114),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4061,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1058,Z2016,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨(R u65 Z446 65),(R Z1256 u17 17),(R Z2196 u59 59),Z3460⟩,⟨Z612,(R (R Z1473 u13 13) u61 61),Z2348,Z3735⟩,⟨Z805,(R u98 Z1838 98),Z2655,Z3906⟩⟩,⟨⟨⟨Z194,Z4109,Z194,Z194⟩,(R u82 Z1107 82),Z2045,Z3087⟩,⟨Z516,(R u82 Z1325 82),Z2229,Z3517⟩,⟨(R u77 Z657 77),Z1546,Z2380,Z3774⟩,⟨Z922,Z1880,(R (R Z2724 u55 55) u61 61),Z3931⟩⟩,⟨⟨⟨Z308,Z4137,Z308,Z308⟩,(R Z1155 u55 55),Z2077,(R Z3228 u125 125)⟩,⟨Z543,Z1381,Z2256,Z3591⟩,⟨(R Z694 u13 13),Z1752,(R Z2456 u64 64),Z3829⟩,⟨(R Z964 u81 81),(R u34 Z1916 34),Z2773,Z3964⟩⟩,⟨⟨Z398,Z1215,(R u34 Z2137 34),Z3327⟩,⟨Z564,Z1428,Z2307,Z3661⟩,⟨(R u77 Z751 77),(R Z1794 u97 97),Z2598,Z3873⟩,⟨(R u82 Z1011 82),Z1962,(R (R Z2880 u55 55) u64 64),Z4038⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
