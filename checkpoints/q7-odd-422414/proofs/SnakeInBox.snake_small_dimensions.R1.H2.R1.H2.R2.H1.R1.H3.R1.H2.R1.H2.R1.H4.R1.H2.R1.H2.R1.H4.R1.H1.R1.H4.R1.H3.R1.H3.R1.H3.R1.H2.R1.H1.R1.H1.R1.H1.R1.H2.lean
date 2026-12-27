import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 119858981978166) (lf 141838208024582) (lf 141838208024582)) (lf 127005875314855) (lf 15906513101) (lf 203417436438578)) (node (lf 87420906365067) (lf 25841409253391) (lf 119861130461395) (lf 3383707)) (node (lf 84023517546404981246148614) (lf 12416639127) (lf 15101239453) (lf 3408207)) (node (lf 1286173) (lf 47834057990151) (lf 136904835670185) (lf 3375485))) (node (node (node (lf 13355835527) (lf 1687630) (lf 13355835527) (lf 13355835527)) (lf 11879653513) (lf 936862535504150670) (lf 138554908508340)) (node (lf 44532435656719) (lf 97318524526737) (lf 48934106587159) (lf 3293473)) (node (lf 7896026202252887867526) (lf 136901614280857) (lf 6376054863) (lf 3473755)) (node (lf 10551960965571011592206) (lf 1035945575462789254) (lf 1062978719843958954) (lf 113259361976336))) (node (node (node (lf 5033287691) (lf 131955757547606) (lf 5033287691) (lf 5033287691)) (lf 10994736881380184383498) (lf 123709085573325) (lf 136905574121656)) (node (lf 3422740499) (lf 32439284424723) (lf 53332287348809) (lf 3522863)) (node (lf 1269787) (lf 33539064504349) (lf 1917155) (lf 3457383)) (node (lf 53328528777233) (lf 50033081294923) (lf 132507057873069) (lf 126454038577176))) (node (node (node (lf 112709673787531) (lf 131957099724906) (lf 112709673787531) (lf 112709673787531)) (lf 4094042157) (lf 8855446076609906966728) (lf 8658034801)) (node (lf 117108525703317) (lf 12685058227) (lf 12765570287405265141786) (lf 3522875)) (node (lf 87421711769739) (lf 1532063) (lf 66528037642343) (lf 3457393)) (node (lf 160532187676712) (lf 129207314800843) (lf 13577380161132188794928) (lf 1294366)))) (node (node (node (node (lf 9799024774) (lf 131953610063926) (lf 9799024774) (lf 9799024774)) (lf 1035927981128999046) (lf 44535523139599) (lf 8121131093)) (node (lf 96216999387271) (lf 1360112928808026126) (lf 1744981) (lf 3244315)) (node (lf 87421443301511) (lf 31339772813337) (lf 16980287645) (lf 3539279)) (node (lf 86322065875085) (lf 12027736546106405347334) (lf 1925227) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 1884262) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637749897) (lf 1712209) (lf 70926621024345)) (node (lf 88520417992841) (lf 132503030849681) (lf 12617996333166656897046) (lf 3260709)) (node (lf 31338296188951) (lf 1531963) (lf 53332287299617) (lf 3375457)) (node (lf 10671579287) (lf 7047028807) (lf 1941613) (lf 131951059927056))) (node (node (node (lf 10403029131) (lf 128657491050586) (lf 10403029131) (lf 10403029131)) (lf 102816082649227) (lf 132505178595529) (lf 14020102025498824900668)) (node (lf 5570453523) (lf 11289668611578937106450) (lf 66526426882073) (lf 3408183)) (node (lf 32437539397643) (lf 68723570860061) (lf 1612345848116297798) (lf 3309929)) (node (lf 88521357631633) (lf 50033081278475) (lf 139104396091597) (lf 100066027552796))) (node (node (lf 1171471) (lf 12684992683) (lf 1728595) (lf 3187075)) (node (lf 17044108140563) (lf 12416622741) (lf 120410684874907) (lf 3547567)) (node (lf 102814874558603) (lf 102266796621982) (lf 66527500754985) (lf 3359091)) (node (lf 12081004712) (lf 981897982156300426) (lf 132507057660081) (lf 123155906297886)))) (node (node (node (node (lf 4764852231) (lf 113262180548666) (lf 4764852231) (lf 4764852231)) (lf 3825606697) (lf 12322848423588720623630) (lf 68727597867093)) (node (lf 113810124955787) (lf 11745452199) (lf 7852433429) (lf 3359007)) (node (lf 118209782161559) (lf 66524279136281) (lf 1135026967093543068) (lf 3359063)) (node (lf 1302559) (lf 127008023060679) (lf 1630362445917470762) (lf 3506559))) (node (node (node (lf 110511187435657) (lf 2064508) (lf 110511187435657) (lf 110511187435657)) (lf 58827026571307) (lf 62127843434569) (lf 13872528070710125068344)) (node (lf 7674566190327676371080) (lf 1080961229026328744) (lf 14430126278) (lf 3211559)) (node (lf 101715631349911) (lf 32439015923739) (lf 12987084341976450596896) (lf 3514795)) (node (lf 18144022470681) (lf 14027399367) (lf 68726792478765) (lf 86871619387416))) (node (node (node (lf 11476787339) (lf 126458870415456) (lf 11476787339) (lf 11476787339)) (lf 837765199746654346) (lf 132505178595473) (lf 16980549821)) (node (lf 14161207443) (lf 1482805) (lf 53332287234073) (lf 3522871)) (node (lf 32437673615371) (lf 103916399599773) (lf 128108608643271) (lf 3457387)) (node (lf 123705863954577) (lf 12175328513094859710474) (lf 1135037413930401964) (lf 123155772080156))) (node (node (lf 25840603750411) (lf 15906250925) (lf 6107619411) (lf 3293443)) (node (lf 47832447000599) (lf 1499191) (lf 16980386011) (lf 3260741)) (node (lf 120407194820747) (lf 1679561) (lf 136905372803303) (lf 3506547)) (node (lf 56628540153895) (lf 7315497035) (lf 132506990543024) (lf 136350046027806)))) (node (node (node (node (lf 11208302727) (lf 128655343566906) (lf 11208302727) (lf 11208302727)) (lf 12416524455) (lf 114912858300559) (lf 139104933028021)) (node (lf 113811198828687) (lf 62125695688749) (lf 2007253) (lf 3490079)) (node (lf 118209782210711) (lf 136901614297269) (lf 6510338079) (lf 3539287)) (node (lf 17044242358287) (lf 127007486173319) (lf 130307900137643) (lf 86871082516496))) (node (node (node (lf 1138699) (lf 131955220676686) (lf 1138699) (lf 1138699)) (lf 58827026554891) (lf 62128917192781) (lf 136905574121656)) (node (lf 7674638256168252833928) (lf 32439284441139) (lf 14430027926) (lf 3408175)) (node (lf 828750302635278484) (lf 1414162721943142426) (lf 1859683) (lf 3342691)) (node (lf 53328528793625) (lf 14027399305) (lf 13429734148749316948012) (lf 113259898847256))) (node (node (node (lf 13624500363) (lf 138553498501216) (lf 13624500363) (lf 13624500363)) (lf 1417261) (lf 132506252353737) (lf 25636634718)) (node (lf 7748434236364146507923) (lf 4094107701) (lf 50033349713947) (lf 3359035)) (node (lf 50031738707979) (lf 139100905906333) (lf 1044962122311188646) (lf 3309933)) (node (lf 123705863905425) (lf 113813212455051) (lf 62129722695729) (lf 136349911810076))) (node (node (lf 43432789794823) (lf 1433647) (lf 12470404365078758055954) (lf 3449251)) (node (lf 30238650327047) (lf 1396146674501828630) (lf 16980336845) (lf 3342663)) (node (lf 8043492070650799079562) (lf 1630279) (lf 136904835915945) (lf 3375481)) (node (lf 56628540137479) (lf 1679563) (lf 7852417075) (lf 123156980039726))))) (node (node (node (node (node (lf 1138823) (lf 123157516910646) (lf 1138823) (lf 1138823)) (lf 127005875298439) (lf 1941709) (lf 203416228479026)) (node (lf 96216999387275) (lf 1360113478899417126) (lf 117661972979858) (lf 3211535)) (node (lf 87421443301523) (lf 12282290327) (lf 16980385997) (lf 3440975)) (node (lf 33537319477275) (lf 56630151012359) (lf 1080992019110232232) (lf 3391869))) (node (node (node (lf 11208417415) (lf 1753174) (lf 11208417415) (lf 11208417415)) (lf 15637815465) (lf 114363102478478) (lf 2039929)) (node (lf 44533509398543) (lf 132503030849709) (lf 48934106488855) (lf 3178789)) (node (lf 7896026205551422750854) (lf 136901614182553) (lf 6376054815) (lf 3490139)) (node (lf 88521357582479) (lf 1646665) (lf 129758144315562) (lf 123154966773776))) (node (node (node (lf 2885902347) (lf 136353804124246) (lf 2885902347) (lf 2885902347)) (lf 129204361732267) (lf 132505178595533) (lf 2072701)) (node (lf 5570224147) (lf 3959873587) (lf 66526963769431) (lf 3244337)) (node (lf 32437673631771) (lf 68723570860085) (lf 1892455) (lf 3506535)) (node (lf 53328528744465) (lf 58829174317131) (lf 139104127639757) (lf 131951596797976))) (node (node (node (lf 95118293082253) (lf 138554169589866) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 8265082710607389065360) (lf 8658034785)) (node (lf 954862087250813074) (lf 12148170901) (lf 14698569931) (lf 3244349)) (node (lf 120407194837147) (lf 1499311) (lf 62129454243913) (lf 3482023)) (node (lf 1417385) (lf 120410416439435) (lf 13577380161131920359472) (lf 113260301500446)))) (node (node (node (node (lf 1105927) (lf 136351656640566) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 44535523106831) (lf 8121131061)) (node (lf 113809185431687) (lf 11879702699) (lf 5973385299) (lf 3277083)) (node (lf 118208171548823) (lf 66524279136309) (lf 16980222109) (lf 3162451)) (node (lf 10537312397) (lf 118211393167559) (lf 59930565173323) (lf 3408255))) (node (node (node (lf 84122371432583) (lf 1917034) (lf 84122371432583) (lf 84122371432583)) (lf 8560118009301034123400) (lf 53331750412365) (lf 66527500640313)) (node (lf 97316511015049) (lf 132503030833297) (lf 12617996333166656798742) (lf 3309861)) (node (lf 48932092846103) (lf 33539064487979) (lf 12987084341976450662480) (lf 3408225)) (node (lf 10671546511) (lf 5973352521) (lf 68727060930667) (lf 136349106503696))) (node (node (node (lf 11476770955) (lf 131956025983066) (lf 11476770955) (lf 11476770955)) (lf 129205167055019) (lf 114912858284177) (lf 1711438235534524476)) (node (lf 10134659219) (lf 102816485367955) (lf 66526963769429) (lf 3424567)) (node (lf 50031738724379) (lf 11658900734476825231388) (lf 1612345848116297766) (lf 3342697)) (node (lf 123705863954589) (lf 58829174300683) (lf 139104396091565) (lf 102265050841116))) (node (node (lf 25840603766799) (lf 15906218155) (lf 5839167571) (lf 3195139)) (node (lf 17044108140551) (lf 16443187381) (lf 120410617757850) (lf 3178821)) (node (lf 120407060603019) (lf 630857) (lf 13282160193960348811304) (lf 3391859)) (node (lf 1368103) (lf 1053962173263995018) (lf 132506789224625) (lf 126454441230366)))) (node (node (node (node (lf 2617434119) (lf 119859250413626) (lf 2617434119) (lf 2617434119)) (lf 7046832169) (lf 12322848423588720590862) (lf 68727597867061)) (node (lf 113811198697611) (lf 11745452175) (lf 1745107) (lf 3408159)) (node (lf 118208171532435) (lf 11511025036863824265240) (lf 6510338139) (lf 3408215)) (node (lf 18144022454295) (lf 118210990497927) (lf 1630362445917274154) (lf 3539327))) (node (node (node (lf 756688309946753158) (lf 123159127523406) (lf 756688309946753158) (lf 756688309946753158)) (lf 58827831877675) (lf 62128917192783) (lf 13872528070709319761976)) (node (lf 7674638247921714299016) (lf 1080961229026328720) (lf 118211594469526) (lf 3309863)) (node (lf 101715631349897) (lf 1414163272303001642) (lf 106390194929471083827036192) (lf 3539297)) (node (lf 18144022470673) (lf 15638012103) (lf 68727060930637) (lf 100065759117336))) (node (node (node (lf 13624270987) (lf 128657893703776) (lf 13624270987) (lf 13624270987)) (lf 1053944579064430763) (lf 132506252353741) (lf 16980484285)) (node (lf 12013756563) (lf 3825639475) (lf 66526963769369) (lf 3211577)) (node (lf 50029859659787) (lf 139100906021037) (lf 128108608413863) (lf 3506539)) (node (lf 88521223381137) (lf 12175328519691929477130) (lf 1135039063399170220) (lf 126454307012636))) (node (node (lf 43432789794827) (lf 15906349229) (lf 50033618214931) (lf 3326211)) (node (lf 30238650327059) (lf 31339772698647) (lf 15101288605) (lf 3293509)) (node (lf 120409073901723) (lf 1745097) (lf 132506789404873) (lf 3539315)) (node (lf 30239724199943) (lf 7315529805) (lf 132506722107568) (lf 138549069316126)))) (node (node (node (node (lf 13355786375) (lf 131953878499386) (lf 13355786375) (lf 13355786375)) (lf 11342766217) (lf 114912858267791) (lf 136905641074869)) (node (lf 6420178585566483398790) (lf 62125695688745) (lf 1745045) (lf 3522847)) (node (lf 118209782145159) (lf 101717107875993) (lf 6376087639) (lf 3178841)) (node (lf 10551960966121102983190) (lf 127008023044231) (lf 129207851638955) (lf 100065222246416))) (node (node (node (lf 1006739467) (lf 138552290541646) (lf 1006739467) (lf 1006739467)) (lf 58827831861259) (lf 53331750395921) (lf 16712106168)) (node (lf 1204243) (lf 3691421747) (lf 118211594469526) (lf 3440943)) (node (lf 828746454143238280) (lf 12685107371) (lf 7181492323) (lf 3359079)) (node (lf 53328528793617) (lf 15638012041) (lf 13429788193594314162220) (lf 117657945423896))) (node (node (node (lf 7453250302387237781643) (lf 128658296356966) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288703019) (lf 123709085524113) (lf 8658067577)) (node (lf 86321931657363) (lf 7852204085) (lf 1558297154224275530) (lf 3391803)) (node (lf 85232590831888008332066826) (lf 1135011022429913260) (lf 127558852591782) (lf 3342701)) (node (lf 725166411895472272) (lf 129207314784459) (lf 13577380161132188991568) (lf 138548935098396))) (node (node (lf 43433863536647) (lf 26941189349415) (lf 120410953392339) (lf 3482023)) (node (lf 47830836371463) (lf 1396146674501730326) (lf 14698520733) (lf 3162443)) (node (lf 8043618172539944263826) (lf 47834058006599) (lf 136905372803273) (lf 3449251)) (node (lf 10847144907794660253702) (lf 15906480331) (lf 6644457523) (lf 102266795671606))))) (node (node (node (node (node (lf 1204359) (lf 126456051843126) (lf 1204359) (lf 1204359)) (lf 819750800968704134) (lf 15906480269) (lf 2007157)) (node (lf 113809185431691) (lf 1360113478899417102) (lf 119860996235410) (lf 3277079)) (node (lf 100615582834835) (lf 828762948696850582) (lf 15101173917) (lf 3457359)) (node (lf 10478020867438799962132) (lf 56630687883271) (lf 1117020816129196200) (lf 3416479))) (node (node (node (lf 13355901063) (lf 1785946) (lf 13355901063) (lf 13355901063)) (lf 12416524425) (lf 114363102445710) (lf 66528306077785)) (node (lf 44533509529617) (lf 97318524493969) (lf 47834326425623) (lf 3195173)) (node (lf 1253401) (lf 833265998702641304) (lf 6375989279) (lf 3539291)) (node (lf 10805829783) (lf 5436416071) (lf 1062978719843958954) (lf 126453501706256))) (node (node (node (lf 5033385995) (lf 123159932829786) (lf 5033385995) (lf 5033385995)) (lf 102815948431499) (lf 114912858316945) (lf 68727329366077)) (node (lf 3422773267) (lf 3691405331) (lf 53332287348761) (lf 3277107)) (node (lf 50029859676187) (lf 33539064438813) (lf 57731273482279) (lf 3178857)) (node (lf 10625473221738958618640) (lf 58829979623499) (lf 139104127639725) (lf 136349643374616))) (node (node (node (lf 112710479126669) (lf 138555109113976) (lf 112710479126669) (lf 112710479126669)) (lf 7315365933) (lf 8855378520966094717072) (lf 8657969249)) (node (lf 954862087519248530) (lf 16443154611) (lf 14698569883) (lf 3309885)) (node (lf 102814874558611) (lf 1499295) (lf 62129454243881) (lf 3506545)) (node (lf 1482921) (lf 129206509461643) (lf 132507057856721) (lf 117658348077086)))) (node (node (node (node (lf 1543626759) (lf 138550679928886) (lf 1543626759) (lf 1543626759)) (lf 3825541159) (lf 43435743043599) (lf 8389566549)) (node (lf 113810124972175) (lf 97318524510351) (lf 7852433491) (lf 3490077)) (node (lf 100615582834823) (lf 31339772715033) (lf 1135030266031145164) (lf 3293523)) (node (lf 12684861589) (lf 127007486189767) (lf 59930564976683) (lf 3441023))) (node (node (node (lf 110511187370119) (lf 1966192) (lf 110511187370119) (lf 110511187370119)) (lf 1400875) (lf 62127843434573) (lf 13872528070710125199448)) (node (lf 97317584773263) (lf 132503030800529) (lf 12617996332616565440534) (lf 3326245)) (node (lf 48932092911641) (lf 33539064487963) (lf 12986944728738332016672) (lf 3473761)) (node (lf 720663361889681550) (lf 7047094345) (lf 62129722712141) (lf 138548129792016))) (node (node (node (lf 13624254603) (lf 136354072559706) (lf 13624254603) (lf 13624254603)) (lf 129204361715851) (lf 132506252353743) (lf 1711438235534458940)) (node (lf 14161191059) (lf 100067639189650) (lf 53332287332377) (lf 3473719)) (node (lf 32437673615379) (lf 103916399665309) (lf 1612345848116068390) (lf 3391851)) (node (lf 88521357598865) (lf 58829979607051) (lf 132507057627309) (lf 1277980))) (node (node (lf 43432789811215) (lf 12685025453) (lf 6107603027) (lf 3227907)) (node (lf 30238650343447) (lf 12685058197) (lf 15101288661) (lf 3195205)) (node (lf 120409073885339) (lf 696393) (lf 13282196222757367775272) (lf 3424627)) (node (lf 30239724216359) (lf 1679437) (lf 132506990739664) (lf 128653464518686)))) (node (node (node (node (lf 4764917767) (lf 123157785346106) (lf 4764917767) (lf 4764917767)) (lf 7046897705) (lf 12322848423038629232654) (lf 13724936103172250435636)) (node (lf 113810124955783) (lf 792729753094504590) (lf 16443416787) (lf 3440927)) (node (lf 118209782145171) (lf 11511308765289616048152) (lf 6510338135) (lf 3424599)) (node (lf 18144022454287) (lf 127008023109831) (lf 1630361895557480490) (lf 83572547584016))) (node (node (node (lf 900812294115631238) (lf 126457662455886) (lf 900812294115631238) (lf 900812294115631238)) (lf 32438747488267) (lf 53331750412305) (lf 136905641238713)) (node (lf 7674638256168252850316) (lf 1080961229026295952) (lf 14430126230) (lf 3244331)) (node (lf 6789122479188201341064) (lf 1414163272303001626) (lf 15101206689) (lf 3162467)) (node (lf 53328528793629) (lf 13490512009) (lf 68727060930605) (lf 102264782405656))) (node (node (node (lf 11476885643) (lf 131956428636256) (lf 11476885643) (lf 11476885643)) (lf 1053937981860438154) (lf 123709085556881) (lf 139104597409980)) (node (lf 14161240211) (lf 4094074931) (lf 103972048137830297449857048) (lf 3277113)) (node (lf 50031738740763) (lf 139100906021021) (lf 127558852821190) (lf 3178861)) (node (lf 123705863938201) (lf 120410416455883) (lf 1974385) (lf 128653330300956))) (node (node (lf 43433863536651) (lf 15906218125) (lf 5839151123) (lf 3350935)) (node (lf 47830836371475) (lf 30239992635415) (lf 16980336853) (lf 3342661)) (node (lf 120409073868939) (lf 1745101) (lf 132506789404841) (lf 3277173)) (node (lf 56628540203047) (lf 5436448781) (lf 1085497268139327664) (lf 100067235512366)))) (node (node (node (node (lf 10134610055) (lf 136351925076026) (lf 10134610055) (lf 10134610055)) (lf 15637749927) (lf 113813078204559) (lf 139104664330421)) (node (lf 1187857) (lf 62125695688721) (lf 1761367) (lf 3211553)) (node (lf 6715326495144419672198) (lf 136901614297257) (lf 6376087631) (lf 3391835)) (node (lf 10551960966121102983182) (lf 963883583378350214) (lf 129758144512202) (lf 102264245534736))) (node (node (node (lf 1812062219) (lf 119861129461846) (lf 1812062219) (lf 1812062219)) (lf 10994520702001000833034) (lf 62128917192777) (lf 136905574121656)) (node (lf 1543675923) (lf 3959857203) (lf 53332287348821) (lf 3457327)) (node (lf 828750302635278472) (lf 846779546229620890) (lf 194620672491619) (lf 3408231)) (node (lf 18143888220177) (lf 1044949476249747592) (lf 139104396091627) (lf 119856968712216))) (node (node (node (lf 86321394720907) (lf 131956831289446) (lf 86321394720907) (lf 86321394720907)) (lf 4094009387) (lf 132505178546321) (lf 8658067569)) (node (lf 117108257235091) (lf 7852236853) (lf 1558297154224275482) (lf 3440955)) (node (lf 85232590957988797898440714) (lf 1532087) (lf 127008761233574) (lf 3285391)) (node (lf 1008894837821505680) (lf 120410282221707) (lf 13577380161132188991536) (lf 100066161770526))) (node (node (lf 43433863667727) (lf 26941189349391) (lf 118211795902611) (lf 3514795)) (node (lf 47832447049751) (lf 1396146124410372118) (lf 16980336797) (lf 3342667)) (node (lf 8043618172539944263818) (lf 56630151028807) (lf 136905372803241) (lf 3187075)) (node (lf 10847144912192706764806) (lf 13758980237) (lf 203417436569682) (lf 1490998))))) (node (node (node (node (node (lf 1204363) (lf 128655075131446) (lf 1204363) (lf 1204363)) (lf 1035923583082487942) (lf 1695823) (lf 8389599349)) (node (lf 87420906365063) (lf 1360113478899384334) (lf 119861130453138) (lf 3375385)) (node (lf 118207768879251) (lf 1515577) (lf 16980385949) (lf 3490127)) (node (lf 10478020867438799962124) (lf 12027664488512367419398) (lf 1117024664621220008) (lf 3359103))) (node (node (node (lf 13356032135) (lf 1835104) (lf 13356032135) (lf 13356032135)) (lf 15637881001) (lf 113813011087502) (lf 66528305946681)) (node (lf 97316511015053) (lf 132503030849705) (lf 12617996333166656897094) (lf 3227941)) (node (lf 48929945346069) (lf 1116994424628740264) (lf 1843297) (lf 3318163)) (node (lf 10805829775) (lf 5973286983) (lf 129207784521898) (lf 128652524994576))) (node (node (node (lf 5033517067) (lf 126458467762266) (lf 5033517067) (lf 5033517067)) (lf 129205167038635) (lf 123709085573321) (lf 1711438235534524524)) (node (lf 5570256915) (lf 3959840787) (lf 66526426882121) (lf 3359031)) (node (lf 32437539397651) (lf 68723570860077) (lf 57731273252903) (lf 3211625)) (node (lf 10625756950164884619280) (lf 58829979639883) (lf 130307900154029) (lf 86871887822876))) (node (node (lf 918828892453707914) (lf 11879686315) (lf 8855446076609772716176) (lf 3162371)) (node (lf 1237015) (lf 12685090997) (lf 14698504347) (lf 3350935)) (node (lf 120407060603027) (lf 1433759) (lf 66527500755017) (lf 3539313)) (node (lf 1482925) (lf 129207314768011) (lf 132507057856689) (lf 119857371365406)))) (node (node (node (node (lf 2617368583) (lf 1523770) (lf 2617368583) (lf 2617368583)) (lf 7046766631) (lf 12322848423588720623686) (lf 8389566517)) (node (lf 113811198713999) (lf 97318524477583) (lf 7852466261) (lf 3522845)) (node (lf 118207768879239) (lf 66524279136297) (lf 1008926177527169180) (lf 3342675)) (node (lf 6936696433977169445004) (lf 113812943986823) (lf 1630362445917470794) (lf 3473791))) (node (node (node (lf 92919001391241) (lf 2031736) (lf 92919001391241) (lf 92919001391241)) (lf 32438747504683) (lf 53331750412361) (lf 13872528070710125199416)) (node (lf 6493974569610265067656) (lf 797232803100295312) (lf 118211661586583) (lf 3162407)) (node (lf 84628054252200188107210760) (lf 33539064422427) (lf 12987084341976450662432) (lf 3490145)) (node (lf 1318945) (lf 7047159881) (lf 62129722712109) (lf 85772107743256))) (node (node (node (lf 10403045515) (lf 138553095848026) (lf 10403045515) (lf 10403045515)) (lf 129205167022219) (lf 123709085573265) (lf 16980549869)) (node (lf 10403111059) (lf 102266662445202) (lf 66526963769417) (lf 3506487)) (node (lf 50029859659795) (lf 139100906021045) (lf 1612345298024710182) (lf 3441003)) (node (lf 123705863954585) (lf 12175256455500821782538) (lf 1080994218401956012) (lf 119857237147676))) (node (node (lf 43433863553039) (lf 11879686285) (lf 5704933395) (lf 3260675)) (node (lf 47830836387863) (lf 16443154581) (lf 15101288653) (lf 3227973)) (node (lf 120407194820755) (lf 178126521466952) (lf 13282196226605859799080) (lf 3473779)) (node (lf 56628003282983) (lf 5436448843) (lf 132506990739632) (lf 131951999451166)))) (node (node (node (node (lf 9597689991) (lf 126456320278586) (lf 9597689991) (lf 9597689991)) (lf 11879653543) (lf 114912858300615) (lf 139104933028053)) (node (lf 113811198697607) (lf 1450033) (lf 14295916693) (lf 3473695)) (node (lf 118208171532423) (lf 101717107974297) (lf 6510338127) (lf 3490135)) (node (lf 18144022421519) (lf 118211393151111) (lf 130307900334283) (lf 85771570872336))) (node (node (node (lf 900812294652502150) (lf 128656685744206) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831894059) (lf 62127843434513) (lf 16712106216)) (node (lf 7674638256168252850312) (lf 1466419) (lf 118211594469526) (lf 3309867)) (node (lf 720660063086346376) (lf 1414163272302936090) (lf 15101198496) (lf 3309923)) (node (lf 18144022437905) (lf 15638077641) (lf 68726792233005) (lf 1245208))) (node (node (node (lf 13624369291) (lf 136354475212896) (lf 13624369291) (lf 13624369291)) (lf 1053944578930204810) (lf 132505178579089) (lf 1056863)) (node (lf 14161436819) (lf 7852171315) (lf 1794139) (lf 3309881)) (node (lf 50031738707987) (lf 139100905971869) (lf 127558852821158) (lf 3244397)) (node (lf 123705863938193) (lf 129206509478091) (lf 70926084186217) (lf 131951865233436))) (node (node (lf 25840603750407) (lf 8707709976289488486540) (lf 6107586579) (lf 3416479)) (node (lf 47832446984211) (lf 1396146674501828646) (lf 14698586269) (lf 3211591)) (node (lf 6862900449933387776138) (lf 14228750536) (lf 136904835915977) (lf 3252619)) (node (lf 56628003266567) (lf 14027432139) (lf 7852548147) (lf 1425454)))) (node (node (node (node (lf 11208351879) (lf 138550948364346) (lf 11208351879) (lf 11208351879)) (lf 12416589993) (lf 114363102478534) (lf 136355885252788)) (node (lf 26939175854089) (lf 11216124826914660876304) (lf 48934106587207) (lf 3277089)) (node (lf 7895918115861830975622) (lf 136901614297241) (lf 6376087583) (lf 3440987)) (node (lf 10551960966121102950414) (lf 1035941177416278150) (lf 129758144512170) (lf 1179664))) (node (node (node (lf 2885804043) (lf 123159664394326) (lf 2885804043) (lf 2885804043)) (lf 10994736874783114616842) (lf 62128917192721) (lf 16712007864)) (node (lf 1812127763) (lf 3557187603) (lf 66526426882133) (lf 3506479)) (node (lf 828750302635262088) (lf 1548349) (lf 1884387) (lf 3424615)) (node (lf 53328528777241) (lf 1663051) (lf 132507057873101) (lf 123155503644696))) (node (node (node (lf 95117487743115) (lf 138553901154406) (lf 95117487743115) (lf 95117487743115)) (lf 7315234859) (lf 132506252353681) (lf 8658067553)) (node (lf 99516339658901) (lf 12416622771) (lf 1558297154224209946) (lf 3506491)) (node (lf 87421711769747) (lf 1532079) (lf 1908841) (lf 3375473)) (node (lf 368681) (lf 129206375243915) (lf 13577312604388730732592) (lf 102265185058846))) (node (node (lf 81605370651179753903570950) (lf 26941189316623) (lf 120410953375891) (lf 3547567)) (node (lf 47832446984199) (lf 12416639143) (lf 16980386005) (lf 3359055)) (node (lf 8043618172539877081226) (lf 56630687948871) (lf 132506789159081) (lf 3219847)) (node (lf 127005338443943) (lf 1712333) (lf 203417436569650) (lf 117659958689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fe63d1829d0ff1 0x219e3cf829d0fed 0x21a62198517081d 0x21ae21383b10845) (w 0x1a42436c06b0509 0x1dec35d46918f12 0x21c60aa819a90df 0x23c439c4450845)) (q (w 0x21de0aa881490eb 0x1ca243cc5610c59 0x21f60cf887b8d22 0x21fe34087870cb1) (w 0x1e1a440c7890e51 0x196439488838f12 0x1b62443c533110b 0x10fc3cc46d98f12))) (q (q (w 0x19ec3a048898fde 0x1de2446c54f1117 0x223e32c88839106 0x1092448c21d0b0d) (w 0xf640044893803a 0x22561c5839706ee 0x1e1c44bc7890ebd 0x111422583769133)) (q (w 0x227633f869a9137 0x196244fc1f50505 0x19fc3c948a18f22 0x1a5a34dc69b0cb2) (w 0x1092451c6bd0ec6 0x43c25c48a586f2 0x22a60aa819c914f 0x1092455c2370509)))) (q (q (q (w 0xec425c48ad889e 0x1cee44b873a915f 0xec41cf844306ed 0x9a41358654912f) (w 0x22ce0ea88269163 0x209441384f11061 0x22de2de85ec916b 0x203a45cc5bd0b39)) (q (w 0x1caa45dc83106aa 0x14da395c7830f0a 0x42c09b48bd889a 0x23063408780917f) (w 0x1c12461c7310e5d 0x116429b47058ec6 0x1c1e3988706918b 0x19e436546bf8d7e))) (q (q (w 0x232643d8530918f 0x232e0b3816b0011 0x1a4c36dc7850db5 0xdbc33a86f4919b) (w 0x111c1bb48cf8d5a 0x14dc28184ff11a3 0x23561ca841e91a7 0x1962468c4ef11a1)) (q (w 0x13fc1bb478d8f1a 0xf8c41048d78a06 0x236e33d86bc91b3 0x208a46ec30705f5) (w 0x5ea46fc8270a2a 0xdda0bdc17d000e 0x2386410817d8882 0x238e3f085231045))))) (q (q (q (q (w 0x23960b781710011 0x1b3a473c7890d8d 0x1b3e34c82fb0cfa 0x1a5438ac77b0e29) (w 0x1c42475c4ab11d3 0x231c34a47118f12 0x178c33f87668d2b 0x1af43b1878e8ecf)) (q (w 0x23b614386bd8cb2 0x1c0a477c67f0d81 0x13e41bb48f18e2a 0x23d616182fc91e7) (w 0x200c3ff84c31015 0x23e63c2878291ef 0x1a9233ec67d0d31 0x1a660f086d30efe))) (q (q (w 0x1ab247dc6eb06dd 0x180233ac1e10cea 0x1c4c33bc6770ed6 0x23f625784268d5b) (w 0x2247fc47f0969 0x240e41089018122 0x1bfa482c2c30669 0x1e1438e46ff8f12)) (q (w 0x1374483c7130f13 0x242e32d882e9213 0x18fc486c57b11ad 0x24461c58424921f) (w 0x20ba489c4711169 0x1c1434b49158cc2 0x20ba48cc413122f 0x4ea48dc8270cc6)))) (q (q (q (w 0x21bc365491d820e 0x126c0c680e490df 0x14c04d418d85da 0xdda176c425083e) (w 0x247e220841f07f2 0x1532423c471108d 0x14ec3f649218ac2 0xa1c451819e9247)) (q (w 0x249e23e84b4924b 0x17c42f783b70b09 0x1fac0a187d29253 0x1cc43c8492b902e) (w 0x1a6e34d819e8f23 0x15023b0c67b0ec1 0xef2496c0570b46 0x168a497c4490ae6))) (q (q (w 0x174a498c26904e6 0xe6421249338802 0xd2411b8336926b 0x24e63bd876c926f) (w 0xfdc1f546dd8dba 0x12c02880ae9277 0x24f62d485ee8097 0x17cc2f784010ba1)) (q (w 0xc9a4a0c227127f 0x192a4a1c1e303ce 0x87c15749458c0e 0x1dac3c286c8928f) (w 0x192c46087689293 0x252e11383bc9183 0x22319c7790c65 0x10924a6c1170226)))))) (q (q (q (q (q (w 0x239c3c0494f8852 0x25463be866691cf 0x254e0f080010d46 0x18c24aac2310472) (w 0x181c3f8495789a6 0x256e3c2876a92b3 0x1cf24aec2370511 0x1fca39ec76b0f0a)) (q (w 0x199c000495992b2 0xec41d046678cd2 0x257e01284248cd3 0xa224b0c6070c01) (w 0x1a1c35d812f013e 0x1b1c36586810cf2 0x3c418884c905f6 0x109c3348422813f))) (q (q (w 0x19a63c286b8825f 0xbea33cc2c305f1 0x11241bb468783ea 0x19fe33f86e08d73) (w 0x255a35dc5390b39 0x7d42a746c78622 0x1b8636c87808d97 0x169a33dc67b0d99)) (q (w 0x109a4abc05500ae 0x14c2d3496387c2 0xa742f1496580a2 0x16f42cf4967887e) (w 0x25ae27a88f292d3 0x1daa4b6c55f0779 0x1d8c3a846698cd2 0x19ee33d87408ed7)))) (q (q (q (w 0x1b243a0c7850e99 0x25be24a84828e9b 0x1db63b6877b0e9d 0xcca4b8c5fd0b1e) (w 0x15cc2f649738cfe 0x15660f5855892eb 0x1bea385c77d0e15 0x13b446846fb8efa)) (q (w 0x25de1f084ea91a3 0x18da4bcc5ab0c99 0x69c29b497b8abe 0x25fe188882e92fb) (w 0x1f824c0c8ff0011 0xe2c25c498386ca 0x261e2498376930b 0x262e4c28989896a))) (q (q (w 0x1cfa4c6c5ab0bc1 0xe54213473f8ef6 0x208422388e08ef7 0x263e027842291c3) (w 0x1f324c8c4ef06ed 0x26421149938692 0x265e4c28820932b 0x23844ccc38b083d)) (q (w 0x254481499b9042 0x18dc41749039042 0x20924cec6050c0e 0x2366289851711b2) (w 0x17b42f882230b09 0x268625d8822933f 0xfe402b84e707d5 0x208428e882489cf))))) (q (q (q (q (w 0x208a4d1c3d707b6 0x148427489a5896a 0x13a602b882107d2 0x146c4d3c98b1045) (w 0x268c27483e1104a 0xfe41f544e789ce 0x208c27184b489d3 0x268e28e8521104a)) (q (w 0x11ec23f88950971 0x22564d18821096a 0x27c17d886f0505 0x192a04fc0f10622) (w 0xc1c30282fb11ce 0x27c417863f0c6e 0xe341d9882903ea 0x14d41bb8349084a))) (q (q (w 0x135c32b84ed116a 0x8dc07881af0a2a 0x1ff43e6879f0f6e 0x7440e7880f0fee) (w 0xd841b383650396 0x208c46f88e3035a 0xf841ea882b112a 0x27e4d1882109ce)) (q (w 0x146c41183f91315 0x268c410809f104a 0xdc41ba891e813f 0x208c4c5809f083a) (w 0x25f2273c8250a36 0x138c25988e30832 0x106604f841d09ce 0x20943f0847f1205)))) (q (q (q (w 0x12ec273c5130a32 0x107420c88df104e 0x208a04fc09f080e 0x268c41044198972) (w 0x169c415409f813e 0x21be11b880e883b 0x261a44ac8e1083d 0x13b444a48e7915e)) (q (w 0x148428d8821104a 0x27c25c882311be 0x18fc1758620912b 0x14944cb491f8c6e) (w 0x12d24c5c7e111c6 0x13b44c8499781aa 0x268e1b287fc9323 0x1a043b486010586))) (q (q (w 0x195c1a4864b0f02 0x1da61b0880e8d03 0x12d4234899d0d02 0x22541d984f30f9a) (w 0x13b427783771316 0x25f64be84228d03 0x1a0441185211042 0x13b427783771316)) (q (w 0x2094293809f116a 0x262e0d384228d03 0x208428f897d0fc1 0x1a0604f86810a3a) (w 0xace15a81e30565 0x13b4412851b1349 0xec41ff83770926 0x262215ac8950d02))))))) (q (q (q (q (q (q (w 0x13aa340c38b07fe 0x2394340842309ce 0x27c28c87e1072e 0x145c4108513104a) (w 0xad446f8895104e 0x236404888fc813f 0x208428c87e1129a 0x13ac04f88270a2e)) (q (w 0x1f844a688d902e2 0xad604f88270a32 0xe2c25884e31335 0x13bc2768377080e) (w 0x14ec41544e7856a 0x180244ac8290d03 0x195c16183491182 0x23041db899c9183))) (q (q (w 0xd840d2880f0a6e 0x149c26b88b508d2 0x13b41bb84f30f9a 0x4643fe82b509de) (w 0x139c41085250fc2 0x69429b48c1813e 0x12c41d888d9813e 0x208429287e11182)) (q (w 0x13b4277837709ce 0x87c19242b5856a 0x13be33d82fa89cf 0x23643f048c18a9a) (w 0x209428988270a3e 0x181431b48d9856a 0x12124bec55f11fb 0x89c2c149898926)))) (q (q (q (w 0x12c24cdc6370c76 0x147446c88e10926 0xad44128513104e 0x178c39d854c9353) (w 0x88c31f473b8cae 0x26ae1b387f68447 0x158441784990c6d 0x219c0fa873b0abe)) (q (w 0xe5441483670fee 0x113441689a906f2 0x236421488e1089e 0x209c3f081190ffa) (w 0x1474289851f1042 0xad604f82b5104a 0x27a39dc3e709d5 0x14dc15a88e3034a))) (q (q (w 0x237c29084ed11c2 0xad4411851b104a 0x5f6223817c813f 0x107a15ac8db0509) (w 0x1d9c36048d9889a 0x44a886ea8d83 0xb044a946eb86de 0x124c25a47678572)) (q (w 0x238e22c837691bf 0x7824a8c3ff0a6d 0x197c41848cf919e 0x26b621f85329353) (w 0x107a3b2c7310ec9 0x89c31d49af87c2 0x1ac3cd49b18c6e 0xfe427547f58fea))))) (q (q (q (q (w 0x148c077819a9367 0x26de3c28692936b 0x220e32c88830c61 0x221429749b98c0e) (w 0x26f63c4878a9377 0x197c4dfc65909b6 0xf2437549c18a26 0xec42ad43c18782)) (q (w 0x100c2e843c9876e 0x165419886029387 0x271e2d5858e938b 0x272600d83b5006d) (w 0x15c42f949cb844a 0x1c764db871c939b 0x26de0aa84df10e2 0x137a471c45311c5))) (q (q (w 0x270a4e7c3c7028a 0x270e2f985ed04e2 0x136c3a887630e41 0x21ec29947518b2a) (w 0x27460a1819a8ec7 0x26d407784c511d5 0xddc23d83e891d7 0x12ee1ca84ba93a7)) (q (w 0x1dc24c7c057131d 0x275639185fd0e62 0xf5c4ebc5c30b39 0x1cbe3b2872e93b3) (w 0x66a3b2c69505f1 0x10cc2ed47638ec6 0x277602e805a93b7 0x277e10085750aad)))) (q (q (q (w 0x81a4f0c42f0a65 0x1e4438b49e3842e 0x279625587918cb2 0x1e2a4f3c78b0cb1) (w 0x1e0e32c87830f0a 0x1bd41b747858c8e 0x1e2e3c086488deb 0x14aa4f4c5e50c6d)) (q (w 0x1c5a3c3c7871102 0x3f44f247178e62 0x279633f87929103 0x1b424f5c6590672) (w 0xbe43c986d18dd2 0x3c418889ed8cb2 0x12c401284b493df 0x108c010841e93e3))) (q (q (w 0x27d61a4833493e7 0x12c24fbc6d105f9 0xe824fcc9f1073e 0x21e24fdc41f13e6) (w 0x3f40cd488f911e 0x226644c865893fb 0x18fa4ffc5610a91 0x28062bc85570432)) (q (w 0xe72377c6ef06dd 0x280e2aa8557004e 0x1572502c3990ab9 0x18da448c5551122) (w 0x55419c4a078ae2 0x282e1eb89fa9413 0xdba506c15509bd 0x83c2b746f38de6)))))) (q (q (q (q (q (w 0x1962507c5490a9e 0x1cc439147878f0e 0x28460ba84ea8e47 0xbe24f2c9e50cb1) (w 0x1641f44a1381fa 0xcd250ac59f0b3a 0x26f426e49e593ca 0xdfc20749bd8cb2)) (q (w 0x28661bf8868942f 0x17b250dc3950961 0x1b40ce4a1d8ae2 0x1b448c819c943f) (w 0x21e633088789233 0x24ba510c107124d 0x198c363492f871a 0x21c628f88708d8f))) (q (q (w 0x26b2511c51309bd 0x144c4dd49ad8cca 0x23ae28c88ea944b 0x24623b1c5190ec5) (w 0x19c400049198a4a 0x19ce33980008ce3 0x2335c66b0001 0x19bc000466d8cda)) (q (w 0x19be35181e08003 0x782351c6a503c1 0x1aa40f046a58d4e 0x78635581e08d4f) (w 0xdba354c6ed06dd 0x1e4c32c436f8de2 0x19663c786588d57 0x1a3a346c7310d19)))) (q (q (q (w 0x1df439a468f8dd2 0x1abe3be86ae8dd3 0x1a8a335c77f0cd5 0x1dfc35446a38efe) (w 0x19b63bb866c8d53 0x1bba352c7770d49 0x1d7400046ed8eee 0x1a9e3ae86a68003)) (q (w 0x1a821b7c75d06dd 0x1c9c38646a18e4e 0x19c639386708ddf 0x19ca378c7270de5) (w 0x148c4fe46738dce 0x1bce28f89b68dcf 0x2892386c0551259 0x6e447547278cbe))) (q (q (w 0x1cd629188808e63 0x27d23aec3c7142d 0x6410347778296 0x1dfe20185f08efb) (w 0x159e2b38569119d 0x1b9a3c7c8990bc1 0x17244cf4793828a 0x107c02983ea9103)) (q (w 0x9c42e848eb884a 0x19ca496c5ed0be6 0x67c4dbc0fb01ea 0xe041bd86ea93eb) (w 0x285e339873893fb 0x156a512c05104a9 0x5144da4a2783d6 0x1e3e2d5878e9453))))) (q (q (q (q (w 0x66a515c1110969 0x2462516c8a10cfa 0x24e438149198366 0xf02518c5fd145f) (w 0x1e0c3254a3388ee 0x136c3918742946b 0x28de1e3837f0a92 0x136c2fe858b0c8d)) (q (w 0xe84212458b91f2 0xfac51cc0530006 0x17e426e4a3b93f6 0x174a51ec64b0eee) (w 0x16742d38a3f84d6 0x290e07384b89483 0xf02522c0f10951 0x17f2523c38106f6))) (q (q (w 0x1d22524c5390c0a 0x19cc3a54a4b8de2 0x293e2de8a14949b 0x16e43acc6f10eb1) (w 0x285c29e45b984ca 0x29460878008942f 0x7a2529c8990bb5 0x1be41c44a5585ce)) (q (w 0xf8452043898ce6 0x29662b88a0294af 0x18ea52dc4690969 0x52c51e4a5d8c0a) (w 0x297e49c871e947b 0x16724eac9d509b5 0xf1c4df4a6187f2 0x1e1e2198786937f)))) (q (q (q (w 0x1be2531c2150ad5 0x42c25a4a658ce6 0x1424285837694cf 0x29ae29c860294d3) (w 0x7a23adc6750eb5 0x29be1568a6d8556 0x1212538c5ab0c8d 0x29ce25c84b101a2)) (q (w 0x15cc2aa4a758722 0xdcc53a4a778722 0x29e629c85fe94eb 0x12d253dc0e70969) (w 0x14f42ff4a7d834a 0x2a061c8855494ff 0x2a0e1d983b10bd9 0x2a162f883b70bdd))) (q (q (w 0x229a543c10b0971 0x44425c4a898736 0x2a361c8855a9517 0x18c63168a630c61) (w 0x14f2531c35703d1 0xf6c2ce4a8f8e6e 0x1041e94a918b7e 0x2c2549c413081e)) (q (w 0x11fc00443fd87fa 0x2a5e1bc84b8952b 0x29c254cc6750e95 0xbc1154a718c0e) (w 0x15741d985568457 0x2a761cd84b89537 0x66a54fca830961 0x16f454f48c99192)))))))) (q (q (q (q (q (q (q (w 0x43c0838008953f 0x2a8e2d485f49543 0x176a552c37f094d 0xec45394aa78b66) (w 0x157c5514aa986e6 0xdc42b9892c9547 0x2ab60738a5a9557 0x14fa557c4690c01)) (q (w 0x16f445b8a150ae6 0x4fc06580e49563 0x13dc1bb40cb827a 0x100c51f4ab389f6) (w 0x8fa51fc59d0b4e 0x2a7255ac6a50d6a 0x22142984ab7822e 0x2a4c37d88fa910b))) (q (q (w 0x2ae6525856c9527 0xd24298872b0c99 0x155401382048e57 0xe4425c4abb8aae) (w 0x2afe183863a957b 0x15c45038495123d 0x18fc17f8aba9583 0x12b2561c5571402)) (q (w 0x1672562c47501ea 0x15ec1bb4ac78b7e 0x2b2e2bb85549593 0x14aa540c5771501) (w 0x126448f4acd897a 0x2b462b88a07159f 0x2b4e1b9857b123d 0x295256ac6210c75)))) (q (q (q (w 0x2b5e31d89b11262 0x2b0a56cc32303d1 0xadc1824ac38ae2 0xc6431c4adb860e) (w 0x19c435946398c32 0x275e1ed89d68d67 0x2b7619e847f0599 0x2b7e1b983b7123d)) (q (w 0x17f22d2c53f0b49 0x1532570c78d1272 0x2b9631b8ae38abe 0x7a2573c6170c6d) (w 0xc7431f4ae9863a 0x2bae10f863e863b 0x2bb62de857d0bde 0x2852577c02f0279))) (q (q (w 0x99c1574af186e2 0x160c0f2862095e7 0xd5c1ac81e895eb 0x28ce2368a3295ef) (w 0x1e44552c4711549 0x2be615585f48f23 0x1d4a57dc0ed0335 0xffc1bb47539186)) (q (w 0x2bfe18f863a95fb 0x1952580c063015d 0xd2451e4b038b96 0x2c161ca8554947b) (w 0x1522583c26b04a1 0x2c2e1bc8b098a76 0x224e1cb88930971 0xddc586c6171335))))) (q (q (q (q (w 0x2c361b98b0c961f 0xf42588c0850011 0xdda1e8c8fb0df6 0x131452246fb8c2e) (w 0x2c4e1f08a3e948b 0xe84012801b0275 0x183c15d85fe962b 0xdcc1c58a72962f)) (q (w 0x2c6e02884229633 0x107a58ec3e50b4e 0xf5c5634b1f871a 0x36606e80d8958f) (w 0x143a06ec6a90ded 0x7c42a546f786e6 0x3f40cf41f18ad2 0x2c8e1df84229643))) (q (q (w 0x108a592c3790a91 0xf5c4394b2787ca 0x2ca61fd85ec90e7 0x1ae2595c3d7083d) (w 0x15ec49646b98886 0x2662596c3770892 0xdc45054b2f8892 0x2cc610f85f29417)) (q (w 0x261a594cb291259 0x1b141644b3387f2 0x1b162bb86368593 0x24b259ac2b70c05) (w 0xde41ea85490abe 0x253a1eac4250846 0xe64213494f86f2 0x2ce611d8594966f)))) (q (q (q (w 0x156a502c2031409 0x18fa59dc2030732 0x2cfe2bc8b3d8646 0x812565c38d1595) (w 0xc7c1b44b41842e 0x2d1620083769687 0x178a5a3c3750b9d 0x1cbe21f89ad0e5e)) (q (w 0x12a21c7c38f0849 0x57c0d64b4988e2 0x2d3623884a69697 0x11c426d89070959) (w 0x2d3e27184b0920f 0x17b45a8c64f0c6d 0x18ea5aac57b16a7 0x19fc19b4b578c32))) (q (q (w 0x2d6e36882fa96b3 0x195233dc67b0a91 0x52c26e4b5d84e2 0x2d86068800896bf) (w 0xe5c25c4b638046 0x109c22283ea96cb 0x2d9e1a4864c888b 0x19ca5b4c6071015)) (q (w 0x19c25b5c14d02a2 0xdda5b6c14f02a6 0x16ea282c5050a02 0xf5c43a4b6f87e6) (w 0x272c114863e90eb 0xa3c5a04b719392 0x24c213428f803e 0x100620085a29683)))))) (q (q (q (q (q (w 0x24265a684711211 0xfa25b9c1ff0aad 0x169c5bac59f07f6 0x2d411089c896ef) (w 0x87410449c98162 0x189631286468413 0x6725bcc26d0be1 0x1f1a5bdc1450a3e)) (q (w 0x2b3c31b4b7d8382 0x247c57a899a959f 0x1cf639e85fc95eb 0xb325bfc6050c79) (w 0x252417d4b8185ca 0x18fc30283070bfa 0xa8c49449498c6e 0x1b041434b8383c6))) (q (q (w 0x13ac2498afc8d83 0x24ee49d8424970b 0x8125c3c5b10c91 0x2e262aa855d043a) (w 0x4e25c5c2c305ed 0x125c09c4b8d81b6 0x25449a4b8f94ce 0x2e4e20185d29723)) (q (w 0x2c1e2d38b070b39 0x2e125cac3950ab9 0x109c2118b978762 0x2e6e0f583c89733) (w 0x180a5cec3951711 0x7bc4a94b9f88d2 0x100c2874ba183ee 0xb0c3004ba38caa)))) (q (q (q (w 0xefc2d485a2974b 0x37606e8386974f 0x15025d4c8ef0505 0xe5425c4bab87ca) (w 0x2ebe4c28376975b 0x15725d8c3b30971 0x120a00fc01f0042 0x28465088bb38926)) (q (w 0x2ed600180070241 0x10925dbcbb309d5 0x11244968bb98766 0x2eee2b88556925b) (w 0x2ef615c83430665 0x2efe29b850102f9 0x108a5e0c17d0a6d 0xe3446b4bc387f2))) (q (q (w 0x2f1e1d983a0978b 0x17b25e4c53b0bfd 0xfec2d34bcb8af6 0x1f43cc4bcd8b3e) (w 0x1ac3d04bcf80de 0x1a6a5e7cbcf0fc6 0x3f42544bd180fa 0x1f840dd879e97a7)) (q (w 0x50c3e84bd5904e 0x2f662e0859e97af 0x2f6e0d780b917a9 0x20825eec4330821) (w 0x2f862ed8bdf8866 0x1aaa4edc66513b5 0x1f43f0497392e6 0x19c435b4be39042))))) (q (q (q (q (w 0x262211ec23d17cb 0x126430f44e589ca 0x20925f4c65517cf 0xe640144beb878e) (w 0x2fb654d839c8053 0x2fbe414837f1045 0x4da5f8c3790ab9 0x17142cf402d805a)) (q (w 0x20e25fac24317e7 0x121241cc435087e 0x2fde25c839f06e6 0x1ebe3ec84d30f5d) (w 0x2fe642684d30f79 0x17ca5fdcbb10b09 0x35c1674bfd91c6 0x30062de85ee97ff))) (q (q (w 0x1442601c3c7081d 0x14ec4024c0592a2 0x173e20185ce980f 0x1442125c24b16ed) (w 0x19525bbc37106e6 0x27c408e45cf8b9e 0x20c0044c09896a 0x116c1bb4c0b8112)) (q (w 0x25ac287445588aa 0x126453483ff11ae 0x118e1ba84628a1f 0x14c2606c21f0bdd) (w 0x15842ee4c0f8866 0x304e01881369823 0x2aae1b988e31555 0x17ba287c50f0ca9)))) (q (q (q (w 0x15442584c158ae2 0x18641a78654982f 0x2cc62be8b309833 0x137a60dc5bd0ca9) (w 0x11741bb4c1d878e 0x1cf639e8548983f 0x12145398005073d 0x19742d58a529843)) (q (w 0x308e11b859094a7 0xa1a2bcc5790aad 0xf842114c258d7e 0x26a64d48826984f) (w 0x195c514887b0a59 0x223432c452d898a 0x11c45af46578a76 0x22361db858690f7))) (q (q (w 0x28a626184c90f7d 0x28a43e284c510ad 0x20fc26987ba8f8b 0xb961728bfe907f) (w 0x1f163e2883f1085 0x20fe25883b313f1 0x2f3a421c4950909 0x24b242bc44d08be)) (q (w 0x15f449f492d86e2 0x2bee0d88afa9453 0x2ffe25883b30c7d 0x100255cc37b1571) (w 0x37c09f440187ee 0x4fa615c3211853 0x1392616c5850776 0x147c50644e581aa))))))) (q (q (q (q (q (q (w 0x263632e898c941b 0x2512617c4491795 0x19744bc49458cb6 0x2f4e2918bd292f3) (w 0x273a5a4c51b1691 0x14743ae49cf8a3a 0x287e2928a1e8ebb 0x22a2566c5151599)) (q (w 0x147455248a98a3e 0x2b162918ac4954b 0x303a590c5231641 0x14743c84c0f8cca) (w 0x2f6e0c88bda8f23 0x28a2296c1b10a59 0xdfc55c4a2983c6 0x223e330888e9573))) (q (q (w 0x1e1a4dcc65b1371 0x19945f047878cca 0x148e29189f497c3 0x2b324fac521146d) (w 0x14545224a378cbe 0x2b3628d8b4c948b 0x303a5a6c51717b9 0x19845384bdd8a2e)) (q (w 0x1e1e28b878694e3 0x1caa4dfc51d137d 0xdc4558472b8cbe 0x242628d89089563) (w 0x104a483c51b120d 0x14541bf843500de 0xc00281768a2b 0x303e1548bfc82ef)))) (q (q (q (w 0x2e62618c53b0a95 0x154c1044c3387c2 0xdc42e84209804e 0x30d61bf854c8ba3) (w 0x161261bc3f707d1 0x16409745d18ba2 0x6fe0df87cc9873 0x161e2ab8a9b0b0d)) (q (w 0xc4a61dc4330825 0x219261ec6a30da6 0x942432c85f0ac2 0x30fe2cf859d00b2) (w 0x1ba633786e914fd 0x20ca53fca990ad9 0x2512419c7a3086e 0x2f342e94c418692))) (q (q (w 0x21ec45a4bcd8b3e 0x2fb65f6855c90f7 0x310e00183e5025d 0x1652622c3c709c1) (w 0x33c0bc4c47878e 0x31261dd803682f3 0x2ca202c40500cd 0x2f9c5814c4b811e)) (q (w 0x313e24a8620989b 0x18ba57ac49915e9 0x25c59b4c518ac2 0x28ae2348a2a812f) (w 0x2d2259bc4371319 0x2d1c30f44c98992 0x18ea30fc5cf17d2 0xedc31f4b478c2e))))) (q (q (q (q (w 0x315614e879898a7 0x25122e8c5d1127d 0x1f3a3c1c65b0f06 0x674454893f8286) (w 0x308c3b685fe98af 0x2aea3b6c2c30a76 0x19a41414c598ae2 0x55449f46698bfe)) (q (w 0x308c3a682f6927f 0xf1c379474d83ea 0xb0c29d874c8de7 0xfc42468a4a8e9b) (w 0x17fc1d482130ade 0x152c2a785950c06 0x14ec11b874d0506 0x1b343b5888b11b6))) (q (q (w 0xb0c17b86c912b6 0x18d458146c983ea 0x3f407687ba8e9b 0x23060fa88c08f77) (w 0x292e3fd8237100d 0x26ea62dc6631109 0x20543da866309a6 0x198c4434c5d813e)) (q (w 0x52c0aa87c698bf 0x318e0a287ca98c3 0x1eec3d980ef0ffd 0x6dc0dc87a28f67) (w 0xa1445188a88f77 0x228e0fa8b8a8fff 0x319614286bf0821 0x1aaa3ffc06b0ffd)))) (q (q (q (w 0x11442f94ba99752 0x31a632e865898cf 0x2fca635c0fd05f5 0xb0417e4bf3848e) (w 0x83416d81e098db 0xc8418c811c98df 0x246a08ec0070006 0x2492638c9a90c32)) (q (w 0x1942864c7380fa 0x11c45d24c75831e 0x31de433882c974b 0x22ac40381f510b5) (w 0x87c1584c79850e 0x31f61bf841298f7 0x67263fc1cf0a6d 0x1ffa640c15500d6))) (q (q (w 0x181c44747ff846e 0x2a9e21c8aa69907 0x169a642c2591799 0x133c4f04c8787ce) (w 0x3226117867493c3 0x19d2312c6250a55 0x63a645c30f0616 0x1a42124c8d80ba)) (q (w 0x32460458934991f 0x1642591c0691645 0x7c5f64c938ed6 0x32561f18b62803f) (w 0x325e04283e30845 0x15e264cc1510ccd 0x2d6435541ff83fe 0x24f62af893c8af3)))))) (q (q (q (q (q (w 0x11525acc44f0a6d 0x31fa64dc5370a02 0x163426f4c9d889a 0x10fc2984c9f8c9a) (w 0x115429b4ca18cba 0x329607c86669947 0x1baa653c22d0529 0x124405e800d0756)) (q (w 0x14c432583f50076 0x6140ce819b0a5e 0x19f44618781030e 0xcd436f86d90d1a) (w 0x197c28c83490286 0x2f638e89ce8077 0x18520c3ca8512d5 0x1abc33743f5891a))) (q (q (w 0x18563028aae8923 0x19ba346c57b17f9 0xb0c4f246af868a 0x273e3308c508db3) (w 0x15ba557c37915c5 0x2b8e2a5854f0752 0x25da5fec5770c7d 0x7b417b4c5188d2)) (q (w 0x66417e4ca9861e 0x53464c4cab8512 0x7b4656c66f1933 0x2ef4655834703e6) (w 0x1b4447789eb0666 0x254a657c6ab0cfe 0x3cc6524cb1861e 0x32ce267852a994b)))) (q (q (q (w 0xdda4b9c23712e5 0x185c35c4cb58b92 0x17fc1fa8602996f 0x32e61e4897487eb) (w 0x78429e860b0bfd 0x1c43384cbb8e6e 0xeb42b64cbd80ee 0x98413285e10bba)) (q (w 0x15b62de85f084c3 0x17ca3f2c7b30fc9 0x1545cc4cbf889a 0x168a660c5a712ca) (w 0x2b22661c26704e2 0x17362f885f30b9a 0x173422bc457183d 0x2b2611b83328b9b))) (q (q (w 0xf4c1be842f081d 0x2d21e9c6fd0dea 0xb9c32a4c1f80c6 0x14ec3014cc585d6) (w 0x3326018813a998f 0x16ea665c45d12e9 0x18642e7475b8eb6 0x333e6658a68999b)) (q (w 0x1652668c31f17f9 0x334e29d89e70e82 0x22a266ac74b15c5 0x75c29b4cd780fa) (w 0x2c8c2c94cd9889e 0x337618b8c2899b7 0x209266fc3b9026d 0x14ca670c8310e4e))))) (q (q (q (q (w 0xde42ad487d90fa 0x19b4344815c99c7 0x3f43b286e682bb 0x171e2e385a28cdb) (w 0xddc344c5810c7d 0x9cc1368c148ecb 0x339e12385c699cb 0x1f843fb8be30d35)) (q (w 0xeee1dd803499d3 0x20e43d084330f51 0x15f415685f28f43 0x25fc3db483988a2) (w 0x1ecc07887b092ff 0x1f40cf4ceb893a 0x18ea677c0ef19db 0x33ce30c8cf18642))) (q (q (w 0x128639184a109b9 0x23b244cc8990bc5 0x85c55d48ed83ea 0x22842508a2c99eb) (w 0x1bc3cf44a19376 0x33e61438cf79042 0x128205ec0bd16f5 0x55451644a182aa)) (q (w 0x7d46128c7c99f7 0x33f62b8863e984b 0x20f641e80fd1001 0x16e267fc67d16f5) (w 0x3406323864b07e6 0x307a681c32103d1 0xfbc26f4c1f8556 0x34164f388850f12)))) (q (q (q (w 0x43404582030051 0x114460f40298056 0x341e0aa87fa983f 0x2bba684c0df0269) (w 0x15fc6334aef8636 0x5940044d0b855a 0x1740584d0d82d2 0x91c2e082769a1f)) (q (w 0x28cc26e427780c6 0x10bc6594d1189be 0x30d60fa8c34885f 0x4e2659c60519e1) (w 0x11c43014d1381c2 0x86c3be4d158586 0x55c0ac86708efb 0x22ee45d87cc9a2f))) (q (q (w 0xc523b2cb0d0ec9 0x11ac37546998d32 0x19cc68286f48dd7 0x1c403b81970332) (w 0x346e0da87cc9a33 0x1372504c2371411 0x64e2388b490326 0x30c268ec26703d1)) (q (w 0x32043d34d1f83ea 0x1e5a690c8190fda 0x1fba3cbc1b50376 0x22a43f94c5598aa) (w 0x2df43cc4d23903e 0x1f43ef47978f2e 0x6d44e84b7d9022 0x349e0d987d09a4b))))))))) (q (q (q (q (q (q (q (q (w 0x308a690cd211091 0x1f4e3e98d298a76 0x1ec2695c1b90f6d 0x1ee43de87b519ae) (w 0x1ef626289ba8f73 0x34b63da84d31039 0x34be0dd81c30f61 0x34bc3cc81b90f29)) (q (w 0x63c24d80e28f2b 0x34be1f08b0681c7 0x310a698c5bd187d 0x10cc4434d3392ca) (w 0x213e691884e9a6b 0x1ebe6968d250f5d 0x235202fc05f0165 0x223450d8a75192a))) (q (q (w 0x161c1ca8b051122 0x21f6219887c8b0f 0x18ca446c24f0b4d 0x2d742e7463390fe) (w 0x22462b086328b9f 0x259a46ac29903c1 0x9c10349678ac2 0x22662b08898804f)) (q (w 0x1f3a397c29d0e5d 0x1e123e7c9d110e2 0xf6c51f4b5d8b56 0x207662e881c992b) (w 0x2bc05a83b9006d 0x31261148c4898bb 0x31da202c2750809 0xbc46754c7784f2)))) (q (q (q (w 0x31f62908c7c99d7 0x2d7a601c51d1805 0x14946394d238a26 0x2a9e32e8aa698e7) (w 0x30424f0c51713c1 0x144c6504c118cc2 0x10be331842e9943 0x259a13bc2ab04ed)) (q (w 0x79c62649678cc2 0x1a361b9868c989b 0x33ba692c1d31935 0x146446445218a42) (w 0xee0da803a8a33 0x28d20efc1df04c1 0x14945e842618cbe 0x21ee04f887a8a4b))) (q (q (w 0x18920c9c51b0325 0x309c1ea451b8cc6 0x189633189e087ab 0x192a217c517085d) (w 0xd4413b48c98cbe 0x278628e8c1c84ef 0x1e3a28fc51f1901 0xaac2e6478f8cba)) (q (w 0x98628982608b9b 0x3442289ca911929 0x145c1e9451d8a3a 0x118e1b9846287a7) (w 0x1f5228bc26b03d1 0x52c3ea47d38fa6 0x1e244ad858a946b 0x2f4627688e28b17))))) (q (q (q (q (w 0x30763f781b10fad 0x2f32640c43718f9 0x41644c9584e6 0x17462e889288593) (w 0x1e5c3d18d270fd1 0x1f0e60e87c28f2f 0xe1a494c3791485 0xa342114c1d8df2)) (q (w 0x8742c34cef8b4a 0x8765828b95175a 0x161e1a481430669 0x2dea582c8df08a9) (w 0x204c3e5879d00d6 0x318449f87e69a23 0x344668887de9a4f 0x31f269bc1bb1359))) (q (q (w 0x34ac3f04d398866 0x86e10d82069a77 0x1e7a641cc831061 0x2f8c14441c38386) (w 0x20a4641882c9a7b 0x320c26987b69907 0x98630382609a7f 0x180431781eb15b5)) (q (w 0x20c42b089210c0e 0x256c43f87791052 0x20b43c6873f13ce 0x12e425a837908d2) (w 0x320c26188230222 0x2146214adb9a7e 0x25ac22584209907 0x2141f184eb095e)))) (q (q (q (w 0x23ce1c588f29a7f 0x34fc4108be310f9 0x1cbc3cf8cfb104a 0x1edc3f0856109a6) (w 0x47c0738829101e 0xd743fb8adb06ca 0x130c4dd411f800e 0x47c088872f9046)) (q (w 0x21f6269852e823f 0x2484060828113d5 0x132c26780dd1a32 0x335c03b852f0986) (w 0x1ca433e873f1152 0x21fc450878d1a0a 0x1f84412815519f6 0x3763fb8829101e))) (q (q (w 0x29a269fc085164d 0x350e0588d418062 0x3761ae836501b9 0x2f8c41087071875) (w 0x11ec1bc88f31142 0x130c41184b50972 0x47c1b280dd1376 0x29a206ec7f715b6)) (q (w 0x1740428d430896 0xde45218bee823f 0x20840d084330826 0x5543e6811f17c6) (w 0xd9469d87e1036a 0x19f438389670f3e 0x209443f88a10ebe 0x6bc3fb8829101e)))))) (q (q (q (q (q (w 0x290e0e187b6823f 0x6d461dc4fd0f99 0x37408f83650fc2 0x40206ec35d15b6) (w 0x21f400086850942 0x19f4454807700e2 0x33ec43f88a10e52 0x1edc08888fe8203)) (q (w 0x47e26184d31046 0x1f8408088251376 0x203c3fb82f106ca 0x63a080c0090176) (w 0xc6c0f4806306b2 0x36c6a08135062e 0x1f8408281b50f9a 0x6bc1b28d3b17aa))) (q (q (w 0x2b6c29380090202 0x4d206ec0dd06ba 0x20aa080c0db03a6 0x208469f84211616) (w 0x158462f8d350852 0x107209ac78d0e7e 0xde42a485390a76 0x208c3db81110972)) (q (w 0x1e7c09a84c309a6 0x1e343af873f12ce 0x20a42b087f710fe 0x4d602b804f00aa) (w 0x26ec20ec4c31349 0x4d400480cf01aa 0x22642148d42826b 0xa6c14c8c3c8d0b)))) (q (q (q (w 0x18cc44782db0d0a 0x1e7c092856105e2 0x1fdc43f875f12ce 0x28ac26e46859052) (w 0x1c8c34284c31046 0x6d43e681af1142 0x6d43e6816b104a 0x13c1b28d3b0fc2)) (q (w 0x12609a81410092 0xc12342c4711a45 0x34ec0bd81010436 0x34e06780d306ca) (w 0x59c0bdcd1b0fc1 0x34c3cf416f82de 0x18cc3af830712ce 0x35420e816f10fe))) (q (q (w 0x4d40248009019e 0x1263fb88290ac2 0x34e4f1821b0165 0x2b6c1ae804901b9) (w 0x1ebc3d84049905a 0x2fe206ac0e70222 0x4443d88d2d10e2 0x13f406a40dd81ce)) (q (w 0x12206ac8a10cfa 0x74c0c7404986c6 0xd94646817a826b 0xb3c17082e3035e) (w 0x2094622882082df 0xc4058421b9056 0x1c8c52d84dc8f5f 0x124417487d9142))))) (q (q (q (q (w 0x16602c8b1a8093 0x20aa44cc471198d 0x20c2515c8290cae 0x33ec3f04adb8e4e) (w 0x2c2e0738119101e 0x22a42ca8b231041 0x1f8411b853b19ae 0xd9458dc80f1056)) (q (w 0x279c3a088a10cfa 0x20a43fb8c5f0852 0x37608c80dc9647 0x134c06e89890839) (w 0x19f43978b231313 0x2c8e1ae80071142 0x2c2c5fbcbf70969 0x1c62f8429163a))) (q (q (w 0x228433e89890a7e 0xd74591872f000e 0x28243f9472f86c6 0x22041bb498990c6) (w 0x33ec0608d189103 0x19f44c487f3109e 0x213e355867f1142 0x1ec63d88a211101)) (q (w 0x10a41b28b1b1051 0x19f443f87290a66 0x1fdc4f387411142 0x25642c5488186ba) (w 0x213c43e81550fda 0x1ec4004458b93ce 0x221443e842902aa 0x4ec0e989468f63)))) (q (q (q (w 0x17cc06687d3026e 0x12143dc85a90b96 0x2c645418bb1076a 0x1ec425c83731552) (w 0x11a469183650b16 0x133c41180dd083a 0x220426184d30996 0x19f43918741101e)) (q (w 0x1cbc02488a113ce 0x2b6a2c5c35d0fee 0x9a462647b18986 0x1fca3dccd3112d2) (w 0x2704270881f02aa 0x11a41b28b07077e 0x19f439180dd083a 0x1ee43d888231142))) (q (q (w 0x1ee456d84d30a7e 0x162c1ae872f0a7e 0xfec4cf40dd8092 0xfee475841f06e2) (w 0x1fda06ec36301b9 0x17045c1458b86c6 0x37606e88248e5f 0x1ec64b482691a61)) (q (w 0x191a0c3c653030d 0x20ac1f3859d0b52 0x10742348ae10a76 0x208c3db80090222) (w 0x26ec26184d3023e 0x1e0441886070a7e 0x191e06e882910fe 0x23cc1cf85a91505))))))) (q (q (q (q (q (q (w 0x107425c8c2308f6 0x203c41580d50a76 0x1ee44f387411052 0xd943fb80490a7e) (w 0x26ec26984c31046 0x35606e835d0c8e 0x35206ec3b50275 0x2fbc41040d586c6)) (q (w 0x1f4e35c841e8c8f 0x15e02b804f025d 0x203a06ec0dd0741 0x213e41588291a52) (w 0x1e243f081931049 0x130c3c689e70e2a 0x3541b281939046 0x149c5378bd490fb))) (q (q (w 0xc5c0b783049103 0x2d4069888106ba 0x2fdc02e8451010a 0x149c5ea81af0012) (w 0xd9469d811102f6 0x2094130883081a7 0x2f540d78c75067e 0x4da130c17b0a4e)) (q (w 0x98406d81111a82 0x21f406980db1442 0xd9469d8bd502f6 0x3540d780490a4e) (w 0x2fdc228898e81a7 0x4442938bd50012 0x64c08889971a76 0x12406983651a76)))) (q (q (q (w 0x114469f40d381aa 0x11441f1841e8327 0x1e0a130c3790c8e 0x18b410a83130686) (w 0x21fc3bc86071372 0x21f627e88308627 0x3ec33586d30626 0x130c13084ab158a)) (q (w 0x1e3438a80391046 0xc5c4404261901e 0x81c5fd83050be6 0x44425c8aef112e) (w 0x12417887e104c2 0x6bc69d84f7024a 0x241ae816f02f6 0x149c069836517aa))) (q (q (w 0xc4559416f81aa 0x20c44dc83070202 0x149c5ea811f09fa 0xd940bd8d3b020a) (w 0x232c06a80d302de 0x354069836502f6 0x1f340e0879e81a7 0x34e1b180d281ab)) (q (w 0x1baa08fc4510849 0x34c417416f88ea 0x81e2288c968383 0x258c58383990a7d) (w 0x2842130c00307c2 0x13b42414313800e 0x125e24b81368da7 0x17a375cadf08c9))))) (q (q (q (q (w 0x17e04281e90556 0x2c9a1cfc3b3073d 0x11ec0be48818122 0x1b7636e8904912f) (w 0x1f92189c3e30625 0xd7c3fb47e599d6 0x26261c588d69197 0x14da4cbcaf51335)) (q (w 0x2440d64a11835e 0x2bd61c984b295b7 0x201c3e489370ff5 0x2c2e1bc8a72926f) (w 0x15c42ab82171451 0x286c4cd421798b2 0x2e72514c4930932 0x264258dc54106ce))) (q (q (w 0xe644b14adf95be 0x2c8e2498a66963b 0x4dc09e82e901c9 0x2e0e4bf87fc964f) (w 0x2fbe010801d0971 0x2fe604f815509b9 0x1fa25fdc8710e3a 0x1e563ca87bf0f76)) (q (w 0x1f343db81b10fc1 0x278419789788363 0x1dac39187810b26 0x197463488a110fe) (w 0x14323ddc09f0b56 0x27823dfc37106e6 0x1af414449798e3a 0x1dfa35ec09f03ea)))) (q (q (q (w 0xfe4661877f87fe 0xc762be831c988b 0x20b23ddc3c70f75 0xf1c4e34c758cba) (w 0x116c0ec8536991b 0x245648a882c992f 0x1ff2663c393114d 0x33ae04f8b8313da)) (q (w 0x4da68cc17b104d 0x2a1268dc0db020e 0xdc437b4d298b7a 0x1bde332882c86e3) (w 0x20b2521ca43104d 0x20c2696c8210f0e 0x7d43cd490b9216 0x1af43fe4d438f4a))) (q (q (w 0x6726a2cbe31052 0xcf24bcc09f12f2 0x31d44184d4784aa 0x352629c8b0698eb) (w 0x33b26a5c49313f1 0x20aa367c09f0d9e 0x14da05ec7cd017a 0x1eda676c45b03a2)) (q (w 0x1bc3604d4d94ce 0x20b43cf8c77086e 0x26f604f89bc8d83 0x353e2de850f133d) (w 0x35464fc8d4b1841 0x1b8662086e10eed 0x67a0cdc09f0335 0x27c253419f813e)))))) (q (q (q (q (q (w 0x14ce04f8532894f 0x672297c09f0a5d 0x27c0d0419d813e 0x137e04f84de8343) (w 0x136a26ec09f09b9 0x27c29844db813e 0x14ae04f852a8a63 0x12b2255c09f0955)) (q (w 0x27c25444ad813e 0x138604f84e08953 0x104a208c09f0821 0x27c2074413813e) (w 0x105604f8414881f 0x249234dc09f0d35 0x27c4dd4925813e 0x26b604f89ac9377))) (q (q (w 0x27424dcc09f1371 0x27c4f649d1813e 0x27be04f89ee93db 0x220a43fc09f10fd) (w 0x27c3554883813e 0x1e3604f878c8d57 0x22824f3c09f13cd 0x27c32c48a1813e)) (q (w 0x275604f89d48cb3 0x28b24f5c09f13d5 0x27c51e4a2d813e 0x1cae04f872a947b) (w 0x1d42549c09f1525 0x27c4434751813e 0x2d7e04f8b5e910f 0x195a529c09f14a5)))) (q (q (q (w 0x27c5704657813e 0x221604f888495c3 0x2bea447c09f111d 0x27c6324afb813e) (w 0x1e1604f87849883 0x1e0a62bc09f18ad 0x27c4f24783813e 0x317e04f8c5e93cb)) (q (w 0x31a262dc09f18b5 0x27c64f4c65813e 0x25ce04f897298d3 0x32ba3c7c09f0f1d) (w 0x27c28d4c9f813e 0x32be04f8cd28a37 0x12825d4c09f1751 0x27c47644a1813e))) (q (q (w 0x309604f8c2491db 0x3412669c09f19d1 0x27c2bc4ce9813e 0x1ef604f87bc8af3) (w 0x348236cc09f0db1 0x27c4484d05813e 0x2d7604f8b5c9123 0x18ca3e7c09f0f9d)) (q (w 0x27c0694633813e 0x28ae04f8a2a81a7 0x12210dc09f0435 0x27c69a4049813e) (w 0x33ee04f8cfa9a43 0x70269ac09f1a6d 0x33fc450409f813e 0x33fe39188a08383))))) (q (q (q (q (w 0x12aa69bc9911aa1 0x1f943ee4d538e2e 0x72c3e647e58f66 0x1ff418f87b69aab) (w 0x1e7a6abc0fd01de 0x139c2fa4d59836e 0x203c1a48ac889cf 0x356e418882b0f9a)) (q (w 0x357646c8b330961 0xef2474c8e90959 0x30226afc021002e 0x1e2426e4d61800e) (w 0xfaa6b2c6931ac7 0x109421183a11ac2 0x66c4388c629ac3 0x14463bf851098c7))) (q (q (w 0x1fda6b3c06d033d 0x24a42094d69852a 0x35ae2788aa89253 0x133626684d10de9) (w 0x1092268c2eb0649 0x4544934d6d810a 0x46e08d8b649adf 0xb926b8c07d0825)) (q (w 0xb9631d830506ba 0x104a6b9c42b0a61 0x2ec42c14d75922e 0x35e60a1819c9aef) (w 0xa0a6bdc0e90ce5 0x11fc25d4d7d841a 0x36062e58b789aff 0x8042ba831b0455)))) (q (q (q (w 0x8ae30b8a068403 0xc6e50e82711399 0x1eba2e0c5c11829 0x1ebe2848a6908ae) (w 0x130c45088c30a55 0x22743554d838cc6 0x343a6c3c1a11b0b 0x8dc4f54d0f810a)) (q (w 0x21b614e886c9b13 0x1eda6c5cb491049 0x11341ea4d8d836e 0x364630388309b1f) (w 0x23c663e88f11549 0x235a552c4711379 0xc343ad4d939a52 0x11744b543098612))) (q (q (w 0xb0c0a1866c861b 0x19b6161866c9b2b 0x22ee0aa81451175 0x18ea6cbc47109c1) (w 0x10dc48c4d99998a 0x1b7636e8ba49233 0x13826cdc2a70fed 0x14ec4fa471d8e3a)) (q (w 0x367607889a293eb 0x2bca6cfccf71355 0x309c2d380ad051a 0x2b3c4854da187c2) (w 0xde407789069b47 0x7643f084250f6e 0x113445e81d1015a 0x368c2bd8991104a)))))))) (q (q (q (q (q (q (q (w 0x369663a89a91216 0x1f840ed8d571629 0xddc24d8505117a 0x20941bc890707f2) (w 0x15ec4fd83bf1322 0x2b4422688231b46 0x2c5663a890b1352 0x2c5464e8d9d0f6d)) (q (w 0xefc4128379120e 0x113456889fb1322 0x208c6d1857b1352 0x2f6258acc751216) (w 0x14fc04c82af15e6 0x355e4858c7515a2 0x2dec3fe835d0f95 0x1f8462bcb2118ae))) (q (q (w 0x2c5421280691aae 0x15f445e81af1b4a 0xfe451c83eb0a0a 0xefc26d8725113a) (w 0x11c4568844d13f6 0x368c2bd8991104a 0x31d44d4890b1046 0x315e62b88249aaf)) (q (w 0x1a462b81a70fc1 0x264428288bd035e 0x26a44858da30af6 0x6c0594c5798ea) (w 0x315c2128bc7162a 0x22746ab85f1080a 0x28e423884db0e4a 0x26444fd8825077e)))) (q (q (q (w 0x2b446d1857b0a0a 0x26a44858c75089a 0xfe41f44b159046 0x1edc0e787e098af) (w 0x355e4d480f101fa 0x2b4429f84030b39 0x1eda6cec90b18ea 0x12b409387fd15fe)) (q (w 0x19fc38a8185120a 0x2424392871f0d1e 0x1f340a58b5f0692 0x209448584711062) (w 0x23bc67b8288824f 0x12b43f0871903a2 0x6bc0fa8d570f26 0x2b44414837f0a6e))) (q (q (w 0x208c2388b151042 0x1f344d4890b18ea 0x355c2568719113a 0x1fdc116835d0ffa) (w 0x49c407824b0b4e 0x315c6ce83770932 0xdfc29f8537035e 0x2c544108ad11052)) (q (w 0x208c412847116ee 0x6164d4890b18ea 0x203c09386051749 0xefc389895b111a) (w 0x6bc6ab8907095a 0x29820e8c82508e2 0x49c24c83770806 0x7443fe835d101e))))) (q (q (q (q (w 0x14dc0d78b77030a 0x2b44414837f0a7e 0x20844858c751352 0x2642093c823162a) (w 0x31d44d4812715a6 0x2b4c28241279216 0x242c63a89a9024e 0x11c44fa882a824f)) (q (w 0x15ec4c88825030b 0x208441189c30abe 0x26a45688829162a 0x49e093890b18ea) (w 0x28520e8c2870fed 0x264424c853f13d2 0x114c58a890b15a2 0x31d409388e308b2))) (q (q (w 0x2644412424b9352 0x1d0c3838c0308a7 0x20a41bf853b0a92 0x208c485855f0ae2) (w 0x11642148b151042 0x20ac4d48c75024e 0x2f44093468f8496 0x136a3a1c9a918ea)) (q (w 0x300c446c7010f12 0x1d0c4128471078e 0x10a458a88211046 0x1d0e125882b024e) (w 0x1d0c1bf8a031051 0x116412585410d1e 0x208c4d48c75024e 0x8f2093cb151042)))) (q (q (q (w 0x31416b83831742 0x152c4e2804304be 0x163c2fe86030a92 0x256c39f84e1188e) (w 0x1c0438187890e82 0x20aa11ec3c70a76 0x35d46b3424b942a 0x2b446a542d780da)) (q (w 0x49c569844d11c6 0x1a3e63a890b1352 0x1a3c29b849314f9 0x10123a1c1271352) (w 0x13621180b3009a 0x2b4469b88930011 0x242c4d48c7515a6 0x17c202c68f024e))) (q (q (w 0x2b3c2be8d6f0632 0x2b4469b8d5d1396 0x12d4098874303b6 0x126431d85370926) (w 0x49c569868f0a0a 0x17e4d48c751216 0x1fdc03382a91895 0xc9446081e7023a)) (q (w 0x1d0c0ed805f0ffa 0x39c09883071396 0x124c24c84b50c76 0x20a4282853706ea) (w 0xde4567857d0abe 0x2b4c5688d371aba 0x1a3c63a890b024e 0x2640ed405f9352)))))) (q (q (q (q (q (w 0x2b40f38321128e 0x3274151809a80cf 0x2b4033832503d2 0x26448e81da80cf) (w 0x188417781e7055e 0x76a04cc0ad0c76 0x19c177c31f06ca 0x2b401a84050132)) (q (w 0x14441bb83f90846 0x14dc282899100be 0x15f45688d371126 0x49c569868f159e) (w 0x19e63a890b1352 0x12d40f3813115a9 0x24c24281db055e 0x2b403380070122))) (q (q (w 0xddc28883f90846 0x2b3c69b857d00be 0x14dc2828ad11322 0x242c0938ad30d1e) (w 0x77202fc9a918ea 0x17c28583f91316 0x20ac3ff898280cf 0x30241ae880f0f3e)) (q (w 0x17c27c8825090a 0x26c5e1409997aa 0xa5c04c8007024f 0x26615187f71126) (w 0x203c36483090ed9 0x1edc1b283610ffa 0x175432188291056 0x17c4b4825907da)))) (q (q (q (w 0x142c06580990a7e 0x99c3fb806712d2 0xddc01a81e90546 0x14fc3028c711126) (w 0x18ec35c857b0afa 0x188c487863f19fa 0x2c6446b403580be 0x246c04cc4f100cf)) (q (w 0x31c40f440cb80be 0x15ec098c5cb0c6e 0x7a20eec05f185e 0xddc2e48309998a) (w 0x17c04c821f03ba 0x19521f6c0cb006a 0x17b431a83ed1b02 0x87c0ee83770b92))) (q (q (w 0xd435c805f0132 0x15ec65a40358196 0x1ae401a85f30be2 0x209a01ac05f0196) (w 0x13c453940998dee 0xfb64c4805f0132 0xd602f80350132 0x10161b98a291229)) (q (w 0x12c46c084171261 0x3314249865503d2 0x185c31d89b10b7a 0x105e20280cb00be) (w 0xc9414a8a6706d1 0x12c4180841b0412 0x360431b8493096a 0x7a4134826d06a6))))) (q (q (q (q (w 0x185c4d8863b05ce 0x9a602f84050196 0x20a441586c90ff9 0x9a613480348a23) (w 0x1ff429d867b0cf1 0x3582310c8291056 0x7a408e8cf30136 0xd7c2f2836112d6)) (q (w 0x188440786551606 0x18dc2af89b100be 0xc04073863b060e 0x12d425889f106f2) (w 0x18ec20b82690926 0x101406586170456 0x17c01a837306ea 0x19541a981e8806b))) (q (q (w 0x25a2065c05f1832 0x17c57982698a7e 0x10141468268880b 0x10942f6857f150a) (w 0x25d42788a8307f6 0x245448d844d11ae 0x18a4584440580be 0x1c7c4458715094e)) (q (w 0x20a43e68b5f0e42 0x2094283882b105e 0x13c4475838d06f2 0x113402f88d70a06) (w 0x11c441189151236 0x17c27888251046 0x3f449244179236 0x1fdc3fe806b03ea)))) (q (q (q (w 0xd843f0835f06ba 0x203c411879f1052 0x22f40d78035082e 0xecc65f8297071a) (w 0x13c420285bd11d6 0x113402f88d70a06 0x1ae2202c9151236 0x952310c5eb15ce)) (q (w 0x99c02c825706be 0x1886310805e84ab 0x954310828b0565 0x238404c4255880a) (w 0x264310c4ff0567 0x22c2314c40700be 0x30e233dc05f0c2e 0x94c12b80030126))) (q (q (w 0x17bc2be80ca84a7 0x19ec12989e90197 0x1ae41158617006a 0x1014314805f04aa) (w 0x15ec1f589fa84a7 0x17c42f980590b92 0xc8c0ed4629939a 0x1a3e31b84048cf7)) (q (w 0x190c364c9131045 0x29323a1c6f700be 0x153c50784ad0026 0x1dc41e6888b0e2e) (w 0x14ec2fe87510ede 0x2104425886110ba 0x1dbc2eb8c928027 0x20a429d85fd0e7a))))))) (q (q (q (q (q (q (w 0x18143a180131056 0x241d180bb0d1e 0xde44f989fb178e 0x188c02c88eb07d6) (w 0x18a404c8503045a 0xd4202825504a6 0x295431d401380be 0x4c5e288ea8d1f)) (q (w 0x94c31480990a06 0x101401a805f04aa 0x4ec31a88b08027 0x33cc072858103d2) (w 0x146af801d002e 0xa4c0d382ed03b6 0x396202805f084a 0xc9209dcb4303b5))) (q (q (w 0x91c09d81cf06ca 0xd840ed413b83c6 0x4ec0f482510646 0xd9c33d81e88277) (w 0x18fc30c813b0486 0x235c07283b30c6e 0x141c29b8059080a 0x340a072c05f09fe)) (q (w 0x394009413b8646 0x26c434740e58132 0x26431080e4834f 0x1952072c05f080e) (w 0x282a0d3c8b1034e 0x30bc35c8377143a 0x94c30b81a684a7 0x3942de8035080a)))) (q (q (q (w 0x18da009c01300be 0x14b43e640e58bd6 0xd943db87e1104e 0xc1c3118511063e) (w 0x1f8433687fc834f 0xd9c1b18bd518c2 0x2d1c18381a70fee 0xd441185d514d2)) (q (w 0x185c065880f104a 0x394115842900be 0x17c22183770c2e 0x27a422684050892) (w 0x112422183770c2e 0x8ac134805f080a 0x17c224844306ee 0x28ea065c013080a))) (q (q (w 0x27342f985c90af6 0x2952072c56d0be2 0x19520d3c05f1b02 0x94e07285e70c6a) (w 0x69c12981310bd9 0x32c598805f006a 0x15ec5a84131880a 0x235c12acc2f034f)) (q (w 0x4c602f84050262 0x13a2134c5e70c7d 0x27ec29f8a3912d2 0x4c41348c2f143a) (w 0xd402f80cb01ca 0x235a065c013080a 0x101431f88eb0766 0x17c06580990a06))))) (q (q (q (q (w 0x235c5fe853e8263 0x4c09885c50b3e 0x17c20280cb0132 0x7a434488d68027) (w 0x26402f84050026 0x17c2028b570196 0x1fdc36886868027 0xefc25689950e32)) (q (w 0xe3448388290e86 0x1edc1de80f106f2 0xc8c112822703b6 0xc1c2838537080a) (w 0x209401a88230026 0x32c04c805f11ae 0x18dc0348bb88263 0xbec36688db050e))) (q (q (w 0xd9c3fb886703ea 0x4c18384051052 0x26402f88d7105a 0x3c436287fd0196) (w 0x186419081db0f6e 0x10143fe813103d2 0x208c00985070a6e 0x26402f88d7006a)) (q (w 0xc6457441318196 0x4c600984050262 0x4c29b82ef0809 0x32c04c805f0a0e) (w 0x1e2436484dc844f 0x1f843c981450d26 0x89c3fe8325039e 0x190c41188250f9a)))) (q (q (q (w 0x17c28386f7006a 0x32c04c8537035e 0x4c40f181e70026 0xd61df8d968027) (w 0x4c60a2871d0f25 0x101c15984ff00bd 0x4e06580990026 0x18fa065c25512d5)) (q (w 0x32c02f42279662 0x954278809884ab 0xc84320426980be 0x9a400942b398e2) (w 0x175c2c74013880a 0x35543f042698a92 0x28d2177c14b02aa 0x262202c8491592))) (q (q (w 0x13a60098451089e 0x95604c82551235 0x7a463885e70c6d 0x13a412a80e50556) (w 0x264009883900be 0x9444b445119236 0x28e41fc853f07d6 0x14446178c1913f6)) (q (w 0xaa40f48c71140e 0x17c12a80e50556 0x4c04c883909d2 0x31c46cc42559236) (w 0x17c2f882ab03d2 0x4c04c883909d2 0xcf41b445119236 0x23451281790a5b)))))) (q (q (q (q (q (w 0x13425a808f010a 0x124c2f3831905be 0x18dc31d8cf316e2 0x193c0f488eb06ee) (w 0x172c2e485bd0ca6 0x7740658a690a22 0x20e4274805f04aa 0x13648d80130132)) (q (w 0x17c454180ad0849 0xe2c20b880e83bb 0x7742de850311d6 0x13c400988d7118a) (w 0x95602f84e9009a 0x18e43d989071049 0x325c41182550fc2 0xefc1c5837919da))) (q (q (w 0xab405681e90846 0x16f447583b3197e 0x23140ee85cb0a06 0x13a402688d709e2) (w 0x208a12ac05f0026 0xd743f28825120e 0x2b421183bf04aa 0xde41c583b3197e)) (q (w 0x33b40ee85bd11d6 0x4c46b88c5192e 0x13a4026850309e2 0x1d0c26e40ad80be) (w 0x208c4da86930f12 0xfb20eec7b7104a 0x2b402f804d09fe 0x6bc3f0814503ba)))) (q (q (q (w 0x209429b8c9719da 0x141c05683770f9a 0x13427884ff0a06 0x4e274801300be) (w 0xb0c334404d9042 0x4c67b40ad83ea 0x168c1458c1484ab 0x1ff21f6c5410a7e)) (q (w 0xcda20bc7b701e2 0x1c4a274c26504be 0x5142388b491ac6 0x26402f85070f9a) (w 0x160628387cc8a23 0x23c44148cd111ad 0x20b404c843700da 0x3f43fe80ef0f6e))) (q (q (w 0x175e48a805f0a22 0x1e7c310cc9711ad 0x3bc3db85d70c53 0x144604c805f0a22) (w 0x235c64b81b103b9 0x51424e84d70322 0x17c04c85070f9a 0x175e23884ac83bb)) (q (w 0x3592334ccf303d1 0x51448c8b7b093e 0x1b428387cd0366 0x17c28881dd0f3e) (w 0x1ff20eec82d0132 0x2bec03e85118b16 0x1374392889d033a 0x278412544dd828a))))) (q (q (q (q (w 0x39c0cd86930f12 0x1edc26e8469096a 0x18dc3cf864f192e 0xecc0a281af1232) (w 0x1f3429f853706f2 0x141c5548a7514e6 0x17c46b84ff0a06 0x135c41680990026)) (q (w 0x77648a81dd1046 0x77432186f71169 0xb0c40741dd80be 0x13760098cf88497) (w 0x19b604c84f100bd 0x19ee0098d9f0825 0x219c1168cf70509 0x4c1b385a30fee))) (q (q (w 0xf1c29d82688d0f 0x1d0439f86871056 0x1c24380870311de 0x10dc31b864f0cf6) (w 0x20a43cf83790766 0x13fc53a8ced14e6 0x20b404c805f11ae 0x19b441281dd0fc2)) (q (w 0x14ec5184269922a 0x19ea344c4710eba 0x1e7c21b86870d7e 0x1a244be823c8d0f) (w 0x191c343882b0eba 0x1f8448a80131052 0x20b43cf843703ba 0x2094134882308e2)))) (q (q (q (w 0x7744c1423d8cda 0x21ec52f8ba48d0f 0x18dc3028361101e 0x235c28385770f9a) (w 0x245437b805f0c86 0x20940ee87e10132 0x1a1c344c7fd0cda 0x8f61348823047a)) (q (w 0x17c46b864f0d89 0x177a343c099122a 0x219c26e85fd0a8a 0x23bc4ad875f0fee) (w 0x1c2438086ff06ce 0x1e7c21b86050cf6 0x177a26ec5a908e2 0x1bfc1b3875f10ce))) (q (q (w 0x137431b855f0cf6 0x16a434388290c8e 0x1f8448a8013047a 0x208c336882503ba) (w 0x20b43cf843704d2 0x9a667688d6847b 0x2640ee87e1047a 0x2234207423d80be)) (q (w 0x1c2226ec37f08e2 0x1fdc20781f516b6 0xde407387fd060e 0x12d41b28bff06ce) (w 0x121426e882314e6 0x1e7c21b8825122a 0x20b40ee87e104d2 0x26427f88d7077e)))))))))) (q (q (q (q (q (w 0x19b462b800700be 0x208a11ec23d0026 0x20a41b28a750d12 0x1f8433688d7047a) (w 0x26602f809903ba 0x314c1b282190409 0xedc1d8855b06ce 0x8f607782d683bb)) (q (w 0x235a16bc64f09cd 0x6960d2840f918a 0xc1c27744e780be 0x7d429d8bff0a9e) (w 0x1504561882913f2 0xde43fb80131056 0x13be25a80e70962 0x281c67e86190649))) (q (q (w 0x13bc54f8aed13f2 0x4643fe84e71236 0xd9c4118a67096a 0x11a404c801300be) (w 0x20fc31b44e788e2 0x1da2336ca070bbf 0x17c48d840f05de 0x18d416b42ef8132)) (q (w 0x185c30c890f11c6 0x143c50e42d780be 0x18d6336865113f2 0xd9c31a8a9f09dd) (w 0x46400987fd00be 0x13c441244ef896a 0xb5a31ac05f1236 0x235c2bd863706ca)))) (q (q (q (w 0x18d402f840f039e 0x190216bc09909ce 0x19ee02f8c71198a 0x1a1e04c857b15d5) (w 0x8dc414853b0159 0x1fdc2a0882b1586 0x17fc5178410815b 0x168c29c83bf0d13)) (q (w 0x95430280ad12d2 0x9b413387f70caa 0xb0c34381e90546 0x1ff4214845d052e) (w 0x203c1b28bcb150a 0x20944b5857b0cf6 0x139c31a82d700be 0x15ec5a883610132))) (q (q (w 0x139c31a882512d6 0x246a16bc09900be 0x2b20d3c05f034e 0x9b415186550c0a) (w 0x1ff414b868703d2 0x69c33d8365150a 0x246c04c896b0af6 0x69e0b9880f00be)) (q (w 0x168c66183ed04a1 0x69c2de8d290b3a 0x25ac275817302e2 0x5ce02f891b0132) (w 0xb0c12a85390d11 0x203c3fb89690c0a 0xd8415182670caa 0x1ff434381e904da))))) (q (q (q (w 0x19ec1b2842908ba 0x15ec2de88b71a52 0x17c48d809912d6 0x31020d3c173077e) (w 0x10a422e829704aa 0x203c11b8bcb150a 0x17c04c891b12d6 0x69c4158173077e)) (q (w 0x15ec5a883611356 0x246c04c805f12d6 0x193c31b891a82e7 0x15ec4b541a780be) (w 0x246c04c81a704ab 0x95448d41a780be 0x194431b425580be 0xa8c66180ac87db))) (q (q (w 0xd9454287fd052e 0x138c1f686550c0a 0x203c02f891b12d6 0x25ac5758a84815b) (w 0x17c33d80ad03d2 0x5cc0d382551236 0x143a056c3610132 0x19440b9c5ed1506)) (q (w 0x124c240863714e6 0x2b404c805f1236 0x124c6108480834f 0x4c0d3857b0ae2) (w 0x69e056891b0132 0x246c04c857b130d 0x14ec47e897084ab 0x1f6c91b078e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,1695873),(15,8523413693231168536719),(19,1035937327380496551),(20,8523328107792261324935),(22,7416311777694326096007),(26,1558357077608030234),(29,4612122900030191558685),(36,74962256289190918019350625),(37,6494024117452704669832),(38,1056846),(43,8486466158036507517062),(44,114363102224523),(47,2064513),(51,1139534415414354127),(75,1040445326933483655),(76,16107184207),(79,9150620989088540393569),(86,1008926723725598799),(94,70727916241477803048165390),(101,1139547611097424079),(105,74961887142613322904313953),(106,85771571437601),(108,64383048328715367900954771),(110,569517102945257196904988704902),(113,465519862336850895076083253388),(114,626472924402985975673557475504),(128,55616380669045303061651592),(141,118211393020039),(142,9187311814154826997899),(143,1085481322938507406),(147,515045625817832034844988752006),(151,8486466158039661658246),(152,225331384312115152915699851293),(154,56825306493165181198278796),(157,136901614207129),(174,27202970889757340920266758),(183,3210107309380807507974),(185,9335137998565172371644),(187,837756402579759239),(188,8043492070650799120522),(189,86871888371745),(190,123709286916303),(194,8633544657488273137743),(195,1139543211574272176),(198,12684796050),(201,1085496716705276043),(205,1288047087694594070),(206,1288047087694594062),(207,1288047087694561294),(208,1288046537603203086),(210,1139543211976679575),(211,8707872125116587450447),(216,86871888822305),(223,85768416796697),(224,4722776328030002585614),(225,79171347030041),(232,1360182748199043086),(238,9187518995133734576262),(239,911232676960712175905661231149),(240,222104838832168),(248,13208413748962376736809),(255,1121523315976298665),(256,72846303851798961763590289),(259,1085487920612253835),(260,128106460790951),(267,623997044324487282064853745838),(269,12766200861180406939674),(270,9150666051479267893455),(273,136901547139241),(275,1121528813937361065),(277,1139547611097522389),(286,215425748266949293630233452561),(293,12482699315),(297,42041886283446800654808606618464780473),(298,8597191660677350039631),(304,71032472508611137922777223),(308,139103321710737),(315,8892389092256384262289),(327,100067437764751),(345,9187523506978356928641),(346,1914056233065988110),(356,17531416866987303042629638),(363,87419832131663),(370,9187428909396083916950),(374,62871780463815627174445190),(375,9150301203825297055771),(388,1139540460513362088),(390,1139543211574435985),(393,986405980031377547),(397,1121528813870252205),(398,136905372393641),(439,220457719136328),(440,123159933690012),(452,30830486416546749686562822),(455,936862535436583047),(463,1049465170840576134),(477,1049431081818857606),(480,27506161805062804009533446),(484,127007620407462),(488,32039633624114613744893962),(489,67797402372312750923445173886997069834),(490,7261726632732959085979889155498082),(502,4706073664176630049952420338483279),(506,112443752373287389384572978),(509,614091105900292572028834799814),(510,62871706699349633019265160),(512,129206643695786),(514,52176945458194211648724393209652174875),(519,139104395993248),(520,1504246261309063182),(521,1504246261309030414),(522,1504245711217672206),(523,100065759387671),(524,13288783958),(526,945838393240854617),(535,1585333595798102089),(546,579421832554398342737652990090),(553,15101132890),(554,123709286916241),(555,132505379938449),(561,1008923428546789520),(584,162181455118376),(587,7859263322892843270280),(592,38689205305893832049819679),(595,1540279456911474758),(596,1540279456911474710),(597,1540279456911376406),(598,1540278906820018198),(605,1040449725517127830),(612,12618117932005862875158),(614,1837521980254421017),(616,1103483625746530456),(621,190221619183690),(622,3800439154584383512650),(623,190221619118106),(624,1558295504352788506),(626,1728667),(628,1414190210337841178),(631,75264524664621917782925441),(642,15101132957),(647,1139540462124204220),(648,442414),(649,1135036313882026189),(650,100949106403997718168330257),(651,130304208887976),(652,38689205256323997699883030),(653,940940819941246109653683413072),(654,12765556770008641781766),(655,86441553675605619815735313),(656,86441406191725022686732313),(657,123623216985036756824997898),(658,4722722293080878473238),(661,1585337444088873040),(662,56826228938466804081344666),(663,1585337444088872992),(664,1585337444088807456),(665,12987084341976047943712),(684,1044962122311188519),(691,36573880323514957748928556),(694,1139543212648169648),(700,576493741612023834),(704,16980385820),(707,11585118260681968443421),(709,1499182),(722,1062978720112394410),(732,33853944816845430664527933),(736,9187564045425672847533),(739,1058458625931321514),(742,1121528812594897041),(743,9335151511563211866289),(744,623996742093032377854448730280),(747,1540281106178818070),(751,9187577553474702426318),(778,203426094538802),(783,76473708756678421285077164),(784,139103321661585),(786,12987052816778052313120),(788,139103321661456),(792,7627077366491404415415201427030088),(793,576527279736946744),(796,1139547610493149365),(803,126458200178759),(811,576519583088295974),(812,3473536),(819,213856219643910),(820,1139547606466494617),(821,216055242899462),(822,9187577559522016379086),(823,213308745809960),(824,222652312666118),(825,224851335921670),(826,224853617901608),(827,229255959691314),(828,1396148323836420118),(829,9187541525777798832257),(830,3514655),(831,3547451),(832,15704318051),(834,12765583798204482674717),(838,1121528813467541680),(839,1121530460318826664),(840,3383583),(842,2547999),(844,4427475311459307946008),(845,576478346570022926),(848,3318049),(849,216057524879400),(850,218256548134952),(851,220455571390504),(852,216059672625224),(853,3539072),(854,188574029463602),(855,14314948153214964662301),(857,162179173138438),(860,132505379938511),(861,129758144315491),(862,4722830383870988599310),(864,72540862415688911043289126),(867,13872496542762679066649),(869,13208332681418425950255),(871,195611453197918226425913270294),(872,3547447),(873,1013430327044628626),(876,576493741612130330),(877,3416379),(878,35062206468091818094813210),(880,4612231004014038630429),(883,10551929453568162258970),(884,916110691831119367050493263912),(885,76171514195249168723312784),(886,218258695880776),(887,3318099),(888,222656742391880),(889,32342123337929553864810518),(890,224306009833544),(893,1139547611365736648),(898,3481935),(899,3514703),(901,3187027),(902,129757607059595),(904,3383639),(906,3449175),(907,3514711),(913,3514715),(915,563003285842886688),(917,37782916796570231252451357),(919,9150670557278186627245),(920,3579060201952221806617),(922,4722762847470307696671),(925,1058466323049431179),(927,3449191),(928,3416427),(934,76473745654669618575777965),(937,2974049),(940,200666509836360),(941,37480832969660159670714408),(942,100949254004974105169363023),(944,3481969),(945,316941969755170267668999782422),(946,76473745650164370754699433),(947,17833685210871661313736710),(948,1302586),(949,3481963),(955,11585118278274758623261),(957,1040449725315760270),(958,126455515504777),(959,16174915760),(961,8389599292),(962,70377133736044),(963,62128917250127),(964,3416411),(965,15200693646216236204092),(966,3440768),(967,563012083009585200),(968,4722830403664949731407),(969,86441553801710807428620317),(970,1008893188151312417),(971,1008893188419747873),(976,1080977169931051089),(983,626470503562699453357658062988),(984,76473450479738993235148974),(988,76473708761182573218447534),(989,4612194984015260409915),(990,576514084456103961),(991,138553499271369),(993,8855148809893817745441),(994,1117015867252736089),(999,86446239585456102966550550),(1001,1085484072322023622),(1018,6715398548333900587023),(1020,8264925050529462878257),(1038,9150593969141250998304),(1049,8265069165717538734161),(1052,1121528812259319953),(1054,8043744286519219970071),(1055,1049465171444646094),(1057,134704805863570),(1059,1035947767908458579),(1063,13356496678134840393775),(1067,8892344068353730928655),(1074,9298276032309361516649),(1075,95667176218673),(1076,12322934001327489499206),(1077,113813011112078),(1078,11142342353119804121105),(1079,102261762416683),(1080,10551947470165694996502),(1081,1058459725644046478),(1082,1058459725644292241),(1083,8264979067335235330075),(1084,13872496542763753201752),(1086,14698127484),(1087,3383424),(1088,1058460275534192779),(1089,576527280542253112),(1090,70375254392864),(1091,576514084523606048),(1092,8855148803293056737310),(1093,3481959),(1095,544999334170386520),(1096,4722911480553876947000),(1097,118211460325511),(1098,15705358435),(1099,8302021239699354034383),(1100,13651072556336153288754),(1101,116562259992721),(1102,3547423),(1103,11142297321521979711530),(1104,3506304),(1105,11437445228900892729391),(1106,114363101986887),(1107,118210788794503),(1108,10551947470165694996494),(1109,11142315338119512449038),(1110,1013423728900579470),(1111,118211527385238),(1112,139104596893867),(1113,88521223381088),(1114,8322285658),(1115,1139543212648366288),(1116,1139543212648317130),(1117,851248505401106459),(1118,132506252337312),(1119,7932820615056929751176),(1121,3514721),(1122,132506252288160),(1123,3449143),(1124,1711436585662947388),(1125,1531950),(1126,2580767),(1127,3099395317540793450536),(1128,123709756678351),(1129,139103322103968),(1130,14905478146905801613352),(1131,16980385992),(1132,1085491219147604166),(1133,3481903),(1134,1396217593001721878),(1135,14430150806),(1137,132506252378321),(1138,120407194820742),(1139,968389932388810902),(1140,1292580927314640918),(1142,4722830383871055749134),(1143,3547439),(1145,9335038907827156017351),(1146,1396148323769171990),(1147,9150593984536427307062),(1148,3416445),(1149,213310893555784),(1151,120410952876179),(1152,932332543839166598),(1153,87420973473870),(1154,1414163272303042586),(1158,1139547611097538785),(1160,968388282987126926),(1161,68176164085843),(1163,2744607),(1165,16644833409),(1167,138555177107668),(1168,13208413754460270542886),(1169,1053929181136314398),(1170,14508844000472858901004302),(1171,118211795402899),(1172,12323393359143632035854),(1173,8486340030308973068315),(1174,9298244509316563935374),(1175,1085494517682479240),(1177,1135039063399211180),(1178,1040445877024571527),(1179,6369256027706776000641441565368346),(1180,3449203),(1181,70730204160228680669446282),(1182,132502963200105),(1183,981870484633411611),(1184,76171219020309195453202601),(1185,136351858475181),(1186,208915598876732),(1187,833263249520951440),(1188,75264192001658714507755542),(1189,7674750867052342616200),(1190,118208171532426),(1191,113808983597127),(1192,15101173920),(1193,1918659564040838266886),(1194,32340684347767820887670790),(1195,129207784136843),(1196,1135043456143368222),(1197,3416435),(1198,11142315338119445266446),(1199,936862532081139847),(1200,1666400589724663858),(1201,1058466322848465038),(1202,129207784038539),(1203,111225640025575111036100625),(1204,1139543212648317098),(1205,16980336840),(1206,936859236700323945),(1207,134704537428114),(1208,4280131072690821414986),(1209,4722848401019082522671),(1210,1085497268072218825),(1211,1058466323049865370),(1212,32342123337914710390685710),(1213,16712106089),(1215,136349642858551),(1216,986406525961584774),(1218,118211393167510),(1222,13577366650333239574576),(1223,114363102093451),(1224,15101288648),(1225,85770296074299),(1227,1135044011403034824),(1228,968388282987135177),(1229,1121530463741853896),(1230,15570280565),(1231,9150670557827942711496),(1232,115462009700438),(1233,1302582),(1234,14094090326),(1235,113813144911958),(1237,1302574),(1238,12987016787981636993041),(1239,1058466322915647686),(1240,16712106153),(1241,120410617782426),(1242,10551929440923711389721),(1243,1842020078430904330),(1244,68727597629496),(1245,70375254458400),(1246,70374851756058),(1247,576519582283087951),(1248,563003285842837578),(1249,1135039612953886928),(1251,13356005721448725102666),(1252,62871485144761566481203340),(1254,1121528813870252208),(1255,13872496542763753201720),(1256,10551803340134145040406),(1257,64987548258139110620332170),(1258,522471438952317002),(1259,1139539913509396685),(1260,1139539913509298381),(1261,13577312604388730871887),(1262,61057026490673648194666635),(1263,1085494518957400233),(1264,1558304301049831450),(1265,1035925232752582790),(1266,576493741612089370),(1267,3408000),(1268,1121530463809020113),(1269,576493191252230170),(1270,576491542320398358),(1271,4722911466257004249113),(1272,14430126215),(1273,114363102478471),(1274,32342603061379457247494223),(1275,1950088878576943126),(1276,1035946125889749192),(1277,8486466158589753508040),(1278,26297235985448724523532298),(1279,13208413754460270772294),(1280,136904701657257),(1281,8560329705974331457736),(1282,1040455772629557383),(1283,136905574195431),(1284,94904624852840169098043423),(1286,1558295503815794719),(1287,891425031574052344718489616454),(1288,15101198369),(1289,11437373169657520209951),(1290,8707921672962785788108),(1291,3911169165215450349574),(1292,100949475365906288218857546),(1293,127008023134415),(1294,1121528814205984976),(1295,10551893412126692425745),(1296,118211795427475),(1297,1558298803491651610),(1299,127558852591655),(1301,1053968765232398374),(1302,576478346570055702),(1305,3357681263619953197062),(1307,12987070831177098764368),(1308,69521130771167260804972683),(1310,940939013525417482114432458781),(1311,1135039063265132746),(1312,9298240006267967471818),(1313,123155504037921),(1314,12618009843415447429145),(1315,27506272508047443628711954),(1316,203426094669906),(1317,8633913996085943459883),(1319,76473450479738995181469900),(1320,968358042658816138),(1321,563012083009781840),(1323,76171182131347190535807180),(1324,75264524642109967228846280),(1325,14429634643),(1326,16711614581),(1329,1139514621117661341),(1330,179771359182854),(1331,118211594150041),(1332,16980181149),(1333,203424885522482),(1334,1085466478122434705),(1335,132503232192657),(1336,1711436585998622827),(1337,119861197570246),(1338,127008224501961),(1339,1085494518957662409),(1340,203424885801010),(1341,14430126103),(1343,36271648864101102147436584),(1344,1121523315976626377),(1345,132506990485703),(1346,132506990485680),(1347,118210788843673),(1348,127008022667399),(1349,118210789040281),(1350,1044962121573015718),(1351,222108463186019),(1352,1085496717980950733),(1353,6774587278111916776881606179225670),(1354,986406530055225478),(1355,14429634631),(1356,198465338834984),(1357,127008761258150),(1358,127008022642823),(1359,9335137998014275797193),(1360,118207768879242),(1361,1085481871217631337),(1362,70374851797018),(1363,13577366650333038387277),(1364,119861197545673),(1365,9298244509318174744777),(1366,14429085719),(1367,1612416773058781222),(1368,76473450479734596463870153),(1369,14698479773),(1370,32038452888361113923944458),(1371,127008022716551),(1372,297137346941367964621597106216),(1373,8560329705972183711912),(1374,127008023060630),(1375,16712106041),(1376,1135044011470151891),(1377,1121528813870399662),(1378,1540278906014392339),(1379,1085496717980852429),(1380,11585037196439035723823),(1381,1121523315976560841),(1382,1540281106246066246),(1383,16913473768),(1384,138555177181415),(1385,138555177181385),(1387,1121530463406080189),(1388,1121498024121827481),(1389,7637672709877644050571),(1390,4442380081194382339079256369610906),(1391,1135044010396311761),(1392,70376529608786),(1393,891425031574052344718489354278),(1394,13208990287230585585702),(1395,139104932921557),(1398,1139547611097555113),(1399,6752269527285920612497),(1400,8707921672962785788105),(1401,797232803033186448),(1402,968389382095683719),(1403,139100905865373),(1404,8892393620597372199057),(1406,14228791496),(1407,136905573720217),(1408,53199119357155448965939336),(1409,1139544862318100653),(1410,1013428127685329041),(1411,8670987639222433071242),(1413,119861197570119),(1414,1139547611030405333),(1415,9335174029561080414408),(1416,932325396946477190),(1417,9298240006267967594703),(1419,1666400588180938805),(1420,119861197529289),(1421,70730683811605592086405254),(1422,8671010166567827783815),(1423,1040445877025063113),(1424,10551929453568162258958),(1425,118211795476633),(1426,1612398074985767010),(1427,64078972100324597892792456),(1428,9298244509318241714379),(1429,1058460275534569670),(1430,76171514199766512648708300),(1431,1085485721589465289),(1433,14161633480),(1434,203421664428114),(1435,111225787599529898527817745),(1436,13355924648406880313355),(1437,1044962121035997319),(1438,136904768299161),(1439,136904701190297),(1440,932356186829086859),(1442,130306356682952),(1444,1540281106246066198),(1445,5903674262249538740366),(1446,12322934001327489499150),(1447,120410953310406),(1448,139104932962536),(1449,1139547611097530576),(1450,1139547611097333961),(1451,139104932528309),(1452,123708950970513),(1454,576529479565713515),(1456,116008611299462),(1457,116009685147786),(1458,118211392749703),(1459,14020102025498287628317),(1460,1116992771535577142),(1461,1842004685268148230),(1462,1824007878944710662),(1463,13429788193594314203180),(1465,1044962122311000233),(1466,71032730812578762820239498),(1468,1085497266528559277),(1470,7600896314764337471503),(1471,136904768422005),(1472,134702389682322),(1473,136351656902713),(1474,986403230916870298),(1475,114852675792886373519163437),(1476,8523413684433464967302),(1477,1396148323836420134),(1478,6789122481387425939603),(1479,64987621946012021447401622),(1480,1040445877024710791),(1481,138554573168812),(1482,1040455773166624934),(1483,986403230916862106),(1484,986402131404865678),(1485,127007620407335),(1486,69823804979453883109982342),(1487,203423811911730),(1488,31131758528153741401669642),(1489,76473561110659443088392348),(1490,13651113082135461191735),(1491,129204025663563),(1492,576487143736950822),(1493,124808462950539),(1494,127008023109782),(1495,968390482010407062),(1496,128107534688406),(1497,14363025554),(1498,963870386017198219),(1499,986405979695562898),(1501,1121528813870399654),(1502,11585118260682304167978),(1503,123708950970525),(1504,123709286899872),(1505,114363102503054),(1508,1666395640982986802),(1509,1121528814205796553),(1510,9298240006267967209642),(1511,927828394320977935),(1512,132506252435665),(1513,12617969311018801094687),(1514,123155906691105),(1515,8264843959344266731547),(1516,1085496717980573866),(1517,67707520536664406315245599),(1518,1585329197751590944),(1519,113257281757265),(1520,13577731441903123890273),(1521,113260301246479),(1522,164378196393990),(1523,16645005492),(1524,1139547061005811892),(1525,119853948723275),(1526,8523413693231168536710),(1527,14429577351),(1528,127008760971335),(1529,1139539913509134509),(1530,1139539913509036205),(1531,69521278376644494559953030),(1532,1558295504352665631),(1533,3357676749022323531798),(1536,1139543212648366256),(1537,12322906976431257542726),(1538,9298172442926768193692),(1539,1035927977034801206),(1541,96217066512527),(1542,1085497268139139241),(1543,8892375602350840471697),(1544,13577348635934797389872),(1545,7416311777694326096017),(1546,1121528814205984944),(1547,1049465722005807314),(1548,1139547610761617589),(1549,1139544862318485692),(1550,15052930516600733884422),(1551,72845418363038630533013646),(1553,13355929156955920621615),(1554,255041945181199821217651351566),(1555,1058466322915647630),(1556,6789217058629136621704),(1557,9187293788211378331784),(1558,614088687900872197106937569428),(1559,1121528814205788361),(1560,1612347497450889254),(1561,1058466322848104590),(1562,108202698242195238399959087),(1563,981899631557959818),(1565,16980336668),(1566,2103172047373022330904),(1567,8707921672960638042284),(1569,8671005660219421343883),(1570,132506923409581),(1571,13355924648408021327914),(1572,128103306305670),(1574,1139547061341356205),(1575,138554908500148),(1576,1058466322848104531),(1577,136903225057464),(1578,8855148803289835233310),(1579,119860593516682),(1580,75264524642109965081100456),(1581,66526963695648),(1582,435805674616520401644369838214),(1583,544988887132012576),(1584,711654509138894875),(1585,86445058993852977741291542),(1586,28455182449),(1587,1085495067438088337),(1588,7708172342585058639871938595741722),(1589,11437373169657520111647),(1590,11437247068317056942099),(1591,1819518574713471015),(1593,23878056036510077672480790),(1595,131951059410991),(1596,747786514375139103323181146126),(1597,1080965627274182828),(1598,12322888959833724805134),(1599,123709018071193),(1600,100949475365900790123339790),(1601,8671005660219421368459),(1602,9298240006267967193133),(1603,1058470171944239243),(1604,15089702393262884872232),(1605,1842038771873669164),(1606,109412398870107956041179215),(1607,114363102445583),(1608,1040445877024596103),(1609,1914089222441812010),(1610,76171182140359338062487722),(1611,123708548259985),(1612,1751932692720738310),(1613,123705796829329),(1615,316950431165883833704062992415),(1616,106390084321065885076029457),(1617,123709286514833),(1618,1751930493697449994),(1619,792729752825872427),(1620,11437526291494759424041),(1621,6288294709540321106910483858055195),(1622,17833574498879822037737478),(1623,576519583088328746),(1624,299598718729367594470465421318),(1625,136901345615989),(1627,9335174032310597722319),(1628,1085497268072161446),(1629,1000367381845491118793814278184),(1630,1823983689688825871),(1631,1085495068646301872),(1632,8670987648569691422859),(1633,129206173704365),(1634,139104060121269),(1635,118210990121095),(1636,7416419864085382987921),(1637,1085497268072161425),(1638,76473745650166568704188588),(1639,9335137998565104918673),(1640,1121523314298642585),(1641,7600842271573506523158),(1642,1010267275345448851108805279782),(1643,86441553765684210439553055),(1644,123708950945937),(1645,109415461452963107158966287),(1646,6752323570481717518472),(1647,7711644334306893152404),(1648,1135026959375073312),(1649,127558852329543),(1650,1121528813870096557),(1651,1058458625931436205),(1652,4722803382066446860314),(1653,9150404799263593086998),(1654,123708548309137),(1655,584378731421040985658298343599),(1656,136905573703833),(1657,139104932503705),(1658,70126220951324129169359015),(1659,113259361722383),(1661,4722776342873476685846),(1662,136905372786872),(1663,2842752),(1664,7707632599820903830494030009606216),(1665,1121498023584923801),(1666,5801348568476083368658189708288032),(1667,6863008500583537827867),(1668,55617266144289887205113992),(1669,1085481323140030609),(1670,102814874558598),(1671,62871780292669494613074056),(1672,5801308944722386652897029327806496),(1673,7859141725703172726934),(1674,13651032017342168522807),(1675,1824007880823758854),(1676,123155906789409),(1677,7932820613957418115208),(1678,98967926169768),(1679,13208350699117684908079),(1680,4722875442959758254112),(1681,12765583798204147130397),(1682,123705595469969),(1683,981871590654828571),(1684,1139543212648112304),(1685,83569393541151),(1686,131955220553816),(1687,71032730817082911062605962),(1688,76473450479738993033724076),(1689,8671005666816961405067),(1690,12987016787981636984849),(1691,1035951623783432392),(1692,100949475365906288218857486),(1693,86871619936289),(1694,11142761248908380553254),(1695,1058460275534078091),(1696,1139497027656360073),(1697,8486322008206566809616),(1698,69520835506141548071215146),(1699,579412764798963876194101182602),(1700,8670879544034477555811),(1701,1035946126091075784),(1702,118211594149912),(1703,76473708761182573486997692),(1704,1035947775492735176),(1705,1932092624492609558),(1708,79167052046361),(1709,94909975052706117683920943),(1712,21377026328423406609591627866211289672287477940358),(1715,10551893412126692392977),(1716,792727004046802990),(1717,1139534415212978377),(1718,936862535235281035),(1719,118211795673235),(1720,12322785372643577421855),(1721,12987084341975443939360),(1723,8855486620552029077654),(1724,10551803340134145040398),(1725,15089576277628300640262),(1726,11142090152090762821673),(1727,8523382168583599734931),(1728,1139543210836074669),(1729,66526963753040),(1730,2351232),(1731,576477796478664718),(1732,4722848400468722704410),(1733,1540350925234429974),(1734,83565098557457),(1735,7261726632733180496448369571192930),(1736,16912425077),(1737,1139543212648308912),(1738,26296313544650700127199261),(1739,1558295504688332826),(1741,132503030800430),(1744,581900130853547722569569075361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15541bb83910901 0x15041f688290456 0x17242de882b04aa 0x26402f81a70b52) (w 0x2b4412891b05ae 0x15041b38ac2834f 0xd9455d44818b7a 0x87c0f482a30a82)) (q (w 0x281c30c85710c7e 0x17c48d8481182a 0xc0ee44e78132 0x139c2d1850f18ae) (w 0x87c0f4826704da 0x18fc2408a1d182a 0x17c50385710c32 0x264056891b0026))) (q (q (w 0x16741fc8a4e83bb 0x139e009805f0903 0x208c302897b13e9 0xf1c29d84ef13aa) (w 0x209416b84e71056 0x69c0ee853f1052 0x13be04c80ad1236 0x15241bf866d1045)) (q (w 0x157c302874f0e7e 0x14ec1f689710b1e 0x16a42de882b078e 0x69c0ee882909de) (w 0x17c48d80ad104a 0x2b616b80990026 0x2d420d3c03d0ccd 0x2b402f8099121a)))) (q (q (q (w 0xfb647185ec83bb 0x26405681dd15ce 0x238c50e41dd80be 0x2b448681dc89df) (w 0xaba0eec05f0132 0x2a146c0857f06ce 0x163c2d486550bda 0x2b413480990a76)) (q (w 0x136c390876b00be 0x156231ac2d7078e 0x105c25682fb06f2 0x208c1b287fd1706) (w 0x18d4414857314ea 0x1c9438f86d10e2a 0x20ac2a083c709b6 0x4c46b85351562))) (q (q (w 0x26420781cf05ae 0x77441280ad00be 0x4c24e8a028ab3 0x1c8c17784e08c6b) (w 0xf1c29d85fd0ee2 0x150c29f8a4f1056 0x2b428182d70026 0x774412805f0132)) (q (w 0xbba336c5590c0a 0x1b743b442ef83ba 0x1814287833f05de 0x116441283650ffa) (w 0x17c2ac80ad0132 0xbbc2f2863485df 0x11642a0866d1052 0x12d2177c099015a))))) (q (q (q (q (w 0xbbc41181a5834a 0x26402f88e3092a 0x235a177c559015a 0x1da22f2c64f12ea) (w 0x69441184170cf2 0x14e42fe87730da2 0x238c1778495149e 0xd943fe8b830bca)) (q (w 0xb5c009866d1052 0x774281840f039e 0x181402f8099015a 0x2b402f84f10ab2) (w 0x235c29a8ab0815b 0x2ac405e41a589e2 0x13c446b8535116a 0x2b43f080130c86))) (q (q (w 0x246c20781af0a4e 0x1b40eec05f0132 0x75405687e10f3e 0x17c04c840f03b2) (w 0x1f40ee42d79236 0x29cc1d98c0f0fee 0x13fc28388d703b6 0x103c05687e109e2)) (q (w 0xb5c02f80991236 0x103c00981a483b7 0x2f402f80991236 0x1f842788507104a) (w 0x246c20781af015a 0x203a0d2c05f0132 0x20ac41286f306be 0x1edc2b684f101de)))) (q (q (q (w 0x1e7c22f81d90552 0x69403e806d0fee 0x103c0d781db1046 0x26402f891b0fc2) (w 0x172c5e541a5815a 0x8ac29f8a4e83b7 0x20ac1e384dc83bb 0x115c115882903ba)) (q (w 0x4c02f842907fe 0x77604c8825034a 0x15b4414855f0309 0x17c0ee89cd0be6) (w 0x2641548825034a 0x1f403687f70f3e 0x9520c2c0ad0fc2 0x17cc2f8883f0b92))) (q (q (w 0x264009805f139a 0x8ac6a541dd834a 0xaa40ee845d08ae 0x1f403687f70f3e) (w 0x4c02f87e11046 0x6140d280ad0132 0x18dc32783ec8027 0x4c27f88d70af6)) (q (w 0x4e0d2809900be 0x17ca0c2c61713d1 0x13d44b584570af6 0x1b43fb879f0552) (w 0x17c00987e100fa 0x4e0d280ad0132 0x13e427a8b5506ed 0x77602f81a50132)))))) (q (q (q (q (q (w 0xa9c151867b03d1 0x9560d280990bd2 0x39c07e88af1045 0x2b43f081f50d9e) (w 0xb5e0d28c53060e 0x17ba11ec37f0479 0xbbe0d280990af6 0xc042728b810a59)) (q (w 0x194425c84b101a2 0x2e6c63943ed80be 0x1f8416b80fd1052 0x8f441442d7815a) (w 0xc7c17f87b70ab6 0xfb441182d70ffa 0x95410f87f715e6 0x18dc32782ef052e))) (q (q (w 0x11741d8879f18a6 0xddc2bd81dd0852 0x13f427a87e11a32 0x2b404c84f109f2) (w 0x209a0eec05f034a 0x15f459e423d9a76 0x4c59087fc84ab 0x26405687e1063a)) (q (w 0xf1c41542d7834a 0x105421488b7104a 0xb5c34b870518fa 0x774009805f06fe) (w 0xb5e0d280990afa 0xbbe5008aed0a81 0xbbc41182d71051 0xb5e02f8099034a)))) (q (q (q (w 0xf1c0cf89170829 0x20943fe882b01da 0xc8c53987b706f2 0x2bb44d8863f0c2e) (w 0xc740ee801305ae 0x2642be80ad0fc2 0x8f216bc05f034a 0x694056809904aa)) (q (w 0xb5c0d7840f05ae 0x17a16bc09900be 0xbfe0d78099081e 0x11741598a6d0be5) (w 0x26402f8a690af6 0x34645ea82d7034a 0xace05682ff047a 0xbfe41281450f99))) (q (q (w 0xfb62388a731045 0x2b5a22fc6370349 0x16f426f8655077e 0x25e4349882b0f12) (w 0x15ec53482ff033a 0x69404c805f08be 0x2b43f082b30026 0x20aa22fc1dd104a)) (q (w 0xddc17f8c4512f2 0xacc009809914d2 0x77441280ad0fc2 0x117c30c81e90c2e) (w 0xbfe16b805f034a 0x14e41df83ed13a9 0x30042738a831986 0x185c30281dd104a))))) (q (q (q (q (w 0xb5c30c81e90c9e 0xbfc2bd805f08be 0x29ca16bc099034a 0x2754238882302e6) (w 0xd7c56188290a76 0x194432786170c0a 0x150404c82ff0af6 0xf1c0d2805f08be)) (q (w 0x20ac4bc8155101e 0x1f8400982b305ae 0x4e0ee8825015a 0x13202fc22b09dd) (w 0xc6c0f440138026 0xbbc30c88210d72 0x7a2026ca070456 0x2d4c2be80998b96))) (q (q (w 0x2d4c2be81e8815b 0x18ec591832482e7 0xf641b283770c2e 0x69604884231472) (w 0x236c68888ab1a09 0x228432c833d0cfa 0xf6427c805b00d2 0x235c5ea898f03bb)) (q (w 0x18ec30b837714d2 0xa5c00982cd0e9a 0xa8c3fb826f0556 0x17c4133853f12d2) (w 0x2b40b98d81034a 0xace5a9857b0afa 0x263c1ae82cf03b9 0xddc53488d717aa)))) (q (q (q (w 0x6720eec0130c2e 0x1d3431d42d780d6 0xaac14b82b303ba 0x25a415187f704de) (w 0x6942f882670a7e 0x2b40b98d810012 0x6965a9857b0afa 0x185c1bb8365024d)) (q (w 0x776003857b0caa 0x31e440b88ed0ff5 0x185c5e1837684df 0x236c13780690caa) (w 0xa5c2bd80130cb2 0xaac0d281dd0fee 0x14fc4b482a316a6 0x17c40b982671b02))) (q (q (w 0x49c1bb41dd815a 0x77432a861706c2 0x2d4c2bd81a5000e 0x36042f882a30556) (w 0x27ca093c0ad02e6 0x195430b837707f2 0x36040938b530af6 0x351a056c0ad02e6)) (q (w 0x12d41b0811d02f2 0x2e8c249835f01ca 0x29a446b85bd0bce 0x2d4c2bd8c190196) (w 0x18ec17382df03ce 0x1a6a08ec0ad0c32 0x1f840d88d6100d2 0x1d0442741278026))))))) (q (q (q (q (q (q (w 0x49c1b387f713ce 0x124c07284b501ce 0xc6400980cb14d2 0x179c2d486190c76) (w 0x16f42bd85c906ee 0x2d4c0568cf3023a 0x25ac1298893198a 0x2b430c863b05ce)) (q (w 0x1360268b530af6 0x209a056c87f0e51 0x2f54065c013110a 0x134228844d0852) (w 0x143c0c286b881cb 0x318c409411d8892 0x303432041278f9e 0x194c328868f0afa))) (q (q (w 0x21140a586d882e7 0x200c3e8881512d6 0x35444241798026 0x5cc1ac835302f2) (w 0xd942248013067e 0x4742148451089a 0x5ce2de850e823b 0x136026811d01c9)) (q (w 0x4762ff89390f19 0x1552026c04d1041 0x19620bcca030762 0x1c5c25641858ec2) (w 0x77633b89e6834b 0x682129c471137d 0x103425642b380fa 0x17c216fc4e10342)))) (q (q (q (w 0xac05b42ff88a2 0x231428240898112 0xc9600988a08633 0x11260cd83ed8cfa) (w 0xef222fc5750be5 0x154431b4495804a 0x7940f382b0895b 0x18dc268863e8563)) (q (w 0x13763b5865889a3 0x16ac32e887f0f15 0x13be16282fc89cf 0x309a296c1cf11a5) (w 0x35c1664535811a 0x155621f853081af 0x13822acc4330a65 0x79c66645758bf6))) (q (q (w 0x17960ea83188b93 0x2fa22f4c7071141 0x14fc0f285bd05de 0x23421245fb8a82) (w 0x19064ff88288c6b 0xfc006823312a5 0x19f4516819d066e 0x193e4f386db1142)) (q (w 0x19b625e84c10de9 0x10c6218842d0de9 0x228232fc65f1109 0x19ee1bf86779aa6) (w 0xca343c6070f09 0x86405480170266 0x18fc1de855b084a 0x5e2bb838d0a6e))))) (q (q (q (q (w 0x1652019c01313cd 0x20f43f340a989ba 0x1682099cacd0956 0x34ac41342198aa2) (w 0x13764fb86aa877b 0x161a2d0c2c313d5 0x19744504689919a 0x9ac2cc82568d1f)) (q (w 0x1094104829500b2 0x23c63382ff0846 0x82622883630552 0xff212bc3e11981) (w 0x3b467d43fd87ee 0x1a5e0e98c128d27 0x21aa280c50108c1 0x5940c746bf87c2))) (q (q (w 0x1b2603e84148d8b 0x1b3607e88e91641 0x1e3a08ec53b0239 0x1ab425446cf8866) (w 0x175e1bf85d68d5b 0x212236ecd8b1045 0x180630084711792 0x168a379c8430c75)) (q (w 0x20cc42a46f787be 0x2bc5ea46ff8f42 0x2eac3bd4701835e 0x28b43f44703972a) (w 0x1c4e6c288a88e13 0x20843f08be30179 0x1c6621b8412817b 0x1c7626280f10955)))) (q (q (q (w 0x109202bc00300ad 0x1fa21fbc42707ee 0x1c7e42a87f9124a 0x1e7a344c68913a1) (w 0x22644124721889e 0x1cf641588291046 0x4c415811d1051 0x1d0e2618878823b)) (q (w 0x25aa3a6c4c30a5d 0x15f42f9474f86e6 0xbb66b682ec8ea3 0x1e7a3b4c4fd1a31) (w 0x1db63e687e10366 0xef200bc447002d 0x91c5ec476f824a 0x80615682008ee3))) (q (q (w 0x15622aac6650aa9 0x198c06945598cca 0x7660ec8b5881a7 0x352a289c9d70a25) (w 0x4c04f466386e6 0xbb600182ec813f 0x2d720dcc1b90f79 0x127409947738cba)) (q (w 0x14061b985008267 0x1eba3c2c01319d5 0x188c069478b83a6 0x1986330889081a7) (w 0x1a1a3d0c0131455 0x1994690465b8cb6 0x14061ba85008ccb 0x3512343c01319a5)))))) (q (q (q (q (q (w 0x2d1421147af8026 0xd1c5c347b390d6 0x1a94361829e8f7b 0x13c0298b84853f) (w 0x256c30088468d87 0xc44441460183ba 0x5fe027817e8f9f 0x4023f2c67d0339)) (q (w 0x22143f447e7820e 0x203c03687128ff3 0x4c41288210f3e 0x4c05647ff8fc2) (w 0x167428b85a6815b 0x21061b28bd49067 0x20b206ac0d5104d 0xa9c3a8484397be))) (q (q (w 0xac0e681368ea3 0x3fc07b8952908f 0xa940f44849861e 0x181c27342a58542) (w 0x1b1606d86c489cf 0x12e425a855305c9 0x1b822a9c111063e 0xa7461246e18586)) (q (w 0xba409b484b80de 0x31843e542e9827a 0x213e49f8813028a 0x121a42ec2370af1) (w 0x341c400486181a2 0x208429087b69003 0x19643b5858e8a43 0x4c412882b078e)))) (q (q (q (w 0x1e7c63b8b3690f3 0x1d435e487b905a 0x3dc636488d846a 0xfbc1f9858e9123) (w 0x854106854a87df 0x1edc0df88269127 0x22a66038806837f 0x227a460c4c3110d)) (q (w 0x4c35548c5846e 0x14be009852e919b 0x2b4293876f09a6 0x902056c82f0f6e) (w 0x325c4c848d38d6e 0x12062de848091c3 0xeea471c5611a3d 0xedc29b42298452))) (q (q (w 0x1db40d7850517aa 0x17946c643bb97aa 0xf945a048e98f3e 0x504619882491d7) (w 0x66c43888f180d2 0x22da47ec0fd1642 0x23f4407490782e6 0x2b605687e091fb)) (q (w 0x317a484c3490f05 0x20bc08587b709a6 0x13143a985329217 0x8dc413823d0b2a) (w 0x1fdc214844f077e 0xd8c6488427101e 0x157429c801306ba 0x1edc04583990406))))) (q (q (q (q (w 0x253c3b140298052 0x34ec26280ef0e62 0x3be3f080130f6e 0x74c2cac0e1026d) (w 0x209c077810d0056 0x20940aa808b19b2 0x2092077c7e1101e 0x50c0e9c013154a)) (q (w 0x20a2398c7e10f9a 0xefc0148237195e 0x1cc46198bb71056 0x22c411801302ee) (w 0xd8c3fb880f06ca 0x2acc077402986ba 0xd741b2882306e6 0x8dc65740298052))) (q (q (w 0x20a41df83d71056 0xe3c49a89f306ee 0x203c3fb80291136 0x4c045835d06c6) (w 0x157c59240298012 0xefc2f7842701df 0x32bc14b8c770b52 0x8dc29d88ab1846)) (q (w 0x55427041778026 0x20941df838f88e2 0x20ac1308b070ea7 0x1ac407882302ee) (w 0x1c8c2a1853f0f3e 0x1dac44588db1142 0x5de3fb80130cb2 0x203c58383e10ea5)))) (q (q (q (w 0x221c251869a8ea7 0x10a441388410a92 0x17bc2f888d90abe 0xa5c63b85a9077e) (w 0x14ec4558c23195e 0x843a9882b046e 0x236c445876b02ee 0x14fc45086590e46)) (q (w 0xd7440788230026 0xd943f0879f00d6 0x861b187f70a86 0x6744128141176d) (w 0x19f41dd80130e26 0x1fdc03580131142 0x203c1b287e10f3e 0x844148b3b06c6))) (q (q (w 0x5de1ae80090052 0x11c40aa8cff09c1 0x5dc1df83e1104a 0xd7440788230026) (w 0x15742a083650fc2 0x8441482030732 0x2632010c0290012 0x178a014c82d18ee)) (q (w 0x18044f34177830a 0x1ea403587ee830b 0xc00280208777 0x17be38b84a88043) (w 0x82300c3650479 0x744af40218236 0x1d8e1cb88a68ea7 0x226a18bc3171a11)))))))) (q (q (q (q (q (q (q (w 0x165603180b10b2a 0x1654453caef03d1 0xac1b28d19062e 0x4340d788410116) (w 0xfee35c83fa8b2b 0x209c3cf89ad1059 0x16562ca8600921b 0x180606880cf12ed)) (q (w 0x14da013c0270971 0x1db40d7890f960a 0x284468c49159a32 0x245e3b68d19089e) (w 0xf64030805900b5 0x1b3202dc085131e 0x167a030c37900d2 0x2040d643d9992a))) (q (q (w 0x8c5b246cd82c2 0x89a48ccb95173a 0x3b443842278afa 0x1b360e486cc90e3) (w 0x136a256c4ad0961 0x75c64d491b8e46 0x24965e88536923b 0x336a498c2571a5d)) (q (w 0x24fe32c869b0ed6 0x53c51680c309c1 0x12aa4b8c8a10e46 0xbea4bac37f0986) (w 0x34a40b949798622 0x11cc07a82de82e7 0x10cc251841285bf 0x15c40bc44738cca)))) (q (q (q (w 0x35ec266497d8636 0x5ce0b9856c899b 0x1f324c1c1550341 0x11bc30149878296) (w 0x1d5c33386ed057e 0x17642dd875b0eaa 0x10400882630426 0x30c41448ba90752)) (q (w 0x196444586ab11de 0x2a41f889e712b6 0x60c4a242bf8a76 0x16ee2f48c0288df) (w 0x359a2f4c53b1919 0x1192355c06d1252 0x11961ff86eb1ad6 0x197632e834913c9))) (q (q (w 0x2722375c2a918cd 0xe2c31a46ed80ca 0x34523aac89b06ee 0x8dc64f47578a72) (w 0x1fa24c4c2c31253 0x208a4c5c7f118be 0x3b43db498d88e2 0x26a62268422932b)) (q (w 0xfea4d6c53b188d 0xece2c283730766 0xfee2f88a850a1d 0xcd2287ccf50aad) (w 0x260a2abc341057a 0x1b4640458580fa 0x212e21b884a80db 0x20b23f2c7e51141))))) (q (q (q (q (w 0x139e418882b09ce 0x1e2451e88e11049 0x21fc4f387810db6 0x6c43b686211062) (w 0x1b6e00987cd1a32 0x1f96009807d0fc9 0x5da36dc6db101d 0x53c16f41778026)) (q (w 0x1906320882c85bf 0x2772208ca470821 0xa0426e48a18106 0x137600985a10586) (w 0x18b2299c0130a65 0x4c317462d8026 0x178600985e08c5f 0x19322edc0130bb5))) (q (q (w 0x4c2ee464d8026 0x192600986488bbb 0x14aa298c0130a61 0x4c325452b8026) (w 0x178e00985e28c97 0x26ea34dc0130d35 0x4c4f649838026 0x26ee00989ee9363)) (q (w 0x21fa39ac0130e69 0x4c441487f8026 0x18c600986309107 0x19623c6c0130f19) (w 0x4c4df46598026 0x271600989ea937f 0x1e424e5c0131479 0x4c44347918026)))) (q (q (q (w 0x195e0098656910f 0x22124e8c01315c1 0x4c28c48858026 0x275600989e48a33) (w 0x25ca4ebc01318d1 0x4c64f49738026 0x77e00981de93bb 0x2ea24f2c013195d)) (q (w 0x4c47649e78026 0x27a60098d0091db 0x33a2292c0130a49 0x4c2bc49eb8026) (w 0x6e600981b88af3 0x18ca36cc0130db1 0x4c5b346338026 0x126009804893db))) (q (q (w 0x1af24f7c01319f5 0x4c36046bd8026 0x26f600989bc8d83 0x2a924f9c0131ae5) (w 0x4c13749f58026 0x168600985a084df 0x1a4a327c0130c9d 0x4c33d46938026)) (q (w 0x94e00982528cf7 0x2a20e0c0130381 0x4c3a640a98026 0x27de0098d868e9b) (w 0x19da384c0130e11 0x4c25046778026 0x77600981dc8943 0x36223dec0130f79)))))) (q (q (q (q (q (w 0x4c3e74a038026 0x1c4e00987128f9f 0x22323fcc0130ff1 0x4c42e488d8026) (w 0x616009818490bb 0x25c249fc013127d 0x4c46049718026 0xafe00982be9183)) (q (w 0x24a22ddc0130b75 0x4c4c449298026 0x74643381d08027 0x1f844078a091055) (w 0x26b44104867904a 0x25024c4c829104a 0x275c19b494183c6 0x168219bc14b0692))) (q (q (w 0x14ec64949d78282 0x130c4264a098cb2 0x17dc324484d908a 0x206432b88169417) (w 0x1fa444485e0944b 0xb740ee4a298fde 0x233433f82bd1592 0x28b62b08c309457)) (q (w 0x206440b8d1f0ff5 0x1ff4161811c945f 0x20ac68f87fc9463 0xb0c4d84a359052) (w 0x1f540da87ec9473 0x28f61618a029477 0x1472523c0790341 0xc9439188c3085e)))) (q (q (q (w 0x14760a589f4885f 0x29365a487150f19 0x14ca52ac0411b2d 0x33459345338e52) (w 0xec41dc88bf0966 0x42c28388d709fe 0x126e24d81388967 0x2bc058845718f5)) (q (w 0xd6e136835a89ff 0x208a45fc0310a09 0x7545df4a5f9616 0x29862148d8283ab) (w 0x2c0c536c26d030d 0x22142148bca94fb 0x1fdc03788ec954b 0xfec037c2970546))) (q (q (w 0x21440ed84570f46 0x194427a804d154a 0x172c2788a7d12d6 0x194622e8af887f7) (w 0x15ec32880d507f5 0x13f427885cb12d6 0x287421480ca87f7 0x15ec32880d507f6)) (q (w 0x13f427885cb12d6 0xfec5368c4c87f7 0x29b61ac8c4c87f7 0x29f60f3835317d1) (w 0x115c08581af171d 0x35468c8b79037e 0x79c19383590b96 0x6bc178840f03c6))))) (q (q (q (q (w 0x209c5308b78864f 0x6bc2e5840f105e 0xc9e62683271046 0x1a1641286850f99) (w 0x1b643d889730809 0x19fc407853f0586 0xfec1b387f7119a 0xd4c1ac8ce5067e)) (q (w 0x6bc2074405864e 0x29842028d1894c3 0x3544411435986b2 0x203c1b888270d0a) (w 0xcc3c48d1906c2 0x35415582ff182a 0x10162e583fb064e 0x172c534857b0ca1))) (q (q (w 0x61455488228ca3 0x15ec60a81730bea 0x29d44c641858c0a 0x614037882903ba) (w 0x29a402686550c0a 0x203c161879f104a 0x10143288bd506c2 0xc9c2e5835907f6)) (q (w 0xa8c62c406f94c2 0x29a20c2c1e3182a 0x1d7452f41db83b6 0x211442988510b76) (w 0x120432c88850e0a 0x13420385090a7e 0x8140018c36864f 0xa8c2a08cb91986)))) (q (q (q (w 0xc9c60a818514d2 0x13420381db0852 0x1bc1fd81e305e2 0x76e53685070b96) (w 0x132193c06b11d9 0x31145278359880e 0x101c1b080bc880b 0x203c1af87f7009a)) (q (w 0x76c0378405104a 0x203a037c3fb0a7e 0x1be03785cb14fa 0x25a432a86051461) (w 0x168436c822d067e 0x172c17888250296 0x1f34037853f07f6 0x29e40c2406f83b6))) (q (q (w 0x172c32a8c4d0c0a 0x52e4c38824817b 0xb0c05e833f120a 0x19fc03781db05e2) (w 0xfec3c68939119a 0x241c22c8370817b 0x15c450e8ce50a82 0x203a0c2c5cb030a)) (q (w 0x1bc0c28a7d017a 0x76c1fd85cb05e2 0x2f6394853080df 0x14aa0c2c5b70c99) (w 0x331461441db8872 0x20aa1b8c031035e 0x16f42388821137e 0x208c27e882506e2))))))) (q (q (q (q (q (q (w 0x2f5453480311a36 0x17ca1b8c23d035e 0x63c09783b3014e 0x30ac174892f019e) (w 0x172c32983eb03d2 0x13f400380050b7a 0x346c06d850908ae 0x29a4685850b0062)) (q (w 0xaac1848c2c819f 0x332c17f85ed185e 0x29a40d78d0b019e 0x36c2848bd508ae) (w 0x2e2067c371047a 0x17ca17fc2ab00c6 0xbfc0f482ad0afe 0x29a422b8031019e))) (q (q (w 0x14240d78bd5047a 0x7d441440cf9a32 0x17452881368613 0x34340bf43718316) (w 0x37c174818f021e 0x1e2c15681e906ae 0xbfc27e837117b6 0x115c0d7823d0062)) (q (w 0x142c067837717aa 0x12520bfcd190a12 0x30a466281230bce 0xab40f48cdd05d2) (w 0x346401882ff019e 0x740044357835e 0x62c02e813706e3 0x5fc1ab8bdb016e)))) (q (q (q (w 0x115c11e8031035e 0x142c067837717aa 0x2de3f08d190a12 0x27da067c4c30cc1) (w 0x4b4526417f89ba 0x2332096c679104a 0x105c09683578da2 0x203c4d1882305e2)) (q (w 0x141c11e84fd0f6e 0x4b41b0823c825b 0x3524415412d8a0e 0x12d423489bf0c06) (w 0x20844128c57129a 0xece1b3878d1272 0x17424289c90961 0xb0c1d980070102))) (q (q (w 0x1d541b28aa90ffa 0xddc0e18361101e 0x6bc11e87b7104e 0x142c27e85090a0e) (w 0x33b43cf412d825a 0x1f343db88d7037a 0x4b609681bf0362 0x203c3e6851d1169)) (q (w 0x12cc41185270c86 0x6bc09680d518fe 0x4b20e1c76d06c2 0xa1a1d9c1c30c42) (w 0x329433781ed0536 0x31bc2ff43fb832e 0x7cc17e44058a7a 0xece1d98d18892b))))) (q (q (q (q (w 0x1c642a3855b1051 0x23bc383855f03a2 0x31dc466832502ee 0x1e7c21b87f70baa) (w 0x12ce278876883a3 0x1682284c3790e31 0x24e43c6450b82b2 0x281c17581e88af7)) (q (w 0xa8e15382a319fa 0x772175c2ef09a1 0x139c417457f88e2 0x16de5698a5889cf) (w 0x28222e5c9931061 0x97c12045e78b56 0x17b6382865884bf 0x2f5214ec29d064d))) (q (q (w 0x226c21043279622 0x2c442134421810a 0x1782328c11b01a2 0x2f045ea46538852) (w 0x1944073869b035e 0x194624980690fc2 0x109a330c06b0d35 0x19843cf46518ca2)) (q (w 0x1a146ac87b68d0b 0x162c07387e10222 0x1c0c04f88268d0b 0x109422783030de6) (w 0x214180811b01a2 0x2432883e30d0a 0x1502180c0d10236 0xc0e00e855d12c6)))) (q (q (q (w 0xc04328c0d11765 0x6960d283248603 0xc0618084af0ca1 0x1e9a328c4af090d) (w 0x1a163cd87a51a3e 0x20ba38cc97b1469 0x203a3aec8271182 0x138c21345cb8b96)) (q (w 0x344091801d004a 0x14c43d141238602 0x34409184868ed3 0x1e2e21488848247) (w 0x1e6e257849314e5 0x315451447a38246 0x1cb444e8761033e 0x1e5c38f85310e66))) (q (q (w 0x8140f1893309fa 0x168c1e485a903d6 0x144361853f0fee 0x1a41f0825711d6) (w 0x244d7842912c6 0x26bc00e87d31136 0x1e8c23d896307c2 0x12bc18080d101ce)) (q (w 0x3441b8401d8246 0x48c2578427040b 0x1fc42af894886e3 0x259c0bb853b03ea) (w 0x1fbc4448c550fd6 0x1f743f687990fd2 0x27445bf87aa8793 0x1a1429d8a2d0abe)))))) (q (q (q (q (q (w 0x1e3439f829d0f4e 0x6ec0cf453183ea 0xeee3d488550776 0x1b440fa88dd0a61) (w 0x6ec3304531919a 0x1ff20ddc7a510a2 0xf241dd81bb0a62 0x21fc192875f0cfa)) (q (w 0x10845a087f7173a 0x39c3e983710006 0x11ec257830108d2 0x138c00e81230a82) (w 0x109200ec1230f36 0x111c59941bb912e 0x81421284270603 0x81600e8123095e))) (q (q (w 0xbb40bec49302f9 0x48c00e8205095e 0x2d04180842485db 0x7410282ed0126) (w 0x48200ec123095e 0x1212091c0d118fe 0x14dc0d184930376 0x5f400e80d1095e)) (q (w 0x48c04a895e8347 0xd940be801d0346 0x1c442994123803a 0x68e1b2801c82fb) (w 0x5f20ddc123104d 0x1d4c254817d8852 0x39c41181210f8a 0x68c09180d108d2)))) (q (q (q (w 0x1344e08830840b 0xf8c21488251216 0x11a4257894d084a 0x101c48181bb077e) (w 0x1d4a176c01d01a2 0x4842628a4502fa 0x1edc3fe82ed1046 0x6ec0d180d108d2)) (q (w 0x7408b8b6082fb 0x2e0c06886f285db 0xc2407382fb060e 0x26ac3c688c70ffa) (w 0x68c58d801d0346 0xf8c1f2801d022e 0xc0c49d42ed85da 0x9400e80950046))) (q (q (w 0x3440d18121176a 0xdcc4cd402585da 0x6ec102848312de 0xbb40be802501a2) (w 0x941f08486804b 0x121a012c0d105da 0x34400e80250216 0x4841f18b608243)) (q (w 0x9600e80250212 0x740d481ab1731 0x19420bec0250243 0x109a0d4c17d01a2) (w 0x6a424381171202 0x74068802502fa 0x1c5c5228826804b 0x42441187b7064a))))) (q (q (q (q (w 0x742348b61022e 0x3460d187fd0246 0x1094521844b1665 0x48c5da84af084e) (w 0x34404880250346 0x42c4304025803a 0x48200ec01d004a 0x76068801d07c6)) (q (w 0x23bc46640258962 0x4262be863e81a3 0x4861ba84fb0909 0x1aba091c4350825) (w 0x51c4b986670682 0x7cc51e82c30292 0x3c44bc414983da 0x68e4a085d082fb))) (q (q (w 0x2eb20d4c4110825 0x6920d5ca1b003a 0x222c32c41bb81fa 0xbb63c48032840b) (w 0xc0603981530339 0x7744d88605157d 0x162444a80a88607 0xdc622b85f08613)) (q (w 0xeee11b83c70611 0x180c1bc8469096d 0x15cc2ad43c98a92 0xe6c54e8b6313a6) (w 0x11f406c439b93e2 0xf9646f850c81b3 0x1f82208c4d31305 0x6de3db879f036e)))) (q (q (q (w 0x20c441586070ee5 0x1cd44114421905e 0x35fa1cac379072a 0x1d43334115822a) (w 0x39c5d6407580f6 0x7245a544479046 0xb5416e857e8907 0x53c0088388890f)) (q (w 0x11240d284c1007a 0x12be2388a4d0d36 0x131c25f83c109b5 0x69c38d44b788e2) (w 0xf0426a841509c2 0x1056102854a834f 0x66a231c463123d 0x2a320cdc2f90d2a))) (q (q (w 0x17b46b842f99762 0x215447087a8898f 0x1fbc3e181b50366 0x102c44341b38fae) (w 0x3f434d44d58cee 0x30cc03089ae89c7 0x34606888aa80c3 0x7360e6808d0359)) (q (w 0x6a619287070351 0x13ee5ce846914d5 0x12d20bec1f502f9 0xd7c1044531820e) (w 0x14ce0c8884e8413 0x2eda2adc191122d 0xfb46bc457d82d6 0x1f842e8c80f0f9a))))))))) (q (q (q (q (q (q (q (q (w 0x10a442080ca8bdb 0x81c1f189a90846 0x7ac5ca8bb68ca3 0x1944034804f12ba) (w 0x233447787f7000e 0x150441583e306c6 0x19460d58313101e 0x1c24e8057176d)) (q (w 0x23a43b6466187c6 0x22542a4467797aa 0x2acc49589c30abe 0x1cfc3f08677033a) (w 0x106c192878d0cfa 0x2cbc10380690122 0xf8c32886611046 0x2f5c40a468586f2))) (q (q (w 0x221408c87e90e12 0x46623d84b501ce 0x10a435c8ab301aa 0x2cbc10389a90846) (w 0xf8c32886611046 0x10a455981188d2b 0x236420f87d3064e 0xc34a80910d0a)) (q (w 0x19844118b2f000e 0x4661ae83e30ca2 0x20c4407872b0f99 0x26a421485a9104e) (w 0x13c4c7870d0eda 0x6ac1898bb702d6 0x46412b83650a7e 0x4661f18007040e)))) (q (q (q (w 0x16a4214827d0bc1 0x19f42d18c271af2 0x217419287611056 0x1f843e68c650af2) (w 0x1fdc416880f1062 0x172c08c83e306c6 0x5c402780550282 0x6c208cc171122e)) (q (w 0x19463b6831391c2 0x17b2330c3651a32 0x198633080690122 0x2e62342c1430af1) (w 0x464330869587c6 0x19861c584b08233 0x22bc20f46af9566 0x74559838b0e13))) (q (q (w 0x1c5db83e30d5e 0x46608c816b07c6 0x1e7c065843f104d 0x4661ae81188197) (w 0x744b588f30e11 0x1c5db84eb0e9e 0x25aa357c11907c6 0x139627286618cc2)) (q (w 0x13c384c86b12d5 0x46608c83e30d5e 0x24c357c3e30e11 0x203c36c87fc8e13) (w 0x1c242e581410e1b 0x2e640b5811906be 0x392049c09307c6 0x32c4164709880e))))) (q (q (q (q (w 0x1c00183268197 0x1db2193c6950122 0x244042832709e6 0x1c36943278d2a) (w 0x23444cc83e309d6 0x1b0a369c3e31322 0xf8c00e841f115e 0x214065401d8d2a)) (q (w 0x32e36983270d2a 0x23bc13782970efd 0x9b456e4327919a 0x1dfc11382af03ce) (w 0x100c0658327133e 0x7420d838b06ee 0x4640d5853f04ae 0x21403480930fee))) (q (q (w 0x13ac23d869500a2 0x1a4405e401d87c6 0x1860308b210852 0xf8c003801d176d) (w 0x2f629f8256803b 0x32e3f4865f0fe5 0x1e9c6a186570f49 0xc9433e80cb05ae)) (q (w 0x108c1bc842912d6 0x109c4d4879710d6 0x50408c83e3040e 0x740b8804f02d6) (w 0x32e04987f7017a 0x2a437e85ad079d 0x292c3fd86731846 0x3d445488071012)))) (q (q (q (w 0xc9e019874101fa 0x50449b84e51019 0x5d4466867f02d6 0x1fdc05e8119003a) (w 0x307432b43cf8126 0x28bc0fa86730ac6 0x106e51e881b102e 0x208c1e780f31056)) (q (w 0x1cfc0ce800d064e 0xc943c684490cfa 0x50401c84d7080e 0x2f406580930fee) (w 0xc9e08c801d02ea 0x1f743f68a3d0fbd 0x15e02b801c879f 0x1dc0fa84ef0835))) (q (q (w 0x5fc4fb88171032 0x1e3439f88cd0da2 0xa642ab83fa89cb 0x106c13788190faa) (w 0x139407980f9032e 0x19fc39f8057093a 0x6cc466878d11de 0x32c1e783270ffa)) (q (w 0x46401c8407017a 0x5ac0a080930fee 0x15e00e817102ea 0x1e740da844f1029) (w 0x27dc26e806b0f96 0x81c4d48796817b 0x5c4027816b07c6 0x50405e40cb803a)))))) (q (q (q (q (q (w 0x1fdc0b5842302ea 0x208c3fe80fd0126 0x13c1f180570ef6 0x1fca05ec119003a) (w 0x1f7c161865d12d6 0x32c0d980bd0f8e 0x5d40b581410ffa 0x13c1f1886b02e2)) (q (w 0x1fa205ec119003a 0x25ac27687f30e56 0x1fb42d185a90f66 0x50404987f7147a) (w 0x108c214886b00aa 0xf8c08c87dd017a 0x1f7c0b587c7009e 0x32e00e817502e2))) (q (q (w 0x6ce00e804f0d5d 0x1fec40683490af1 0x6d63fb8a4b0f92 0x6cc0da80fd0891) (w 0x5d40b581410126 0x1dec41180cb017a 0x7402783e300ae 0xb0c34441b38232)) (q (w 0x14643e8881510b2 0x50407e896b09da 0x10a4435817502d6 0x208c06580bd0846) (w 0x1542d187b30ef6 0x7402783e30366 0xfb40ce417580ae 0x202a0dac44f0fea)))) (q (q (q (w 0x6d440188c10c6e 0x15443d9849902ea 0x32c0d982570b46 0x108c4118429017a) (w 0x13c02b877b084e 0x24c00e814100aa 0x104a00ec3e30232 0x255c0d6404f952e)) (q (w 0x15e1028c3080ab 0x26c419285f90bdd 0x24e18880f10f9e 0x249205ec4d50d35) (w 0x1b43cf40cb839e 0x1b6414882d0fc2 0x2ce208cc2b30fed 0x10c19a41758796))) (q (q (w 0x37c09a41b38666 0x21bc4154135854a 0x816154882c836b 0x4fa103c1030905) (w 0x17400442578646 0x34ec0d780b50112 0x149c5ea8c0b02f6 0x95430d81e88113)) (q (w 0x115c044417b940e 0x4da044c52717aa 0xbf2081c10301b6 0xafc504426f81ce) (w 0xc460ca89f4854b 0x17fa191c11311fd 0x10ac44243278a8a 0xf8e156845e879f))))) (q (q (q (q (w 0x203a074c0e90ce1 0x23ea1f6c82502aa 0xc0465289830996 0x14921fdc3250cfa) (w 0xa845ea441b81da 0x43c01582e88543 0x226154808885d3 0xbf21abc3571715)) (q (w 0x4a61618b8b0252 0x117e117823512a5 0x15e411782350ecd 0x1276466867f066a) (w 0x13563d681bd0fb5 0x13763ec81bd0f55 0x27da272caa90a09 0xd5a0bfc17f16fa))) (q (q (w 0x125c25a435783ea 0x29ec33c4519964e 0x155e51d88528a8b 0xb22f7cca90dd1) (w 0xe441bb402d821e 0x1976303862c8bf3 0x34642980d11029 0x209c3cf8cf70245)) (q (w 0xc9438384b906f2 0x1fdc5b288210247 0x34da32fc11706ce 0x86a344ccc7156e) (w 0xff466183250e46 0x58c1bb84ff015e 0x146423484970312 0x145338847027a)))) (q (q (q (w 0xac66381ad0282 0x2d941b386890cbe 0x6260d7811717de 0x1ff44078a3d1055) (w 0x6b40a0836106ca 0x45c5f783670fee 0xe4c282421b835e 0x1f3224bc1170972)) (q (w 0x125c27fc79f037a 0x125e0c48a430f6e 0x12e461b86ed07d1 0x125c48781bf02c6) (w 0xd845b2821b160e 0x14fc5f781ad06ce 0x62408b8003035e 0xc5c0f44189956e))) (q (q (w 0x7a41c9894a8437 0xe4e032806306ee 0x6bc0158bef0161 0x197e29b8bd4892f) (w 0x125e0c481af092e 0x125c344c5370479 0x1a2224bc189035e 0xb2344c189035e)) (q (w 0xe4a016c5050316 0xba409e813701c2 0x43c0168bd50056 0x6240d784970d12) (w 0xb429b8d18805b 0x6da016c189035e 0x8f40c5c1b1123a 0x2f54282876c85d3))))))) (q (q (q (q (q (q (w 0xb601683b90312 0xe4e11e891d0361 0xb60c4802d0056 0x2bd20c5c1890315) (w 0x3842798505090a 0x62c0878137000a 0x43c28c802d035e 0xb400281af0316)) (q (w 0x27c409083768317 0x4dc0708005198e 0x8f401681af021e 0xb60c4818b1a32) (w 0x23b441485731519 0x1fdc0348297051e 0x115c04480b10172 0xb4004805d035e))) (q (q (w 0x2f5411e80311a32 0xde44b6408985e2 0x1a414b84130bc6 0x20a2087c0b10172) (w 0x23bc4768287144e 0x9ec1374121919a 0x6263f089dd0972 0x1b440c48be30241)) (q (w 0xcfc09a4121919a 0x2284116804b0666 0xedc1d881210fee 0x2244168433021e) (w 0x23343af87070cfe 0xb0c413887f064a 0x2402e880f035e 0x8f40188d19005a)))) (q (q (q (w 0x1fda044c82117aa 0xa5c2d1804901a2 0x9c417f80690106 0xc7c05880b904ce) (w 0x4f445781e90722 0x44418b8aef0972 0x13dc0d780890ffa 0x8f4559803100ba)) (q (w 0x240b5801d17aa 0x2aca041cd19005a 0x20c08380db0d2e 0x20e5ea8d19047a) (w 0x21f2044c4b31061 0x2d3a041cd190106 0xddc01880b10762 0x17402983dd09ee))) (q (q (w 0x2f5468c823d035e 0x2acc0188d1a8173 0xb40d780b90012 0x20c5ea8d19047a) (w 0x20c32884f30107 0x13543c184dc8107 0x2494468845508ca 0x1edc0d7853709da)) (q (w 0x12d408584f309e2 0x2e627884f30b96 0x14da087c02d11c9 0x6b402984b9172e) (w 0x328c3cf40538216 0x2402987b7037a 0x6bc191802d0f9a 0x2e423d810f09e6))))) (q (q (q (q (w 0xc8c016800880a7 0x251c0d140b98106 0x4f437f89651286 0xe441da84130a7e) (w 0x2a1c48f870706f2 0x13f45598bb1064a 0x1b34034847b1042 0x42c1b281ad096a)) (q (w 0x43e0d78367003a 0x7741838a5d12fd 0x2c2090c2c31472 0x31242bb89b308c2) (w 0x48431f8cfd08d2 0x20a451c897f060e 0x2334368812903ea 0x1b34073805d0102))) (q (q (w 0xd9c3fb87b71486 0xd943fe801d035e 0xb405c810f101e 0x2205cc08300a6) (w 0x35408581ad0102 0xc8c01680b9037e 0x23940418053035e 0x348a029c02d0106)) (q (w 0xc9439187cd14b6 0x203c0298827104a 0x108a041c1bf0216 0x249c00440b99136) (w 0x2722087c02d129a 0x33f437984b10a02 0x7d43c283071052 0x6bc09482c30cf2)))) (q (q (q (w 0x203c46686d10ffa 0x1fdc073810b0f6e 0xd9c366808100ba 0xd94029810f000e) (w 0x1c0c414410f8106 0x1b4409481eb03ea 0x203c1b387f7119a 0x1ff4085894d0f6e)) (q (w 0x486087808d06ca 0x4d636684830011 0xb4087808d0242 0xb409a410f8106) (w 0x16c3aa4121811a 0x486090894d1136 0x2c405a8221006d 0x4b428687bf07fe))) (q (q (w 0x42c4a6808100ba 0x20aa01bc02d035e 0x11a44df86030d76 0xb0c3c68939096a) (w 0x20944108c570806 0x1b341b287fd101e 0x14c0878121006e 0x121425a41218106)) (q (w 0x350468d413580a6 0x1434096813502d7 0x14c0d780370242 0x2b6a01bc10f0106) (w 0x6ac414410f82c2 0x40a090c7f711da 0x31dc35c85f30452 0x28840348121052e)))))) (q (q (q (q (q (w 0x1ff4004815f035a 0xd9c3fb810f06ca 0x290c085802d035e 0xd9c09187f68207) (w 0x290c08581031042 0x254201bc083006e 0x299a041c037035e 0x1eda081c10b11ce)) (q (w 0x14dc272810309fe 0xdc02981af0106 0x40e48488308107 0x43e40787cd105e) (w 0x203c090c14b0e19 0xd9464d85cb00a6 0xdc0418269035e 0x20e69386d8806f))) (q (q (w 0x48e01b891d0db5 0x48c3b6805309c9 0x1a5c57e4123806e 0x346411e80db020e) (w 0x4b601b812317aa 0x1b4455a820d05f9 0x97446685bb05b2 0xb0c0bf85a11472)) (q (w 0x39c08887fd0e1a 0x14c1f68485096a 0x10a41bc80370fc2 0x2084412880f047a) (w 0x4b4004803900a6 0x29cc01680370246 0x14c6a8403980a6 0x291c1e0412d86e6)))) (q (q (q (w 0x20bc0738477099e 0xf945fc84df0a56 0x19f441280b715a2 0x209c40783251186) (w 0xdc3f0805307da 0xdd4410812d05da 0xdcc1ba84610912 0xe621481230072)) (q (w 0x1692091cb0d132d 0x20942108a23077e 0x16a41168a69104e 0x15843fe85db0b42) (w 0x1c8c091882f0092 0x20b443f83250ebe 0xb43f0882707da 0x1144407842900a6))) (q (q (w 0x20a468c889b0896 0xdc01c8bd50356 0x6dc0ea876c8093 0xdc01c8049089e) (w 0x1260d7865e8073 0x1fda091c0391421 0x8243fb412d811e 0x28840328376826b)) (q (w 0x1641458009016a 0x23c68c802d035e 0x167c34040598092 0xa5414b85dd0b52) (w 0x27fc0f5853900b2 0x82441685611242 0x1d7c047842506f2 0x1243c6873f10fe))))) (q (q (q (q (w 0x48c414882f0072 0x11a45fc4059806e 0x44406984b50fd2 0x2094407802d06d2) (w 0x1c8c02c803700a6 0x166091882f064a 0xc46878d1b0011 0x6bc0918d1900b2)) (q (w 0xdc01c8049005a 0xe401b80490726 0x16601b82e88093 0xf7c0048aa11719) (w 0x196c2d4859d142a 0xb40d789cf060e 0x1de468c853f00b2 0x124414805310fe))) (q (q (w 0xdc091882f0c0e 0x20b4578899e816b 0x16a429f8039016a 0x20bc02488310cb6) (w 0xb0c28840b580a6 0x14ec4d685ff046e 0xcc4ad87411056 0x20c405a882f0c0e)) (q (w 0x209402488211052 0x233a05ac80f00a6 0x7c42ff860b0c12 0xdf454587fd0586) (w 0x16b42d789ff06f2 0x5fe3c6873f0a76 0x28541ef816b0011 0x346401681af0b3a)))) (q (q (q (w 0x5fc2c7416b97aa 0x209a0bfc53b078e 0x20ac0b585a913b6 0x209429f856102fe) (w 0x1d0443f875f105e 0x2084414803312b6 0x164091880f016a 0x20b402980370092)) (q (w 0xdc09180b5016e 0x20b430287728093 0x29a460f88311336 0x20ac017803103d2) (w 0x6bc0428d3f1a1e 0x1665ea8d19047a 0x288409c85cd1a05 0x33c2042c10701b6))) (q (q (w 0x16402d8b2d0c36 0x20e404280091a7e 0xb458c8a69132e 0x14dc11e8bd51a32) (w 0x28e43fe4059835e 0x39c088830700b7 0x346c1cf8bf70c7e 0x3544331803114e6)) (q (w 0x2f5468c802d00b2 0x203c0d78537047a 0x14c01b80390092 0x1263c1882e8073) (w 0x19f42348a7b0341 0x10bc19289bd00f2 0x16641387e1105e 0x12c41df85a90431)))))))) (q (q (q (q (q (q (w 0x11a441584df0bb6 0x1eec11687230ebe 0x1684192887f137a 0x2b3c2af85530ffa) (w 0x164568882d1086 0x20c43f0882707da 0x203c68c8a7514d2 0x48c4108053104a)) (q (w 0xe601b80390356 0xba2029c2a90fed 0x63a01bc0370072 0xcf201cc0df069a) (w 0x2161ae8059859a 0x1b140048169048a 0x6bc0f3806306a2 0x346411e8037005a))) (q (q (w 0xe4042406397aa 0x2bba042c1af006e 0x95c02440b58222 0x2f5411e802f035e) (w 0xcfc1aa8831031a 0xe40f48007010a 0xdc11e8d1902d2 0x29d2024c063035e)) (q (w 0x7d4418882909fa 0x2d43fe89e70f1e 0x2f5468c823d035e 0x20b40708afd0852) (w 0xa5c156821f027e 0x12c3fb882b0162 0x8b4124824f00a2 0xe40f4802f0092)))) (q (q (q (w 0x8f401b81af02d2 0x1260318bd51a32 0xe40f4802f026d 0x240b2810701b6) (w 0xdc01681af0092 0x18c5ea8d19047a 0x7a416580d88073 0x36c34b802f06ee)) (q (w 0x2468d8165020e 0x18c01c805d00ca 0x6bc11e8d1917aa 0x1152016c037005a) (w 0x247401640398936 0x12e508802c8093 0x2454073835f0231 0x209419281450cfa))) (q (q (w 0x113c22d88211322 0x1f843e680370096 0x1392024c02d0092 0x1243b6853709e6) (w 0xdc1b081af005a 0xde03a866e805b 0x13842a783bf1a91 0x27c425c846906f2)) (q (w 0x1cfc1928723022e 0x7d41dd882b0f1a 0x150c3fe8821104a 0xd9c3fb836106ca) (w 0x6b40b1814116ca 0x2404381c9022e 0x2adc51e885a8093 0x7240d681410fee))))) (q (q (q (q (w 0x12e1b38117010e 0x14fc1168b75160d 0x1240258a9d0b42 0x7240d6814102c6) (w 0x2408b808716ca 0x2012025c36106ce 0x1241b2804b156e 0xff41f440498012)) (q (w 0xde400d8a25160e 0x205c0fa84b90a7e 0x58c02487fb156e 0x21c08b8b65035a) (w 0xd841b281c90012 0xdda024c3670fee 0xdc42f98bb10806 0xeec415404b88ae))) (q (q (w 0x315c5838821104a 0xc8c3fb853f101e 0x1460898483011a 0x209c4108843009d) (w 0x1a4027c3250e0e 0x18e0898483011a 0x19641784110f6d 0x2b443f385a301a2)) (q (w 0xddc53482e70806 0xbe40c7825103d2 0xa3c05382ad0556 0x18c02582970156) (w 0xb423e80cd18ae 0x72419187f706ca 0x120c046806902be 0xd9c02480510226)))) (q (q (q (w 0xb840c7404b86c2 0x12c08984b480a3 0x89426840498092 0x1342025cc490c7e) (w 0x2bc05882ad0bd6 0x28e440e40638096 0x42c5c180e7005a 0x268c02486cd06ca)) (q (w 0xd940e4806306c2 0x42c02e80810006 0x203a031c0490d9a 0x42c5c180e700b6) (w 0x317202dc3650d9a 0x88a03ac1e50562 0xd6c1368af718f6 0x38c02d804b015e))) (q (q (w 0x174085806300ea 0x1c04086cd02c2 0xd841b380490006 0x1112024c1c906ca) (w 0xe0018c910732 0x12e2248aad1379 0xfea02dc46903b9 0x21fc39489ef13e6)) (q (w 0xd1c0c2836e80c7 0x1d618a86990daa 0x1d416c82db0c95 0x183425e86ac80eb) (w 0x1e45b5408188d6 0x21e0a78448810b 0x29e00780110cad 0x2ae02180450151)))))) (q (q (q (q (q (w 0x25aa057c2111af9 0xfb40e940b18aee 0x2b60568826816b 0x34652689831089) (w 0x273206cc47117f5 0x1fda06fc82d040a 0x1acc0fd40e18ea2 0xb0c238881281c7)) (q (w 0x44643b8844820f 0x19ac039815113ed 0xbf418781fb0d62 0x233436882c30cf2) (w 0x45e38a86dc8227 0x23d208cc5710dd5 0x26dc336412381fa 0x4de4c184af13d6))) (q (q (w 0x74209cc6f118dd 0x1c1c416879f0a12 0x31dc14381eb064a 0x4fe46688ef0fee) (w 0x200409b8a550e25 0xc9439188030ff6 0x1b9c257811082bf 0xc9433e815f01fa)) (q (w 0x1b3c41041119046 0x209466b882082bf 0x221420484de82c3 0x2f9c0f282ae82c7) (w 0x31340b98c1b199e 0x8b42bc41658b7a 0x150c0d5811082d3 0xfcc26585b88223)))) (q (q (q (w 0x1c9c32d88c90756 0x6ac411416b910a 0x61653b8a6882ff 0x10940f5806912b9) (w 0x1f943fb41898aba 0x3294337418b86c6 0x18c2678982831b 0x2eb409b882280c7)) (q (w 0xd8c3fb80e700e2 0x101c2a1871313de 0x130c0bf413782aa 0x108c01a8822831f) (w 0x1c4c39180690356 0x172a01ac155064a 0x209c3108a750a0a 0x3f403187b71046))) (q (q (w 0x22743fe870d10e2 0x23344f7818b0ffe 0xfb441281911042 0x101c0884063901e) (w 0x203c4128827026e 0x1ac390411180c6 0x203c2c58713006a 0x62e07e817e806b)) (q (w 0x44401a87fd13de 0x18e407882500c6 0x44601680b51045 0x19b2031c82f00c6) (w 0x61c0b941a38cea 0x6f65f2823e830f 0xc9444e87070d55 0x27cc33641bf919a))))) (q (q (q (q (w 0x112403c872916d6 0x2f634d80bd10fe 0x20c4265860713d1 0x189427e898318b6) (w 0x174443f87290f02 0x20bc2c4819117c6 0xa2c54241d19042 0x7ee2de896b0b46)) (q (w 0x2acc1c8805b0961 0x20c4303803b0f9a 0x203c3fe82c303f6 0x260a02dc82f00c6) (w 0x81641181fb8986 0x7443fb858b00b6 0x1754413882f00c6 0x2a841cd898080b7))) (q (q (w 0xf6c1f380ad040a 0x20bc031819100b6 0x316c417405b904e 0x16e02d88271086) (w 0x812056c1eb1a79 0x209c41781d18356 0x2c7a02dc05b0433 0x251210fc99111a2)) (q (w 0x13cc27888b50b96 0x1e04110c52709ae 0x20bc031805b10fe 0x87e1f0821e80b7) (w 0x88e1c6844b083d 0x8a61f082259566 0x27a4073846b0951 0x360c18b87810e2e)))) (q (q (w 0x8040f4887f064a 0x80630384c30f0e 0x21fc6c1878113d1 0x3f416180810c0e) (w 0x117417f82010ffa 0xe8c0188831105a 0x6bc55984fd0f0e 0x130c0c88bd5047a)) (q (w 0x20840168823104e 0x1b6c40780630b12 0x8a402d8191105e 0x16c5ea86db00c6) (w 0x13cc36d42018322 0x804031805b0322 0xb7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(1,70730683825116388485349511),(9,4612167936026800939039),(11,1121523315909451977),(14,14698537099),(15,8523413693231168536719),(16,13893034119),(18,118211393142935),(19,8486470643495065673878),(20,111230030490288337657135151),(22,1761313),(25,416),(26,571996307864988826552339005471),(27,23878203610465966420541455),(28,68009788921096004305076369),(29,4612122900030191558685),(36,1008924524702572689),(37,968323949811458074),(38,139104932995150),(39,8855446079908441407502),(40,54710497992602620552970380),(41,132503030603822),(42,71032730551344142352498827),(43,58830852251686),(44,56826413423925238221193362),(45,1117021915707818015),(47,9335174030111239102689),(48,319901816720906870535249776034878350155790),(49,1117019715812147231),(50,136349643186208),(51,1139534415414354127),(54,100954161410891702050938959),(55,139104395567159),(58,7707625170668330071903551304826904),(64,4612122915425703313430),(65,8043492070644423024695),(66,15089792469102649106447),(67,409845160357314579),(68,120407127457825),(73,544983939262373913),(75,1040445326933483655),(76,1139543212782157992),(79,1117019163707097185),(83,58830784421895),(84,58830449360938),(85,58830448975883),(86,11142761253863632003114),(87,1360118426701742121),(88,1139547610560651483),(90,119859250389023),(91,1139543211909562401),(92,954876934013198478),(94,29319661214940391251632150),(101,1085491219952558233),(103,4464621029226963460152),(104,8265123178124996247574),(105,1035928528602734689),(106,123155772473377),(107,116010692018355),(108,3357699267020460384278),(110,569517102945257196904988704902),(111,9187518994582233817200),(112,1121528812326428718),(113,30829305680793252013359110),(114,9335174030109292347470),(116,14942002325038624227334),(119,1612416773058781282),(128,55616380669045303061651592),(129,138546585755677),(131,8043618133502381711411),(132,136905372401833),(135,138555109621916),(136,119859249946655),(137,20106642437638784940331754355576422406),(138,8523382168583600005267),(139,1896135304252424214),(140,9187564043225038971025),(141,118211393020039),(142,128658296438834),(143,1085481322938507406),(144,8043618185734083018811),(145,11437373171306787553311),(147,86446239720617418101612566),(148,11437247068317057032217),(150,113809185431598),(151,8486466158039661658246),(152,225331384312115152915699851293),(153,103371201177208931308200006),(154,132505043869742),(155,571990866812955974236476014623),(156,35364179619045444489150503),(157,136901614207129),(159,1080959577744859150),(164,3947868974391583105053),(165,119857236893723),(174,27202970889757340920266758),(175,7600621570451344990256),(176,86446239810636085341716511),(177,104575662474886722212806671),(178,626472622171607642554435485853),(180,94012271190042),(181,7707625170971742298597752312651808),(183,3210107309380807507974),(185,1139543212648005808),(186,13355924648407215857675),(187,62129386946608),(188,8560329705974331482318),(189,9187564043225441599641),(190,93696215596118192817561625),(191,15503843414),(194,9335137995815990780061),(195,1139543212648259760),(196,6125859696912937899834266526113839),(197,1040445317067300887),(198,16624648679265192862998538),(199,1040445321497026649),(201,1085496716705276043),(205,16926990841650492131721238),(206,1288047087694594062),(207,1288047087694561294),(208,1288046537603203086),(209,29319735037954830299922472),(210,47834259308566),(211,258938448241298791826545500775206501218662569782427654),(212,27506272508047993652527118),(213,15503909071),(216,86871888822305),(217,1414163272303001611),(218,128655343083563),(219,86871620321313),(220,53332152672281),(221,391858252256043039),(222,32038231518424478720802822),(223,7932460283098153869329),(224,409845160357371918),(225,139098691076129),(230,7637668203529170501777),(232,1040445321497026592),(233,14630445082),(234,123708950945945),(236,123708950913169),(237,1585329197751664717),(238,7785300018),(239,111234457600773039487164461),(240,222104838832168),(248,13208413748962376736809),(253,66526963752992),(255,1121523315976298665),(258,117655865139232),(259,5866771764703640297614),(260,132505044115601),(267,623997044324487282064853745838),(268,1117019716214972448),(269,453138044387519280696312119432),(270,9150666051479267893455),(271,1058472921126363343),(272,1711491568157278329),(273,1040445326933696657),(274,8523382164185217736849),(275,136905372598441),(277,1139547611097522389),(286,123155906756641),(293,12482699315),(297,58829979705423),(298,136905372278937),(303,10994750418568285085706),(304,71032472508611137922777223),(315,8892389092256384262289),(334,4169428061659701960721),(335,4132304886632550826000),(336,8264938578374802260001),(337,1121528813869998255),(338,37480648475195075696345126),(345,10551893420373029634070),(346,1914056233065988110),(351,307042076919425948391274004518),(356,17531416866987303042629638),(363,10551749296938616569873),(367,856757880895007686586643243027),(370,9187428909396083916950),(373,76473745654669071705620632),(375,1139547611097522345),(383,72845455256526777952116872),(384,10551947481160811274251),(385,1121441390883389462),(388,126451018448938),(390,1139543211574435985),(392,409875397061369871),(393,8302021208359581130785),(395,55315034689386229911437448),(396,132506251952285),(397,1121528813870252205),(398,136905372393641),(401,120410952949907),(402,428),(403,13651113089833116254247),(411,940939013525403961419945697309),(427,463903200970727471),(428,139104932995279),(452,30830486416546749686562822),(455,12765556774406822780959),(458,8523328116583991533599),(473,139098825392161),(478,123155503128607),(484,916183835864812461557218558002),(487,53331616178208),(488,32039633624114613744893962),(489,67797402372312750923445173886997069834),(490,7261726632732959085979889155498082),(492,9298240006267967348906),(497,1085494517749325969),(502,119859249930267),(503,1630361895557537869),(506,112443752373287389384572978),(507,113813212414094),(512,129206643695786),(514,8195009662498192237714924686901287),(519,139104395993248),(521,1504246261309030414),(522,57181517660198),(523,100065759387671),(524,13288783958),(525,2914833287466285522969),(526,945838393240854617),(536,1837530776011939919),(547,127007485247511),(548,17594266632214),(553,15101132890),(554,123709286916241),(555,132505379938449),(559,17833574512392270791196678),(561,76171514159228618242900112),(567,14020088512495348850715),(569,826978101976098343806891646990),(576,9335137998015014060238),(577,5866771763054372855950),(579,50033618034741),(584,162181455118376),(586,11437229051170372370439),(590,18136064257743956060880902),(592,3579078225698459222047),(595,1540279456911474758),(596,1540279456911474710),(597,1540279456911376406),(598,9187577554025263587538),(599,252569087823042508302728814614),(601,139102919049249),(603,856691080549234782378760749062),(605,1040449725517127830),(611,360331405596942367),(612,12618117932005862875158),(614,240187269024894923367306575878),(616,1121523862779265176),(621,190221619183690),(623,190221619118106),(624,1558295504352788506),(625,391843406298734606),(627,1135043461647253564),(628,1414190210337841178),(631,1396146123604934675),(637,7505063546636816165178100044316722),(642,15101132957),(645,409860005375066123),(647,8560329705972183736494),(649,129207784661197),(650,100949106403997718168330257),(651,130304208887976),(653,940940819941246109653683413072),(654,50033618018333),(655,86441553675605619815735313),(656,86445796845599329597259807),(657,123623216985036756824997898),(658,355810211233259542),(662,1139534414675697817),(663,193520556769312),(664,118211594100883),(665,981886983817388059),(666,8670956117324985524369),(674,11437949715072487456823),(682,1585329197751205905),(683,8634085119684489592865),(684,12987016787981637378080),(685,113809922727967),(691,36573880323514957748928556),(694,1139543212648169648),(698,12765592805402864934938),(700,32989308600346),(701,371),(702,8080637785666252587147),(703,63777782030386),(704,16980385820),(706,86441553765684210439544854),(707,11585118260681968443421),(709,1499182),(714,1008920128266493985),(720,32439284351002),(731,76171514199764864320848078),(736,9187564045425672847533),(739,1058458625931321514),(740,9335174029561348718773),(741,138550948626493),(742,1121528812594897041),(743,9335151511563211866289),(744,837755294745616398),(747,12618036867212570648598),(749,1657386792527921232),(750,1657386792527921200),(751,9187577553474702426318),(752,1657386792527724592),(753,1657386792259289136),(754,132506251927705),(755,563012083009773610),(756,109412398870107956376723535),(758,837756402578751502),(759,503669413082284387587133374349276860506156),(764,1040449725651321031),(765,1139543212111134889),(768,1058466322848080019),(778,203426094538802),(783,76473708756678421285077164),(784,139103321661585),(786,12987052816778052313120),(788,139103321661456),(790,1693419988130267224),(791,1693419988130267192),(792,931039717331005828323848421448),(793,66527433523256),(794,936862535235395729),(796,1139547610493149365),(800,13208949747138566045766),(803,126458200178759),(804,1711436585663037500),(806,208915598770236),(807,2170366398229017461856369264246802),(808,1013430323286081569),(809,1657439569421631536),(811,58830784872486),(812,424),(813,8389599340),(814,1693422187489067096),(816,1139531116678103247),(818,508960090113040416),(819,213856219643910),(820,1139547606466494617),(821,216055242899462),(822,1837521980254511180),(823,213308745809960),(824,222652312666118),(825,224851335921670),(826,224853617901608),(827,1085454381278830623),(828,1396148323836420118),(829,463919145969901590),(830,3514655),(831,3547451),(834,270248416054075421),(835,927837191353401366),(838,1121528813467541680),(839,28723617905),(841,3357573164031870754841),(844,4427475311459307946008),(845,17594266599438),(848,3318049),(849,216057524879400),(850,218256548134952),(851,220455571390504),(852,216059672625224),(853,827030392371196752716760342545),(862,463901001343385614),(863,1058466322848489614),(864,8855085730906832756774),(867,13872496542762679066649),(868,12322780866295170981919),(869,13208332681418425950255),(870,716158662482206859),(871,4612194984015663063088),(872,3547447),(876,32989308706842),(877,102265185861665),(878,1540350933690155030),(880,4612231004014038671389),(883,10551929453568162258970),(887,3318099),(890,224306009833544),(891,1062978718434410635),(893,1139547611365736648),(896,67706339863979995392180257),(898,3481935),(899,3514703),(900,1139547611097325726),(901,3187027),(902,102266795687962),(905,409860003831472142),(907,3514711),(908,108208048433064985868288047),(910,12618009843414642122777),(913,3514715),(919,9150670557278186627245),(920,981871590655057979),(922,396364600662482975),(925,1058466323049431179),(926,13651644583316341571634),(927,3449191),(928,3416427),(929,113643491678320666228826199),(934,1585333595798167584),(939,13651612981694099316791),(940,200666509836360),(941,37480832969660159670714408),(942,1117015858729320480),(945,118211392774279),(946,76473745650164370754699433),(948,12987516713378261499920),(949,3481963),(950,86871888756769),(951,123147517157401),(952,1085496717980688557),(955,11585118278274758623261),(958,126455515504777),(961,8389599292),(962,1116992773346967574),(963,62128917250127),(964,3416411),(965,14026547232),(966,420),(968,463920795304517711),(969,86441553801710807428620317),(970,1008893188151312417),(976,128658296061990),(983,8486430115495793778730),(984,76473450479738993235148974),(988,76473708761182573218447534),(990,14020088509751536082989),(1010,355810211233259546),(1020,1008893183318556702),(1023,8043708259925788590112),(1049,1058470170803470504),(1052,1121528812259319953),(1054,8043744286519219970071),(1055,1049465171444646094),(1057,131955220553809),(1060,299607785746815195682787483658),(1061,34155954825249060334985233),(1062,9150593986729276547159),(1067,8892344068353730928655),(1070,481918149437284378),(1074,9298276032309361516649),(1075,94909310897861870236352559),(1076,12322934001327489499206),(1078,11142342353119804121105),(1081,1058459725644046478),(1082,1058459725644292241),(1084,1053962166820683855),(1085,111230030490288337657126959),(1086,14698127484),(1087,413),(1088,1058460275534192779),(1089,66528238829624),(1090,6510215200),(1091,53332220182560),(1093,3481959),(1094,3800385095994014294027),(1095,544999334170386520),(1096,11437373171306787553299),(1097,1612345298024603689),(1098,15705358435),(1100,13651072556336153288754),(1101,116562259992721),(1102,3547423),(1103,11142297321521979711530),(1105,11437445228900892729391),(1106,114363101986887),(1107,55314997849942927288221841),(1108,1053968768856514614),(1109,11142315338119512449038),(1110,1013423728900579470),(1112,139104596893867),(1113,88521223381088),(1114,8322285658),(1115,1139543212648366288),(1116,1139543212648317130),(1117,851248505401106459),(1118,132506252337312),(1119,1013396238089986185),(1121,3514721),(1122,91277847448039477437923375),(1123,3449143),(1125,1531950),(1126,432),(1127,3099395317540793450536),(1129,14905446625006609326090),(1130,14905478146905801613352),(1131,16980385992),(1133,3481903),(1136,123709756219537),(1137,108203325476540737525309487),(1138,120407194820742),(1142,463901001410535438),(1143,3547439),(1144,1058459717925560335),(1147,9150593984536427307062),(1148,3416445),(1149,213310893555784),(1150,708172734500929640585205383199),(1154,1414163272303042586),(1156,68727597391901),(1158,12987588814957059964960),(1160,968388282987126926),(1161,68176164085843),(1163,113810057953313),(1164,8523413693780991590574),(1165,235851351736394),(1166,15100780689),(1167,138555177107668),(1168,13208413754460270542886),(1169,1053929181136314398),(1170,132506252435616),(1172,37782879731931553494065183),(1174,9298244509316563935374),(1176,8670987648569691291822),(1178,1040445877024571527),(1180,3449203),(1182,132502963200105),(1183,515045622238861879591110434838),(1187,833263249520951440),(1191,113808983597127),(1193,1918659564040838266886),(1194,32340684347767820887670790),(1195,129207784136843),(1196,1135043456143368222),(1197,3416435),(1198,11142315338119445266446),(1200,1666400589724663858),(1202,129207784038539),(1203,111225640025575111036100625),(1204,1139543212648317098),(1205,16980336840),(1208,409868250168680467),(1209,481918149437308975),(1210,103367622153040725921095702),(1211,1058466323049865370),(1214,75264524642109967228846253),(1217,6510280736),(1218,118211393167510),(1220,13356478657140603314218),(1221,74961665669069155716038686),(1224,15101288648),(1226,83566574952471),(1229,1121530463741853896),(1230,15570280565),(1232,115462009700438),(1234,14094090326),(1235,113813144911958),(1236,1085491219147604110),(1237,1302574),(1238,13355924651156800397354),(1239,1058466322915647686),(1240,30790016974870),(1242,10551929440923711389721),(1244,68727597629496),(1245,544983387359035417),(1246,6107578394),(1248,563003285842837578),(1250,32438948806682),(1251,13356005721448725102666),(1253,114860719424487787185266717),(1254,1121528813870252208),(1255,13872496542763753201720),(1256,7785431122),(1258,32989308665882),(1259,85216111026218),(1260,1139539913509298381),(1261,13577312604388730871887),(1262,37781108826483329887191071),(1263,1085494518957400233),(1264,1558304301049831450),(1265,1035925232752582790),(1266,58830784905258),(1267,26391433527334),(1270,1711436585125765149),(1271,409860003831472150),(1273,1585320400450592800),(1274,6107619354),(1275,17044175241230),(1276,1035946125889749192),(1277,8486466158589753508040),(1278,26297235985448724523532298),(1279,13208413754460270772294),(1280,136904701657257),(1281,481917599077490714),(1282,1040455772629557383),(1283,136905574195431),(1284,59380809392170),(1285,14020088505352952709171),(1286,1558295503815794719),(1287,891425031574052344718489616454),(1289,11437373169657520209951),(1291,3911169165215450349574),(1292,100949475365906288218857546),(1294,1121528814205984976),(1295,10551893412126692425745),(1296,118211795427475),(1301,481930244065239087),(1304,1053968768856653883),(1305,3357681263619953197062),(1306,13208922725544895512623),(1307,12987070831177098764368),(1310,481917599413035034),(1311,1135039063265132746),(1312,9298240006267967471818),(1313,123155504037921),(1314,12618009843415447429145),(1316,203426094669906),(1318,50033685356566),(1321,563012083009781840),(1323,76171182131347190535807180),(1325,14429634643),(1326,16711614581),(1329,1139514621117661341),(1330,179771359182854),(1332,16980181149),(1335,132503232192657),(1336,1711436585998622827),(1338,127008224501961),(1339,1085494518957662409),(1341,14430126103),(1343,36271648864101102147436584),(1344,1121523315976626377),(1345,132506990485703),(1348,127008022667399),(1351,222108463186019),(1352,1085496717980950733),(1353,6774587278111916776881606179225670),(1354,986406530055225478),(1356,198465338834984),(1357,127008761258150),(1359,9335137998014275797193),(1361,1085481871217631337),(1363,13577366650333038387277),(1365,9298244509318174744777),(1367,1612416773058781222),(1369,14698479773),(1371,127008022716551),(1372,297137346941367964621597106216),(1373,8560329705972183711912),(1374,127008023060630),(1375,16712106041),(1376,1135044011470151891),(1377,1121528813870399662),(1378,1540278906014392339),(1379,1085496717980852429),(1380,11585037196439035723823),(1381,1121523315976560841),(1382,1540281106246066246),(1383,16913473768),(1384,138555177181415),(1385,138555177181385),(1388,1121498024121827481),(1391,1135044010396311761),(1393,891425031574052344718489354278),(1394,13208990287230585585702),(1407,136905573720217),(1408,53199119357155448965939336),(1411,8670987639222433071242),(1414,1139547611030405333),(1415,9335174029561080414408),(1417,9298240006267967594703),(1419,1666400588180938805),(1420,119861197529289),(1422,8671010166567827783815),(1424,10551929453568162258958),(1428,9298244509318241714379),(1429,1058460275534569670),(1434,203421664428114),(1439,136904701190297),(1446,12322934001327489499150),(1451,139104932528309),(1458,118211392749703),(1460,1116992771535577142),(1461,1842004685268148230),(1462,1824007878944710662),(1463,13429788193594314203180),(1465,1044962122311000233),(1471,136904768422005),(1473,136351656902713),(1476,8523413684433464967302),(1477,1396148323836420134),(1478,6789122481387425939603),(1480,1040445877024710791),(1481,138554573168812),(1484,986402131404865678),(1486,69823804979453883109982342),(1487,203423811911730),(1488,31131758528153741401669642),(1490,13651113082135461191735),(1491,129204025663563),(1494,127008023109782),(1495,968390482010407062),(1499,986405979695562898),(1501,1121528813870399654),(1502,11585118260682304167978),(1503,123708950970525),(1510,9298240006267967209642),(1511,927828394320977935),(1513,12617969311018801094687),(1514,123155906691105),(1518,1585329197751590944),(1520,13577731441903123890273),(1521,113260301246479),(1522,164378196393990),(1524,1139547061005811892),(1525,119853948723275),(1526,8523413693231168536710),(1528,127008760971335),(1529,1139539913509134509),(1530,1139539913509036205),(1532,1558295504352665631),(1536,1139543212648366256),(1538,9298172442926768193692),(1544,13577348635934797389872),(1546,1121528814205984944),(1547,1049465722005807314),(1549,1139544862318485692),(1553,13355929156955920621615),(1555,1058466322915647630),(1559,1121528814205788361),(1561,1058466322848104590),(1562,108202698242195238399959087),(1565,16980336668),(1566,2103172047373022330904),(1567,8707921672960638042284),(1569,8671005660219421343883),(1572,128103306305670),(1575,138554908500148),(1576,1058466322848104531),(1577,136903225057464),(1579,119860593516682),(1580,75264524642109965081100456),(1581,66526963695648),(1583,544988887132012576),(1587,1085495067438088337),(1589,11437373169657520111647),(1591,1819518574713471015),(1595,131951059410991),(1598,12322888959833724805134),(1601,8671005660219421368459),(1602,9298240006267967193133),(1603,1058470171944239243),(1604,15089702393262884872232),(1605,1842038771873669164),(1607,114363102445583),(1608,1040445877024596103),(1612,1751932692720738310),(1613,123705796829329),(1616,106390084321065885076029457),(1617,123709286514833),(1618,1751930493697449994),(1619,792729752825872427),(1620,11437526291494759424041),(1621,6288294709540321106910483858055195),(1622,17833574498879822037737478),(1624,299598718729367594470465421318),(1625,136901345615989),(1627,9335174032310597722319),(1629,1000367381845491118793814278184),(1630,1823983689688825871),(1631,1085495068646301872),(1636,7416419864085382987921),(1640,1121523314298642585),(1642,1010267275345448851108805279782),(1644,123708950945937),(1647,7711644334306893152404),(1648,1135026959375073312),(1649,127558852329543),(1651,1058458625931436205),(1655,584378731421040985658298343599),(1657,139104932503705),(1659,113259361722383),(1662,136905372786872),(1665,1121498023584923801),(1673,7859141725703172726934),(1674,13651032017342168522807),(1675,1824007880823758854),(1676,123155906789409),(1678,98967926169768),(1679,13208350699117684908079),(1682,123705595469969),(1683,981871590654828571),(1684,1139543212648112304),(1686,131955220553816),(1688,76473450479738993033724076),(1689,8671005666816961405067),(1690,12987016787981636984849),(1691,1035951623783432392),(1692,100949475365906288218857486),(1694,11142761248908380553254),(1702,118211594149912),(1703,76473708761182573486997692),(1709,94909975052706117683920943),(1716,792727004046802990),(1719,118211795673235),(1723,8855486620552029077654),(1724,10551803340134145040398),(1729,66526963753040),(1735,7261726632733180496448369571192930),(1736,16912425077),(1737,1139543212648308912),(1738,26296313544650700127199261),(1739,1558295504688332826),(1741,132503030800430),(1744,581900130853547722569569075361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ba05ec0fd0179 0x10d40df42018cda 0x25ac08187cc837f 0x1d344118a771566) (w 0x132c2974229901e 0x8fe4f986250dea 0x1ca42a0822900c5 0x8a602d882f10fe)) (q (w 0x209c1148bdd1059 0x8a643f87291042 0x43400d8b010435 0x7ac2ae8bed003e) (w 0x2f8c455895d052e 0x203c2a0858b13be 0x6e46688ef1056 0xe0408989290111))) (q (q (w 0x3f45e9873508ea 0xc9438b81910586 0x124200fc02d1046 0xe040b781fd1456) (w 0xa641e183cb06f6 0x2d344ae84c70536 0x2f8c41688431156 0x7c3fe858b0036)) (q (w 0x8f468c8bd50986 0x8a40d7802d1046 0xc94466870711de 0x20bc41588271042) (w 0x18c2a18191101e 0x454004401b80b6 0x15041028a05003a 0x10a41ca8c8e803f)))) (q (q (q (w 0x208c3ae84c31642 0x6c466889d0356 0x7c3fe8827105e 0x16c41780630036) (w 0xe34559401f904e 0x162c46688ef0312 0x24a43fb41138a82 0x13f416188310412)) (q (w 0x2f5422881130ffa 0x6c0c8801f1a32 0x16c415880f00c6 0x1c40a8819c803f) (w 0x12ac25380fb02de 0x10f421c818906f2 0x209c261875d0852 0x162c1928717105e))) (q (q (w 0x44c2258ab2822b 0x15040c881151a32 0x1e7c466889d11de 0x1ca441784c31a6a) (w 0x209c415882d10fe 0x48c0f5855c8227 0x1b4408987fd072a 0x87441188cd0986)) (q (w 0x203c4178827003e 0x16c03185410036 0x7e07c819e8037 0x21634d80850891) (w 0x21407c80f30ce5 0x44e5558990810b 0x45600d84f100c5 0x16c00d811300c5))))) (q (q (q (q (w 0x13cc2e5416f822a 0x6c08a816f09ce 0x269200dc05b00c6 0x19e4509806381ce) (w 0x5be65387f6822b 0x5ae43f878102d5 0x62611985b10b21 0x1164541842518ad)) (q (w 0x364c6a7828d09e2 0x19e20cfc24d0b7a 0xa2c0b941fd932a 0xa9c531420592d2) (w 0xfb40a181870f9a 0x8b4102833f0af2 0x14fc3dc89690e5e 0x30f20c3c01b101e))) (q (q (w 0xcbc12e8449031a 0x224c2c78a09008e 0x63616c878d0e7e 0x9943ad83ef18b5) (w 0xb640328125031a 0xcc3a0882f101e 0x20a43c6873f1126 0xd8c51840658036)) (q (w 0x81640789830c4e 0x2daa104c3630e19 0x1bd402b885d03ee 0xeac265862b0fee) (w 0x22144c1820507de 0xcc3a08829101e 0x20ac032882b112a 0x20c44178187112a)))) (q (q (q (w 0xfb202bc01b0baa 0xcfc2bc806589e2 0x25a445c822d033e 0x203c00d853f0f72) (w 0x78407580e8833f 0x11c197825d0892 0x224c2c78a09031a 0x3a616c878d0e7e)) (q (w 0x1d6c1f88a0d1169 0x1c8c16c80e904ca 0x224c0198741064a 0x193a0c6c78d0e7e) (w 0x11244ea80c1057a 0x20ac449818d00ca 0x15c413819f112a 0x17544188829101e))) (q (q (w 0x15e00d878d0e7e 0x6361f681431875 0x132c3ac419f901e 0x260c1f783ab16de) (w 0x329433c4205910a 0x132c47d83630ffa 0x22144c183ef0756 0x308c3fb878d118e)) (q (w 0x1d042c78047101e 0x22544148a090066 0x63427440479056 0x20bc0238205101e) (w 0x1d04466867f0baa 0x6c44a80570066 0x11e41881871056 0x26a427888791041)))))) (q (q (q (q (q (w 0xefc197819d00d2 0x19f4414858f1412 0x22540198741064a 0x26a44c440579056) (w 0x135c50683bf0b1a 0x67c0ce8069116a 0x1c8c33e880f00ae 0x6c0198741064a)) (q (w 0x209c41881871056 0x21742c54057808e 0x209c02b80650e1a 0x203c0c3882b008e) (w 0x1c4c41240479062 0x15e21289af00d2 0xde402b842918b5 0x1e3439f882f0c82))) (q (q (w 0x24c20c3c821104e 0x5041f68c33011e 0xefc5068824811f 0x6740348423184e) (w 0x10a421f879f011e 0x23e2b0880f0bb6 0x20941f685751389 0x167c1df83e1045a)) (q (w 0xc94391880f0b3a 0x6342d4808e831b 0x209c5ee8821030e 0x20bc416880f0a7e) (w 0x21fc3af87291052 0x11c19287230cfa 0x75c2e8408f8036 0x10dc20585370f3e)))) (q (q (q (w 0x203c1bc80571042 0x10a40478047105a 0xd8c4ca87fc80af 0x28c3fb879f0c42) (w 0x19f4224819d04fe 0x13cc3e640a3864a 0x248403280a2830f 0x158460885db00ae)) (q (w 0x1d7c414882f105a 0x11c3c6873f10fe 0x15e418808f0036 0x1041f88a3307a1) (w 0x26f450683a308da 0x1c8c41888b511ae 0x6740068527064a 0x23c02b80650892))) (q (q (w 0x19f4418880f0b12 0xefc2134057864a 0x23e5ee882080cb 0x47414a86050b9d) (w 0x8b411b832b0fee 0x28e19f882b101e 0x81603480650611 0x8dc05182090fed)) (q (w 0x1ca4407808f040a 0x7ac320837910fe 0x20a441685610a96 0x674034878d0e7e) (w 0x20c444a882b033e 0x5ba051c3250cfa 0x30446118a09052e 0x1c8c4f0882082df))))) (q (q (q (q (w 0x2094415819f064a 0xe3c1fb89a68413 0x209410482050b1a 0x112407383790e46) (w 0x67c0ce806902de 0x152c0f583250cfa 0x22543c6873f0ac2 0x21fc3af80330e82)) (q (w 0x13c4415880f1052 0x225432080a3104e 0x20b43c6873f00ae 0x6c4178831008e) (w 0x15e1968782808f 0x1e3449c86070bfe 0x2c04f87fc8147 0x208411f8673010a))) (q (q (w 0x28c32d85a9031a 0x203c29f8151029a 0x21fc3948047105e 0x107429740858036) (w 0x181c4e884690147 0x5be073887f0e52 0x8fc03982c70ce5 0x6341168821138a)) (q (w 0x5bc32d85a90b3e 0x214224819d001a 0x20bc023880f0a7e 0xc9433e887f0e52) (w 0x8841f640738036 0x21fc3c0882f010b 0x1ffc4c2850482df 0x1edc4da8823123a)))) (q (q (q (w 0x20944e587cd0bca 0x21fc3c0880f0322 0x39c466867f0e46 0x636192867d0892) (w 0x1cc413816f0442 0x21fc3c0882f008e 0x32643f2882080e7 0xd8c005811b0fee)) (q (w 0x1bd464587fd01a6 0x133c41185b511f6 0x1d0c32d8aa70996 0x273c2b0875f101e) (w 0x20b4447887f0ef2 0x11c303801b1052 0x1e0404240d3905e 0x1ffa042c82710fe))) (q (q (w 0x22cc09e88bf177e 0x64441289cb0f9a 0x1c8c43f8781101e 0xc9441388cd0cfe) (w 0x1e7a08dc44901ce 0x5be4108a1f11c2 0x5bc52b8441184d 0x4ac03487b70236)) (q (w 0x209c0428449033a 0x223c4e7830701a6 0x20a429f8073105a 0x20bc02386070c86) (w 0xc9433e887f0ef2 0x39c05140738036 0x21fc39480570892 0x1fda042c469101e))))))) (q (q (q (q (q (q (w 0x24743cf83630a3e 0x203c41283370f9a 0x2f8c2c540a39056 0x28c6c7819d0322) (w 0x233433f87230c86 0x15c0ce8069104e 0x1e3439f8a31010a 0x47444a89d11052)) (q (w 0x21fc3c0860700e6 0x19f4407882f008e 0x3a202bc01b064a 0x20b427389cf0b56) (w 0x1cc44a882b00ae 0x21fc01987790e82 0x190c00d8829101e 0x11e41780470c0e))) (q (q (w 0x15e44d891106ed 0x58a039c0691865 0x208438983250e46 0x28e0a18186810b) (w 0xb7c2eb80fb096d 0x1c8c38b867d0f22 0x76433b40d3864a 0x2e9c32640e98322)) (q (w 0x34c41140fb89be 0x165404f40d3805a 0x3f408b411b904e 0x208408d87fd02c7) (w 0x20a4412878d01a6 0x20bc41384c30036 0x34e023802d1046 0xac17f8317114d)))) (q (q (q (w 0x31f404f84291086 0x1c1c07381970ffa 0x6bc192867b0e6a 0x6445ea823d1052) (w 0x208c41788270986 0x1b6c01686471042 0x27e02381910036 0x151c316860710f9)) (q (w 0x20a436d880f0246 0x20bc41384c30322 0x46c3fe802d1046 0x1de4463801b008e) (w 0x130c43f878d0e6a 0xb4411882f104e 0x27c08d87fd01a6 0x11a04fc01b008e))) (q (q (w 0x1b6c04f84f30222 0x115a023c191008e 0x27e45b86370c2e 0x273467e82a3128d) (w 0x34e2b8817912fa 0x7a4154863918b1 0x15c418d89cd07c6 0x46c11584568237)) (q (w 0x7e03c801e8237 0x25a4698826702e5 0x11ec4fc40798f62 0x1c1c239869a82df) (w 0x150408d4197864a 0x15b208dc571013e 0x2a044b54205861a 0x181423484ac8413))))) (q (q (q (q (w 0x86e29c85ff0c06 0x8a623d84990959 0x8a448f857706ed 0x38e10680e28453) (w 0x17e2115c39112d5 0x91625a84b908f6 0x19e40a680e305f9 0xde445640e38586)) (q (w 0x9360a880e28493 0x275a12bc8ab1055 0x11d416d897708be 0x17fc0f981ed08d2) (w 0x231c49c81230c06 0x3f4161878d1362 0x8c00c813c84cf 0x48a00cc55d1712))) (q (q (w 0x33466f40238da2 0x88c4bb89af0f2a 0x6bc5598167071a 0x338a066c60107c2) (w 0x1012134c1eb0abe 0x2dac11786710e72 0x2b240d98333029a 0x1e3449c82c30db2)) (q (w 0x7ce0f988cd0cfe 0x254a136c1f50245 0xf2406182dd0aca 0x1cfc19a86030bfe) (w 0x233433f878d1272 0x123423c426f81ce 0x9ba138c6030bfe 0x168429d825d0476)))) (q (q (q (w 0x112407c86d90586 0x1a6c00889208477 0x1e3439f80f903f2 0xfc12e81bc84df) (w 0x3436c85a101e6 0xaf41a18972837b 0x186234806084f7 0x3e40798a65070d)) (q (w 0xaec4aa428b81fa 0xbf403b828d858a 0xa3e3c688c70d36 0x10c12d867111a5) (w 0x3e40cc86bd11da 0x1ca45ee429581e6 0x945d742a390fe 0x2042153c3770716))) (q (q (w 0xaa640b88130bae 0x3403f866b0d05 0x3fc50b8d1480ff 0x12ec5b284fa855b) (w 0x150c07382ad1046 0xafc36542b18586 0x5ae303816a857f 0x2a3a165c4711381)) (q (w 0xb364fa8d151a2e 0xaf451584d90671 0x199216cc8cd0cfe 0xf9c5db42dd8986) (w 0x15120b8c00702e2 0x208c29e87391916 0x15fc2ff834708d2 0x150c303878312c2)))))) (q (q (q (q (q (w 0x24e446686d10586 0x11fc29842e18f1a 0xafe15f8c2285cf 0xd140a3803712b9) (w 0x25cc51e81490682 0xde46688ef0586 0x24f2174c5ab13d9 0x231468f8a09052e)) (q (w 0xc9c31742ed846e 0xbe616186071716 0x26a121c2430fed 0x9e4128409b84f2) (w 0xabe13c82ae84a3 0x1fda17fc27906d1 0xa4c3fb42918522 0xc3613c89468527))) (q (q (w 0x1fda193c2791575 0x9e4561432b90ea 0xcd613c8b06865b 0x2e7219bc2791711) (w 0x9e462c433984f2 0xd1613c8c3e8683 0x1fda1adc2790d0d 0x9e43dc435f99de)) (q (w 0xd9e13c893086c7 0x1e2130c27904c1 0x9e44f1407984f2 0xdbe13c877c86d3) (w 0x1fda10bc279042d 0x2fd43fb41ff83fe 0xdce5b987f686e3 0x9a1c7c2791231)))) (q (q (q (w 0x9e4287402784f2 0x46608c87f68723 0x1fda09fc279027d 0xa843fb40df81be) (w 0x59613c81648543 0x1fda158c2790561 0x9e400c4097812e 0x9e601688228033)) (q (w 0x28605280a1050d 0xc0a048c0911885 0xd1c199430388e2 0x24e418585ef045e) (w 0x1e344dc86d10cfe 0x18ea1c9c2c3119a 0x25ca1ccc5770df6 0x5fa0c1ca030306))) (q (q (w 0x9e462d417f898a 0x11c3f040cf819e 0x14fc1b389aa8737 0x7d41bc8920873f) (w 0x10fc3cf89ab0c6a 0x167c2d485db0852 0x1fc17e43a38ac2 0x26ac0fa89670d7a)) (q (w 0x8b42d0815902ae 0x1d7c368873f0746 0xb0c43f88cd0f1a 0x20a4413882d104a) (w 0x14fc1cd8047101e 0x20bc1cd839f080e 0x34e4020884880ff 0xc2c1318a1912ea))))) (q (q (q (q (w 0x1c1c38b89db04f2 0x316c0bb80cf0ebe 0x208443f83250ac2 0x20a4413882d1086) (w 0x26aa03fc82f00fe 0xe6c29f807f06c6 0x5ac1b38824819f 0xe6c4d585890a7e)) (q (w 0x20c4413807f0baa 0x26ac1cd407f819e 0x1af42b48c8882d7 0x19cc1c1800d0a9a) (w 0xbdc17d80c10572 0x1e3439f88cd0da2 0x19ca131c88d03ea 0x1af4199807b0582))) (q (q (w 0x98c645822f068e 0x19fc11f816b111a 0x208443f88cd0e52 0x20a4413883100fe) (w 0x1af203dc0cf101e 0x50419881ad00d2 0x1a7421d81c480ff 0x19142b386a30a36)) (q (w 0x1fc24e83470692 0x184430980e701fe 0x220c17d82f70ad2 0x7d426181af0c66) (w 0x5f443f87810e52 0x1fe13c88cd0da2 0x1a740e280a11b05 0x9e41a383490d46)))) (q (q (q (w 0xc2c3c188cd11de 0x1b440be807f061e 0x20c44d581f5119a 0xe6c023880f1052) (w 0x209c03d8279019e 0x141c1d9407b905e 0x1de436882f880ff 0xcc43f88cd12b6)) (q (w 0x188436088208143 0x15841ab8b830a5a 0xbc4414882d03ea 0x33c29f8078819f) (w 0x5ac1cd807b101e 0x52c0b480fa819f 0x1c8c43f8781104a 0x12944d040fb864a))) (q (q (w 0x258417e846901ce 0x24e446686d10586 0x1e3439f892106f2 0x203c414883103ea) (w 0xc620b4c16b019e 0x28440742638396 0x2092050c8311052 0x179406587cd0dc2)) (q (w 0x203c41880a11706 0x20b41cd807b05e2 0x1ee41780cf02d2 0x284c4118b0d054d) (w 0x203c29f82c313b2 0x28603d88cd0da2 0x209c05082a31041 0x1d940f440a1905a)))))))) (q (q (q (q (q (q (q (w 0x14fc1b889d916ae 0x185441f40cf80f6 0x23a0b4c63f0c76 0x1f840508307019e) (w 0x21fc394882d104e 0x9e425980b48143 0x169a050c7e10142 0x2c641f086bf0526)) (q (w 0x14fc4ec8b0d06ee 0x2864d580a0819f 0xbfa149c8fd0fc1 0xae605082a385e2) (w 0x136a160cb19161d 0xc94391882508e2 0x208c0488335077e 0x14fc1b389d90582))) (q (q (w 0x28415c82f980f6 0x209c047882c8573 0xae4198c87f0e52 0x9040608be48693) (w 0xbec01f800d04ba 0x23b444f8b8b05ee 0x15419a400d83ea 0xefc0348be301ce)) (q (w 0x7d450c8d3905fa 0x209c41688210586 0x2334368880f1052 0xfe29f83250e0e) (w 0xd2413c81af0142 0x26ac14940558572 0x208c050c8cd113a 0x2b62067c07b019e)))) (q (q (q (w 0x1f8418381fd19e6 0x14fc1b889ab02d2 0x28c1f641fd8586 0x203c466889d0dce) (w 0xae64d587e08147 0x7f441180a38146 0x23343688055101e 0x33c03d878d1272)) (q (w 0xd2621b86aa819f 0x48c373800f1959 0x26ac03f43579642 0x33e02a80cf06c7) (w 0x18a420b42a38546 0xc1c0b488231096 0x20840fa8b8b05fa 0x1b441788829105a))) (q (q (w 0xb0c3c68939119a 0x15415182f9101e 0x2dfa02ac07b019e 0x11a42a681dd0abe) (w 0x39c25c84b506f2 0x1cfc46686d105fa 0xe2c4cd40cf8f1a 0x11a40ee86050972)) (q (w 0x39c5098823096a 0x1ec46686d10cf2 0x210c44242a38586 0x11221c5c2a305f3) (w 0xe7e34d89ef11e2 0x208c1cf82f3019d 0x233444e82c30526 0xc1c3f0882900f6))))) (q (q (q (q (w 0x1f841c5808f0747 0x21fc3948827105a 0xeae4d5838b901e 0x1b4441483a31145) (w 0x221d8c80f119a 0x120c3db813d0056 0x4ac04681c90d9a 0x1f343cf830701ce)) (q (w 0x272c6508b8b05fa 0x20c4670882503ea 0xd9c1618829105a 0x1ca4407853f00aa) (w 0x19fc368887f0f02 0x4ae1928723119a 0xbe20e4c0cf1045 0xeac413838b0256))) (q (q (w 0x27d40aa87e08257 0x28fa0aac279104a 0x209c4168869077e 0x20841bf83250e0e) (w 0x203c13c81551626 0x4ac29f80551052 0xcd21c5c9ab05f3 0x209423889c1077e)) (q (w 0x24629f83670122 0x1544138831007e 0x4ac13c802d035e 0xa8a01fc2f90716) (w 0x4ae3f0880f0746 0xa8e48e83490f3d 0xa8c411891d00d9 0x161c3e6812b1042)))) (q (q (q (w 0x203c161803f0fc2 0x20b434787070cfa 0x233433f80551062 0x1b40ea88208257) (w 0x9e436d8c9b036e 0x1c1c4d5812b035e 0x15441688310d1e 0x6bc5df406d807e)) (q (w 0x13b422a876c836f 0x7560d7853709e6 0x1f3417cc1cb177d 0xd9c41888250eee) (w 0x1e7c01c85368693 0x208c20b884b039e 0x39c1a4882102d2 0x7d45c582fd060e))) (q (q (w 0xb0c0958829105a 0x14fc02a82f1101e 0x233433f86d1007e 0x1ec036878d1272) (w 0x20a413687e08073 0x2334368880f0257 0x9b601c827900da 0x3fc0e3866b0d39)) (q (w 0x224417e888d1096 0xd240fa88210252 0x149c29f8829105a 0x9e4466867f0da2) (w 0x9b440782c30322 0x15401f806d0072 0x25dc03480608073 0x3ec418403f9866)))))) (q (q (q (q (q (w 0x20941f6804a80ab 0xec3e68ab300c3 0x208c0728ad31062 0x101c01c82930fc2) (w 0xb0c03d88cd113a 0x244411406d901e 0x20c45c58307019e 0x1b44d5807903ea)) (q (w 0x203c41488270586 0x1ec46686d10072 0x8d4285406d8a7e 0x4a62cb842281f7) (w 0x110c1eb835f0be1 0x36441241c78b7e 0x2f5206cc7e101fa 0x9b609a82359356))) (q (q (w 0x204a149c155101d 0xb2e40a881f0596 0x20c4016809104f1 0x14fc1ac83670526) (w 0x1ec01c806d04da 0x3684346406d904e 0x113429b80e11322 0x3f433e81268123)) (q (w 0x349c48287e10dbe 0x384031819a81c3 0x18ec183880f0586 0x172c29984990926) (w 0x2b4c3f0850506ee 0x71c29b81af009a 0x14fc048844d080e 0x26ac03d803900da)))) (q (q (q (w 0x11c448d832480c7 0xec403140919026 0x49e0d788bc81c3 0x172c407814b0db1) (w 0xd641b380e105f2 0x1b409380630a7e 0x306a031c07b0072 0x366c68e833f0c32)) (q (w 0x25ac1168d290666 0x5bc1bb406d92d2 0x2f43f040e195a6 0x208c05ec8271042) (w 0x233433f806d01c2 0x203c161853f1522 0x1b601c806300f6 0x1304070c20d00e9))) (q (q (w 0x1cd40918a130102 0x9e441387e101fa 0x21fc3c0823d024a 0x20616188cd0da2) (w 0xdfc02982051062 0x20a44078bd51042 0x1ec311806d04f2 0x212029c0630072)) (q (w 0x209c3f0882507da 0xa4c0318053101e 0x1a2a029c9ab00a6 0x3dc07f815b0002) (w 0x19fc4d889d50366 0x19cc100406d919a 0x7244f9889101fe 0x223417e8b8b060e))))) (q (q (q (q (w 0x209c41082c303ea 0x21fc394880f1052 0x1ec03188cd0da2 0x1ddc1e9408580a6) (w 0x15bc0e2836b06da 0x19cc000874b0d3e 0xbf4448821501fe 0x30d40c8871d1716)) (q (w 0xb0c0fa888d0a2a 0x208409588310c8e 0x1b444078829104e 0x1c5c38388cd0cfe) (w 0xb43c6873f064a 0x14fc03c808504f2 0xe42ea86230b12 0x603d806300a6))) (q (q (w 0xe40fe8ad31a6d 0x2334368880f0002 0x1ec031878d1272 0x208c051800080a7) (w 0x172c02a405380a6 0x4ac20b82630196 0xbf418381691046 0xbc441481f51716)) (q (w 0x14fc01c80790002 0x1e3449c88cd0da2 0x203c161807b00c6 0x52c4fa405380a6) (w 0x249418c8055904a 0x172c4d58082810b 0x14fc4928481101e 0x402981af00c6)))) (q (q (q (w 0x14c0d783190072 0x69a041c0390002 0x3dc1d78c050912 0x1e4423880f101fe) (w 0xaa418c837f186a 0x188c40b88111026 0x1c8c38b87070a4e 0x2143c6873f064a)) (q (w 0x18c29f84810106 0x14c0d7892504f2 0x603d80390002 0xe641781fb104d) (w 0x14e000805b0571 0x209c41682dd1041 0x18840e14063905e 0x1edc085804e80f7))) (q (q (w 0x24340c784d319ee 0x210a027c8270092 0x20e413888503a2 0x20ba042c4f90489) (w 0x2092041c0010106 0x141c41882e109e6 0x203c41780830b12 0x88453a40a38002)) (q (w 0x20c087882f11ae 0x28c000887f0f02 0x13c428e882481e3 0x3c441181030217) (w 0x203c41780a30f9a 0x3ec15640838106 0xb441286dd01ee 0x10a429a40a384f2))))))) (q (q (q (q (q (q (w 0x130c06a8d831a5a 0xe4a06ac279104e 0x13f441880f18c0e 0x209c26180a301aa) (w 0xc9438b82790b12 0x1ea06ac78d1272 0x884412407b8a0e 0x1ec07bc83105c2)) (q (w 0x26ec3c087b701aa 0x203c41782c310fe 0x14c3f085430b12 0x20c13c800100b6) (w 0x25ac19f812080f7 0x181454f8c1b14d2 0x14e430185ff08d2 0x1e3449c880f00f2))) (q (q (w 0x1b1c2348d4c8107 0x20c418860712c2 0x21fc3bc82c305e2 0x3563c68939101e) (w 0x35407dc74d1045 0x1ec029887f0e52 0x402d87e1105e 0x20c07b40d5904e)) (q (w 0xb0c000858905e2 0x20e407887f0f02 0x1f34170810b1061 0x1edc06585e5104a) (w 0x162404188231376 0x1f84417807b00a6 0x203c161800100b6 0x982041c0d500b7)))) (q (q (q (w 0x3fc24a4095812a 0x20bc6548cba8197 0x6cc11780cb0ce2 0x181460d833f0666) (w 0x24e430185ff08ea 0x23343c686d10cfe 0xb0c13c85430b12 0x203c02980790a72)) (q (w 0x1ee000807b0106 0x209c41884c301e1 0x1ec41782790b12 0x14c0008543101e) (w 0x30ea029c05b0106 0x82402dc8231b2a 0x1ee029880f0002 0x66c0768cf30f6d))) (q (q (w 0xb0c029807b07da 0xc1c5ab407b901e 0x7fc1b881e900f6 0x16a03dc00100a6) (w 0x4029857b0436 0x1c4a02dc80f0586 0x20941f6819b037a 0x203c161858900b6)) (q (w 0x15ec52e85fe80b7 0x14e440782c300a6 0x1f8403d805b060e 0x12b202dc2f105fe) (w 0x29d41bb86170926 0x20e1cc863e80f7 0x21fc3948367011d 0x2c431b40d5905a))))) (q (q (q (q (w 0x35429c85ff0c0a 0x203c161878d1272 0x16c02980011356 0x55c0ac82b081ab) (w 0x6ac41189f50606 0x1ca449c8bdd1042 0x2094161887f0f1a 0x1624178880f105a)) (q (w 0x22c2078c0530002 0x167c1fc85770df6 0x78c2e28833064e 0x3c44d540f783ce) (w 0x35641380d500b6 0x300404f830d19f9 0x26ac06a857100de 0x16e000805300b6))) (q (q (w 0x3561b886690479 0x2c419340f19356 0x352058ca0101e2 0x176a06ac9ab03fe) (w 0x203c41680a30a52 0x1d7c00085430b12 0x24e4192871710fe 0x2804193855f0f1a)) (q (w 0x417883450b52 0x2c406a80f700a6 0x16c000805305e2 0x181412585fe8147) (w 0x14e44b585770c6e 0x4051878d1272 0x1d5c41240b180a6 0x3c613c80d5901e)))) (q (q (q (w 0x24e42ff810713a1 0x2c407840f78f1a 0x16c051878d1272 0x13e407b40a3904e) (w 0x34c18685390106 0x2f543028cb71356 0x300445b809f0c6e 0x9e4051857100de)) (q (w 0x4029805b005a 0x27e2bb88d680b7 0x28040f486190c6e 0xdc404f83268147) (w 0x16a04fc0a303c6 0x181407b40a389e2 0x208c46b85770c6e 0x16c04f853900f6))) (q (q (w 0x28c178800100a6 0x203a02dc05b0a06 0x21a4410407b817a 0x16c589882d104e) (w 0x1574192870706f2 0xd142ce8291077e 0x402d8bcd0ba6 0x402d805315a2)) (q (w 0x11a4275409f8a26 0xb0c2d086030282 0x18f2051c78d1272 0xc1c3028469182e) (w 0xb0c33c85ff0c06 0x24e446686d10a72 0x28c40740b18f1a 0x2f61f085a3045a)))))) (q (q (q (q (q (w 0x14e4116859b0145 0xf8412885a28147 0x340c31d40d3803a 0x8f42ff8605167e) (w 0x26ac407807b0586 0x208c2e98539017a 0x402d809f0452 0x1ee029878d1272)) (q (w 0x2084434849f0f0d 0xb0c3018827105a 0x9442d183bf101e 0x1ec17f80d302e2) (w 0xc943c687071272 0x8a441185d30a72 0x4029805b013e 0x1544567407b85e2))) (q (q (w 0x16c568807a817b 0x203a03dc00100a6 0xf6c04f85a30146 0x1ee03d840300f6) (w 0x28404fc9ab02a9 0x109c09684668147 0x18f42bb8551083e 0x14e409d80f70c0a)) (q (w 0xefc522859d0f6a 0x205440982cb08e2 0x1ec19287170146 0x6ac411805b0ba6) (w 0x2c2051c0530002 0x14e4301846914f6 0x2c63c689390586 0x27a051c0a30661)))) (q (q (q (w 0x28e051880f00f6 0x28441180610fc1 0x6ac000406180f6 0x8d44d580608143) (w 0x28e051832b00c3 0x203a05ac0b50fc1 0x28c04fc331013e 0x62c1cf40a380f6)) (q (w 0x34e40780010fc2 0x2e4404682070011 0x10a43cf87b71102 0x2214650817f0f9a) (w 0x20b44128ce10eee 0x2334394867f1062 0x34c40782c310fe 0x3c602d8001104e))) (q (q (w 0x32c07bc2cd1049 0x23343c686d11272 0x203c081c2c304f2 0x150c2c480f1020f) (w 0x41c19880f18002 0x42a185890146 0x2cfc68140a380f6 0x464030410b99fa)) (q (w 0x18602980a30002 0x209c3ff878b01bd 0x175403d80530002 0x247a030c0610146) (w 0x18206fc57102f6 0x37c11e40619356 0x28c02d80611356 0x12d2030c0530002))))) (q (q (q (q (w 0xc8426840df9582 0x10a41138cfd03d2 0xbc42b88827110a 0x43e05180530002) (w 0x2341c881291439 0x8f45218c6708a2 0x35208cc5710216 0x9e408c85b70af6)) (q (w 0x28c030810f005a 0x14c00082f100f6 0x59c3e6406180b6 0xae4161803f0076) (w 0x16c40788271062 0x41f080970012 0x40d58823003a 0x208c4d580d8807f))) (q (q (w 0xfe01f880f0142 0x180c04a88e518a1 0x1e3413389390fc2 0x1ee16183670a72) (w 0x3c440781ab1046 0x14c5688001007e 0xcc401fc05b0002 0x17041558462812b)) (q (w 0x254050c5710636 0x16c0008053007e 0x334004403f80c2 0x26ac04b8d19012b) (w 0xfc13c880f00f6 0x1ee00083e1003a 0x48c509837b01c1 0x8f43f08081024a)))) (q (q (q (w 0xb0c41882791356 0x2334368887f0f02 0x27dc19781f2812f 0x3f44ee81231426) (w 0x1b4416187e117c6 0x8540bb40a3919a 0x2a4a03ac0750422 0x128c0f68a7f154e)) (q (w 0x1b44d882f70686 0x1e1c26084c500ea 0x233436887810ebe 0x1ca451b83250e0e) (w 0x188c2c4818110fe 0x209c26b806104b2 0x28c0c882c31042 0x1ec407805b1062))) (q (q (w 0x150c029803f04f2 0x16cc336406d8002 0x193469681470ce6 0x172c3e6870d0366) (w 0x28dc04b80cb00da 0x1ca43c086d10cfe 0x210c161887f119a 0x209c418882d1042)) (q (w 0x14c31182f1101e 0x1ec01f827900b6 0x4029807b0142 0x8a036c06100b6) (w 0x2fe46b4872503d6 0x2f5415087e1025a 0x203c41289ab08e2 0x90c036803f04f2))))))))) (q (q (q (q (q (q (q (q (w 0x2b44078402380c2 0x16c00080530046 0x1b404f402380da 0x150c2c481070046) (w 0x284036803f0002 0x402980610046 0xbe402a402380b6 0x6ac411880f01a6)) (q (w 0xfe0008023043e 0x245a02ac1b70db5 0x40c4d54061836e 0x162401f880f00aa) (w 0x4011821f0a86 0x3f412686e6807f 0x1f3415188230146 0x19fc383801f0b0e))) (q (q (w 0x2334192889d0da2 0x20b441087e10586 0x42a1880f1062 0x7e01f802300b6) (w 0x209407b80ff0605 0x2adc643800880db 0x264203ac3230162 0x14f42ff899d0aee)) (q (w 0x208c06586710e6e 0x6cc0a3822d00ea 0x172c3e6870d0666 0x150c2c482f109e6) (w 0x16c41880230002 0x19fc368880f0586 0x14c3c68939119a 0xa1c134841280eb)))) (q (q (q (w 0x10a463b8cf70bc6 0x1f340e585371936 0x26ac03a88250eee 0x1d7c477867f0e0e) (w 0xb0c43f88cd064a 0x203c418882d1042 0xfc011805b0002 0x16c567401f803e)) (q (w 0x7c02980010ae2 0x8c0ea80b4803f 0x1b2011c01f04f2 0xfe3c689390586) (w 0x162401f80751355 0x8c40782790a86 0x60008053003e 0x22743f0819f0dcd))) (q (q (w 0xe5c012401f919a 0x59c275402396ca 0xec4e387cd077e 0x20c415c882b112a) (w 0x244168025904e 0x203c1618a950cc2 0x401987410046 0x7c4114023803a)) (q (w 0x2e7c012403b8046 0x1d04004882d112a 0x24e4161801d0066 0x83433740258f1a) (w 0x48c5098c990c1e 0x225451881890dce 0xbc441882b91056 0x1d0446686d1113a))))) (q (q (q (q (w 0x9201fc2c30066 0x203c01d803f0016 0xcc400080231046 0x20ac11d873c8017) (w 0x24e4414882d07da 0x2c16180010f1a 0x1a62005c7e1101e 0x1b440918a13041a)) (q (w 0x1f841618279119a 0x1d0430381890c1e 0x24e429d85ff0066 0x209404482c30f1a) (w 0x8f429d81251a2a 0x9e44158829101e 0x43c689390016 0x8e278800b9356))) (q (q (w 0x20c415c8587030d 0xb0c00588cd0cfe 0x266a005c023101e 0x226430288231632) (w 0x20ac44a80470bfe 0x24e441487e1104a 0x2c4d580010f1a 0x233a011c80f0586)) (q (w 0x27fc0f8860b06fa 0x11a424685df105e 0x180c30285af0b5a 0x225451888790e7a) (w 0x20a441688211056 0x24e4161873f05e2 0x203c00580010f1a 0x26ac030400b8046)))) (q (q (q (w 0x83c0fc89528047 0x183c32b854908ea 0x191c0c481750c06 0x208441588951462) (w 0x1cfc17888291062 0x24e416180330e82 0x176461140258f1a 0x20ac44a8a35118a)) (q (w 0x203c1788829105a 0x1e3439f88cd11de 0x2c00080330e82 0x208c20b87848017) (w 0xae201dc21d0a5a 0x38a00dc00b0036 0x2c843738151001e 0xae4007c12301fa))) (q (q (w 0x150c0d5803f9046 0x23c46686d1113a 0x20b443f8729104e 0x14c54088d680a7) (w 0x150c2a0801b007e 0x1b4444e880f0016 0x20a00dc001119a 0xc0a01fc82509f2)) (q (w 0x2a6c534405381ce 0x1f8468c812303d6 0x9e446686d10a82 0x203c00d83631356) (w 0x23a00dc00b0002 0x21fc39488270356 0xa8c410405b905a 0x1f34411805b0356)))))) (q (q (q (q (q (w 0x20b43f08587001e 0x6c00585431062 0x233433f86d1113a 0x203c16183250e0e) (w 0x2fc4040400f9356 0x11c091862303d6 0x1b4413c85410fc2 0x2c4188001119a)) (q (w 0x16e007880f0036 0x10a40bc855f14a5 0x20ac36d81b70a6e 0xb40d78831105a) (w 0x6c005854100b6 0x3e4d58001001e 0x50c4338c3b1061 0x1f841618013147a))) (q (q (w 0x233433f880f1056 0x1f32009c001001e 0x18c01b8823009e 0x20bc65482191042) (w 0x1b4443f87290016 0x44158013119a 0x6e007880f0586 0x1edc41180530399)) (q (w 0x15540bf879f0356 0x2b2c4b588251306 0x20b443f87290a82 0x209c00d808f0282) (w 0x4c43f87290016 0x44158a3d105a 0x6e007880f0586 0x32a441080370b01)))) (q (q (q (w 0x1504178882f0076 0xb0c41588cd0da2 0x13c4283814a8077 0x3c4158a3d0036) (w 0xa200dc80f0002 0xa6416879f087e 0x13e046878b0845 0x27cc2ac829b0345)) (q (w 0x208c027882102be 0x1ca441380290092 0x356c009887f0ebe 0xd1c13d88cd0cfe) (w 0x164c1df82c312e6 0x20b400d88310b56 0x20ac0198741046e 0x1260078001101e))) (q (q (w 0xbe464d887b1041 0x356c02481cb009f 0x21fc3af882b1062 0x400788cd0cfe) (w 0x6c40782c30026 0x18241d288fa8037 0x2b346c181db0cce 0x20940ac8157174a)) (q (w 0x21fc39484c309fa 0x1e3449c83250e2e 0x1d240ef834a8093 0x16e68b84870dca) (w 0x190c02d84fd1049 0xec413405b8f9a 0x1f3402d86230092 0x28f44b981830196))))) (q (q (q (q (w 0x20b441580130586 0x1d7c0058543101e 0x3c46686d110fe 0x2e00d82790002) (w 0x71201dc08d1731 0x2ae40f0871d0d42 0x1b3c1e18a370426 0x9e4410884317c2)) (q (w 0xa404e882d0b56 0x6b402988248093 0xa4024808d0076 0x1c5c43f875f0e52) (w 0x64413c81af064a 0x209a014c82f077e 0x164c5388029009e 0x16ac6ad8141068e))) (q (q (w 0x28f44b9818304f6 0x4c41882c3046e 0x1d7c407882d1056 0x233433f887f0f02) (w 0x400780330e82 0x2e005801b035e 0x103a007c743104d 0x7444144013839e)) (q (w 0x2334477882f05da 0x203c005878d0e7e 0x6e000882b02d6 0x3ec0c282ed1051) (w 0x6c41080370f9a 0x1cfc47783251186 0x1b4465485410f1a 0x2c161882f119a)))) (q (q (q (w 0x4415816b101e 0xe941e286f48037 0x136c3048d830ce6 0x2e940ab8159159a) (w 0x1f3427e882508e2 0x9e40c184c30196 0x1c8c38b882f0036 0x24e446686d1064a)) (q (w 0x203c1618a3d0f1a 0x209c000882b02d6 0x98c0a487cc8037 0xa646686d11716) (w 0x5ac00d80131706 0xbc4407882b0fc2 0x4e00580470002 0xd0200dca990add))) (q (q (w 0x7d415f403785de 0x20ac4148895046e 0x1e3401987410e7e 0x7a430c8a068077) (w 0xbc42a0803706e6 0x4c2b8806f0002 0x296c41140498016 0x22544d5801f0c06)) (q (w 0xb0c3c689390002 0x2334368867901ce 0x190c000803b101e 0x994199401f901e) (w 0x1dd435382331412 0x225416d83f51126 0x19fc415811d1052 0x1e3449c873f119a))))))) (q (q (q (q (q (q (w 0x203c161801f009f 0x4c31186430002 0x15c408582ea803f 0x2c03782f1003e) (w 0xec4d5401f8026 0x284c3f086430002 0x2334368880f0586 0xb0c027801f04f2)) (q (w 0x4c3118643101e 0x472009c0490002 0xb0c00fc82f1b22 0x1260008013101e) (w 0x11e2027c2c30229 0x1a4c3778449029a 0x1a641ab81e101da 0x180c234804f1126))) (q (q (w 0x1f84306860f0312 0x47441488951062 0x2334368889d1056 0x188c01987410e7e) (w 0x26ac3c689390586 0x4009880f009f 0x191461140498092 0x47444a803b12e6)) (q (w 0xb0c01987411056 0x124029c80f0077 0x4d401240498002 0xb400589ab17aa) (w 0x4009804904f2 0x4407803b101e 0x177c01288228077 0x961788a310c0a)))) (q (q (q (w 0x11a40128023009d 0x22541618603003e 0x1e3449c803b101e 0x14a00fc0010026) (w 0x18c200fc01f0002 0x63c62f862d075a 0x19d43a5823f1042 0xb0c3038ca90f7a)) (q (w 0x7c2a1800b0baa 0x21fc3c087790e52 0x19fc11b8bbd0da2 0x4c418880f119a) (w 0x2e0c2f28d5a8047 0x4c17880290586 0x1f84407800b0002 0x8c4138025808e))) (q (q (w 0x20ac466867f105e 0x360a011c16b0002 0x1a8412b81c5014a 0x1ef44a981e1007a) (w 0x24c0638ca90196 0xb0c30389611212 0x21fc3c08047147a 0x1e3449c86d111de)) (q (w 0x5ac4158237177a 0x203c00088cd0cfe 0x209c26180131062 0x940118279105e) (w 0x4466867f1056 0xc1c67e401382d6 0x15045dd81eb1716 0x7c00988cd0da2))))) (q (q (q (q (w 0x6000800b101e 0x1284411400b8ffa 0x203c41283ed0096 0x7e2c5800a8027) (w 0xdda009c013104d 0xe6a011cad31ade 0x2a012c00b06ca 0xbfc00f402986ca)) (q (w 0xf600987e08077 0x11e00f853f06ce 0x25ac35f82230135 0x2092024c01d07c2) (w 0x203c3f08827026e 0x7c024804f8076 0x14e023803b0042 0x221421480bd135d))) (q (q (w 0x9400f8367104e 0x11a029c053008e 0x242023c053009e 0xcd41df85070e62) (w 0x11c03388231a66 0x14e00f853f06ce 0x272c3cf8cd90f99 0x1e0433f806b0f12)) (q (w 0x21fc46687130066 0x7c3f08831104a 0x14fc1b38053101e 0x2092029c047003e) (w 0xd601d87e1006a 0x11e0298047043e 0x37444d8b2b06ed 0x40406d8d130062)))) (q (q (q (w 0x846418009020a 0x2f5468c802d035e 0x252018c23d063e 0xc468c8021003a) (w 0x11c14980250076 0x2e2023c04700aa 0x13d40ce879f00d2 0xefc477819f10da)) (q (w 0x2a433e88cd1062 0x6d444a83250bce 0x11c41487e11056 0xf4029c82d003e) (w 0x32f414d81e0807b 0x16e5d0895d0506 0x20c41748ab30f99 0x15040278acb12d6))) (q (q (w 0x20ac416880f007a 0x94023803311f2 0x16bc07a805a807b 0x208c22482d911de) (w 0x20941e688cd1412 0xc24414806707da 0x20ac407803d00a6 0x13e00f8047036a)) (q (w 0x13c00b896b0069 0x1f3200bc03d004a 0x1e7c66c85cb0d0a 0x23bc40781b510da) (w 0x20b400b801f119a 0x5e3f0803d008e 0x1c435281ef0511 0xaf41a5805b0dc6)))))) (q (q (q (q (q (w 0x67c501885d058e 0x16bc32188cd11de 0x20a400f82371412 0x203c415855b0302) (w 0xd600b882d008e 0x9401a8acb14d1 0x5c02385410ab6 0x8dc2f3882c806b)) (q (w 0x7c023880f1056 0xa4c00b403d9062 0xf44148acb1566 0x156c0128541006a) (w 0x5e3f08017008e 0x9400b83591061 0x7c1b38012806b 0x39400b403d8a7e))) (q (q (w 0x4ba023c407004a 0x1144221809b0046 0xa5c14240238042 0x8c1ea85f100d2) (w 0x2450483bf0b52 0x8441488950612 0x1cfc46688ef003a 0x203c41582370f1a)) (q (w 0xf401280170076 0x4e0098047003e 0x5c009870915a1 0xb9425a4013804a) (w 0x865948422803b 0x2b4a009c0130fc1 0x8e2038991009a 0x2b4c28285330319)))) (q (q (q (w 0x4c01180350e12 0x4e3f08025002e 0x16a41df8c2f13f5 0x20ac11b8a0913ca) (w 0x114401688290062 0x203c18f8cfd17aa 0x5c00f803b047a 0x4c02a8013004a)) (q (w 0xde420c40138052 0xd6c263819701ce 0x4c5f188210fc2 0x7c41688271086) (w 0x208200bc0290026 0x4c00f8bcf027e 0x5e00b891d0047 0x1f845f18d790f99))) (q (q (w 0x19f400b8013101e 0x1f8200bc01f064a 0x19f4009880f02c2 0x5a018c01f064a) (w 0x1c0200bc00b06ca 0x1cea01ac36f06d2 0x175c0d2882508d2 0x9e4192871706fe)) (q (w 0xb3c17180508077 0xd401d80e7060a 0x20840d7895712ca 0xc7c4148d190026) (w 0x14fc00087fd047a 0xefc2be40358012 0x8dc4d689e5104a 0x2402e80351056))))) (q (q (q (q (w 0x34640098821005a 0x20a432c876b101e 0x434015813c806b 0x8f418f81af006a) (w 0x9400080170ffa 0xbc2c1863e806b 0x41406d81011992 0x8f418f8d19006a)) (q (w 0x9400080170ffa 0x1264651402f803e 0xd664d81b115fe 0x1ff401281af005e) (w 0x2eda017c001002e 0x2d344128141077e 0x209c5f185850566 0x4c410802d0fc2))) (q (q (w 0x14e459a403b901e 0x2e4a01ecbed060a 0x8b437b85c70b86 0x11c401e81eb1a7a) (w 0xddc1ef8ab3104a 0xc7c01681af1a26 0x24e432c88db003e 0x334400982790f1a)) (q (w 0x9401780010ffa 0x8c00b8d19047a 0xf4073803a807b 0x1964382801f0012) (w 0x5c41683250cfa 0xec0828b8c8077 0x1ff418f8d19035e 0x5c11e80250002)))) (q (q (q (w 0xc1418b82ce8077 0x14101810d0056 0xae00087fd035e 0x150411b80ad0ab9) (w 0xac1ce803b1056 0xb432c88db19a2 0x203c68c8023005e 0x1ff411e831f0026)) (q (w 0x7c0128001002e 0x940d78023006a 0xa400080170ffa 0x424013801c802f) (w 0x19b44c1401d863e 0x54400e88230a46 0x1f941e780e7113a 0x2f8c00b8525119a))) (q (q (w 0x203c41087fd104e 0x17b2000c0130002 0x42f2801317c6 0x600b839b003e) (w 0x3ac0a884cd1305 0x203c1ad87e5079e 0x1edc00988271042 0x2b4a00ec01f0002)) (q (w 0x5c0098d3709e2 0x7600e839b0062 0xc9433e80130a41 0x74411801f0002) (w 0x128c41140018fc2 0xd6c0df8887098e 0x1e7c0098821086a 0x7c41380170236)))))))) (q (q (q (q (w 0x5a00ec39b0002 0xe6c000801d15a2 0xc7404c805e803b 0x2c56885710c72) (w 0xe6c0008017003a 0x2a8c2a440018fc2 0x95c29d8c23052e 0x2e40780171056)) (q (w 0x1e41cd8ad31565 0x10a40058111002e 0x3464414837f18fa 0x1d0419287070a7e) (w 0x23bc32c888b0066 0x208403e8279119a 0x2e009801f0002 0x2474492853303a5))) (q (q (w 0x6bc00b86770016 0x2e3f0800104f2 0x2c1cd811b15a1 0x19dc3f0400b802e) (w 0xa4000800b002e 0x209426487b68003 0x4e19480008017 0x5e4168c11105d)) (q (w 0x200ec34f0001 0x91c000401f869a 0x9612780008047 0x2013c16d0001) (w 0xd540004029867a 0xbe00982408057 0x2018c35d0001 0xd8400040359196)))) (q (q (q (w 0xf619d80008077 0x2023c3530001 0x339c000404f86a2 0x14e009815c80a3) (w 0x202ac2770001 0x1dc4000405b97e6 0x17e00982c880bb 0x2030c01304bd)) (q (w 0x4c14a400180b2 0x30c45486028027 0x17f202cc0f30182 0x18e454880d16d2) (w 0x11243918d971079 0x283a033c823064a 0x1b6652828b0e8a 0x14ec01080ef0849))) (w 0x23dc23881ba80eb 0x1c5c4118133109a 0x79864a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6936795525814429106322),(1,70730683825116388485349511),(5,12618554814707104669718),(6,6288294724956080724926911553601583),(7,113647291730119498471891031),(9,32040334496790677406572567),(11,13577920662906461806640),(12,571996609764393329138481700911),(13,36271907132028932963270696),(14,16980091061),(15,12685058205),(16,76171219020335036124225678),(17,15772000427),(18,15771984011),(19,14698127515),(20,103366039781530),(21,16980091037),(22,1761313),(23,1342130966025822218),(24,183),(25,416),(26,46),(27,76473745654668521614262319),(28,136354474942496),(29,159),(30,1548459),(31,1139547610426048602),(35,16980091053),(36,626468692793686942745235603503),(37,968323949811458074),(38,139104932995150),(39,12684992669),(40,129206375235757),(41,3320540048901900681222),(42,1085496714423672977),(43,7933054828629254611086),(44,111834272426507666664382483),(45,139103993348269),(46,132506923581613),(47,1992482575180009390086),(48,1342132619454013450),(49,916151800548456154392152391734),(50,113812742193227),(51,65894353195156653968973850),(54,487304290122605574296286467690242938953738),(55,139104395567159),(57,1058466322848104463),(58,7261726632733512488302100442079335),(60,614085967375191322107532853279),(63,139103321702433),(66,1139537714016346262),(67,409845160357314579),(83,58830784421895),(84,58830449360938),(85,58830448975883),(87,1360118426701742121),(91,1139543211909562401),(103,75263565199681321209053222),(104,8265123178124996247574),(107,116010692018355),(111,9298280541963484323990),(116,8892344067253883641887),(133,1121528813869957273),(137,9298244509318174744795),(139,1896135304252424214),(141,1139547611097522321),(142,128658296438834),(143,1085481322938507406),(152,225331384312115152915699851293),(156,35364179619045444489150503),(157,136901614207129),(177,127247486258674562610159647),(178,626472622171607642554435346479),(185,1139543212648005808),(190,93696215596118192817561625),(195,15101288476),(197,1040445317067300887),(201,1085496716705276043),(206,1288047087694594062),(208,1288046537603203086),(210,47834259308566),(212,27506272508047993652527118),(213,15503909071),(219,123708950945825),(220,53332152672281),(224,409845160357371918),(228,75262421136747835551006758),(236,123708950913169),(238,7785300018),(240,222104838832168),(248,13208413748962376736809),(267,623997044324487282064853745711),(274,8523382164185217736849),(277,1139537714016346311),(286,123155906756641),(290,1040451924875903126),(292,1013423725343785031),(297,58829979705423),(298,136905372278937),(311,36574175471404191230189575),(312,111838108754749273594544146),(316,704545),(325,23576710133417695275835402),(326,32340795046248860879224838),(327,2170354015201515107819704578990102),(334,4169428061659701960721),(335,4132304886632550826000),(337,6775032977332139319517479619002399),(338,37480648475195075696345126),(339,118211728761036),(343,797231703320035375),(345,10551893420373029634070),(346,1914056233065988110),(352,626472924366146532921159835852),(363,10551749296938616569873),(367,856757880895007686586643243027),(371,120410952900755),(384,10551947481160811274251),(385,9186888424105894625302),(390,833263249386504239),(392,409875397061369871),(393,8302021208359581130785),(402,428),(406,1121528813870399535),(408,131956429406240),(411,8523413684433464639535),(412,69823804979453883109654575),(428,139104932995279),(429,927828387811295254),(452,30830486416546749686562822),(455,8523413693780991590447),(458,8523328116583991533599),(478,123155503128607),(492,9298240006267967348906),(512,129206643695786),(522,57181517660198),(524,13288783958),(525,2914833287466285522969),(536,1837530776011939919),(547,127007485247511),(548,17594266632214),(553,15101132890),(567,14020088512495348850715),(576,9335137998015014060238),(596,1540279456911474710),(599,252569087823042508302728814614),(601,139102919049249),(611,360331405596942367),(624,1558295504352788506),(625,391843406298734606),(631,1396146123604934675),(651,130304208887976),(658,355810211233259542),(683,8634085119684489592865),(703,63777782030386),(731,76171514199764864320848078),(740,9335174029561348718773),(742,1121528812594897041),(749,1657386792527921232),(750,1657386792527921200),(752,1657386792527724592),(755,563012083009773610),(756,109412398870107956376723535),(765,1139543212111134889),(783,76473708756678421285077164),(784,139103321661585),(791,1693419988130267192),(804,1711436585663037500),(808,1013430323286081569),(809,1657439569421631536),(811,58830784872486),(812,424),(814,1693422187489067096),(823,213308745809960),(824,222652312666118),(825,224851335921670),(827,1085454381278830623),(830,3514655),(845,17594266599438),(850,218256548134952),(852,216059672625224),(862,463901001343385614),(868,12322780866295170981919),(869,13208332681418425950255),(872,3547447),(883,10551929453568162258970),(891,1062978718434410635),(899,3514703),(901,3187027),(907,3514711),(908,108208048433064985868288047),(913,3514715),(922,396364600662482975),(928,3416427),(945,118211392774279),(948,12987516713378261499920),(949,3481963),(951,123147517157401),(961,8389599292),(966,420),(969,86441553801710807428620317),(976,128658296061990),(983,8486430115495793778730),(1010,355810211233259546),(1020,1008893183318556702),(1052,1121528812259319953),(1062,9150593986729276547159),(1067,8892344068353730928655),(1074,9298276032309361516649),(1078,11142342353119804121105),(1081,1058459725644046478),(1085,111230030490288337657126959),(1087,413),(1093,3481959),(1095,544999334170386520),(1097,1612345298024603689),(1098,15705358435),(1102,3547423),(1103,11142297321521979711530),(1106,114363101986887),(1108,1053968768856514614),(1117,851248505401106459),(1118,132506252337312),(1121,3514721),(1123,3449143),(1126,432),(1130,14905478146905801613352),(1133,3481903),(1137,108203325476540737525309487),(1142,463901001410535438),(1143,3547439),(1161,68176164085843),(1166,15100780689),(1168,13208413754460270542886),(1169,1053929181136314398),(1170,132506252435616),(1174,9298244509316563935374),(1178,1040445877024571527),(1180,3449203),(1183,515045622238861879591110434838),(1191,113808983597127),(1193,1918659564040838266886),(1194,32340684347767820887670790),(1195,129207784136843),(1196,1135043456143368222),(1197,3416435),(1204,1139543212648317098),(1208,409868250168680467),(1221,74961665669069155716038686),(1236,1085491219147604110),(1240,30790016974870),(1244,68727597629496),(1246,6107578394),(1255,13872496542763753201720),(1260,1139539913509298381),(1267,26391433527334),(1275,17044175241230),(1278,26297235985448724523532298),(1283,136905574195431),(1284,59380809392170),(1285,14020088505352952709171),(1294,1121528814205984976),(1296,118211795427475),(1306,13208922725544895512623),(1312,9298240006267967471818),(1316,203426094669906),(1318,50033685356566),(1335,132503232192657),(1348,127008022667399),(1367,1612416773058781222),(1369,14698479773),(1374,127008023060630),(1375,16712106041),(1378,1540278906014392339),(1379,1085496717980852429),(1391,1135044010396311761),(1393,891425031574052344718489354278),(1394,13208990287230585585702),(1417,9298240006267967594703),(1419,1666400588180938805),(1422,8671010166567827783815),(1424,10551929453568162258958),(1439,136904701190297),(1446,12322934001327489499150),(1451,139104932528309),(1460,1116992771535577142),(1462,1824007878944710662),(1473,136351656902713),(1481,138554573168812),(1484,986402131404865678),(1494,127008023109782),(1499,986405979695562898),(1510,9298240006267967209642),(1511,927828394320977935),(1513,12617969311018801094687),(1514,123155906691105),(1521,113260301246479),(1522,164378196393990),(1524,1139547061005811892),(1525,119853948723275),(1546,1121528814205984944),(1561,1058466322848104590),(1572,128103306305670),(1575,138554908500148),(1577,136903225057464),(1587,1085495067438088337),(1589,11437373169657520111647),(1591,1819518574713471015),(1595,131951059410991),(1602,9298240006267967193133),(1608,1040445877024596103),(1618,1751930493697449994),(1621,6288294709540321106910483858055195),(1624,299598718729367594470465421318),(1625,136901345615989),(1629,1000367381845491118793814278184),(1630,1823983689688825871),(1631,1085495068646301872),(1642,1010267275345448851108805279782),(1657,139104932503705),(1676,123155906789409),(1679,13208350699117684908079),(1682,123705595469969),(1723,8855486620552029077654),(1729,66526963753040),(1739,1558295504688332826)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1ee3fe87931049 0x20ac41282531041 0x218c4328d1e8103 0x1af2041c80d10be) (w 0x20a43fe87af00e6 0x130c0b14073806a 0x226411882f0ffa 0xde4213859917d1)) (q (w 0x7d435e892100d2 0x20a441787fd0f5e 0xf432c888b045a 0x187a046c82d006a) (w 0x23401e8be904d6 0x14fc58987ae811b 0x21c4a9408f806a 0x273c1d3830b0516))) (q (q (w 0x1c44908299111e 0x7d444f860704de 0x1ff441888250d7a 0x21fc3bc8829105e) (w 0x20b432c888b11b6 0x2463f087af080e 0x209c00581d90f3d 0x20bc04480fd10da)) (q (w 0xc9438b878d0fc2 0xb401a865911b6 0xd43d787fd04f2 0x82c0478091105a) (w 0x8b401a802303d2 0x20c2f38828811f 0x1964445882b105a 0x2341168035011e)))) (q (q (q (w 0x4e009819c8107 0x1a42a6894f0bb5 0x1ff435e856103ea 0x21fc3af8829105e) (w 0x16a441686591116 0x23e3d7859f011b 0x5a009c0130d35 0x4c13e859f0b52)) (q (w 0x1f842c488290ffa 0x21fc3af83250cfa 0xd429f808f002f 0x238c415408f8106) (w 0x24e414882f0ffa 0x23c41686591116 0x1884007408f806a 0x1e7c20a87b70bee))) (q (q (w 0x7d42b0817d05fa 0x20a441780fd053a 0x231c43f87790fc2 0x9e4007c0350f1a) (w 0x23c04ac82d0ffa 0x2661ec8028812f 0x3f40fa82fd056e 0x14fc3f088290126)) (q (w 0x231c41686591116 0x23c13c87fd0f1a 0x20e01a8083012e 0xaec41381b90629) (w 0xbf4105891d0dae 0x31ac0f487cd16da 0x16c3c986e701fa 0x21cc16088251046))))) (q (q (q (q (w 0x1a45f180771866 0x188c29f85890026 0x231c192867d0106 0x20a40fa87e10f1a) (w 0x106202dc0350ffa 0xa9414780e701fa 0x28d43d0856506f2 0x7d43cf805b1056)) (q (w 0x1f8441487fd053a 0xd432c888b0c86 0x33c033405b905a 0xaec17b8cab060e) (w 0x279c14d829903c2 0x1e34463865911b6 0x3214017406783ea 0x32f435b8067045a))) (q (q (w 0x209452083bf12e2 0x2f8c0388b1310e6 0xa74009879f00d2 0x19f42c4853f1052) (w 0x1f843fe8067864a 0xaec3878270811f 0xa2c4aa86730bd2 0xa3c02c80f901fa)) (q (w 0x195c2b185650472 0x28d444a81f50bce 0x222c41488311056 0x1d043fe80938cb2) (w 0x23c3f0803312b6 0x20c01a805b105a 0x8b418886bc80b7 0x3f417e82b70052)))) (q (q (q (w 0x7d43c688c704f2 0xac27e88251052 0xae3f0807f1a32 0x32f446a40838ffa) (w 0x236c35e89e7015e 0x262047c1f50cb2 0xb1415d808f045a 0x7d463582fd056e)) (q (w 0x1e34463853f1052 0xd43fe827901fa 0xa32047c82d0fc2 0x195c2b282fd070a) (w 0x20ac51a81f50bce 0x25e07e88291062 0x222c3fe8279006a 0x1f843c688c70cb2))) (q (q (w 0x20b401a8083011e 0xf45f4405b80b6 0x16c29f89690b7a 0xaec305811c8107) (w 0xa3c02c80f912aa 0x7d42b48657054a 0x20bc3fe882b146a 0x196444587e11052)) (q (w 0x20c04cc78d1272 0x1ca041c0350c86 0xd644b48481045a 0x2b8c65287448137) (w 0xa94105828f0472 0x7d403786cb03d2 0x20a43fe882b112a 0x222c32185d50fc2)))))) (q (q (q (q (q (w 0x9543e0409f8cb2 0x188c04d809e8143 0x16c29f80350106 0xc9433e80128107) (w 0x66402588248027 0x28840c980088097 0x2e0c3cf8763054e 0x26c02582fa8137)) (q (w 0x1ac0348ac71866 0x231c0fa85890026 0x209a025c0350f1a 0x2e0c3cf84c303b2) (w 0x208c07e8c6b022e 0x16c5f18c330096 0x7d43c688c70a7e 0x1624009806b00d2))) (q (q (w 0x1f84414882f006a 0xc2c17b404b8ffa 0x7c40f0409b8576 0x8e4118853b0ce2) (w 0x1af4009805901f2 0x24e432c888b0d36 0x1e3446381f50136 0x8e43398cd4813f)) (q (w 0x1af402c80f90426 0x1e3449c869b11da 0x196444581f50a96 0x1c2c5b6847880b3) (w 0xebc2b587450e92 0x26e431781dd0916 0x1de40f682f305ea 0x28e07c860710fe)))) (q (q (q (w 0x255418782130c5d 0x28c04d82870512 0x2b622888a4814b 0x2f8c057c79f0f42) (w 0x7d404f806900d6 0x27e01a8829105e 0x29c2d8804112a5 0x10635e8a090152)) (q (w 0x18ac2f984291315 0x1f8c17d8297197e 0x441c1801511da 0x157c162804112aa) (w 0x7c436585ff0136 0x1fcc49181f51a3e 0x1fac4ac87f10fda 0x231c32c888b013e))) (q (q (w 0x26e01a878d1272 0x17e02f82d50f05 0x5432b409f8192 0x674055809f03ee) (w 0x17fc192867d0d36 0x17a00ac78d1272 0x32400a807700e2 0x202c5b488070bfe)) (q (w 0x1f74031880d1152 0x1e3449c809b100a 0x20c02d80350096 0xc1c07e81c8802b) (w 0x231c0fa82f705fa 0x31aa025c0350f1a 0x2b8c1d48387042a 0x17e0fa86cb0a96))))) (q (q (q (q (w 0x12e4627837915c9 0x39c07e8823096a 0x1da2031c03503ea 0x27e214885708a2) (w 0x222c2a6855f0c7d 0x27c21240a78cb2 0x2f8c04fc069006a 0xc9446180a706f2)) (q (w 0xc1c2c4801300d6 0x1964445806305f6 0xd40fa878d118e 0x1a6c07680a08153) (w 0x20d441c87a48143 0x284055c07d00d6 0x20c01a80a903d2 0x14fc02d801500ba))) (q (q (w 0x14ec02c405d8fc2 0x2b405340598026 0x1be402f853b0f4e 0xc1c65e86730e92) (w 0x18c02582fb058a 0x196444586230baa 0x1a40fa878d118e 0x1ac038807d00ee)) (q (w 0x25540204063806a 0x31416988930083 0x1b422482fb05fa 0x14ec68f86570752) (w 0x1c403188371076 0x7d402c807700fa 0x196444586230baa 0x18e01a878d118e)))) (q (q (q (w 0x208c25a8c4f0e31 0x19f434d8b2101ce 0xd432c888b064a 0xe8417383ea80db) (w 0x2cc00280071892 0x9cc28b82750002 0x109401085f106ea 0x114415585cd0846)) (q (w 0x20d43d281e9125a 0x1a403e806b0156 0x601a806300da 0x1af410982310035) (w 0x215c3fc400591da 0x222c03a8429000f 0x1fac3f680350cb2 0x1c2fa401b80d2))) (q (q (w 0x1034205858f0b52 0x6c5e787e314de 0x157c1d48b17000a 0x1fcc4918d1f0d96) (w 0x24e400087eb0fda 0x19643c6888b0ed6 0x20c2ea803500ba 0x602d80150c46)) (q (w 0x1ff2002c45100e9 0x96c14f40018002 0x1e47686bd0422 0x30cc212837900f1) (w 0x1f4410845101d2 0x2e0c04e800700d2 0xbec01685d50cee 0x1e3446382fd0576))))))) (q (q (q (q (q (q (w 0xd40fa827901fa 0x1a9435a40158ffa 0x84412d8043005e 0x3f447686bd0342) (w 0x208200dc58904f2 0x29c1bc8677023e 0x5400d806900fa 0xbec17e83070576)) (q (w 0xc943c6867d118e 0x1ff407e803503ea 0x20a402d800104f2 0x19dc04e80068037) (w 0x2bc41040078baa 0x1c034807d00d6 0x7d417d82fd0576 0x231c13c87fd01fa))) (q (q (w 0x6c41480350f1a 0x63f0800100b6 0x15c30e808d0ca9 0x31dc13e87af13b2) (w 0x6e034801d006a 0x6c4f3822d002d 0x4c0fa80010a7e 0x20b200bc0350b12)) (q (w 0x20a400b8823001e 0xbec0738d76801f 0x7945ab83070c6e 0x2afc63540178c32) (w 0x231c0fa80171046 0x20a430c80350f1a 0x2f32007c001001e 0xa6c416401783ce)))) (q (q (q (w 0x24200dc1ed13ce 0x5c116803500e6 0x20b2010c53f0002 0x8b400d802100ce) (w 0x429f800f002e 0x3e3fe87e1006a 0x26200bc3a90515 0x86321801d0b92)) (q (w 0x1e3449c876b0125 0x1f84010882d0cb2 0x401a800f0ffa 0x860fa89e6801f) (w 0xba02bc2b50cb1 0x20c2017c04317ca 0x1be43a5805f1416 0xb140148673067e))) (q (q (w 0x167c2d4804b056e 0x1e0429f8021045a 0x231c32c888b10fe 0x1c403e80770f1a) (w 0x188c01a85890026 0x319c557809e8087 0x12e01a8be30f3e 0x3c2ea8043052e)) (q (w 0x222c19288c303ea 0x20a4009806b0cb2 0x32c2021c0350b12 0x209412e800d12e2) (w 0x2f8c3038c330c92 0x236c43f8781105e 0x1a43c688c70cb2 0x20c4009807100ee))))) (q (q (q (q (w 0xefc01a80210b12 0x8b42cf85a70b52 0x12a006c0350042 0x222c19288c303ea) (w 0x3414b806b0cb2 0x4168800f0086 0x162441480130a7e 0x3cc277400d806a)) (q (w 0x3600687e08027 0x5cc11682970041 0x20a4006801d12d2 0x3c000853f006a) (w 0x4c65e400d8ffa 0x143cf404384fe 0x1ac0348be31056 0x196444585d500b2))) (q (q (w 0x3c04d86230fc2 0x1601a8829001a 0x1f8402c807d0099 0x2642ea80350c46) (w 0x3c41480050c86 0x163fe8035001a 0xefc6198d971049 0x1f439185a71042)) (q (w 0xc941168069032a 0xd4414802111da 0x1ff43f082790a7e 0x1d42ab400d800a) (w 0xa42288537003e 0x1a403e82b71042 0x8447682fd045a 0x3f433b882903ea)))) (q (q (q (w 0x19644458279035e 0x1f8401a878d118e 0x400287fd001a 0x1b5c3b78314801b) (w 0x1c0218be3117a 0x188c4638c6b0422 0x20a40fa80150f1a 0x1ff413c82d1006a)) (q (w 0x1f840008005035e 0x44020400f801a 0x1e844158831000e 0x31ac0098211112a) (w 0x231c13c882903ea 0x3c3f080350f1a 0x1ff400082d1001a 0x1fc05b4007800a))) (q (q (w 0x12003c005000e 0xd2006c007011e 0x1400687fd0056 0x19644458096801b) (w 0x1ff413c878d118e 0x1f8401a800d000a 0x252007c007105a 0x34007801d0b92)) (q (w 0x60008005000e 0x1d8c1538a210011 0x255c3cf87b710e6 0x1a422480ed05ae) (w 0x19f43738823033a 0x2f8c01a8141064a 0x40a0853f033a 0x1f8401a83250cfa)))))) (q (q (q (q (q (w 0x5c32b40058ffa 0x1964445882b1a3e 0x674038882903ea 0x22740a084490fca) (w 0x43f08035119a 0x2082002c7fd000a 0x1b9c0738823175a 0x233444e807d0892)) (q (w 0x7402381e8800f 0x8b414780290416 0x233436882fd056e 0x6c46a8282801b) (w 0xbec65e82d3001a 0x23bc368801305fa 0x194c49f400d919a 0xfa007c87f0ebe))) (q (q (w 0xc2c637882f0afe 0x254c15d89b1060e 0x66403b8071197a 0x4e2008c03503da) (w 0x12a40ee848f074e 0x3140638ac51362 0x3c2d785ad0022 0x1c5c006827f0502)) (q (w 0x6640a08035064a 0x1c0d58823105a 0x2082006c035000a 0x34415400f80fa) (w 0x244a006c035001e 0xe5441181a50986 0x24d4212833906f2 0x190c3cf882f08a2)))) (q (q (q (w 0xd401b806b00d2 0x111a008c1990a82 0x233444e84490dce 0xd4006800f0022) (w 0x11c014400d800a 0x12d459f80d703d2 0x8ac5f586c88023 0x208425c803506f2)) (q (w 0x208c07383250e0e 0x20ac5d6869b01fa 0x1a6c07380fd1046 0x1ff43f08005001a) (w 0x4e58e8048801b 0x59200ac5251041 0x7043f287cd1176 0x208c04288251042))) (q (q (w 0xd400a80e701fa 0x343f080050c86 0x100200ac03517c6 0x17ec6298377007a) (w 0x18dc157830d0c2e 0x305450e85710236 0x1bc2de8015006e 0x56002800d006a)) (q (w 0xa6465d82bb0cdd 0x11b421840178536 0x18417a85e10c06 0x14f400b8057050e) (w 0x329433987370d6e 0x214412830116da 0x39c07980f91272 0x1f943af88ef113a))))) (q (q (q (q (w 0x21fc466869b0f1a 0x1f842c48543006a 0x20bc00a882d1042 0x208a00ac005001a) (w 0x1f8400a801789c6 0x5601a87e1001e 0x2cfc008802303d1 0x39c0a087b719e6)) (q (w 0xd434d87e50836 0x140068821002e 0xd45f180150fc2 0x69412488268023) (w 0x1e7c4128471095e 0x1a6c034806b0026 0x3f42038543006a 0x1400681ab1046))) (q (q (w 0x363fe80110fc2 0x245c980250ded 0x91417383db00a2 0x39c07687b71512) (w 0x1f32004c0170d36 0x209419881c10546 0x3f44118821105a 0xc9434d889d0e0e)) (q (w 0x140068009119a 0x37c41140098fc2 0x4634d80e701fa 0xa1c144825b005d) (w 0x3f407c80a311de 0x1f941ad88cd017e 0xd441788311042 0x442ea85890a86)))) (q (q (q (w 0x26002800d0012 0x1f82008c0550215 0x1f8401a800f0012 0xf1c22988268013) (w 0xde426386c90866 0x1c1c415882d0972 0x208c55e8035064a 0x39c192867d1642)) (q (w 0x208400280090d36 0x292009c03517c6 0x1b44417882b0c0e 0x2334477887f0ef2) (w 0x150c41880f901e6 0xd40ce82170baa 0xc9433e8b210d36 0x14009800f0a82))) (q (q (w 0x1f840048035001a 0x3e0c5869a8013 0x4e00281ab0011 0x12bc3e6891d104d) (w 0x1ac3cf882500f6 0x5601a83250cfa 0x30cc0098823080e 0xd400381410332)) (q (w 0x2400780690a86 0x8542ee4013800a 0xa0413e828f05f6 0x20ac1df85ab0b26) (w 0x1a420380151732 0x21fc3af88cd0da2 0x20b401a80330e82 0x1c41181410332)))))))) (q (q (q (q (q (w 0xd400780130356 0x3400488310a86 0x21c1c44007800a 0x34403c884d074e) (w 0x2924503400f9046 0x1f3200ac471065a 0x1e7c238813103ae 0xe44114017904a)) (q (w 0x85c01a8541071e 0x6e08980350a82 0x208c07e8407001d 0x5a007c07700e2) (w 0x3c4d488bd077e 0x1a6c034806b0036 0x3400382170a86 0x15041c7882301fa))) (q (q (w 0xd400280090026 0x20c2002c7fd0fc2 0x12003c82f0cba 0x2ec02940058062) (w 0xefc0228381176e 0x6042198b4d098e 0x9e40168d19104e 0x14da004c14109ae)) (q (w 0xc94383800915be 0x6bc01a84b313ee 0x36002827901fa 0x17f424784310351) (w 0x19c433987370a7a 0x54c49c81a50702 0x1e342388a4d029e 0x2f8c006882513ee)))) (q (q (q (w 0x9e407e80351042 0x1ff44168589000a 0x24159400d8a86 0x19f44108be3105a) (w 0x3f4004c3250e0e 0xd400282790ffa 0xacc2378186801f 0xd4410882f1062)) (q (w 0x1e04192867d01fa 0x13c4002827910fe 0x3e00687fd001e 0x4e0168089104d) (w 0x6a40d2842d13f9 0x12fc23882df02a6 0x20b408b88250566 0x3f44108be3105e))) (q (q (w 0xc9439187170cfa 0x1ff4016800f0f1a 0x3401a800504f2 0x3e2598004801b) (w 0x20c443d84f30625 0x2084259882b0012 0xd4002887f0ebe 0x1413c87fd01fa)) (q (w 0x20413c4009801a 0x260048005001a 0x34641de80110a81 0xb40d789250b6e) (w 0x3600780050cee 0x1d1c354842b1b05 0xea4187846b0ad6 0x1cd44dc8bd3000e))))) (q (q (q (q (w 0x20bc49288270986 0x21fc38b8779001a 0x20840078831064a 0x150c0028279035e) (w 0x24e400a40078baa 0x2a006c2790f1a 0x3441780131a4a 0x1e340a287170f9a)) (q (w 0x2f8c41289f7064a 0x9e407e80350cee 0x143fe8009000e 0x3f45f189f6800f) (w 0xd400282790ffa 0xc400380010282 0x265598d18800f 0x32440188541066d))) (q (q (w 0xf84004838d0896 0x2f540038035044a 0x2004c0051a32 0x346401380090062) (w 0x143288009800a 0xa2004c00909e6 0x17f2005c023009e 0x3629c81e91966)) (q (w 0x2c006813b0031 0x6bc59f8303056e 0xde43fe878d1272 0x2e13c8471034a) (w 0x27dc270806900c9 0xa006c3250e46 0x2c2a083370116 0x6941bc800d0282)))) (q (q (w 0x2f5400387fd01fa 0x2094238823d1a32 0x240028279006a 0x4c3c640038062) (w 0x2400280030062 0x11c40a289bc8007 0x2413c88250f9a 0x6dc003400b800a)) (q (w 0xe001800b000a 0x5040d283790019 0x1c3fe800101fa 0x2441284710006) (w 0x1f84018800504f2 0x76 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h57 h59 h61 h95 h96 h97 h108 h110
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4040,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z952,(R u98 Z1943 98),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨Z328,Z1141,(R (R Z2111 u97 97) u121 121),Z3341⟩,⟨Z536,(R u95 Z1373 95),(R u110 Z2368 110),Z3682⟩,⟨Z671,Z1764,Z2693,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4067 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1008 82),(R Z2006 u111 111),(R (R Z3016 u114 114) u121 121)⟩,⟨Z362,Z1211,Z2174,Z3473⟩,⟨Z562,Z1436,(R u63 Z2399 63),Z3738⟩,⟨(R Z750 u31 31),(R Z1796 u97 97),(R Z2749 u119 119),Z3906⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4120,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1048 u17 17),Z2039,(R (R Z3123 u108 108) u128 128)⟩,⟨(R u1 Z420 1),Z1247,Z2228,Z3543⟩,⟨Z618,Z1506,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3789⟩,⟨Z792,Z1854,Z2783,Z3934⟩⟩,⟨⟨⟨Z277,Z4158,Z277,Z277⟩,(R u18 Z1087 18),Z2058,(R u63 Z3269 63)⟩,⟨Z498,(R u82 Z1319 82),(R Z2302 u61 61),Z3596⟩,⟨Z646,(R u127 (R u95 Z1595 95) 127),Z2652,Z3829⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1892,(R Z2883 u55 55),(R (R Z3966 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4046,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z967 u81 81),Z1962,(R u57 Z2968 57)⟩,⟨Z332,(R (R Z1155 u31 31) u55 55),Z2117,Z3445⟩,⟨Z543,Z1397,(R u110 Z2374 110),Z3688⟩,⟨Z702,(R Z1769 u33 33),Z2700,Z3881⟩⟩,⟨⟨⟨Z139,(R (R Z4073 u32 32) u96 96),Z139,Z139⟩,(R u82 Z1012 82),Z2011,Z3088⟩,⟨Z384,Z1218,(R Z2193 u59 59),Z3493⟩,⟨Z571,Z1447,Z2453,Z3758⟩,⟨(R u95 Z762 95),(R u34 Z1802 34),Z2753,Z3914⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4128,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1063,Z2043,(R Z3199 u61 61)⟩,⟨(R u1 Z426 1),(R Z1256 u17 17),Z2233,Z3574⟩,⟨Z626,Z1510,(R (R Z2615 u55 55) u59 59),Z3799⟩,⟨Z805,Z1867,Z2793,Z3944⟩⟩,⟨⟨Z300,(R u82 Z1107 82),Z2064,Z3318⟩,⟨Z513,(R u82 Z1328 82),Z2320,Z3620⟩,⟨Z652,(R (R u95 Z1600 95) u96 96),Z2656,Z3833⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1900 u97 97),Z2901,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4053,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z981 18),(R Z1982 u55 55),Z2977⟩,⟨Z341,(R u95 Z1166 95),(R u34 Z2137 34),Z3460⟩,⟨Z548,Z1404,(R u110 Z2380 110),Z3716⟩,⟨Z724,Z1780,(R (R Z2722 u55 55) u61 61),Z3885⟩⟩,⟨⟨⟨Z185,(R (R Z4078 u32 32) u96 96),Z185,Z185⟩,Z1027,Z2017,(R Z3094 u59 59)⟩,⟨Z401,(R Z1230 u96 96),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3500⟩,⟨Z597,Z1464,(R Z2459 u46 46),Z3763⟩,⟨Z778,(R u98 Z1826 98),Z2762,Z3919⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4135,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1070 u81 81),Z2047,(R u110 Z3222 110)⟩,⟨(R u65 Z447 65),Z1288,Z2241,Z3579⟩,⟨Z632,Z1534,Z2623,Z3806⟩,⟨Z812,(R Z1875 u33 33),(R Z2804 u114 114),Z3952⟩⟩,⟨⟨Z314,(R u82 Z1115 82),(R u57 Z2076 57),Z3325⟩,⟨Z522,Z1341,(R u110 Z2358 110),Z3637⟩,⟨Z659,(R u98 Z1735 98),Z2678,Z3840⟩,⟨Z926,(R u34 Z1911 34),(R (R Z2909 u119 119) u128 128),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4060,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z998 82),Z1988,Z3004⟩,⟨Z346,Z1186,(R u110 (R u98 Z2160 98) 110),Z3465⟩,⟨Z557,Z1424,(R u63 Z2392 63),Z3724⟩,⟨Z735,Z1791,Z2736,Z3897⟩⟩,⟨⟨⟨Z194,Z4110,Z194,Z194⟩,Z1039,Z2025,(R (R Z3119 u123 123) u128 128)⟩,⟨Z405,Z1236,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3538⟩,⟨(R Z614 u108 108),(R (R Z1473 u31 31) u61 61),Z2488,Z3774⟩,⟨Z784,(R u98 Z1838 98),(R Z2776 u50 50),Z3928⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4140,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1076,Z2054,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z455,(R u18 Z1299 18),Z2294,Z3589⟩,⟨Z638,Z1546,(R Z2643 u119 119),Z3816⟩,⟨Z821,Z1882,Z2872,Z3959⟩⟩,⟨⟨Z318,Z1129,(R Z2086 u33 33),Z3333⟩,⟨Z529,(R (R Z1364 u31 31) u59 59),(R u110 Z2363 110),Z3651⟩,⟨Z666,Z1746,Z2682,Z3858⟩,⟨Z937,(R u110 (R u98 Z1936 98) 110),(R u57 Z2922 57),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4041,(R u65 Z24 65),(R u65 Z24 65)⟩,Z963,(R u110 (R u98 Z1948 98) 110),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨Z329,(R (R Z1151 u31 31) u55 55),(R (R Z2114 u97 97) u121 121),Z3384⟩,⟨Z539,(R u95 Z1384 95),(R u110 Z2369 110),Z3683⟩,⟨Z674,Z1765,(R Z2696 u114 114),Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4068 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1009 82),(R (R Z2008 u111 111) u119 119),Z3071⟩,⟨Z363,Z1212,Z2179,Z3488⟩,⟨Z564,Z1440,(R u63 Z2401 63),Z3739⟩,⟨Z755,Z1799,(R (R Z2750 u119 119) u125 125),Z3909⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4122,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1053,Z2040,Z3177⟩,⟨(R u1 Z421 1),(R u57 Z1248 57),Z2229,Z3547⟩,⟨Z621,Z1507,Z2594,Z3791⟩,⟨Z795,Z1855,Z2787,Z3936⟩⟩,⟨⟨⟨Z287,Z4161,Z287,Z287⟩,(R u18 Z1089 18),Z2059,(R u63 Z3270 63)⟩,⟨(R Z509 u66 66),(R u82 Z1322 82),(R u110 Z2307 110),Z3601⟩,⟨Z648,(R u127 (R u95 Z1597 95) 127),Z2653,Z3830⟩,⟨(R u82 Z906 82),Z1893,(R Z2884 u55 55),Z3969⟩⟩⟩,⟨⟨⟨⟨Z88,Z4048,Z88,Z88⟩,Z970,Z1965,(R u57 Z2969 57)⟩,⟨Z333,(R u95 Z1157 95),(R u34 Z2119 34),Z3446⟩,⟨Z545,Z1398,(R u110 Z2375 110),Z3697⟩,⟨(R u110 Z715 110),Z1777,Z2706,Z3882⟩⟩,⟨⟨⟨Z172,(R (R Z4074 u32 32) u96 96),Z172,Z172⟩,Z1021,Z2013,Z3091⟩,⟨Z385,Z1224,(R Z2195 u59 59),Z3495⟩,⟨Z575,Z1452,(R Z2456 u46 46),Z3759⟩,⟨(R u95 Z767 95),(R u34 Z1810 34),Z2755,Z3916⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4129,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1064,Z2044,(R (R Z3200 u46 46) u61 61)⟩,⟨(R u65 Z434 65),Z1267,Z2235,Z3575⟩,⟨Z628,(R Z1526 u32 32),(R (R Z2616 u55 55) u59 59),Z3800⟩,⟨Z807,Z1868,Z2794,Z3945⟩⟩,⟨⟨Z308,(R u82 Z1109 82),(R u57 Z2067 57),Z3319⟩,⟨Z517,(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3632⟩,⟨Z653,(R u34 Z1719 34),(R Z2670 u50 50),Z3835⟩,⟨Z917,(R Z1903 u97 97),Z2904,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4055,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z983 18),(R Z1983 u55 55),Z2978⟩,⟨Z342,(R u95 Z1169 95),(R u110 (R u98 Z2148 98) 110),Z3462⟩,⟨Z551,(R Z1415 u32 32),(R u63 Z2385 63),Z3718⟩,⟨Z725,Z1781,(R (R Z2724 u55 55) u61 61),Z3886⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4105,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1032,Z2019,(R Z3096 u59 59)⟩,⟨Z402,(R Z1232 u96 96),(R (R Z2218 u108 108) u111 111),Z3505⟩,⟨Z608,(R (R Z1469 u31 31) u61 61),Z2460,Z3764⟩,⟨Z779,(R u98 Z1828 98),Z2767,Z3923⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4136,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1071 u81 81),Z2051,(R u110 Z3223 110)⟩,⟨(R u65 Z449 65),(R u18 Z1290 18),Z2242,Z3582⟩,⟨Z633,Z1535,Z2630,Z3808⟩,⟨Z814,(R Z1877 u33 33),(R Z2805 u114 114),Z3955⟩⟩,⟨⟨Z315,(R u82 Z1120 82),Z2077,Z3327⟩,⟨Z524,Z1349,(R u110 Z2359 110),Z3639⟩,⟨Z660,(R u98 Z1736 98),Z2679,Z3841⟩,⟨Z934,(R u34 Z1917 34),(R (R Z2910 u119 119) u128 128),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4061,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z999 82),Z1991,Z3007⟩,⟨Z347,Z1189,(R u110 (R u98 Z2161 98) 110),Z3467⟩,⟨Z558,Z1428,(R u63 Z2394 63),Z3725⟩,⟨(R Z747 u31 31),Z1792,Z2745,Z3901⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4113,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1043,Z2026,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z406,(R u57 Z1239 57),(R (R Z2222 u111 111) u123 123),Z3539⟩,⟨(R Z615 u108 108),(R u95 Z1475 95),(R u57 Z2499 57),Z3784⟩,⟨Z786,(R u98 Z1841 98),(R Z2779 u50 50),Z3929⟩⟩,⟨⟨⟨Z244,Z4153,Z244,Z244⟩,(R u18 Z1077 18),Z2055,(R u63 Z3265 63)⟩,⟨Z486,(R u18 Z1303 18),(R (R Z2297 u46 46) u61 61),Z3591⟩,⟨Z640,(R Z1548 u96 96),(R (R Z2645 u119 119) u123 123),Z3817⟩,⟨(R Z824 u96 96),Z1886,(R Z2880 u55 55),Z3960⟩⟩,⟨⟨Z319,Z1130,Z2091,Z3335⟩,⟨Z530,(R (R Z1366 u31 31) u59 59),(R u110 Z2364 110),Z3661⟩,⟨Z667,Z1751,Z2690,Z3861⟩,⟨(R Z940 u17 17),(R u98 Z1937 98),(R u57 Z2932 57),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z964 u81 81),(R u98 Z1950 98),Z2965⟩,⟨Z330,(R (R Z1153 u31 31) u55 55),(R (R Z2115 u97 97) u121 121),Z3427⟩,⟨Z541,(R Z1391 u123 123),(R u110 Z2370 110),Z3684⟩,⟨(R Z694 u46 46),Z1766,(R Z2697 u114 114),Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4069 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1010 82),(R (R Z2009 u111 111) u119 119),Z3085⟩,⟨Z373,Z1214,Z2185,Z3489⟩,⟨Z565,(R Z1441 u96 96),(R u63 Z2402 63),Z3741⟩,⟨(R u95 Z756 95),(R u34 Z1800 34),(R Z2751 u125 125),Z3912⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4124,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1057,Z2041,Z3195⟩,⟨(R u1 Z423 1),(R u57 Z1251 57),Z2230,Z3559⟩,⟨Z622,Z1508,Z2598,Z3793⟩,⟨(R Z798 u32 32),Z1860,Z2788,Z3938⟩⟩,⟨⟨⟨Z288,Z4167,Z288,Z288⟩,(R u18 Z1094 18),Z2060,(R u63 Z3272 63)⟩,⟨(R Z510 u66 66),(R u82 Z1323 82),(R u110 Z2309 110),Z3603⟩,⟨Z650,(R u127 (R u95 Z1598 95) 127),Z2654,Z3831⟩,⟨(R u82 Z907 82),Z1894,Z2897,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4049,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z972 18),Z1971,(R u57 Z2971 57)⟩,⟨Z335,Z1158,(R u34 Z2125 34),Z3456⟩,⟨Z546,Z1402,(R u110 Z2376 110),Z3704⟩,⟨(R u110 Z716 110),Z1778,Z2710,Z3883⟩⟩,⟨⟨⟨Z176,(R (R Z4075 u32 32) u96 96),Z176,Z176⟩,Z1023,Z2014,(R Z3092 u59 59)⟩,⟨Z387,Z1227,(R Z2196 u59 59),Z3496⟩,⟨Z584,Z1453,(R Z2457 u46 46),Z3761⟩,⟨(R Z772 u111 111),(R u34 Z1811 34),Z2756,Z3917⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4131,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1065,Z2045,(R (R Z3201 u46 46) u61 61)⟩,⟨(R u65 Z441 65),(R (R Z1285 u81 81) u121 121),Z2236,Z3577⟩,⟨Z630,Z1532,(R (R Z2619 u55 55) u59 59),Z3803⟩,⟨Z808,Z1872,Z2795,(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨Z309,(R u82 Z1113 82),(R u57 Z2070 57),Z3321⟩,⟨Z518,(R u82 Z1331 82),(R u110 Z2356 110),Z3633⟩,⟨Z654,(R u34 Z1720 34),(R Z2671 u50 50),Z3837⟩,⟨Z922,Z1905,(R (R Z2906 u119 119) u128 128),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4056,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z985 18),(R Z1984 u55 55),(R Z2991 u50 50)⟩,⟨Z344,(R Z1178 u119 119),(R u98 Z2151 98),Z3463⟩,⟨Z554,(R Z1420 u32 32),(R u63 Z2388 63),Z3719⟩,⟨Z726,Z1789,(R (R Z2726 u55 55) u61 61),Z3895⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4108,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1037,Z2020,Z3112⟩,⟨Z403,(R Z1233 u96 96),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3521⟩,⟨Z612,(R (R Z1470 u31 31) u61 61),(R u110 Z2476 110),Z3765⟩,⟨Z781,(R u98 Z1829 98),Z2768,Z3924⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4137,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1072 u81 81),Z2052,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z450 65),(R u18 Z1293 18),Z2249,Z3585⟩,⟨Z634,Z1536,(R (R Z2641 u119 119) u123 123),Z3810⟩,⟨Z816,Z1880,Z2859,Z3956⟩⟩,⟨⟨Z316,(R u82 Z1121 82),(R u57 Z2080 57),Z3328⟩,⟨Z525,Z1355,(R u110 Z2361 110),Z3641⟩,⟨Z664,(R u98 Z1739 98),Z2680,Z3847⟩,⟨Z935,(R u34 Z1918 34),(R Z2911 u128 128),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4063,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1000 82),Z1997,Z3010⟩,⟨Z353,Z1192,Z2170,Z3470⟩,⟨Z559,Z1429,(R u63 Z2396 63),Z3735⟩,⟨(R Z748 u31 31),(R Z1794 u97 97),(R (R Z2747 u119 119) u125 125),Z3902⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4114,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1044 u17 17),Z2028,(R (R Z3121 u108 108) u123 123)⟩,⟨(R u1 Z408 1),(R u57 Z1242 57),Z2224,Z3540⟩,⟨(R Z616 u108 108),(R Z1498 u125 125),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3786⟩,⟨Z788,(R Z1850 u108 108),Z2781,Z3930⟩⟩,⟨⟨⟨Z275,Z4154,Z275,Z275⟩,(R u18 Z1081 18),Z2056,(R u63 Z3266 63)⟩,⟨Z489,(R u18 Z1306 18),(R (R Z2299 u46 46) u61 61),Z3593⟩,⟨Z643,(R u127 (R u95 Z1592 95) 127),(R (R Z2646 u119 119) u123 123),Z3823⟩,⟨(R Z827 u96 96),Z1887,(R Z2881 u55 55),Z3964⟩⟩,⟨⟨Z320,Z1132,Z2094,Z3337⟩,⟨Z531,(R (R Z1367 u31 31) u59 59),(R u110 Z2365 110),Z3670⟩,⟨Z668,Z1752,Z2691,Z3866⟩,⟨(R Z941 u17 17),(R u98 Z1938 98),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z4035 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4045,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z966 u81 81),Z1958,(R u57 Z2966 57)⟩,⟨Z331,(R (R Z1154 u31 31) u55 55),(R (R Z2116 u97 97) u121 121),Z3432⟩,⟨Z542,Z1394,(R u110 Z2371 110),Z3686⟩,⟨(R Z695 u46 46),(R Z1768 u33 33),(R Z2699 u114 114),Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4070 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1011 82),(R (R Z2010 u111 111) u119 119),Z3087⟩,⟨Z382,Z1215,(R Z2191 u59 59),Z3491⟩,⟨Z569,(R Z1442 u96 96),Z2435,Z3756⟩,⟨(R u95 Z758 95),(R u34 Z1801 34),(R (R Z2752 u119 119) u125 125),Z3913⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4127,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1058,Z2042,(R (R Z3198 u46 46) u61 61)⟩,⟨(R u1 Z424 1),(R u57 Z1254 57),Z2231,Z3572⟩,⟨Z624,Z1509,Z2604,Z3794⟩,⟨(R Z802 u32 32),Z1866,Z2789,Z3940⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1103 82),Z2063,Z3317⟩,⟨Z512,(R u82 Z1325 82),(R u110 Z2311 110),Z3613⟩,⟨Z651,(R u127 (R u95 Z1599 95) 127),Z2655,Z3832⟩,⟨(R u82 Z910 82),Z1898,Z2898,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4050 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z974 18),(R Z1979 u55 55),(R u57 Z2972 57)⟩,⟨Z336,Z1161,(R u34 Z2131 34),Z3458⟩,⟨Z547,Z1403,(R u110 Z2377 110),Z3706⟩,⟨Z718,Z1779,(R (R Z2721 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨Z184,(R (R Z4077 u32 32) u96 96),Z184,Z184⟩,Z1025,Z2016,(R Z3093 u59 59)⟩,⟨Z400,(R Z1229 u96 96),Z2211,Z3498⟩,⟨Z590,Z1455,(R Z2458 u46 46),Z3762⟩,⟨Z777,(R u34 Z1813 34),Z2757,Z3918⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4132,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1069,Z2046,(R u110 Z3220 110)⟩,⟨(R u65 Z443 65),(R (R Z1286 u81 81) u121 121),Z2240,Z3578⟩,⟨Z631,Z1533,(R (R Z2620 u55 55) u59 59),Z3805⟩,⟨Z810,(R Z1874 u33 33),(R Z2802 u114 114),Z3951⟩⟩,⟨⟨Z310,(R u82 Z1114 82),(R u57 Z2074 57),Z3323⟩,⟨Z519,(R u82 Z1334 82),(R u110 Z2357 110),Z3635⟩,⟨Z657,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2673 u50 50),Z3839⟩,⟨Z924,(R u34 Z1906 34),(R (R Z2907 u119 119) u128 128),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4059,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z997 82),Z1985,Z3003⟩,⟨Z345,Z1182,(R u98 Z2152 98),Z3464⟩,⟨Z556,Z1423,(R u63 Z2390 63),Z3722⟩,⟨Z729,Z1790,Z2732,Z3896⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4109,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1038,Z2021,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z404,Z1235,(R (R Z2220 u108 108) u123 123),Z3524⟩,⟨(R Z613 u108 108),(R (R Z1471 u31 31) u61 61),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3773⟩,⟨Z782,(R u98 Z1837 98),Z2773,(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4139,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1074 u81 81),Z2053,(R u63 Z3235 63)⟩,⟨(R u65 Z452 65),(R u18 Z1297 18),Z2276,Z3586⟩,⟨Z637,Z1545,(R (R Z2642 u119 119) u123 123),Z3813⟩,⟨Z818,Z1881,Z2870,Z3957⟩⟩,⟨⟨Z317,Z1126,(R u57 Z2083 57),Z3331⟩,⟨Z528,(R (R Z1363 u31 31) u59 59),(R u110 Z2362 110),Z3644⟩,⟨Z665,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2681,Z3854⟩,⟨Z936,(R u98 Z1932 98),(R u57 Z2921 57),(R (R Z4019 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4064,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1007 82),(R (R Z2005 u111 111) u119 119),(R (R Z3015 u114 114) u121 121)⟩,⟨Z359,(R Z1208 u32 32),Z2172,Z3472⟩,⟨Z560,Z1430,(R u63 Z2398 63),Z3737⟩,⟨(R Z749 u31 31),(R Z1795 u97 97),(R (R Z2748 u119 119) u125 125),(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4115,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1046 u17 17),Z2031,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨(R u1 Z417 1),(R u57 Z1245 57),Z2226,Z3542⟩,⟨(R Z617 u108 108),Z1500,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3787⟩,⟨Z790,Z1852,Z2782,Z3931⟩⟩,⟨⟨⟨Z276,Z4157,Z276,Z276⟩,(R u18 Z1083 18),Z2057,(R u63 Z3267 63)⟩,⟨Z497,(R u82 Z1316 82),(R (R Z2300 u46 46) u61 61),Z3595⟩,⟨Z645,(R u127 (R u95 Z1594 95) 127),Z2647,Z3826⟩,⟨(R u18 Z890 18),Z1888,(R Z2882 u55 55),Z3965⟩⟩,⟨⟨Z322,Z1135,Z2103,Z3339⟩,⟨Z532,(R u95 Z1372 95),(R u110 Z2367 110),Z3680⟩,⟨Z670,Z1763,Z2692,Z3868⟩,⟨Z950,(R u110 (R u98 Z1942 98) 110),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
