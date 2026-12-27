import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1779136 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 66524279119897) (lf 132507057856689) (lf 786518)) (node (lf 47832447000599) (lf 1581121) (lf 3195173) (lf 47832447000599)) (node (lf 1859747) (lf 62128917192777) (lf 3473785) (lf 1859747)) (node (lf 3154468903) (lf 1908965) (lf 12483584058) (lf 3154468903))) (node (node (lf 13356032135) (lf 106115288604825) (lf 1135043461982748852) (lf 13356032135)) (node (lf 7969822190145161560200) (lf 1679561) (lf 3547567) (lf 7969822190145161560200)) (node (lf 96218610196615) (lf 6241853525) (lf 95667175669776) (lf 96218610196615)) (node (lf 106114751783085) (lf 62129454243913) (lf 11677581358) (lf 106114751783085))) (node (node (lf 7453250302387237781643) (lf 68723839311931) (lf 136904768684216) (lf 7453250302387237781643)) (node (lf 10551681742394114621454) (lf 14564270279) (lf 3473761) (lf 10551681742394114621454)) (node (lf 12416524455) (lf 66526963769369) (lf 10201251864) (lf 12416524455)) (node (lf 92484965266054652776169490) (lf 1630362445917274154) (lf 126456051843126) (lf 92484965266054652776169490))) (node (node (lf 82209907429036952849072140) (lf 139101174472885) (lf 3162371) (lf 82209907429036952849072140)) (node (lf 35736342700049) (lf 14027432139) (lf 3408241) (lf 35736342700049)) (node (lf 129205167022219) (lf 16980353181) (lf 12885426206) (lf 129205167022219)) (node (lf 16443220149) (lf 132507057873069) (lf 12885540928) (lf 16443220149)))) (node (node (node (lf 1204363) (lf 94298575369917379513745432) (lf 132506990543024) (lf 16107044960)) (node (lf 819738705199775878) (lf 11806208974138999439392) (lf 3211559) (lf 819738705199775878)) (node (lf 1482915) (lf 131955422757008) (lf 3219847) (lf 1482915)) (node (lf 792729753094504590) (lf 57731273482311) (lf 1335382) (lf 792729753094504590))) (node (node (lf 900812294652502150) (lf 9150418326558640242840) (lf 66528306077785) (lf 900812294652502150)) (node (lf 10537361547) (lf 125358554317000) (lf 3342661) (lf 10537361547)) (node (lf 100617059360903) (lf 16443482325) (lf 9664315408) (lf 100617059360903)) (node (lf 97318524493969) (lf 132506789404841) (lf 15369355310) (lf 97318524493969))) (node (node (lf 1171471) (lf 68723570745373) (lf 68727329235005) (lf 1171471)) (node (lf 53328528793629) (lf 15638143177) (lf 3342691) (lf 53328528793629)) (node (lf 15637815465) (lf 1810587) (lf 10469228572) (lf 15637815465)) (node (lf 819754100241744018) (lf 129758144512202) (lf 138550679928886) (lf 819754100241744018))) (node (node (lf 7674638256168252833928) (lf 9298023808193998979228) (lf 3449251) (lf 7674638256168252833928)) (node (lf 88521223381137) (lf 15906513101) (lf 3506545) (lf 88521223381137)) (node (lf 1417261) (lf 1585320401323032608) (lf 786462) (lf 1417261)) (node (lf 101717107957927) (lf 139104396091565) (lf 15369502784) (lf 101717107957927)))) (node (node (node (lf 4765048839) (lf 106115288719529) (lf 203417436438578) (lf 16108003440)) (node (lf 1253401) (lf 106115288670369) (lf 3244349) (lf 1253401)) (node (lf 1482925) (lf 5704933395) (lf 3441021) (lf 1482925)) (node (lf 96218677297294) (lf 1612345298024710182) (lf 15704809578) (lf 96218677297294))) (node (node (lf 11476770955) (lf 103916399648923) (lf 1693419987324829752) (lf 11476770955)) (node (lf 1286173) (lf 56630687899719) (lf 3440975) (lf 1286173)) (node (lf 8486285992611741450374) (lf 1777753) (lf 138548129792016) (lf 8486285992611741450374)) (node (lf 132503030849681) (lf 136905372803241) (lf 138550143057966) (lf 132503030849681))) (node (node (lf 43432789794823) (lf 106115557187741) (lf 1711436585662906428) (lf 43432789794823)) (node (lf 35736342749201) (lf 58829174317131) (lf 3457383) (lf 35736342749201)) (node (lf 58827831894059) (lf 1810525) (lf 105563585773596) (lf 58827831894059)) (node (lf 7852236853) (lf 129207784521898) (lf 12483035194) (lf 7852236853))) (node (node (lf 12013723795) (lf 532511) (lf 3383707) (lf 12013723795)) (node (lf 88521156264080) (lf 1504246261309063182) (lf 3424627) (lf 88521156264080)) (node (lf 12684992683) (lf 7181492323) (lf 15704342558) (lf 12684992683)) (node (lf 828762948696850582) (lf 9298226494919463764140) (lf 136352327729216) (lf 828762948696850582)))) (node (node (node (lf 11208351879) (lf 136901614297257) (lf 68727597867093) (lf 11208351879)) (node (lf 119307817394327) (lf 106115221553312) (lf 3375425) (lf 119307817394327)) (node (lf 1368103) (lf 5973385299) (lf 83572547584016) (lf 1368103)) (node (lf 62125695688721) (lf 127558852591782) (lf 100067235512366) (lf 62125695688721))) (node (node (lf 13624270987) (lf 103366643826842) (lf 136904835801273) (lf 13624270987)) (node (lf 121508719763613) (lf 5436416071) (lf 3244381) (lf 121508719763613)) (node (lf 3825606697) (lf 66526963769429) (lf 95667712540696) (lf 3825606697)) (node (lf 132504104607913) (lf 9150634525732254580904) (lf 12214517814) (lf 132504104607913))) (node (node (lf 79174434898054) (lf 103916399599773) (lf 139104664395965) (lf 79174434898054)) (node (lf 53328528777241) (lf 128656552321162) (lf 3441003) (lf 53328528777241)) (node (lf 129205167038635) (lf 68725987057693) (lf 1335326) (lf 129205167038635)) (node (lf 16443154611) (lf 68726792478765) (lf 131953878499386) (lf 16443154611))) (node (node (lf 954862087250813074) (lf 450607) (lf 3522845) (lf 954862087250813074)) (node (lf 811043) (lf 62128917192783) (lf 3375481) (lf 811043)) (node (lf 15906250925) (lf 1876069) (lf 11677319203) (lf 15906250925)) (node (lf 100617260679318) (lf 1657386792527921200) (lf 1876046) (lf 100617260679318))))) (node (node (node (node (lf 1138823) (lf 66524816023593) (lf 132507057660081) (lf 1876054)) (node (lf 47830836371475) (lf 4362575905) (lf 3227941) (lf 47830836371475)) (node (lf 10773348927599370633250) (lf 62128917192721) (lf 3506553) (lf 10773348927599370633250)) (node (lf 97318524510375) (lf 1941733) (lf 12885426211) (lf 97318524510375))) (node (node (lf 92918464454791) (lf 136902151184553) (lf 1117027413064843444) (lf 92918464454791)) (node (lf 1269787) (lf 1745097) (lf 3178821) (lf 1269787)) (node (lf 127005338443943) (lf 16443416787) (lf 100065222246416) (lf 127005338443943)) (node (lf 97318524526737) (lf 66528037642313) (lf 11677646894) (lf 97318524526737))) (node (node (lf 9887797121270329483274) (lf 68723570860061) (lf 1121530463204868280) (lf 9887797121270329483274)) (node (lf 1318945) (lf 15638012103) (lf 3490145) (lf 1318945)) (node (lf 11342766217) (lf 136903762026649) (lf 10201333784) (lf 11342766217)) (node (lf 102816619602099) (lf 1630361895557480490) (lf 128655075131446) (lf 102816619602099))) (node (node (lf 114909770817679) (lf 106115557073053) (lf 3326211) (lf 114909770817679)) (node (lf 53328528744465) (lf 15906480331) (lf 3441009) (lf 53328528744465)) (node (lf 8633859947400709554314) (lf 53332287299617) (lf 548894) (lf 8633859947400709554314)) (node (lf 9002857885867424759956) (lf 139104127639757) (lf 12885606464) (lf 9002857885867424759956)))) (node (node (node (lf 1335435) (lf 106115288719541) (lf 132506722107568) (lf 16643981408)) (node (lf 83573018345606) (lf 106115557171377) (lf 3211569) (lf 83573018345606)) (node (lf 1417385) (lf 131955422724240) (lf 3375485) (lf 1417385)) (node (lf 96768768688294) (lf 1612345848116297798) (lf 1335392) (lf 96768768688294))) (node (node (lf 1138699) (lf 9150449853405299277976) (lf 1693419988130267224) (lf 1138699)) (node (lf 12550643867) (lf 1630279) (lf 3162443) (lf 12550643867)) (node (lf 127005875364007) (lf 1540279456911474710) (lf 9664462864) (lf 127005875364007)) (node (lf 132503030849705) (lf 136904835915977) (lf 126455514972206) (lf 132503030849705))) (node (node (lf 43432789811215) (lf 95507501207548606221221916) (lf 68726792364093) (lf 43432789811215)) (node (lf 18144022437905) (lf 14564270217) (lf 3359079) (lf 18144022437905)) (node (lf 15637881001) (lf 14832722075) (lf 95667980976156) (lf 15637881001)) (node (lf 837768498751226002) (lf 129758144512170) (lf 105565599039546) (lf 837768498751226002))) (node (node (lf 10134659219) (lf 532539) (lf 3482023) (lf 10134659219)) (node (lf 106113677893785) (lf 15906611405) (lf 3539313) (lf 106113677893785)) (node (lf 4094042157) (lf 1585320401054597152) (lf 827422) (lf 4094042157)) (node (lf 101717107957911) (lf 139104127393965) (lf 126456722931776) (lf 101717107957911)))) (node (node (node (lf 9597689991) (lf 106115288719513) (lf 2007157) (lf 16644874360)) (node (lf 84628054252200188107210772) (lf 106115490054320) (lf 3277117) (lf 84628054252200188107210772)) (node (lf 1876141) (lf 5839151123) (lf 3506557) (lf 1876141)) (node (lf 1450033) (lf 127558852821190) (lf 16107462768) (lf 1450033))) (node (node (lf 13624254603) (lf 102816351084699) (lf 136905641238745) (lf 13624254603)) (node (lf 51131384569877) (lf 56630687948871) (lf 3359063) (lf 51131384569877)) (node (lf 8486322021408760414342) (lf 66526963769431) (lf 85772107743256) (lf 8486322021408760414342)) (node (lf 106114751766673) (lf 136904835670185) (lf 102266795671606) (lf 106114751766673))) (node (node (lf 96216999387275) (lf 139101174472891) (lf 1711436585126035516) (lf 96216999387275)) (node (lf 53328528793617) (lf 12175202411205714526218) (lf 3506535) (lf 53328528793617)) (node (lf 102816082665643) (lf 68725987057749) (lf 10469769244) (lf 102816082665643)) (node (lf 12416622771) (lf 1941613) (lf 15369453626) (lf 12416622771))) (node (node (lf 12013756563) (lf 483383) (lf 3326221) (lf 12013756563)) (node (lf 105563922071696) (lf 1504246261309030414) (lf 3473779) (lf 105563922071696)) (node (lf 11611234445) (lf 106993846205060452603936802) (lf 16107044894) (lf 11611234445)) (node (lf 101167352135846) (lf 9298240007367613317292) (lf 138551351017536) (lf 101167352135846)))) (node (node (node (lf 13355835527) (lf 136901614297241) (lf 68727597867061) (lf 13355835527)) (node (lf 119307817394325) (lf 614467) (lf 3440961) (lf 119307817394325)) (node (lf 56628540203047) (lf 6241820755) (lf 85771570872336) (lf 56628540203047)) (node (lf 62125695639569) (lf 127008761233574) (lf 102266258800686) (lf 62125695639569))) (node (node (lf 11476885643) (lf 103366643761306) (lf 136905574121688) (lf 11476885643)) (node (lf 8117414157133615939732) (lf 4899528713) (lf 3375457) (lf 8117414157133615939732)) (node (lf 7046832169) (lf 53332287332377) (lf 100065759117336) (lf 7046832169)) (node (lf 7084346957107568115856) (lf 9150666052578913616040) (lf 12214599734) (lf 7084346957107568115856))) (node (node (lf 95667176464522) (lf 139100906021037) (lf 139104597409980) (lf 95667176464522)) (node (lf 35736342732817) (lf 1679437) (lf 3457387) (lf 35736342732817)) (node (lf 102816082649227) (lf 12839492372788570325020) (lf 11677319198) (lf 102816082649227)) (node (lf 12685090997) (lf 68727060930637) (lf 136351925076026) (lf 12685090997))) (node (node (lf 954862087519248530) (lf 450591) (lf 3440927) (lf 954862087519248530)) (node (lf 1368227) (lf 53331750412305) (lf 3408249) (lf 1368227)) (node (lf 15906349229) (lf 827491) (lf 11678277678) (lf 15906349229)) (node (lf 1515577) (lf 1657386792527724592) (lf 15704342606) (lf 1515577))))) (node (node (node (node (lf 1204359) (lf 66524816023577) (lf 132506990739664) (lf 16643981398)) (node (lf 100615582834835) (lf 4362543153) (lf 3260709) (lf 100615582834835)) (node (lf 1384611) (lf 132505178546321) (lf 3539321) (lf 1384611)) (node (lf 97318524510351) (lf 2007269) (lf 12886237248) (lf 97318524510351))) (node (node (lf 110510650499207) (lf 136902151184537) (lf 1135041811574325428) (lf 110510650499207)) (node (lf 102814874558611) (lf 1876169) (lf 3195205) (lf 102814874558611)) (node (lf 100616656707719) (lf 14832836821) (lf 102264245534736) (lf 100616656707719)) (node (lf 132503030849709) (lf 66528037642281) (lf 11677728814) (lf 132503030849709))) (node (node (lf 918828891648401546) (lf 68723839311901) (lf 2072701) (lf 918828891648401546)) (node (lf 18144022470681) (lf 14564335817) (lf 3514795) (lf 18144022470681)) (node (lf 15637749927) (lf 136903761928345) (lf 15369175064) (lf 15637749927)) (node (lf 100617462112403) (lf 130307900334251) (lf 131953610063926) (lf 100617462112403))) (node (node (lf 7674638247921714299016) (lf 139101174472877) (lf 3350935) (lf 7674638247921714299016)) (node (lf 53330676293657) (lf 13758980237) (lf 3457393) (lf 53330676293657)) (node (lf 8633913990596238000266) (lf 1585320401323098192) (lf 639006) (lf 8633913990596238000266)) (node (lf 1499191) (lf 139104127639725) (lf 12885688384) (lf 1499191)))) (node (node (node (lf 1335443) (lf 101717107974297) (lf 203417436569682) (lf 15436914790)) (node (lf 100065759912082) (lf 106115557171361) (lf 3162419) (lf 100065759912082)) (node (lf 1482921) (lf 1728595) (lf 3391869) (lf 1482921)) (node (lf 96768768688270) (lf 1612345848116297766) (lf 1876003) (lf 96768768688270))) (node (node (lf 5033287691) (lf 1531963) (lf 1693419988130267192) (lf 5033287691)) (node (lf 12550627475) (lf 47834058006599) (lf 3342667) (lf 12550627475)) (node (lf 127005338427527) (lf 1540279456911376406) (lf 15369109520) (lf 127005338427527)) (node (lf 106114751783057) (lf 136904835915945) (lf 131953073193006) (lf 106114751783057))) (node (node (lf 43433863553039) (lf 106115557187765) (lf 1711436585663037532) (lf 43433863553039)) (node (lf 35736342749209) (lf 15638012041) (lf 3408231) (lf 35736342749209)) (node (lf 8560118009301034123400) (lf 1663131) (lf 100066027552796) (lf 8560118009301034123400)) (node (lf 1482805) (lf 1062978719843958954) (lf 12482887738) (lf 1482805))) (node (node (lf 12013707411) (lf 532535) (lf 3514795) (lf 12013707411)) (node (lf 106113677893777) (lf 15906480269) (lf 3359091) (lf 106113677893777)) (node (lf 7315234829) (lf 12986944727638820388896) (lf 1875998) (lf 7315234829)) (node (lf 101717107859607) (lf 9298240007368016167084) (lf 128655746220096) (lf 101717107859607)))) (node (node (node (lf 11208302727) (lf 136902151184567) (lf 8389599349) (lf 16913309820)) (node (lf 84628054252200188107210760) (lf 106115490054304) (lf 3244351) (lf 84628054252200188107210760)) (node (lf 1876149) (lf 14295916691) (lf 3539325) (lf 1876149)) (node (lf 62125695688745) (lf 127558852821158) (lf 16644333688) (lf 62125695688745))) (node (node (lf 10403045515) (lf 846779546229620890) (lf 136905641238713) (lf 10403045515)) (node (lf 85837127663781805736230924) (lf 47834057990151) (lf 3424599) (lf 85837127663781805736230924)) (node (lf 1384489) (lf 53332287348761) (lf 10200793112) (lf 1384489)) (node (lf 132504104607917) (lf 9150666052579048063144) (lf 105565330604086) (lf 132504104607917))) (node (node (lf 96216999387271) (lf 103916399665309) (lf 139104664527069) (lf 96216999387271)) (node (lf 53330676293663) (lf 12175328511995280900106) (lf 3359083) (lf 53330676293663)) (node (lf 129204361732267) (lf 53332555767837) (lf 15369207836) (lf 129204361732267)) (node (lf 12685058227) (lf 68727060930667) (lf 126456320278586) (lf 12685058227))) (node (node (lf 29139004497941) (lf 483375) (lf 3457297) (lf 29139004497941)) (node (lf 319523) (lf 1712209) (lf 3506547) (lf 319523)) (node (lf 15906218155) (lf 126459139874978) (lf 16643981342) (lf 15906218155)) (node (lf 101167352135830) (lf 1974385) (lf 1876035) (lf 101167352135830)))) (node (node (node (lf 11208417415) (lf 106115288703129) (lf 139104933028053) (lf 11208417415)) (node (lf 7969822190145161576596) (lf 811075) (lf 3506497) (lf 7969822190145161576596)) (node (lf 88858040197222780681601030) (lf 7852433491) (lf 9663922192) (lf 88858040197222780681601030)) (node (lf 62126769446929) (lf 1908841) (lf 105564793733166) (lf 62126769446929))) (node (node (lf 13624369291) (lf 102816283967642) (lf 136905574121656) (lf 13624369291)) (node (lf 8117414155484147122316) (lf 5973352521) (lf 3408225) (lf 8117414155484147122316)) (node (lf 7046897705) (lf 66526963769417) (lf 102264782405656) (lf 7046897705)) (node (lf 8855234388183685070992) (lf 1630362445917470794) (lf 12214640694) (lf 8855234388183685070992))) (node (node (lf 95667176464518) (lf 139100906021021) (lf 139104597278908) (lf 95667176464518)) (node (lf 53328528777233) (lf 7315497035) (lf 3285391) (lf 53328528777233)) (node (lf 129205167055019) (lf 16980353237) (lf 12214255646) (lf 129205167055019)) (node (lf 16443187381) (lf 68727060930605) (lf 138550948364346) (lf 16443187381))) (node (node (lf 1237015) (lf 385055) (lf 3522847) (lf 1237015)) (node (lf 1400995) (lf 62127843434513) (lf 3424633) (lf 1400995)) (node (lf 1433647) (lf 893029) (lf 12214255651) (lf 1433647)) (node (lf 66524279136281) (lf 1657386792259289136) (lf 16107044942) (lf 66524279136281))))) (node (node (node (node (lf 1335431) (lf 66524279021593) (lf 132506990739632) (lf 1876064)) (node (lf 100615582834823) (lf 4362477601) (lf 3326245) (lf 100615582834823)) (node (lf 1417379) (lf 114912656949392) (lf 3187075) (lf 1417379)) (node (lf 96218744414351) (lf 1892455) (lf 1335374) (lf 96218744414351))) (node (node (lf 900812294115631238) (lf 136901614182553) (lf 2039929) (lf 900812294115631238)) (node (lf 102814874558603) (lf 1745101) (lf 3227973) (lf 102814874558603)) (node (lf 127005875314855) (lf 16443449557) (lf 105562780467216) (lf 127005875314855)) (node (lf 106114751783081) (lf 136905372803303) (lf 11677769774) (lf 106114751783081))) (node (node (lf 918828892453707914) (lf 68723570810909) (lf 68727329366077) (lf 918828892453707914)) (node (lf 35736342749213) (lf 15638077641) (lf 3539297) (lf 35736342749213)) (node (lf 12416589993) (lf 119311240331416) (lf 136349643374616) (lf 12416589993)) (node (lf 102816619585683) (lf 130307900137643) (lf 136351656640566) (lf 102816619585683))) (node (node (lf 7674638256168252850316) (lf 9298010295745849426076) (lf 3416479) (lf 7674638256168252850316)) (node (lf 53330676293649) (lf 14832771277) (lf 3482023) (lf 53330676293649)) (node (lf 8633913991695749628042) (lf 1585320401323098144) (lf 704542) (lf 8633913991695749628042)) (node (lf 3825655859) (lf 139104396091597) (lf 12885729344) (lf 3825655859)))) (node (node (node (lf 89070240874630) (lf 136901614297269) (lf 203417436569650) (lf 15705350250)) (node (lf 100065759912070) (lf 106115557105825) (lf 3211577) (lf 100065759912070)) (node (lf 1876137) (lf 5839167571) (lf 3416479) (lf 1876137)) (node (lf 96768768655502) (lf 1612345848116068390) (lf 15436374118) (lf 96768768655502))) (node (node (lf 5033517067) (lf 103916399648939) (lf 1693419988130136120) (lf 5033517067)) (node (lf 12550627467) (lf 56630151028807) (lf 3359055) (lf 12550627467)) (node (lf 127005875298439) (lf 1540278906820018198) (lf 131951059927056) (lf 127005875298439)) (node (lf 132504104607919) (lf 136905372803273) (lf 136351119769646) (lf 132504104607919))) (node (node (lf 43432789794827) (lf 106115557187757) (lf 1711436585663037500) (lf 43432789794827)) (node (lf 53328528793625) (lf 1663051) (lf 3424615) (lf 53328528793625)) (node (lf 1400875) (lf 120960373571738) (lf 102265050841116) (lf 1400875)) (node (lf 4094107701) (lf 129758144315562) (lf 12482953274) (lf 4094107701))) (node (node (lf 10403111059) (lf 532527) (lf 3547567) (lf 10403111059)) (node (lf 106113677861009) (lf 1504246261309063238) (lf 3391859) (lf 106113677861009)) (node (lf 11879686315) (lf 1859683) (lf 15435874334) (lf 11879686315)) (node (lf 100617327796375) (lf 8855504637150434525356) (lf 131954281152576) (lf 100617327796375)))) (node (node (node (lf 10134610055) (lf 101717107875993) (lf 8389566517) (lf 138554572243056)) (node (lf 88520954929301) (lf 106115489988768) (lf 3350935) (lf 88520954929301)) (node (lf 1026919682631073954) (lf 14228807826) (lf 3383707) (lf 1026919682631073954)) (node (lf 35737416622097) (lf 1044962122311188646) (lf 16912769148) (lf 35737416622097))) (node (node (lf 11476787339) (lf 103366643826858) (lf 136905641107641) (lf 11476787339)) (node (lf 121506840682651) (lf 13423403142) (lf 3473751) (lf 121506840682651)) (node (lf 2751782921) (lf 66526426882073) (lf 10939990040) (lf 2751782921)) (node (lf 106114751733905) (lf 8855486620552901755048) (lf 12214452278) (lf 106114751733905))) (node (node (lf 783705509597364358) (lf 139100906021045) (lf 139104664527037) (lf 783705509597364358)) (node (lf 35736342732825) (lf 15772246155) (lf 3391851) (lf 35736342732825)) (node (lf 102815948431499) (lf 68725987057741) (lf 286750) (lf 102815948431499)) (node (lf 12148170901) (lf 62129722712109) (lf 128655343566906) (lf 12148170901))) (node (node (lf 99516339658901) (lf 483359) (lf 3522841) (lf 99516339658901)) (node (lf 417827) (lf 62127843434573) (lf 3252619) (lf 417827)) (node (lf 12685025453) (lf 128658163130530) (lf 16912449566) (lf 12685025453)) (node (lf 101167352037526) (lf 1657386792527921232) (lf 786510) (lf 101167352037526)))) (node (node (node (lf 13355901063) (lf 136902151184565) (lf 139104933028021) (lf 13355901063)) (node (lf 7969822190145161576584) (lf 11953940565911115726914) (lf 3522881) (lf 7969822190145161576584)) (node (lf 100617059377319) (lf 5704933397) (lf 10939924496) (lf 100617059377319)) (node (lf 91880723694654925561987088) (lf 66528037642343) (lf 11677491246) (lf 91880723694654925561987088))) (node (node (lf 13624500363) (lf 1548349) (lf 136905573990584) (lf 13624500363)) (node (lf 2080563215) (lf 14027399367) (lf 3440993) (lf 2080563215)) (node (lf 11879653543) (lf 53332287234073) (lf 105563317338136) (lf 11879653543)) (node (lf 1466419) (lf 1630362445917470762) (lf 15369420854) (lf 1466419))) (node (node (lf 1187857) (lf 106115557138589) (lf 139104060407996) (lf 1187857)) (node (lf 53330676293661) (lf 6241787981) (lf 3375473) (lf 53330676293661)) (node (lf 129204361715851) (lf 16980353229) (lf 12482723870) (lf 129204361715851)) (node (lf 12685058197) (lf 139104396091627) (lf 12885450816) (lf 12685058197))) (node (node (lf 47830836387863) (lf 11732417493144888000542) (lf 3178789) (lf 47830836387863)) (node (lf 1466531) (lf 62128917192781) (lf 3449251) (lf 1466531)) (node (lf 3288719399) (lf 1876195) (lf 12215148598) (lf 3288719399)) (node (lf 66524816023605) (lf 132507057856721) (lf 16912449614) (lf 66524816023605))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132a162c2c50551 0xdc02b46198a2e 0x127e237849e8c37 0x12fa30ec4ff09f9) (w 0xdac30fc4fd09fe 0x10aa311c42f0c43 0x186427c4625873e 0x134623584d08c4f)) (q (w 0x137a170c2e10589 0x11bc23e46298a2e 0x11f60ae819088df 0x18ae043812903ed) (w 0x18b62ad815d0abd 0x18be18180e306d5 0x16d62da827b0ac1 0x34606a80d10a55))) (q (q (w 0x18c6137826b0b35 0xfe2246c5070919 0x132a0cac195074a 0x5d422d44cb8c52) (w 0x4ac1ca463382e2 0x18de10e81168c6b 0x18e6286850f0979 0x11c4285463b86d2)) (q (w 0x18fe26284c28c7b 0x157a320c1b90531 0x165c007464384e6 0x16162c2800e8c8b) (w 0x3a2c5c58b001d 0x119425445818b02 0x18da323c487053e 0x4ac0c546378442)))) (q (q (q (w 0x12d627f84b48c93 0x12ca23dc32d08f6 0x192e27c84b38a2e 0x193613582770ac1) (w 0x12c2327c57f001d 0x1946179832d096a 0x994329c1a1052d 0xd7e1af82a88cab)) (q (w 0x16ec2dc83330b8d 0x196625984ba8caf 0xda232dc50f0a19 0x45a236c46d0986) (w 0x15fc2cc824d034e 0x15fe0bb85b30b7e 0x94c30a85970c6d 0x68408b465d849e))) (q (q (w 0x11ee23d80c08cbf 0x16263018589022d 0x180e07e80ff046d 0x19861c1838508b5) (w 0x45a301c6030c6e 0x180c2cbc6150b2e 0x121a301c21d0442 0x642232c10308ca)) (q (w 0x7a40078487806a 0x54c11d823700e6 0x9b6136855c8c6f 0x8da32fc1a70cbd) (w 0x198e127829302de 0x199611c803b046d 0x162a333c2530475 0xf3a334c5a502b6))))) (q (q (q (q (w 0x6bc149466b82ba 0x19be28b84ae8cdb 0xe62338c2f30976 0x12da339c1230752) (w 0x19d6196838f09a2 0x19de07d80ff03e5 0x166a33cc1d503e5 0x157a33dc55b04ee)) (q (w 0x19f633d827d04ea 0x19dc09586790cbd 0x19de09583988cbf 0x156a33cc12b0321) (w 0x167233fc56104de 0x19fe33f827104fa 0x15cc340c39f071d 0x132c1fe46838ade))) (q (q (w 0x15bc2b9839f0d06 0x56c243823a8d07 0x15ee2bd800e890f 0x15c22c3c587001d) (w 0x75c03d468586e2 0x1a0e341857480f7 0xee2098c0fb0261 0x1a1e2048407058e)) (q (w 0x1a2608f81a7031d 0x934345c1c3046d 0xe041c2843c8d1b 0x2140e381f48d1f) (w 0x11ae23584e48d23 0xf3c1bb44e587fa 0xccc2d74693807a 0x105421746958b46)))) (q (q (q (w 0x135234bc46909fa 0x44411446998a2e 0x13fc278469b8216 0x145e28b84ec89e3) (w 0x143434ec41508a1 0x51c0dd446788ce 0x143628b84de8377 0x10c2276c63d09d9)) (q (w 0x11a4288463d89f2 0xfc2234c4fd08a2 0x76c11c43f18706 0x196c27d44fd83a6) (w 0x118628384608a23 0x13e234fc4150ae9 0x1332350c40f0a2e 0x15da277c4ef0a1e))) (q (q (w 0x5bc149469f8d3e 0x59e0b38163049e 0x11c623884d5077d 0x102a26ac65b09c1) (w 0x5bc0b244e1835e 0x4041bf83748d47 0xdc01c83d086eb 0x12be31484ae8d4b)) (q (w 0x15ca1aec35d06bd 0x139c26d435f835e 0x5c40bb818c89b7 0x1a9e0ec84228c53) (w 0xc5a26bc50f09ad 0x844149450f8646 0x1aae194845e8d53 0xb4c25185070955)))))) (q (q (q (q (q (w 0x94c22e42d3853e 0x141e20585ee8957 0xfea356c3d508a5 0x13fc26746af87aa) (w 0xc9c16582a8899f 0xf4c1e785ec8597 0x11040ee842489ff 0xdc42f646b18876)) (q (w 0x10fc0a583b68d67 0x52422046b58876 0x1ae60af81908d6f 0xa5a29bc537001d) (w 0x128a35dc29903b6 0x118614f800108c2 0x8ea082c105001d 0x191c08144a3849e))) (q (q (w 0x1af616082b68c8f 0x13a235fc30306d5 0x52c21f44c5898a 0x7140fa46c18876) (w 0x1b160dc84068d87 0x1b1e196865906d5 0x8da364c0eb0529 0x10c2365c1d903c2)) (q (w 0xe7c310c3410c42 0x19c00980288d9b 0x1314261401380d2 0xe8418083f68053) (w 0xe8611f823a80cf 0x7da261c2f907ed 0x1b22262c125042e 0x12a414f46cf84a2)))) (q (q (q (w 0x1b4613d85988953 0xe7c1c586270861 0x20407286c68c4f 0xfdc265838a8da7) (w 0x1b560fd82988997 0x4c236bc1b90525 0x1b660f981f5003a 0x1b6e33f82530cf9)) (q (w 0x7da36ec39f0715 0x12d419546df828e 0x49c1ca44b5897e 0x129c14f46e1875a) (w 0xe5401082b6894f 0x30c1b540218726 0x1b8e13d855a8727 0xd92372c145076d))) (q (q (w 0x10aa373c32d0cb2 0x19c41b546e98c3e 0x1b46368855a8ce3 0x19fa375c2510471) (w 0x1b8e3718599042a 0x1bb60fa801d03e5 0x1ea377c215087d 0x3fc0e5407b80da)) (q (w 0x108e1c284228397 0xdda212c3850849 0x3fc0e443778202 0x59607e81648393) (w 0x4ca0b1c0fd02c5 0xe14210413381f6 0xfbe1c183ee8843 0xeda1dac3810769))))) (q (q (q (q (w 0xe041dd43b78702 0xfce1c183f28777 0xee21f6c38307d9 0xe1416543b98702) (w 0x1a8e07e86a28597 0xb52353c3850d4d 0x3dc0e0429b8536 0x3d607a811c81ef)) (q (w 0x131207cc0f906e5 0x1974301411d810e 0x59e07e81668383 0x1a4a16ac28b0cbd) (w 0x41c31b43738202 0x180e19a86d2898b 0x40a000c4630001 0x1204081446388fe))) (q (q (w 0x1206241810288ff 0x9fa081c4850205 0x129414f427f892a 0x11d62738474853f) (w 0x11e223bc4a108ed 0x142423f44798942 0xa7e284829e88ff 0x129a240c4f70901)) (q (w 0x1374081448389ee 0x11ce24b84728207 0x3a000c4970001 0x42400740fb81f6) (w 0x406080800e8213 0x3a07ec0fd001d 0x41c00740ff81fe 0x12162ac800e820f)))) (q (q (q (w 0x3a24ac58f001d 0x165400744978b26 0x12962c8800e8943 0x45a007c51f001d) (w 0x2c08b4007800e 0x3600681168017 0x3e61bd829d01f1 0x1a9a08bc37f06ed)) (q (w 0xec1b9429d8646 0xdde10a859886e7 0x3fa1bdc2730b3a 0x191a253c00b000e) (w 0xec0b142bd857a 0x10bc325832a89bb 0x13de131829689cf 0x113a284c04b05e1))) (q (q (w 0x15661fd851f89aa 0x2c00680070af5 0x1646129845e8b1f 0x14e22c9c30d0655) (w 0x196c26645958426 0x139e04084e68b3b 0x163a1bbc27b06ed 0x18de2d4821f0446)) (q (w 0xdee2cd863106f5 0xcaa318c49f0511 0x6407d40818102 0x139e0fe84e68c97) (w 0x11ea234c469085d 0x16c223dc2b30096 0xf6c323465d882a 0x5dc0de465f87ba))))))) (q (q (q (q (q (q (w 0x191a349c299052a 0x93c14b43d987b2 0xf541fb46a7836a 0x1bc6209843e8da7) (w 0x1b221c5c2b30715 0x19f42cc82510426 0x163a379c27b0cfe 0x4e4216458f8b52)) (q (w 0x113237ac3a507fa 0xdbc20746f787aa 0x102416384068df3 0x1be60df86f88df7) (w 0xd6e24184b906b5 0xbcc177802d0535 0xa6e31c8366805b 0x105437b42ef88a2))) (q (q (w 0x2bc16b834e8907 0xe6c16183948973 0x12d625a83668587 0x8f411d81d50391) (w 0x1bf6053823a8def 0x56411d46ff82c2 0xf6c1fb4701849e 0xd641b442f785ee)) (q (w 0x1c16209843c8e07 0xa4a383c4af07f5 0x18e42294709842a 0x90c385c3690c73) (w 0x74c0e5470d86b2 0xdaa387c1f903ee 0x20c19747118662 0xd0c15440838626)))) (q (q (q (w 0x89414c432f868a 0xc9417382c48e27 0x1c561128440858b 0x10f2385c3590e15) (w 0x117a38bc41f041e 0x117238cc3e504b6 0x19238dc41f04ae 0x1cc0e44047808e)) (q (w 0x12b238ec2370476 0xb402780510002 0x6159808305e6 0x10fa016c1c703f1) (w 0x70c11c404f841e 0x784212405184aa 0x12b610c84408107 0x107c2c7471f875a))) (q (q (w 0xedc08684248e43 0x144c17a846c8e47 0x1c9e17a84088e4b 0x1b4a394c02906d1) (w 0xfa422d46d385f2 0x1cb612782928e57 0x122a397c149076d 0xe9c098448b88fe)) (q (w 0x107415441318762 0x20619a80808e63 0x1cce18180dd06d1 0xda439ac02907f5) (w 0x1ce607882988e6f 0x163a30fc61f06cd 0xa5239dc26504c2 0xa41b5473d842a))))) (q (q (q (q (w 0x1ba41b5473f87ee 0x1d0618083a30dd3 0xff23a1c2a707dd 0xc0c35f87458052) (w 0x1d2620f843e8e8f 0x117c22e83e70e61 0x16a41d783b10e76 0x163c20f84428e63)) (q (w 0x102c1f481b90c6e 0x6d43904405880a 0x1c8639d840908b6 0xfa420086370525) (w 0x10141d8873b0e42 0x116c19482a8880b 0xec4398873b05ce 0xb1e2d482c707fe))) (q (q (w 0x18dc2c7841f0879 0x10ea173c1b50372 0x88c39d42c5858a 0xb1e163845d0886) (w 0xa4a21dc17908b5 0x94433e47218326 0xd6431c83668e63 0x163c126867c8e77)) (q (w 0xa540a481770e97 0x9342c7474d8532 0x42d5474f8e5a 0x156c33e874f075a) (w 0xff40c982930b46 0x12cc23586d305ee 0xdac25d84c10cde 0x15e42cf85a105f2)))) (q (q (q (w 0x10e43a680c3073a 0x16942d885ad0662 0xd9c23384bc8003 0x1cc42a5835905ef) (w 0xa4c233c0c3047e 0xeec0a4814b0532 0xcc42d285b10b5e 0x1092000c0010592)) (q (w 0x1d3621e86d3864e 0xa4c07681bd0222 0x1cd435f4751852a 0x78421e47358606) (w 0x1d561ac82ee8ea7 0x8fc06187310a96 0xd6406e82ee8eaf 0x1094086875085df))) (q (q (w 0x22a3a8c43d064e 0x7cc0fa801d00de 0x3bc2ad827b0b32 0x4440ec81bd0472) (w 0x90c2cd8425021a 0xd9c25e865b08a2 0x30c3a8854b06b2 0xcc42d88293052a)) (q (w 0x1d4621e83270826 0xc9c3a887530849 0x8543684751887a 0x42d287510ea7) (w 0x106412486468003 0x114c17f8301074a 0x196c1fd83f9089a 0xd9c26084bd08d6)))))) (q (q (q (q (q (w 0x152c2c78359039a 0x14840db80ed0366 0x15e42cf85a70e6a 0x114217fc0c30326) (w 0x197c24983530496 0x10bc37a82010206 0x12fc235865b0c3a 0x1afc13b84c1097a)) (q (w 0x148429c855b0606 0x169c05880ed01d6 0xf7414085790b3e 0x80606184150e82) (w 0x103c18881e701ed 0x132424680f9081a 0x3de32f846508c6 0x10bc1238243074a))) (q (q (w 0x1874228842b0c4a 0x12f425f85170cb6 0x152c1ac83670976 0x169c20a87410402) (w 0xf5406185790b3e 0x80617f80f987ba 0xcc42d68293052a 0x14840db874a85ff)) (q (w 0x1cc420a854b05de 0x1682188c177047e 0xc442d2435385f2 0xa62188c5af0662) (w 0x169417f831108ce 0x148217fc5af0662 0x82c317858f0366 0x9ec37985990a72)))) (q (q (q (w 0x1662188c55b028e 0x166c2c782730422 0x118e0ed825104c6 0x152c1ac841508d1) (w 0x12fa231c23f08c6 0x18fc18844678d2e 0xc4620a842f0a06 0xa5c2d681fb0662)) (q (w 0x12361a9836488d3 0x13262a5835908ce 0x16b40fd833108d2 0x118e0fd846288d3) (w 0x12a4125835708a5 0x40c232865f0926 0xe8c20d841902d2 0x10c4217858f074a))) (q (q (w 0x196c30e820b0422 0x9ec25e84bf0b32 0x14842ad86bf04ee 0x167c2d380b101da) (w 0x30c0fd82810af2 0x118c23484c90207 0x42d782ff03f6 0xcc42d285b10b5a)) (q (w 0x106c20c865e8003 0xb96172804485ff 0x90c1d283a301ed 0x10ac3128249048e) (w 0x1144241844d085e 0x196c25d8517082a 0x3de25f861d097a 0x3e620a80f90899))))) (q (q (q (q (w 0x81e1d282070861 0x9ec06785950b31 0x110c20a85ae86af 0x19f4126858f0292) (w 0x104c14a829902ee 0xc041d183fc8887 0x196c22184508603 0x123414a823f097a)) (q (w 0xd64398854a8747 0x104c21f85ae8887 0x196c1fe84510852 0xda426084bd08d6) (w 0x6dc06485210606 0x934128858f0a96 0x5dc0c9855b0cfa 0x110c1d1823f0532))) (q (q (w 0xff21d1c5ad052a 0x11041ce846386a6 0x30c1b384c108d6 0x3e42d744698326) (w 0x12f432d846901f3 0x16b414980c306ce 0x16c42d280010746 0x104c21f80f888d3)) (q (w 0x12f432d84690eae 0xe8c06185ad06ce 0x3e62d885a50002 0x118e260846b08c5) (w 0x118c1a9c35306d1 0x64c0618441073a 0x197c123845088c7 0xff41fd83a50852)))) (q (q (q (w 0x130425e846b0cb6 0x152c290830306d2 0xd0429c86c901de 0x118c2d78339067a) (w 0x167c2d382930326 0x114219cc0c30af2 0x18fc1a943a58de2 0x8fc06183a50a26)) (q (w 0xbfc22943538672 0x4d425e865b08a2 0x19f4181874f06d2 0xd0429c80ef0a42) (w 0xa3c1a985af067a 0x169c07c8339047e 0x30c2d685790b3e 0x16c42d280010746))) (q (q (w 0x16bc1a0820081f3 0x5bc0de81490882 0x19f414980ab0476 0x3b407587310a72) (w 0xe8c07c83590a96 0x42d285b10b5a 0x148417f87348003 0x6cc1038301085e)) (q (w 0x163c29c846b0c3a 0x82c10984c1097e 0x9ec1ab859906ce 0x7ec2bc859f0b4e) (w 0x16bc2ad81470326 0x18da07cc2970ea6 0x156a100c37b049e 0x16bc233836706ae)))))))) (q (q (q (q (q (q (q (w 0x3e60fd80f90402 0xa5c37183110b5d 0x3e41ac84430a96 0x168a07cc1fb0b5a) (w 0x1a541128539066a 0x119c1b340f981f2 0x80606181fb0b62 0x16ba103c2130da1)) (q (w 0x407c87530402 0x16ba100c5b10b4a 0x40c180c55b06ee 0x16b410083590a96) (w 0x16c42d2800101f2 0x3e41a0830081f3 0x169400082070a72 0x3e60ad823a8003))) (q (q (w 0x1392081c66f05e5 0x171a100c4c1073e 0x10542e343018682 0x34005864e8623) (w 0x2ac11d43398b7e 0xce60038338867b 0x6321a9c055031d 0x57411d43578362)) (q (w 0xdee1ba83d086ef 0x6421d1c1d508b9 0x18f2221c18f0d46 0xb3c33544638966) (w 0xce62df833888cf 0x11a60db82210531 0x123612f821d0529 0xa52249c1b309ed)))) (q (q (q (w 0x51409944c984be 0x48e091818a8267 0x13de127824d0671 0x1ce11d8073046d) (w 0xb3c2db85090ab9 0x2ac2a645098cde 0x142425d836906b2 0x63400c818a8a13)) (q (w 0x15e60c981990b32 0x16562e282fd0a45 0xe6a2ccc2eb079d 0x3742a4459b822e) (w 0x1ac439186b48b3f 0x16fe1e983fa8b4f 0x18de08581a50d0d 0x6ea277c4ef081d))) (q (q (w 0x1c407f41bb82ee 0x191e0ad86f68c7b 0x64234bc12b03ed 0x13ca351c0fd01f6) (w 0x9340e444e589ca 0xa41b646b1847a 0x147c1fc40298d5e 0x110421f839d0826)) (q (w 0x147e347861286db 0x1332364c1b50e59 0x116404144cd89ae 0x135e0bd83f288b3) (w 0x1b8e00c801b0735 0x113a378c01f0735 0x7540e545118a22 0xf2c17183d08de7))))) (q (q (q (q (w 0x1bd617c852885c7 0x1cfa37bc2fd07f9 0x9e42ae472385f2 0x34c293473f84fa) (w 0xbc23a0c5e50ac2 0x135c11d474b85f2 0x164226bc2e30796 0x684003474f86a2)) (q (w 0x6842534751834e 0x9ec2dd4753834e 0x2c00385808eaf 0x190c2ae47598ba6) (w 0x3f407d818a8c87 0x2a3adc00b000e 0x15b4003475d8ada 0x1d7c3ae84848ebf))) (q (q (w 0x1d7e19c827b0ebb 0x9ec3af856d0019 0x2b4242475f8672 0x643b1c0350ec3) (w 0x54c11d818d0316 0x62c01a864a8ecb 0x2b40a9864b831a 0x93c3b3c1530476)) (q (w 0x88410e82130ebe 0x84c39f82068ed3 0x9dc2d942078ed2 0x343ac45b384f6) (w 0x1dae2d986428ed3 0x8e2103c213040e 0x34242476d8392 0x9ec2b687510016)))) (q (q (q (w 0x87410981a10672 0x1b42103c2070442 0x72411a421d8e7e 0x84c103821c8393) (w 0x886039864a840f 0x8ea368c00d0eb5 0x1d9c36842218442 0x9c4136475b8ada)) (q (w 0x13122dac5b504db 0x1d9e002800d02ee 0x19bc2b8846705e1 0xa242ac849907aa) (w 0x119e17e824501b6 0x119c24cc0ab0a91 0x54c3ae4467882a 0x157c2b687670476))) (q (q (w 0x15b4006875c8ecf 0x159402484668ebb 0x116c194842288cf 0x15dc3b8c45f0edf) (w 0x4a40c884670ee7 0x15cc2ba81fb098a 0x68c0d287670a3a 0x64c0b7817702f2)) (q (w 0x10b2233c75d0abe 0xa2424d861d0d3e 0x8fc12c854901b6 0x15bc1cf84450eb6) (w 0x1d740a9818b0256 0x131224dc19d0aea 0xdd41e5476784b6 0x1dde056823c8eeb)))))) (q (q (q (q (q (w 0x126c28e8053090a 0x54c0c58129031a 0x1d6a24dc5770eba 0x126c2b9868702f6) (w 0x4ac0f481290ece 0x15b40fd84670316 0x119e2af875d02a6 0x1a7c24dc6a10859)) (q (w 0x1a862ba81bf0d0a 0x1a7c288c5110859 0xf543508237047e 0x15d41cf85710aee) (w 0x193423385608ef3 0x85c10d820d0cfe 0x1612233c2070b6a 0x56c003877b801a))) (q (q (w 0x1aca3bec5e902a6 0xdd40bc840f0796 0x10b427c85170c96 0x6fc11d8387073e) (w 0x8dc2f48073094e 0xe7427246b38efa 0xdbc1cc82fd081e 0x1b8c00d85270bc2)) (q (w 0x1d9c272c1930346 0x1acc2f5864b0322 0x8ec10d85f103f6 0x1cc25381e9037e) (w 0x85c3be82370bd2 0x19342e5867f041a 0x81c23382710b6a 0x132e15984ca8ecf)))) (q (q (q (w 0x1d9c209843b0315 0x8dc03981e9094e 0x83410b877d0bd2 0x9c42e5867f0b6a) (w 0x10ee103864d08ce 0x17a4003800b0ef5 0x1dee0d2864a8ecf 0x10ec039823b0bde)) (q (w 0x19342e5877d04b6 0x119c13887670cfe 0x81c2da820d042e 0x64427284c48877) (w 0x17bc35985eb0c96 0x6fc0f484150ef6 0x17c40fd82370476 0x19342e5877d0436))) (q (q (w 0x83410b87670cfe 0x81c21d85f30b6a 0x8d2272c46704e2 0x1392359c18b03d2) (w 0x19342e5877d00e6 0x16d410682170cfe 0x13962338271040e 0x1dfe1ea839f0a21)) (q (w 0x10543bf86370bdd 0x9c42f585f10bd2 0x1e0613885f303f6 0x4ac3c087750bd9) (w 0x5dc0bd818b04e2 0x1d9c21d84e5047e 0x119c13885cb0efa 0x16d4106821b042e))))) (q (q (q (q (w 0x81e103864d0cfe 0x101c20582e907e1 0x119e30f842e8877 0x140a272c2c3056d) (w 0xacc2f1446d88da 0x76c11b45ed8bd6 0x51c0a0818a8f03 0xf943b787188f07)) (q (w 0x18641c6471984b6 0x96c38e476f86e2 0x1aae35584228f0b 0x8ea3c3c3e90c6d) (w 0x1e023c4c1530c52 0x1aac210478183a6 0xbec18185fc8843 0x1ca639483fc8d57))) (q (q (w 0x1bd635f86f506d5 0x14e23c5c1990e69 0x19c23c6c54b01b2 0xc0c366478f85f6) (w 0x4a4387479181c6 0x11c623884ba8e1f 0x1d663ac82730671 0x3419c82730ba5)) (q (w 0x87c11180068f27 0x1e5e17d836a8f2b 0x8e23b6c4fd0ed9 0x10542984799838e) (w 0xbf402686508a63 0x93414a404d8566 0x1e6e17583ee8ca3 0x1e0422e845b02ba)))) (q (q (q (w 0xa623cfc1dd0f3b 0x81c2bfc2950afe 0xa642da47a18a76 0x19443ae47a3840e) (w 0x1e8c0d381a10ca3 0x16d410e8535040e 0x1e8c13d87a08f47 0x8740be822d0b6a)) (q (w 0x193c13d84848f43 0x1d5e3ab85688f47 0x17162e2827b0ae5 0xd0406c869f08cd) (w 0x16d23d2c5750a92 0xd0417b47a7852e 0xd643d080c5047e 0x9ec2a682530b92))) (q (q (w 0x3162da87a704a2 0x16ea17bc2230531 0xbdc13d85c7018a 0x1e9c127824d0ebe) (w 0xe542b740c58b6a 0x45c21d85c50efe 0x1a7c3c1815d0ae2 0x15742ba81fd0aee)) (q (w 0x13f20fec14b0282 0x1e6c22e477f815a 0x2b411c479b88b6 0x5f4116857e8f4f) (w 0x15fe13d85b5043a 0xf542dd83410e69 0x1e843c0815d0b86 0x148c0c9821f0b8e))))))) (q (q (q (q (q (q (w 0x16d40d785c5035a 0x1e742e447a9843a 0x6bc29180cb0f52 0x9ec3d0821d035a) (w 0x9342bf81dd0222 0x16d412682970b6a 0x62c0ae843a8aff 0x6840d3875e8f3b)) (q (w 0x16d410e857f018a 0x9343cf8294818b 0xd0407187348aff 0x15c41ea85690f3f) (w 0x87c2ba857f0aee 0x69c3af824d052a 0x14740d785c50342 0x64c10e85b5035a))) (q (q (w 0x8da3d4c0c50f42 0xa540e987a90c5a 0x934062817d045a 0x8740d081a70ebe) (w 0x4b40c7462d8b6a 0x4841a947a98dc6 0x54c0ad80fd0eba 0x15402980fa8f57)) (q (w 0x1eae3d5818d0316 0x9343ae82f703f9 0xa6411f824f04a6 0x16d4062862d052e) (w 0x1eaa0fec21d0f42 0x63a17bc1a9021a 0xb2a316c017003a 0x101c21e814d05d2)))) (q (q (q (w 0x8641d8811f0882 0x62c0ba875c8597 0x18f2165c4030596 0x7dc0f987a18c5a) (w 0x6ac0d2875c8f5b 0x1ec61ae845e8f5f 0x1d960bd81790ec9 0x10f421f82c90dc9)) (q (w 0xa8c37284408f67 0x1b963d98425064e 0x4e40e782df0579 0x113c22683f702d6) (w 0xe342b741cf87f2 0xa8c1538306857b 0xc24150830a8f6b 0x8643d7875a8613))) (q (q (w 0x16d433f823f0abe 0xc2e140828904d6 0x15bc2b382b30c05 0x86433985350aba) (w 0x156c2b48565044e 0x157a301c51d032e 0x5ec3ad86738c9a 0xc1c15f86030eba)) (q (w 0xbd421a840705d2 0x156c0c982810612 0x65e0ee851d032e 0xafe2b383330c45) (w 0xc1e17a85690826 0x101c22f87af0375 0x180e10c85b48377 0xc240dd83e90eba))))) (q (q (q (q (w 0x1ed4212843503ba 0x127431f836906a2 0xa0418482f50616 0xc1c2ba81dd0ad2) (w 0x65e1838575032e 0x764365818303e5 0x16d433f855f0f5e 0x8e20ddc28104d6)) (q (w 0x7640f086cb0076 0xc260958486860f 0xc2e0ba81790315 0xcf224ec2f906d1) (w 0x94c14947b584ba 0x6940da867e8f6f 0x19ca37dc3e90df6 0x1bec3d8826504b6))) (q (q (w 0x159a339c56d07d2 0x95c22d46fb8666 0xebc1ae47b1883e 0x1ee638d856d0816) (w 0xb162b683ff0589 0x10f438b821f0b69 0xb143dc8401083e 0xb1620f871b0f62)) (q (w 0x1eda301c2230c05 0x180c21e47178446 0xb2c20546038762 0x19fc0d5811f080e) (w 0x9b614083b104da 0x9b42b081b90f6d 0x65a136c603086e 0x102c1f382a9060a)))) (q (q (q (w 0x14d42b480e5080e 0x88c11381470ac2 0x1b04220841d03f6 0xb143ae83b104da) (w 0x12b432141978ada 0x1932113c1970762 0x1d7420f843f043e 0x89e0cb855f044e)) (q (w 0x19f432682610cd9 0xec421c875d04db 0x89e11381970abe 0x9b6321820b04d9) (w 0xb162af826b0ac2 0x58a136c26d0abd 0x8dc11c803b09c2 0x872165c45b07be))) (q (q (w 0x10de0e181d30cda 0x2dc078830506b9 0x8e41658403052e 0x116c22e856d086e) (w 0x8e2165c2c504ae 0xb2c2da81c30692 0xb16162825708ba 0x9042a480ab0abd)) (q (w 0x5441df4241848a 0xb2e19b84e682a3 0xcc419984410ae9 0xd6431d84508807) (w 0x139e10a872c89c3 0x1692301c21503e5 0x81c04e463b8d2a 0x1ee6116876a8d2b)))))) (q (q (q (q (q (w 0x147a3ddc2150881 0x150a3dec6070666 0x182a3dfc333066e 0x151e3df8547066a) (w 0x181430083410a81 0x7640f945418a8e 0x180619a85668a8f 0x181613b85350ad2)) (q (w 0x159a276c4ed089d 0x16741c6460b866e 0x68413282928b3b 0x147418187288f7f) (w 0xa4c2b98193035a 0xdc0c547298cda 0x89c132866c8f83 0x7cc03881ca844f))) (q (q (w 0x47c3ae41cb83ee 0x1eec2ba47c38396 0x9c2b382cd0666 0x77c34a80a1010e) (w 0x69c0d081ad0eba 0x15a410382950532 0x1bec2ba40a18662 0x1144392840883bf)) (q (w 0x15dc133835902f6 0x19b4113823f03c2 0x99e2098549035e 0x1d743df84e10aed) (w 0xb36209823f03c2 0xd643ae841f0aed 0xb3414987290342 0x43408587c289c3)))) (q (q (q (w 0x99c2b9830309c2 0x100c2ba839d0dde 0x14742a485670666 0x28406180ef01d6) (w 0x181410383310ad2 0x9ac13b85610c86 0x1c0a050c22d0cfa 0x3ac28e85490606)) (q (w 0x159a133c0c301de 0x97c3ae81490806 0x84c14a829904c6 0x98c12f875c84d7) (w 0x18163e0818e89c3 0x1d72022c2ed0089 0x1d72321c1b9036a 0x63a34ac223043e))) (q (q (w 0x10ea381c149028a 0x54c35947c18762 0xa4c108820b0da2 0x1f1615986c68d67) (w 0x1f1e19884410a81 0x8e411d815b0c79 0x89412882948f93 0x14740738568844b)) (q (w 0xca422c40d181a2 0x31606285b281cf 0x1d02019c03305c9 0x3ac24642e581a2) (w 0x11a6077846888b3 0x129a112c0eb0449 0x44c3c3448d801a 0x16ce3c98758894f))))) (q (q (q (q (w 0x1c621b9c37f06e5 0x4442bf47198222 0x1d0634787b28aff 0x197a3acc10b0f81) (w 0xdf417f465f86fa 0x16c001805c85ff 0x234002808e80b7 0x236089863680bb)) (q (w 0x10da047c0090c8d 0x6bc173437d83aa 0xb1e163840485cf 0x1da2202c69b0e59) (w 0x1c3c3b544378ba6 0x18de34e85c68ba7 0x16560d681af0b29 0xe040bd86d10b1d))) (q (q (w 0x844323c40b0812 0x9d414c82970d76 0xa4a387c2f50f72 0x1cea3b4c20b04c2) (w 0x5d40b242438486 0x90e050824282cb 0x5960c5860502c9 0x1b443c3c20b0525)) (q (w 0x1ece2b684e10f27 0x3b428e82fb0ac9 0x1c3c06182430a92 0x15dc17a840907a6) (w 0x82c368470f84ee 0xa841f847c18422 0x9dc387856887e3 0x59408f86d08e1f)))) (q (q (q (w 0x1c3c1f483df04da 0x8b433e856d0812 0x193417a87b904ee 0x1dbe1ce876e8e1f) (w 0x1b4414981d503e9 0x1c2434347cb8f82 0x63408981750c52 0x1f360c7812b0d12)) (q (w 0x163a189c31308c1 0x101a230c2110416 0x45a3e7c3810706 0x1a141c847d182aa) (w 0x5942588119099e 0xacc34382f307c2 0x124108870f070e 0x9dc2b687c10f9a))) (q (q (w 0x1ee4326822d0cfa 0x12c603184088723 0x5c40ba8059052e 0x4ac267c18b0c0a) (w 0x1f342b283910ade 0x19f413b856d0f82 0x159c3dc864d045a 0x142e9439184ee)) (q (w 0x8b433e83910ba7 0x1f4e03180588723 0xe4400b81ed099d 0x19343dc87c10f9a) (w 0x9dc116867d0ada 0x5c4324808c8723 0x47c34344cf82f6 0x1640c746498256))))))))) (q (q (q (q (q (q (q (q (w 0x1bcc0f847d58c0a 0x1f54379c005002e 0x1024324818f00c6 0xdac2b447d58ada) (w 0x1a7c22785130c7e 0x2840b283df0aee 0xf4c11f80c30e1e 0xe4414c82930faa)) (q (w 0x9dc3dc864d0cfa 0xfc41dc47d7845a 0x15dc386856887e3 0x1ecc368854904da) (w 0x1f541e987d7023e 0xa6414980c3099e 0x193438787b90722 0x8b433e82770ada))) (q (q (w 0x1a1417083cc84db 0xe74377838d0686 0x101c2b78375059a 0x4ac031854901e2) (w 0x98c0bd81710232 0x1f0c0e5810b0f9a 0xa4c116867d0ada 0x15a41b584bb0c32)) (q (w 0x30c38780a104ee 0x1ee413682150532 0xacc2b342cd8c9a 0x15bc1c7856505c3) (w 0x7cc1ce83a70232 0xb340f081d5087a 0x15a41b584bb0c32 0xa4c13b870f0142)))) (q (q (q (w 0x9b410a82990186 0x15a2166c64d0f72 0x1ecc2bb85490486 0xec411383d302f6) (w 0x19f413b840b0812 0xa640618293045a 0x19343dc826d042a 0x1c42424227859a)) (q (w 0x7dc0f986f30487 0x149a136c18f0c0a 0x196c35642cd8f1e 0x1d021c8c4bd0687) (w 0x8b433e43cd8256 0x1b94132875c8de7 0xf34095811f03c2 0x1c2428f86f304da))) (q (q (w 0x9dc116864d042a 0x9b63dc8427044e 0xdac37a86ab0a5d 0x1c361e681f68deb) (w 0xb0e1ca82c30775 0xb0c1bf87d10f81 0x9b411381f70422 0xeee0c587b90c9a)) (q (w 0x82c3ae87d10585 0x5c31e81f30422 0x63c0c586050776 0x9b411387b904ee) (w 0xc3c14f43bb8c9a 0x3d42b384890656 0x1f404a81370576 0x158c13980a104ea))))) (q (q (q (q (w 0x25600882770ad6 0x6fc207841308b5 0xa5c061809503f2 0xefc16e83d50aee) (w 0x1a6428b838d0786 0x13e423b84b30c32 0xe7c31384310a0a 0x14d42b786850ae2)) (q (w 0x28413b85730aea 0x193413682270f72 0x5c40ba820703f6 0x62c0a783bb02aa) (w 0x9dc108820b0eba 0x90a04ac64d0f72 0x2540fb81f3002e 0x18140c787b904ee))) (q (q (w 0x4de231832c812b 0x1f12121c2b3073e 0xbe42b4427385f2 0x11fc247820884eb) (w 0x1864170838e8413 0x15d41cf811909f2 0x15bc113857304da 0x9dc3dc80950256)) (q (w 0xe7c05084310aca 0x89c2b9826d0aea 0x1ee404a812b0ade 0xa7e32686d504ee) (w 0x1efc14982610eb9 0x4e40fd82ff0aee 0x1a041fe8431055e 0x12fc30c846b0c3a)))) (q (q (q (w 0x1ba439184bb0982 0x47c08c80a106d6 0xe7c2ab85630186 0x4ac2b7826d0aea) (w 0xa7c13a87b9012a 0x9dc32682270ae6 0x25613b85650ad2 0x19f207ac48901e9)) (q (w 0xa5204ac22d012a 0x196c241413988c2 0x19340d6851c844f 0x1bcc04a82770606) (w 0x14ac17e85f6845b 0x9dc116856884db 0x7643a08682845b 0x64c0fb81f50232))) (q (q (w 0x82c34b822d07ea 0x2540d381a10eba 0x1ee4379864d04ee 0xacc33b856e853f) (w 0xe4c14a42bb8556 0xacc14f42dd8c7e 0x1d7410586970ade 0x25437981a70342)) (q (w 0xa7e32687b904ee 0x21404380a90909 0x14d427080770176 0x37407183510a92) (w 0x28436386e70186 0x1d740d6851d0f72 0x1bcc32681a70342 0x1de03e8277012a)))))) (q (q (q (q (q (w 0xb541fe82dd09d1 0xacc15d856f073a 0x64c050829f00ee 0x1d74105856d045a) (w 0x25437981a70342 0x159c32687b904ee 0x9dc2b2856904ee 0xf2c17183f280ef)) (q (w 0x2c00686a28143 0x2a60d081a70ea2 0x1c005800d0941 0x13941cd40bb8c26) (w 0xa7e08b82c2845b 0x1bcc03b835f0c99 0x1d6a03bc277012a 0x6bc105828d0422))) (q (q (w 0x7c204ac0770abe 0x1b4408f818b045e 0x254336872d049a 0x1dc2af81af0f9e) (w 0xb861e9873a85bb 0x18c29a84090682 0x143ab805901de 0x15dc11f82dd0186)) (q (w 0x18140c782510a92 0x1edc3ce83b10aea 0x19b4126872d0da2 0x6bc3e780770abe) (w 0x106420d83d885c7 0x114422982af05a2 0x19bc32d82f305e2 0xbec1b484bb097a)))) (q (q (q (w 0x14742b2875706b2 0x15d42b782e30f56 0x1241d883a90ae2 0x62c0c7879d02ba) (w 0x30c2b585570ac6 0x1edc2bb823f05ba 0x1b4409a82510a92 0x157c336824d0e5a)) (q (w 0xabe0d787cf00ee 0xf4c17a870b0ead 0xabc0a284070816 0x94436885770a92) (w 0x1cb43db823f049a 0x157c0d787cf0cda 0xabe16e80c300ee 0x1d6a168c15d0441))) (q (q (w 0x54c21d814b0efe 0x1dc2af82d100e6 0x56c11042e3835e 0x157c0d782e3090a) (w 0x722171c28d00ee 0x1408881530ef6 0xd9c1ac849885ff 0x10c427e85030c7e)) (q (w 0xe740a583410eb6 0xbfc34a843b0aea 0x7ec061857705c6 0xa3416882070a6a) (w 0x1d5c0d780770abe 0xd7e30f843085c7 0xb1422e839d06a2 0x14d41a081fb03ba))))) (q (q (q (q (w 0x104c3114393840e 0x102c05b82f508ba 0x8a43d5814b01e2 0x157c0fd80c30726) (w 0x1d5c2ba834100ee 0x11721d4c2070a6a 0xeee311841306c2 0x52c078840b05ea)) (q (w 0xea427e82290f56 0xbfc34a85750682 0x14d40fd80c3000a 0x1d5c0d7828d040e) (w 0xf0e03b855f05c6 0x50420587d3031d 0x13f40ad82290296 0x3c21ecc2070476))) (q (q (w 0x63c1d48063014a 0x157c0a581410816 0x1d6a1d4c20700ee 0x15d41ec83a90726) (w 0xa3406181af0d2a 0x1dc2af82e30eae 0xb8e17186730786 0x1f02157c2dd055e)) (q (w 0x1f3c0fe82990d4e 0x25417142dd835e 0x25603b855f05ba 0x101c1b483d30c71) (w 0x15940a2835905f6 0x1eac302851d0eae 0x15dc11f80c30f46 0x1cb4126875d0f6e)))) (q (q (q (w 0x25433682510a92 0x157c16e82af0c5a 0x1d52171c1af00ee 0x15d419983938d3e) (w 0x5743ab85670eb2 0xb8c0378071047a 0x8fc16e82af0186 0x9343ae87b70aee)) (q (w 0x9442a481af0e5a 0x1dc2af80950cda 0x15041c9856885c7 0x1e7424283b1010a) (w 0x18b4171811f0c0a 0x9442bb875d0a92 0x1cb43db823f049a 0x30c15780950cda))) (q (q (w 0x6bc03b855f05ba 0x3408f87ac812b 0x1acc146824f049a 0xabe00481af0f9e) (w 0x98c0f9811f086d 0xb7603b828d04be 0xbd41a8846d0861 0x101c20480bd073a)) (q (w 0x7b40c5816502e6 0x19b42ed81fb0f82 0x6bc3e782dd0e12 0x30c035807100de) (w 0x21429e85cf066a 0x5540c542dd80ee 0x6bc3e787c103da 0x10dc02c868885c7))))))) (q (q (q (q (q (q (w 0xb8c336825f04c6 0x6bc31680ed05ba 0x1dc03782af0012 0xf7c39d85dc85bb) (w 0x17521c9c07707a6 0x63c2e6812b0f8a 0x30c03b82f500c6 0x1cec13085dc8753)) (q (w 0x7b4336823f0c8e 0xf4c0be8077023e 0x19b21e1c1af0812 0x5941718393047e) (w 0x3c41d484090786 0x174419a82dd0a9e 0x14f42e780c3035e 0x21403e806f055e))) (q (q (w 0x1054374416580ee 0x1d641ce85c70cae 0x172411e815d0876 0x19b439687b709ee) (w 0x6bc17a805d040e 0x1dac061807100de 0x25413d81650b76 0xec432b873a80bb)) (q (w 0x1edc11f84f70b92 0x16ec0d782070cda 0xec4180873a855f 0x1edc11f84f70b92) (w 0x8e216ec1af0cda 0xabc29d82dd051a 0x174205840907a6 0x25413d854d0b76)))) (q (q (q (w 0x30c038806f035e 0x1dac37581650ed6 0x176038806f02ca 0x3143e08215099d) (w 0x6bc3e78299052e 0x18140a98580818b 0x1dc3e081ed0316 0x5960d7862d0f9e)) (q (w 0x173c25d82b30205 0x30c2e8835906d2 0x17342ea80770a9e 0x17740c582f50256) (w 0x5c413186470092 0x42c12787cd0f7e 0x6bc0be80770222 0x31402e81650cda))) (q (q (w 0x18b40454103812a 0xccc17042af835e 0x173c21f85db0c92 0x17742e882af0132) (w 0x78412f82610a9e 0x1604302811f086e 0x18b406187cf00ee 0x594336823f035e)) (q (w 0x40c04a80c500ba 0x47c3028104855f 0x40c157824d0da2 0x18b43e781650cda) (w 0x254062805d035e 0x192c358866c8207 0x193c044815b040e 0x18b402e81030ed6))))) (q (q (q (q (w 0x254062827b035e 0x101c1d8863680bb 0x15341ac845307a6 0x13dc3db85c901d6) (w 0x16ec103866d047e 0x25413d80c50ed6 0xbec2db4089835e 0x224289863f06d2)) (q (w 0x1724075854d06b2 0x148c2dd82070f6e 0x314061876b01de 0x2260d7809504f6) (w 0x224062825101e1 0xeea081c0950ed6 0xbd42dd80f10682 0x52c2e3840b0f3a))) (q (q (w 0x40c33681fb0f2a 0x42c090818f00aa 0x31406181af0f9e 0x9ec044853b0ed6) (w 0x2dc0784103812a 0x7743ce845d09fa 0x59617d86208243 0x148c090839d0eae)) (q (w 0x314061818f00aa 0x8a42e381fb0a76 0x6bc3e782ff0f2a 0x40c27b866d0112) (w 0x48604a827b0ed6 0x10ec182835d08b9 0x11a157c7cf0816 0xabc1dc83ff0542)))) (q (q (q (w 0x11e3e7868701e2 0x1e3c1b5838908e1 0x12c0b2834105f6 0x16ec02380ed0a46) (w 0xf4c0a7815d0b86 0x542e08687031a 0x30c090812d0032 0x7ec001853b018a)) (q (w 0x1e5411481dd0b8e 0x2240d787cf05fe 0x1dac08184f70cda 0x9ec2db809504f6) (w 0x88c1ec4047812a 0x6bc12880a50cda 0x56c3d18095018a 0x32081c0470ed6))) (q (q (w 0x1c0a090c14b0efe 0xb7427b83d30962 0x16ec07881210cda 0x31406181af0f9e) (w 0x1e8c044853b0ed6 0x25413d854d008e 0x2b418a834e8243 0xabc18284550552)) (q (w 0x102c17487cf01e2 0xb643b5843b080e 0x102c21d82e904a6 0x3140d78121080e) (w 0x56c3d181530112 0x59604a80470ed6 0x19b4006821f07b1 0x59412880a50206)))))) (q (q (q (q (q (w 0x1f3c0ad81530f46 0x2543b580c5035e 0xdf411a4103808e 0x1dac00480350392) (w 0x59403987a282cb 0x634023876b04a2 0x51421d41c9835e 0x59433384f7049e)) (q (w 0x1dac04a827b006a 0x6bc081818d0316 0x4cc1d3840482cb 0x164031840b0242) (w 0x62c0c681c902ca 0x25406281af0206 0x22602380890ed6 0x102c039814509ed))) (q (q (w 0x9ec02980630f46 0x62c0238095018a 0x1dac044815d031a 0xd40474103835e) (w 0x2240ae81af031a 0x63408180590ed6 0x1dac023808902ba 0x9343684047835e)) (q (w 0x7a411b4089849e 0x62c08f80890cda 0x23e02381af0f9e 0x8bc044811f03e1) (w 0x23c0a987c10cda 0x11c02e81af0f9e 0x6bc3e787ca811f 0x40e023811f00ba)))) (q (q (q (w 0xe3c2e782b30b99 0xd641b484bb0c32 0x4ac2ea81190ba2 0x153c1ce82f500ee) (w 0x98c32385dd080e 0x40c08887bf02f6 0x6bc0be80770cda 0x23c04a80c50186)) (q (w 0x1772081c047023e 0x1dbc2054121882a 0x188c21782f509f2 0x175c2e883410242) (w 0x129c04685db07c2 0x81c3e082150a7a 0x4ac2ea810303f6 0x6bc3e780770232))) (q (q (w 0x11c04a80c50186 0x11c0fb8103811e 0x174c02c412180ba 0x1f040ba840900c6) (w 0x25406287cf0242 0x62c047804700ba 0x6bc0818605031e 0x23e0da84e680bb)) (q (w 0x1eec21e83270105 0x6e438b83b10e12 0x854347837d091a 0x17433e821d011e) (w 0x2563a687ba8107 0x1c2412682150f6e 0x190c13e858e818b 0x3140dc808f0207))))) (q (q (q (q (w 0x7d40f9801d0262 0x19f410e82150106 0x1bc11c40c580ba 0xa5404c808b0243) (w 0x4c43dd80c5049a 0x20c0fa81f3003a 0x17410e867d042a 0x31613e84848107)) (q (w 0x44434684dd0471 0x3142bd4131849a 0x7cc00e808a818b 0x87410581f50242) (w 0x17433e837d049a 0x25c18381e28267 0x48400e80c50266 0xa541be81f503e6))) (q (q (w 0x874105867d049a 0x6e4354413380ba 0x6d40dc810282cb 0x1d52081c13300ba) (w 0x15242b4869f0df6 0x8a62bb81c98aea 0x1d72157c3410ea9 0x84416ec46104fa)) (q (w 0x87433e82990d4e 0xb86081813300ba 0x4cc02e82dd0439 0xb8e1ac856885bb) (w 0xba62bb827d0b61 0x72217fc3330ad1 0x8fc061808304fa 0xba417082930e62)))) (q (q (q (w 0x17433e81030f6e 0x169431d87548393 0x7242d7854b082a 0x1cc411f80c30106) (w 0x1edc17482e10526 0x72602e81030cfa 0xd6428e80ed0a91 0x1a7c311846705f6)) (q (w 0x15d41a081fb05d2 0x30c0e482070a6a 0xc0602e808305c2 0xc161f484210e55) (w 0x4cc18283010ac9 0x84416e82e1051a 0x724041805d043a 0x188a099c27d0ad2))) (q (q (w 0x40c17484150e4e 0xd0417081fb0186 0x14e404185af0b4a 0x724103805d0266) (w 0xd4420984668207 0x40c22f872b0603 0x7ec06185a50682 0x84416e82e1051a)) (q (w 0x14e404185af043a 0x724103805d0266 0xd041ac84668207 0x152c20a85a5062b) (w 0xfa425182e90156 0x16bc29c810302ea 0x81c10882dd0266 0xb8406181c903f6)))))))) (q (q (q (q (q (q (q (w 0x17433e821d0106 0x20e057823c80bb 0xf541b8859d089d 0x184c20a86148207) (w 0x128420a86448267 0x4cc003800b001a 0x2c00681008393 0x1232080c37f000e)) (q (w 0x68439642dd8386 0xc8e191842485d3 0x222193c4150c2d 0xdf6149818b023e) (w 0xdf21c4c1830525 0x43c0d38293045e 0x103c28683f886fb 0x92a1c9c371073e))) (q (q (w 0x1532125c4810922 0x1cd21d4c54904f6 0x30c29a851d0c02 0x3ac076805d0b8a) (w 0x1dac0fe85b50eae 0xeee19a85b88773 0x9ec291853b0e6a 0x3b407587570772)) (q (w 0x5ac1ee82490752 0x17143b581fd0186 0x18ba0b5c5b500ba 0x74412543c38776) (w 0xf54357844d0336 0x16fc335419b80ee 0x8ec3d185090af2 0x170a0e8c6ff00e6)))) (q (q (q (w 0x53c0ae82cf0782 0x112c055823b069e 0x742125c23f06a2 0x92c0cd85c302ba) (w 0xcd403f832b061a 0x1a64235865b0b72 0x12ec26084bd0966 0x148c29d83030786)) (q (w 0x8742ae857d0b7a 0x1742e280c30502 0x3ac076816b047e 0x7f42da83a90eae) (w 0x57419e41d18ed6 0x11ac32d819b0ae2 0x8741b484c1097a 0x5ac11f80c30502))) (q (q (w 0x1474181856b0aae 0x1d5c07681d104f6 0x17143b581fd0752 0xb620cdc5b500ba) (w 0x75c0368079054e 0x15d2019c033017a 0xa4c2b382cb0d2a 0x64c019834f061a)) (q (w 0x56c0ae81530772 0x112c055823b0472 0x14d40cd83510892 0x3b407581d104f6) (w 0x7f410e85b50752 0x1d5a019c23f0ed6 0x1e6019806d86b2 0x66e188827b0d3d))))) (q (q (q (q (w 0x15920e8c5950b6d 0x8740e8827b04ea 0x7462da805d0b8a 0xa4a0cdc4450335) (w 0x92e11181d7834e 0xb2e2db827b0ac9 0xe2a16cc3290b4d 0xc462b3856f0d0a)) (q (w 0x1dac3af81530e39 0x9ec2e0438b843a 0x19ac2e143c38ade 0xfea1ecc3d307aa) (w 0xb3c1ec83e18e42 0x148c103804b0e96 0x2c411f821d01e2 0x12ec33782f90066))) (q (q (w 0x30c24e84c108d6 0x171403c876b03fa 0x9ec3ab85b500ba 0x4ec245819e87b3) (w 0x67e17c84c307f6 0x67c1ea82d10b85 0x16f41ec805f035a 0x1cfc10e827b0afa)) (q (w 0x91c0b5823f0502 0x1274260846b0066 0x1e43b581fd0186 0x1d5c2da805d0b8a) (w 0xf54168857087b3 0x87428e819f035a 0x5ac11f82810e7e 0x13042358033048e)))) (q (q (q (w 0x1dac0fe80c3093a 0x16d402e85c500f2 0xf642b585570eae 0x8dc37c83ca82d7) (w 0xf54223857102ba 0x145c11f821d07a6 0x7f4061849d0976 0x1742e280790ed6)) (q (w 0xf841ec87570b6a 0x5ac02f80f1040e 0xbe424e84c108d6 0x17143b581fd0186) (w 0x2c411f85b500ba 0xce3ab80790066 0x170a03cc3030e6d 0xb2a0b5c57104f6))) (q (q (w 0x48c1ba40338066 0x934147819f8ebe 0xf2c2da81fd049e 0xb4610e876b02ba) (w 0x19ac168834d0475 0xf4c1ea816b02ba 0x1742e2876b043a 0x1c441b642d18b6a)) (q (w 0xcc0fe80c30eae 0xfec274863f0ed6 0x16d402e85c505a2 0xa440e885590336) (w 0x1742e281fd0326 0x1dac16880330b6a 0x284126819e8337 0x1dac10e8221049e)))))) (q (q (q (q (q (w 0x66c22285b500ba 0xcc41b685c68337 0x148c29d87350682 0x3ac1dc875704f6) (w 0xcc02e85c50186 0xa440d6819305a2 0x16d43b581fd043a 0xa46128833c833f)) (q (w 0x127219ec5b50ed6 0xea43ab83590722 0x66c0b582cb067a 0x17143b581fd0186) (w 0x66e01985b500ba 0x18fc165c49d0595 0x7f406186ad0a26 0xcc2da805d0b8a))) (q (q (w 0x1dac0cd815d02d6 0xeec1b5433d843a 0x1d7a1b6c5130c7e 0x171c360843f03a6) (w 0x164a1c8c3310682 0xb3c2dc834f00fe 0x12ec25986990782 0x113c209839106d6)) (q (w 0x14ec11c830306da 0x3b407580ab0a46 0xd441ac83a904a2 0x17140fe80c3067a) (w 0xb4401985b500ba 0x5740b58153029e 0x157410e876b0336 0x99c3ab433d8eae)))) (q (q (q (w 0x1742e2876b03fa 0xdb619e827b0b6a 0x7f406182cb0ead 0x16d402e85c50ed6) (w 0x15d434a82928597 0x14743ab86bf0682 0x30c12880ed033e 0x16d402e85c503fa)) (q (w 0x1dac10e819b02a6 0xb2a0cfc33d04f6 0x1b60cf83a900da 0xd3c18680810acd) (w 0x1d5c1ac83a90156 0xf0435682cf06a2 0x12f425986990cb6 0x1742e2806d0976))) (q (q (w 0x53c16880330b6a 0x1dac0cd815d02d6 0x1b619e827b043a 0xea425e83590685) (w 0x14d4075836d0eae 0x5ac19e827b00da 0x1714019819b02ba 0x16d410e81fd00ba)) (q (w 0x120413f40338ed6 0xfdc1fd813b0332 0x4c2036c0770606 0x6dc0d9875d05ba) (w 0x3bc14a4081835a 0x9242b0806d0a3a 0x1ab411f8245048e 0x130425e846b0cb6))))) (q (q (q (q (w 0x15ac2ab803303ca 0x202036c3d5040e 0x1c4c0ef40818ada 0x6dc0d986508277) (w 0x30c06f85610276 0x1dc2af836906ca 0x6dc3ae413b840e 0xa5414c824f049a)) (q (w 0x1d720cdc56102d7 0x47c0cfc7ab0346 0x77e0fa81f70386 0x147409d82f90ac9) (w 0x1dd2036c06d0e66 0x4ee33f87650256 0xb74050812706e9 0xf41b983c88493))) (q (q (w 0x4ec396870102f2 0xcc2b684450492 0x4ee03b855f02c2 0x14d41fa8571040e) (w 0x99c0c982008493 0x1b9404f872d0aea 0x5433f82dd0ade 0x1214094811d025e)) (q (w 0x15b422281ef0492 0x81c348833107ea 0x157c01981c30a6a 0xca425c401580ee) (w 0x157c21f84250a1e 0xccc2ba820180ee 0x7dc04384850ace 0xcc422281c3002a)))) (q (q (q (w 0x157c10380330d22 0x15c42b282f900ee 0x562b4853500da 0x21c24281610105) (w 0xcc348801503ea 0x14d40368571040e 0x5603b855f0ad2 0x30c06f819b0a39)) (q (w 0x1dc2af875505de 0x3740b5851c8337 0x37606f85610186 0x21c0de812503e1) (w 0xa5414980c501de 0x5740ac803b015a 0x91411b82390ac2 0x157c1038033047e))) (q (q (w 0xc7418941f180ee 0x12d42b585570ac6 0x121415682b50056 0x1f40438565065a) (w 0x1cec1ed869103ea 0x12ec25981f10336 0x15c41fa80dd06ce 0x159c03b855f00da)) (q (w 0x7c60198535040e 0x21c0fb812f0dc9 0x8042cc832e8493 0x12d418682d70972) (w 0x4ec0fb807d0ace 0x15d4124848502c2 0x71c06e836701ee 0x15c400a81f10386))))))) (w 0xcc22283f500da 0x158c2b680770abe 0x81c2b4856b0aae 0x158a6a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1135039060446134318),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,515043509127709532471063355532),(10,4612194975764829151256),(16,127558852821192),(20,2535581007247682056356713288040480),(22,842273746773524627),(25,1491069),(34,1067447679351627914),(35,132504104648879),(38,279805581965369832402776670225),(39,1121530462130856117),(40,842273747780214938),(45,11678122127),(46,1974465),(51,13577312604388663763017),(57,103366643761299),(59,59),(60,34156139337732940059901969),(61,116560246309013),(64,70729281732942006118916126),(65,102816283967627),(68,68915893012529460567990440),(70,9150670557827942441133),(71,9187564022332975931565),(74,76171514159211574134759604),(80,9298240006267967209642),(84,8412584591307564245134),(93,1116991675178483832),(98,95667310641286),(104,9664208929),(110,6899910999227337261085),(115,16443482301),(122,14462490573459618586630),(123,58654720914825514701912814031623962653),(124,846779546028163211),(125,91819019944070),(126,94018043199622),(127,98416089710726),(128,124806650757288),(129,309520072839559995970852192294),(130,92918531571846),(131,95117554827398),(132,99515601338502),(139,1917155),(142,100616656593031),(144,846779546229465235),(145,1040428282691272873),(152,70729281732942006387622062),(153,138555109974133),(155,36573843362474464784089110),(156,58337607596431973335433262),(168,13355929156955920621615),(177,1053937981860438154),(178,1085473625686335657),(179,8633945522390900760714),(181,7121285486748013568030),(202,13577348635934796931113),(203,9335174030107950284830),(205,455599717668964420971596595229),(207,56523923683072752921747486),(221,9039990064794825138206),(224,7121285487298574753916),(228,9298276004824792498293),(229,837770698043064486),(231,34714767393885933500583382057903757640672481845282),(232,12215263313),(235,869298094524981417),(239,463045192032731039139965837342),(254,12550848672),(259,1515673),(260,2028399433919380983149711151349784),(270,1491118),(272,846779546095444138),(274,1121502422637977753),(275,15385147573955225018460),(276,9298275991623135658014),(278,127008760971398),(288,698126666081738782),(289,299615645461891783585207615510),(293,1121502422705234089),(309,477900169424069408243508256798),(310,79172421288017),(313,279805582297415733729370046486),(314,62127843434526),(328,106115422830749),(333,1715924790516842528),(334,136355885244595),(335,9150666053128870494374),(343,309521584107469918509283385369),(349,70124449834157238676676638),(350,13208904641871515795486),(351,36574286124860781229244446),(353,9150666051479267508390),(354,626471413245774489637514051614),(355,5132066197616804054682140230926382),(358,3894579199952133019351631326871566),(361,247613398177322352499382304778),(362,69823878667341090608521391),(364,5111783788315346990716298077077704),(366,8412557571359201657000),(368,16174817440),(369,68725718106141),(370,12886081569),(371,76473745654669069155442734),(372,869297544769167533),(379,6899870506420693770270),(383,66526426882078),(384,74054860457265503704383520),(386,9335169526508390088877),(387,134702725243019),(388,8523242541600378052747),(389,130303873360038),(392,13208922725539660816414),(394,309521584107469916310260129817),(401,138554908500148),(403,1135039055613829232),(412,819754099772031030),(425,792729752825897095),(427,1085463728873414798),(429,307039356319737415769300418588),(430,139103523545288),(431,36573843403009611417452576),(441,129757607059595),(442,1884387),(443,1058449279075868826),(445,129208052957354),(446,58337570707452373815910569),(452,7121289990348647784615),(453,103366308298920),(457,299616552525281459020553928752),(464,102815746965565),(465,1139544860908757171),(466,114857140314817161924935740),(474,1117024664621465768),(475,1080992019110232232),(481,15436529766),(486,75264635363083714307678375),(502,1135039063399415980),(503,1080994218401956012),(504,623996741945458426917663637672),(505,1135039063399170220),(513,8560117965864955469854),(529,136355885252788),(530,138554908508340),(539,837768498281513018),(541,9298244509318241452204),(545,8633913992245169733770),(556,106115020071065),(560,7121276478999942758446),(562,15089887040847405711394),(563,36574286124867380446691360),(564,106114214731921),(565,3481969),(567,3547423),(569,3350797),(570,3481873),(571,3547417),(572,3547421),(573,2089306092920087586909012038434833),(574,1058448728514674830),(575,14499591230488700059682),(577,14020088512500718198876),(578,80273610948638),(579,846779546028261515),(582,1026919683100868776),(585,869289846577012881),(586,1035908187906162790),(587,1080944184179867760),(588,102814739316764),(589,4464634540575668240434),(590,12987016787981905813536),(591,3547457),(592,1116972981198831736),(593,869297544030929050),(594,1053922586415644778),(596,15052993570294320398402),(597,1139544860908855483),(598,1121523865061089449),(599,3023183),(601,3383639),(602,29319845722928921511723030),(610,56826413437437686706446470),(612,869295895300276381),(613,279807093713012229090033926223),(614,2974055),(616,3481959),(618,3121521),(619,76171182131347188388020378),(621,3481963),(627,9187347846252058771629),(630,1670904189016703036),(631,197370122616882),(632,3449203),(638,102816753819802),(639,7453349390372918083648),(643,8560226104488653357120),(646,3039601),(648,37783396497499936803749944),(651,3383667),(655,15369437304),(664,1134986279055695888),(667,684627416971264024),(672,16644243545),(675,1103483076057931942),(684,37783212016548399215509552),(703,76473413397078220452782240),(704,837749804301860922),(706,864771402066083904),(707,80273610948686),(708,98967590600790),(709,80273610948704),(711,810743601982406702),(712,1139540462862344379),(715,1135006073687965820),(717,128658364219558),(719,702614870398582801),(729,837769598330044584),(730,1573046),(738,16107618416),(758,1035933472713662528),(768,53332286881817),(769,1121502422369714342),(770,96768768655499),(773,66526426415129),(780,3383655),(781,783720353071489158),(782,3449209),(786,13872496542763753201752),(787,36574175471427834488602680),(788,103915594293390),(789,828762948495417479),(790,96768768532615),(792,15975173134797358104608),(793,139104596893867),(794,1044962122311065775),(797,136351119515694),(798,98416425255046),(799,3514721),(800,1085473625417785504),(804,614091105974070521880817033383),(805,792729753094414482),(809,869298093920985248),(810,1139516820342284448),(811,136351656386614),(812,2892119),(813,3416445),(814,1135002771730112558),(815,2535581007851665260734022372622370),(816,16980418748),(817,869297544769192109),(818,103366643826827),(819,1139516821147566234),(820,6899852479376994861102),(821,1062978718233223343),(822,1085473625686343855),(823,3383631),(824,29319698112943135964528654),(826,31435871735624143372337174),(827,1044962120432017583),(828,1040432130981970062),(829,12483674158),(830,1523886),(831,1573038),(832,13208413754460270542886),(834,128649773473822),(835,74962293209726508034556072),(836,869295345141883022),(837,846779546565255338),(838,869297544702107818),(839,16711983288),(840,842274297670213779),(841,72542670448848202592682128),(843,1040432681274695830),(844,3383659),(845,1116994424628682904),(846,1711436585998450748),(847,138555109056542),(848,623996741834530193568877183006),(850,129207784038539),(853,131947905556497),(854,14020088508102268911676),(855,13577366650333239574576),(858,75264635363109006095352008),(859,1121515066820534441),(860,1058442130840731787),(861,106115020226720),(862,14564253830),(863,12987016787981636993041),(865,828762948898046099),(866,1085497268139204777),(867,29319698144468883111936022),(868,1085473625619234989),(869,134702725243050),(870,299615645461932312132019552281),(871,869297544769020057),(872,8412526042313250930856),(873,138554908549300),(875,1085473625686343849),(876,8486331036855090659496),(877,16980091054),(878,13208413754460270772294),(879,824256049930616982),(880,1121523315976364201),(881,127008760782983),(882,623997044287575777866839130279),(884,36574286156395326617550880),(886,101167352135815),(887,1121530462130938039),(888,1040455769877831815),(890,12987588770973440737312),(891,13577312602188029493265),(894,846779545692643467),(896,1058452027854921882),(897,128104850071694),(898,136904768422005),(899,1508768004824498224),(900,1121502422705299632),(902,75264635363083714307678358),(906,1121523865061171353),(907,9335174003719671251113),(908,1139547060938694829),(909,1139547609687875765),(910,846779546498138282),(911,1121523315305275561),(913,34156139369260888915304480),(914,1715986363503575072),(916,3914970574576588225931615683215390),(917,1139544862318100653),(918,869297544769175725),(919,1080992019110232241),(921,12987016787981905403921),(922,34156139337730741036646417),(923,34156139337732942207516704),(924,7121271971550816567440),(925,37782916796574629366071325),(926,1121502422705299616),(928,9187577558973266985127),(929,1080994218402029740),(930,1589832797848731696),(931,34155991763778151360233489),(932,1139547609419415733),(935,1139540461050355805),(937,68915892971992665942253714),(939,1491040),(941,56826413414915840278855710),(942,98967590600734),(943,100067639132328),(944,842258351731556382),(945,842258352067100702),(946,1067455927769473054),(947,864790096045736000),(948,1139516820879220912),(949,1523894),(950,6936818046562150334610),(952,1139547061005811892),(953,9150648013438170660894),(955,102816283967635),(956,5111781309108766790864497354932254),(957,8892118868581959295122),(958,58035339234529919429312576),(960,102816753819818),(961,101716571013289),(962,9334894774494990540970),(963,869298094457921712),(964,842269349196808334),(965,34156139337730740969537553),(966,6420169582762187407393),(967,29319698108434585984573454),(968,36574175471427282584936465),(969,564558995521729838427049132200),(971,12986944725439192760337),(972,846779546565034131),(973,9335151511563211866284),(975,36574175493945280184918033),(976,806241102067851402),(978,623996738956468816300518653977),(979,103366643826835),(980,1040455770549117063),(981,56523923687580200839815198),(982,6789226074625692450954),(983,1085466478122491934),(984,1139547610761617589),(986,139100771664029),(987,1139516821147680944),(989,1121523865061171383),(990,125906430140503),(991,1139516820946280621),(994,255044967790932805512935505942),(995,127555698098265),(996,6936818041062713122950),(999,16175112368),(1000,124806315221163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1779136,get4 s1779136 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1779136 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe41ce866b0621 0x634203812b0aca 0x56c0e187af0316 0x1dc2af805d0cfe) (w 0xf4c30c80830066 0x37c1b3873b0976 0x19fc0ad8561048a 0x1b603b855f00ba)) (q (w 0xe3c09dc2b30ac9 0x104c228850b0c32 0x15bc2ba839d087e 0x46409583330806) (w 0x19fc10381f30ace 0x7c6019833100ba 0x27401382a300f5 0x7bc08f80f3013e))) (q (q (w 0x70c3d7818b0f56 0x56c036833103e2 0x157c01980030012 0x15a4058820700ee) (w 0x17433f8561048a 0x1a443158484804f 0x17433f802700db 0x157c01980150ae6)) (q (w 0x5629a820700ee 0x12f42ba865b0749 0x15942b3849d0666 0x15d203dc331040e) (w 0x1ec2b9409d8dca 0xb7412c823a80f7 0x1ebc0c5811f013f 0x15b403d81f10386)))) (q (q (q (w 0x1dc2af815b014e 0x56c05383a10066 0x1aba03dc0770abe 0x135a058c6ad09aa) (w 0x15cc058857106ea 0xa0c029867906ae 0x9ac2b082e5050e 0x56c03d80c306c6)) (q (w 0x14d42b48033088a 0x152403b855f014e 0x3ac135407b802a 0x15a4019807b0cfe) (w 0x1ee00a85490a6a 0x81c03b86cf0abd 0xe433c83748163 0xf4c2b8866b09ae))) (q (q (w 0xc0c0ce87350052 0xcc222851d05ca 0x19fc0ad85610ad2 0xa62b980770abe) (w 0xbdc04fc09f0479 0x56c05380090ada 0x9540e1823483e3 0x91608f809e8403)) (q (w 0x15b401487af0316 0x29c33f815b0402 0x7c401980770abe 0xcc03d80b10cfe) (w 0x152429a80770abe 0x1b40194029802a 0x14d410380770abe 0x1b3c33f40298052))))) (q (q (q (q (w 0x81c00a85490052 0x5603b855f0a6a 0x1dc2af82910cfd 0x6cc0db82dc8053) (w 0x2c607b836680f7 0x197c25982b10659 0x1cec18784170976 0xcd425a819b06ce)) (q (w 0x8a41d685670ade 0x8c0fb814d00fa 0x93c16e8135024a 0x111403d8293047e) (w 0x15cc2ab85630ada 0x1dc2af803300ba 0x542b4854901b2 0x114438285748047))) (q (q (w 0xa540a6c23f0d3a 0x11ac32d83fd073a 0x66418184c1097a 0x8c28e80f10e66) (w 0x2442b480290a92 0x1742b9855b002a 0xa43d240238cfe 0x111401181fb042a)) (q (w 0x19fc00a85690066 0x84409281f28047 0x8dc126824f000e 0x15b403b855f0066) (w 0x19fc2428023090a 0x8ec01e83ce8047 0x1abc1fd857107a6 0x1ccc18184c108d6)))) (q (q (q (w 0x157c019807b0a3a 0x1742b9856d00ee 0x2bc11a403d8326 0x19fc03b855f007a) (w 0x15a401180290a92 0x12f432d814c807b 0x5ac0a4851d0e66 0x93c145828f0eba)) (q (w 0xa42a4803d049a 0x15cc2b480770abe 0x1ce201ec67f00ba 0x1d7410880150122) (w 0x1dc2af824f049a 0x2c20a6c0330cfe 0x155c2b180b18682 0x1742b980d90ad6))) (q (q (w 0x22c0fb416b8cfe 0x666001843d028a 0x1d423980430169 0x145432f84a908f2) (w 0x66c228833f0676 0x5ac2ba81990826 0x155c2b183db07ba 0xac02e85730ad6)) (q (w 0x9343ae8211026a 0xcc03b855f049e 0x24433f80d9047e 0xac300873a8057) (w 0x8c11f814d00be 0x15a42a480d9007a 0x2c42ba4023802a 0x152406c80230e12)))))) (q (q (q (q (q (w 0x15ac2ab85630066 0x1742b980150ad2 0x8e014803d0cfe 0xa603b80730abd) (w 0x7d4015c06f0479 0x93c3ae8211007b 0x8c0e38029049a 0x19fc03b855f0066)) (q (w 0x49c0b5809c8047 0x15243ae821103e6 0x1114128824d049e 0x71c33f805d0ada) (w 0xa603b855f0066 0x157c01981c70f4d 0x542b4802900ee 0xd0414d84828053))) (q (q (w 0x15d411384bc8087 0x1a4012801280bf 0x15c402f836505ea 0x5bc0ac8173090a) (w 0x15d43ae834102ae 0xcc10582150422 0x30c02e85730122 0x1dc2af80e30a3a)) (q (w 0x3642a48251052a 0x19fc03b855f0186 0x1ab439280648027 0xa4c11f8251029a) (w 0x4fc0a180370062 0x4c4331875d02c6 0x1dc2af803303e6 0x4c33f805d0ae6)))) (q (q (q (w 0x15a400a80230052 0xcc43dd40258ae2 0xb7428e81490f16 0x10c0b780810aea) (w 0x157c019822f0526 0x15c41ea856d00ee 0x156c012805d0ae6 0x8c01480130cfe)) (q (w 0x7da012c569002a 0xe740978399003e 0xc6312842b0ade 0x7409282dd03e9) (w 0x15bc3e28564806f 0xcd428e83990606 0xa4c2b381b70292 0x8bc16e807d003e))) (q (q (w 0x121401b81f303ee 0xcc012816102b2 0x4c2b680770abe 0x15cc00a80230052) (w 0x962b4867f00ba 0x5641b3805f0ae1 0x8442ba875d0682 0x4c012820b042a)) (q (w 0x1742b980230052 0x1dc2af80330cfe 0x1212009c0150ad2 0x1a5c33c80170072) (w 0x1d9433583cb06ea 0x5603b855f02ba 0x1d7416e820f03e5 0x19ac08b40238ada))))) (q (q (q (q (w 0xbc415582cf0736 0x6440bc804905e6 0x15ca012c1530316 0x67a014c05d04ea) (w 0x10f40e181c7075a 0x62a021c12b03e6 0x86401181a302a6 0x4ac17e851d0086)) (q (w 0x10f410787ae8087 0x10c2b983a70816 0x157c17a80290cfe 0x6c262404380ee) (w 0x4ac0a986790732 0x1bdc257802480bf 0x68c28e81930086 0x157c0a9812b0316))) (q (q (w 0xe74012c56500ee 0x1ebc0bb857300be 0x1d740a9812b0316 0x1dc2af8219041e) (w 0x19612086308087 0x1a617e86af09d6 0x1a42bb834908bd 0x7ec103853501c2)) (q (w 0x1642b8801703ee 0x14742b080350796 0x64411d80698aca 0x1cd42b4407582a6) (w 0xd341e7408187aa 0x2740408570813b 0x30c0bc81930662 0x1dc2af81770476)))) (q (q (q (w 0x1ebc33f408182de 0x20428e40b180ba 0x9433f807b052a 0x15dc0588573076e) (w 0x8c0bb817908b6 0x157c0e1856d0292 0x10fc164839d00ee 0x93c10a829303e6)) (q (w 0x20603b855f0cfe 0x5e40d1837500e9 0x1dc2af819302ee 0x121205ac6ef004a) (w 0x2d40c54135806a 0x54c01283b70592 0x1dc2af839d0102 0x103a012c10b0ae6))) (q (q (w 0x7cc2b781bf0d0a 0x117420984230dc2 0x45c1f782a705d6 0xdea040c10b021a) (w 0xbc415582cf0cee 0x57423e804905e6 0x137c33785170102 0x5240c982fd07f6)) (q (w 0x157c2da8147023e 0x19fc0d5857300ee 0x1212040c56507a6 0x1cc01a81f7002e) (w 0xfb40ae847d0476 0x42c03b855f0102 0x6ac0a385b5023e 0xc640e740818cfe))))))) (q (q (q (q (q (q (w 0x142c215842d081a 0x1a6430e84f109be 0x1a141cf83bf09b2 0xf542b585570ac6) (w 0x71c0f940b58ae2 0xe54371814b020a 0x1c431684848287 0x4da0a6c1f703e6)) (q (w 0x15d403e8567066e 0x12141558023005a 0x1b8c1cd8143073a 0x7ec03b855f072a) (w 0x13f209bc2070a6a 0x7e4316848500de 0x56c2b6875d05ba 0x1dc2af85b502a6))) (q (q (w 0x101c2b941438cfe 0xefc21883d3073e 0x12dc25984db09f2 0xaec2b2416b8aea) (w 0x159c19b816b065a 0x15c40a7802d00fa 0x1a14103853503f6 0x63c08b81370ade)) (q (w 0x5742da815302b6 0x15d433f80770abe 0x15a209bc1430296 0x19fc2da82bb0f1e) (w 0xb142b9416b8aca 0x10bc218869f073e 0x7742ba820703f6 0x4ac30c82bc8333)))) (q (q (q (w 0x10c40a184f90232 0x19fc2da839d0296 0x8a0cdc57503f6 0x67e03b855f0432) (w 0x1eac28e80e102d5 0x4dc19b810d0296 0x1240cf85750286 0x54c2da8561031e)) (q (w 0x1dc2af82070a6a 0x15ca09bc5670cfe 0xefc1cf83d30c92 0x13e430c8699071a) (w 0x15d419b819b0332 0x1d742b7820f0d0a 0x4dc08c811f0256 0x54c0a785b50ada))) (q (q (w 0x1dc2af815d0ae2 0x159c10385350cfe 0x15a41a0835e826f 0x126c209845d06a2) (w 0x1dc40bc82970186 0x15bc1cf87790d0a 0x14d40fd81170586 0x15d402e8573040e)) (q (w 0x8dc0f481bf042a 0x157c105875d049e 0x91c24c414380ee 0xe3c15c84a908ca) (w 0xfdc18d817f05be 0x1044226819507f2 0x186428b865b08d6 0x10b427c84fb0a02))))) (q (q (q (q (w 0xf942bb869f0a22 0xe7c1ba83cb07a6 0x15ac2ab8563070e 0x5a42ba80770abe) (w 0x5ae305853482d3 0x15bc3b281690ab5 0x103c1b782c30796 0x5ac21784f90a2e)) (q (w 0x7a40a187190d3e 0x7ec11b823b037e 0x15d402e8573040e 0x82c3ae824f042a) (w 0x1a7a0a1c0770abe 0x7ec21784130c66 0x81c10a857502d6 0x4bc3b0823882d3))) (q (q (w 0x1a142b782c303d2 0x15dc1ea83bf06de 0x55c0a7805d0ae6 0x157c12781590ae2) (w 0x13e434c821500ee 0x82c3ae814302d2 0x5fe1b3856882b3 0x30c0ac859106a2)) (q (w 0x5a4281863f052e 0x50c0b7817502d6 0x93c10a8575040e 0x1dc2af820b0eba) (w 0x6fc11f82368287 0x13c4285840f089e 0xdc41df84d90d32 0x1dc3b1855e82b3)))) (q (q (q (w 0x62c00c81e9047a 0x1d740a981770c52 0x19fc03b855f03b6 0x10d402141698286) (w 0x10e03b855f00be 0x68c0f480750ae5 0x8dc0c980b102f2 0x8ac02183750eb6)) (q (w 0x1dc2af811102a6 0x5a40a1867f040e 0x10bc032850480bf 0x14740708567066e) (w 0x64c05a85730362 0x7ec2b781370d3e 0x11142b082070a6a 0x157c0ae814f0aea))) (q (q (w 0x166a032c67f00ee 0x7e40378485003e 0x56c0ae80650256 0x1dc2af82370472) (w 0xb743ae820f0cfe 0x157c2b6816900be 0x4da02fc14300ee 0x19fc11b81f90306)) (q (w 0x19603b855f0286 0x5e40d180690ae5 0x1d6c0c881930162 0xb740a9823b0386) (w 0x1dc2af867f0ada 0x76c12d875c80d3 0x10c1ba806880eb 0x70c0f482dd0456)))))) (q (q (q (q (q (w 0x50c33f82070ada 0x157c02f857700ea 0x100422d404380ee 0xc7c1ad4069858a) (w 0xcac1b382df0166 0x18fc36682890126 0x140c24f84770966 0x664158850509f2)) (q (w 0x15bc34283b50c4e 0x15ac2b181170736 0x15cc2ba833703f6 0x14d43ae856901ca) (w 0x63c0c98069040e 0x77400b801f0ace 0x7b43ae8485033e 0x56c0ae806f00fa))) (q (q (w 0x8dc11c806502a6 0x17c2bb80750086 0x157c0a185610cfe 0x62a021c20700ee) (w 0x19fc0a38141026e 0x189a021c0430422 0x1c7202fc3370566 0x7f414680658f02)) (q (w 0x1d0c21140698b6a 0x77403ac79b0ee2 0x1a40ae80938f36 0x87402382070d36) (w 0x1dc2af81fd051a 0x10c01985770b6a 0x88c10f838a80d3 0x16d40fe828d00d2)))) (q (q (q (w 0x10e03b855f0086 0x104c2ba80c3057d 0x5743df82530f36 0x14740fe87570606) (w 0xcc2bb87b7035a 0x171402180770abe 0x1a62da821d008e 0x69c08b81830585)) (q (w 0xcc2bb87b702ba 0x11c02180770abe 0x103a059c5b5043a 0xe7c34283fd0a1a) (w 0x1a40f380b30786 0x1e6c20987570606 0x11c2e2855d02ba 0x14743df819304a6))) (q (q (w 0xcc2bb87b7035a 0x16d402180770abe 0xfea034c575043a 0x1714279846b03a2) (w 0x64c2da821d008e 0x1cd421487288167 0xdbc059840f0eae 0xf4c1a8834b07a2)) (q (w 0x116c22e879b037e 0x1a4365823b046e 0x30c02385c50aea 0x1d7c0c9825303fa) (w 0x6b428e81a70f7e 0x157c01985770f6e 0x8742da804300ee 0xd4403c875680d3))))) (q (q (q (q (w 0x1a43d8871b07a6 0x6b40d3875f0a3a 0x15dc3db87bf0326 0xcc02385c50186) (w 0x157c2da821d03fa 0x8ea023c04300ee 0x1a603b855f0692 0x19fa03cc07b01e1)) (q (w 0x5243db80b38c96 0x157c2b683eb05ba 0x2d6023804300ee 0xb740bc84e70165) (w 0x110405a82a90766 0x11c11d80430ada 0x117420e8073046e 0x1dc2af806908be))) (q (q (w 0x5e41e883ee8167 0x19fc11081bb069a 0x157c11d80430ac2 0x1e438440b580ee) (w 0xa841a280b5052a 0x117402382370ada 0x157c021806908be 0xd54169407980ee)) (q (w 0xdac1b3802f05f2 0x18fc03383bd077e 0x13cc27a846b09b6 0x15cc2b88685081e) (w 0xaa416d83e707c6 0x158c2b680dd00f2 0x8dc0df80430ad6 0xf4c22e841d0826)))) (q (q (q (w 0xdd42b7806908be 0xcc42a480770abe 0x7da017c5690166 0xba00cc019002e) (w 0xbe03b855f0f6a 0x30c03d878b0a39 0x17414a87090ae6 0x15a433b867f0ab6)) (q (w 0xeac22083310582 0x1dc2af856d0552 0xada033c0470086 0x49c0fb8397003e) (w 0xf8c16e8117075a 0xbc03382a107d6 0x117422f841d07a6 0x10c2b6823700d2))) (q (q (w 0xbe03b855f008e 0x1c7c00b86bd0731 0x47c0fb8679075a 0x95c12d875d0db6) (w 0x11c03b855f005e 0x5240c540678086 0x47c03cc44100d3 0x95c12d875d0db6)) (q (w 0x11c03b855f005e 0x47c03440b38086 0x95c12d875d0db6 0x11c03b855f005e) (w 0x18fc35f8568816b 0x1a1406d840f09ea 0x14c33580db8a3a 0xcc403b855f0072)))))))) (q (q (q (q (q (q (q (w 0x11f40d480da81bb 0x158424280dd0312 0x15cc12e854904a6 0x6fc0fb8071032e) (w 0x1d7436d811f03e6 0x1dc2af825704b6 0x2cc19880670ade 0x2d421e84570826)) (q (w 0x19e01780470086 0x10c02380190321 0x1b6c3ae811f00ce 0x157c017825704b6) (w 0x1bf2017c04700ee 0x4c1ac854904a2 0x19fc03b855f0ad2 0x2ce0e1842480cf))) (q (q (w 0x2d611e80350c51 0x10f4365802f0da5 0x36e03b855f0086 0x19fa06ec1290321) (w 0x4a4097874100ba 0x15a41ac8012826f 0x52414982510a92 0x19fc02e80250eba)) (q (w 0x10cc09b81f30386 0x1dc2af80470086 0x624058872e8027 0x7cc0e180130cf2) (w 0x1dc2af8019026e 0xbc2bb80470086 0x4e06d82c90866 0xeda09bc7af0315)))) (q (q (q (w 0x1d720a1c2c900d2 0x4dc0128143075a 0x7cc0e180db0866 0x1dc2af80470086) (w 0x1214017857700ce 0x19c2bb40258026 0x50e0098485005e 0x18fc2b480d10f2d)) (q (w 0x1a142b2838d09a6 0x77c16e851d002a 0x1dc2af856d03ea 0x158419880470086) (w 0x1dec11e40d180ba 0x5a603b855f0eba 0x22a0cac0a70401 0x6542a48359004e))) (q (q (w 0x1dc2af856902d2 0x3440f7802f0aee 0x10c1e6812b0ade 0x4640a281430866) (w 0x36c1ce8013090a 0x157a009c025008e 0x4c21f80770d96 0x8f42af40258086)) (q (w 0x7bc09b402780ee 0x11c3ae877b004e 0x1a14277838c804f 0x5408c81f5037e) (w 0x943ae8137004e 0x15bc21f8413073a 0x10c0098441074e 0x6406e4025808e))))) (q (q (q (q (w 0x8da013c0470086 0x5dc30240b5816a 0xedc095830901a3 0x157c05a80b30546) (w 0x9c242802f00ee 0x4c2208047004a 0x10c009843f0086 0x1b2c021843e804b)) (q (w 0x1dc2af80250eba 0x4c03c40258026 0x94023811f0086 0x40c0c08158804b) (w 0x8fc050857107aa 0x5242b7870906ea 0x1dc2af810b0e3e 0x15cc2ad802f0aee))) (q (q (w 0xe74377841300ba 0x11c012867f0f76 0x19c24240278026 0x15dc03cc01f00cf) (w 0x45a05ac025005e 0x128c05a839b013a 0x8c396817903ee 0x7cc05982a3076e)) (q (w 0x157c01786ef0086 0x4c02387bb00ee 0x9c012867f00ba 0x8e05784848027) (w 0x1d7425186e5025e 0x157c2b680130d1a 0x11c017804300ee 0x9c012867f00ba)))) (q (q (q (w 0x1b94093875c8027 0x15b402e824f049a 0x11c02180770abe 0x9e0e3803c804b) (w 0x10c03b855f0026 0x71c3bb4013808e 0xbe03b855f008e 0x4d201ec1c7046d)) (q (w 0x74011409d802e 0x10c02381f303ea 0x1dc2af823d005e 0x624029851c816b) (w 0x11f206dc193033a 0x186418841358d4a 0x14c28e86f709be 0x159406d81350322))) (q (q (w 0x1dc2af86670ac2 0xe7c1ba8047023e 0x4d600985750ade 0x8142b2868500bd) (w 0x6429a847d0ace 0x15bc09a848500da 0x158401780130aea 0x10c03b855f0cce)) (q (w 0x1c1a02fc047023e 0xbf433582f307a6 0x147401c81170556 0x159424286350cee) (w 0x5c0c981490352 0x17c33c81230092 0x10c03b855f03ee 0x15cc023811f005e)))))) (q (q (q (q (q (w 0x96c16e811f026e 0x8c402381c30ada 0x17e03b855f016a 0x15b413487530315) (w 0x157c02381c3005e 0xf3c2b8412380ee 0xbf42ac83d307aa 0x36c01c80530a3a)) (q (w 0x6424240db8aca 0x48c128856101b6 0x15dc11f80430216 0x15cc009805f0d3e) (w 0x11c05a81c3026e 0x36e01780770abe 0x36c16e81770315 0x157c02380b50ada))) (q (q (w 0xf541c940db80ee 0x11f42b781930ae2 0x15cc06d86790312 0x70c0df8575026e) (w 0x2d402f869f0aee 0x4c03b855f008e 0xe7c046857281b7 0x103c27984d1071a)) (q (w 0x15bc00a817b0d0a 0x46408f812b05ba 0x15b402f869f01b6 0xbc00985750086) (w 0x157c02380b5037e 0x494033405f80ee 0x19e2bb802f008e 0x145c28582e30d39)))) (q (q (q (w 0x157c26b836f081e 0x19fc02e857500ee 0x1524009869f0aee 0xbc03c839a811b) (w 0x15bc021804703ee 0x142c28b840f0d0a 0x15c408b83d5089e 0x15cc16e8067011a)) (q (w 0x94412785770d3e 0x17c33f86db00ba 0x15b405a81bf0462 0x4c02380770abe) (w 0xe7c081405f847e 0x1d74093856f00cf 0x174127824d0ae6 0x8fc02380770abe))) (q (q (w 0x19a03cc4150232 0x17c3454067882a 0x23603b855f008e 0x1dc2af87af0441) (w 0x23402e867f00be 0x15d41cf857301b7 0xc840e741038026 0x1dc2091c3d50906)) (q (w 0x1edc09ac07502f2 0x142c31281230aee 0x13cc28b846b09f2 0x15c4342840f0936) (w 0x10c2b585570ac6 0x157c02f80130aea 0x2d40df808d00ee 0x48e08180db0ae6))))) (q (q (q (q (w 0x187431282ff0acd 0x1dc41e983f909c6 0x15d402187b70326 0x1dc2af805f0026) (w 0x40c06d8573011a 0x5e41e5408d8ac2 0xdd402182930142 0x48c06d805f070e)) (q (w 0xa4a046c08d0ac2 0x50e02f81238086 0x192c0d480810a39 0x15b400a82dd0796) (w 0x8ec01780470086 0x19fc02f80770abe 0x4423f80f4802b 0xe4c1c686dd07ae))) (q (q (w 0xa140ff820309a2 0x1a14207849b09e6 0xa0413780150ae2 0x15cc05a81bf011a) (w 0xe1c1ba810301b6 0x15d40f2856b0aae 0x1a5a008c0470026 0x11c0218679013a)) (q (w 0x1bc40fb4015805e 0x442b78043025e 0xf543b94081808e 0x50c33f408d87a6) (w 0x8ec0408022813b 0x70c0f94023805e 0x17433f812b026e 0x11c02180770abe)))) (q (q (q (w 0x1dc011855e8103 0x5ac018402380be 0xc60238043010e 0x14741fd82fd0ac9) (w 0x157c2b6819300f6 0xf4c04e804700ee 0x8ec00a867f06e6 0xdbc20784f308d6)) (q (w 0x15cc11b81bf0046 0x17c008856f0102 0x7da00ac0770abe 0x54242812f0062) (w 0xdbc207851709f2 0x15cc11b81bf0046 0x10c008856f0102 0x17c01780130aea))) (q (q (w 0x4603b855f008e 0x8ec209834908b9 0x4c02f80110d3e 0x1212008c0770abe) (w 0x7cc0fa801d00de 0x1dc2af803b0466 0x4e00880470086 0x640f9870305b9)) (q (w 0x1e6424240158252 0x11c021856d002a 0x157c33f815b02a6 0x56009801100ee) (w 0x1dc2af8799008d 0xcc40bf401d8026 0x15dc22f844106a2 0x18fc1df83d307aa))))))) (q (q (q (q (q (q (w 0x10c27984f509b6 0x103a011c011029e 0x15c402180230e0a 0x4403b855f02ba) (w 0x4d435040238ae6 0x8c2ba839f040a 0x6a42b9851d01c2 0x6fc0e182dd0162)) (q (w 0x4a400c81f3031e 0x15bc342801d090a 0x1b429a80150c6a 0x158402380430ada) (w 0x57408b815b02a6 0x4403b855f0cfe 0x761f8843a802b 0xe74198813b0ce9))) (q (q (w 0x8a4021843d087e 0x78412a854901ae 0x47c03e875d04ae 0x7cc0fa85350232) (w 0x1584023804300da 0x8bc11f815b02a6 0x1dc2af867f002a 0x4ac0f940238022)) (q (w 0x159c011856f005f 0x11c0218015045e 0x1dc2af80110cfe 0x157c1298024802b) (w 0x4c11c801500ee 0x8e2011c0770abe 0x4e03b855f0026 0x13e430c813b0d01)))) (q (q (q (w 0x15bc2b382ff0c4a 0x93434f875d024e 0x15d4009817104a6 0x1dc2af81190046) (w 0x1742b98011008e 0x11c02181f3002a 0x54c38081668027 0x54021856d05ba)) (q (w 0x11c00980110466 0x532011c0770abe 0x54021856d0ea6 0x121401181250386) (w 0x157c0238013038e 0x48c00a403180ee 0x1dc2af8013045e 0x1342b2405f8022))) (q (q (w 0x1742b9816b009b 0x1ec28e80310ab6 0x1f408e856d002a 0x7c1cc856f0ace) (w 0x1214092804303ee 0x157c0238013038e 0x8c02f814900ee 0x1eec198804c80db)) (q (w 0xe642b7806d0aea 0x7dc03e801f0ace 0x49402e85730086 0xc42ad81c7090a) (w 0x1ec28e80230292 0x15b4009801500be 0x4e02380770abe 0x7d40fb812705b9))))) (q (q (q (q (w 0x159401480148047 0xc611782928053 0x94c2bb807903e5 0x5402380430472) (w 0x4c0b085710076 0x13600880770abe 0x132a02fc1270459 0x17c2b7839f0d0a)) (q (w 0x15b416e80290aca 0x8bc0e1808d022e 0x1340b085710ae6 0x174009800302ae) (w 0x157c0238011002a 0xa62b3842700ee 0x7dc026c0990115 0xb740a4813f0f76))) (q (q (w 0x17e11c8709052a 0x8bc129802503e5 0xec014857500be 0x4c001800902ae) (w 0x10c0238011002a 0x462b680770abe 0x1102009c3b10129 0x103a00ac43d0da6)) (q (w 0x3429b402589da 0x151400385450016 0x2c00384a48053 0x3f201dc60f001a) (w 0x161a021c00d000e 0x17e4006800b000e 0xe34266815080db 0x7140f940798236)))) (q (q (q (w 0x116c200843c8103 0x1dc2c0408d8526 0x2c00380fd046e 0xe1420f848d001a) (w 0xa4c0da86d7011a 0x25603b8436811b 0x234130826504a6 0x10f422b86c4813b)) (q (w 0x23604e808d0762 0x8dc1638079086d 0x3f41e9828d0da2 0x10041ce82150672) (w 0x12541b88439086a 0x2c0068007074e 0xfa401d8383091a 0x234111821f07be))) (q (q (w 0x85412985b280f3 0x234111821f07d2 0x100403c8296813b 0xe0c1d7835d013a) (w 0x163c173818a80f3 0x2c00380fd01f6 0x87c1c183e9001a 0x1e603c808d0446)) (q (w 0x1e204ec253046d 0x87c1f4833904f2 0x1e60468223042a 0x88c10a82790671) (w 0x116a058c08d043e 0x1f3c36840b584a6 0x2c42c781af01af 0x2c60468223043e)))))) (q (q (q (q (q (w 0x23420384350e55 0x1e40588265036a 0x34003858a80f3 0x1fc2e7408d8016) (w 0x14aa058c53d0abe 0x3a065c0cb019e 0x181c04640db8016 0x3861308294811b)) (q (w 0x15a207ac2ed07e5 0x15a2081c5e504e2 0x4208dc5a504fa 0x9f4008412384e2) (w 0x49e0d68296824b 0x4be11b81e90315 0xf4209bc12b0615 0x1b8c116413b85ae))) (q (q (w 0x7540e9866c8287 0x5bc0bc83ce829b 0x7cc30287a082a3 0x1b920acc12b0d2e) (w 0x116a0b3c74103b2 0x1eb20b4c1dd03b6 0x4ac14f416b8c0a 0x60608f81ca82ff)) (q (w 0x65e0ea81db03e5 0x5aa022c0450179 0x91430241998252 0x6642c2815b014e) (w 0x66633f81230bd2 0x56c37e419b8d22 0x56c0ca806c833b 0x17f42c381a50356)))) (q (q (q (w 0x1a4435f836b05f6 0xe427f406d8c56 0x64418187350d5e 0x11ac0d5813f0bde) (w 0x56c05384c1013e 0x17a42f9858500da 0x64c33f81230c56 0x17c2036c6910336)) (q (w 0x16d403683330246 0x149a0cac0c301e6 0x65610381950246 0x1c00580fb03f1) (w 0x27a0cdc2dd001a 0x5cc05e419f8156 0x9a205ec259013e 0x5c611c823d02e2))) (q (q (w 0x17ba0b9c1750475 0x56c029835701ee 0x19fc31585850367 0x1544199835906ce) (w 0x160c2ef85f30be2 0x16d434881230bce 0x6560ca80e90186 0x6520dac4fd02e1)) (q (w 0xd3a0cac103040e 0x2f416e41b7862e 0x26404d81f7028a 0x86c347843f087a) (w 0xc1c05e87668137 0x10fc2c28145014e 0x26404b80870882 0x1a442f481f503e6))))) (q (q (q (q (w 0x1b4c35b40978436 0x29c0ad809b013e 0x66433f862b0b0a 0x70c10d86910bd2) (w 0x16d40ca80f3012e 0xc1c3b340978246 0xd5c0d481a30e82 0x14c0c686790322)) (q (w 0x1a44315858502b6 0x25c04dc67f0436 0x25e0ca81230b6a 0x14ba04fc22f0315) (w 0x2f6355852905f2 0xcc023827b0b91 0x1cb40b784a28067 0x656183800a808f))) (q (q (w 0x6ee34480a90da1 0x27a0e5c15b01f5 0xb7408f824b034e 0x1cca04fc2e90d1e) (w 0x18442cb835901ee 0x17d43de852d0aaa 0xb7405d83790b1a 0xba40e1809f06fa)) (q (w 0x8f4147864a813f 0x7cc07d815b046e 0x174000862b013e 0xcc1098691024a) (w 0x3de04b80ef01d6 0x1d4c36841cf8eae 0x4942d282e906fa 0x84c34886070386)))) (q (q (q (w 0x23408f811a83a3 0x21c2c58665049a 0x7440fa81f30cc6 0x3dc0e782130d22) (w 0x2dc11c4097812e 0xd240da40f78172 0xca405940f781ee 0xb740b781988167)) (q (w 0x10f404c81f7028a 0x109c10d851f087e 0x8ec2da80b3038e 0x2ce04b80b70172) (w 0x3c250833300d9 0x30c33f862b033a 0x3a404b80b90b6a 0x16d40e380b3040e))) (q (q (w 0x16d4091809a801f 0xd9a036c00f01e6 0x18ac19985850366 0x177c2f985f10aa2) (w 0x48c33f85e70b06 0x3c079806d040e 0x25c1a880c3038e 0x56c33f400f8b6a)) (q (w 0x21c11e81230b0a 0x3dc34881f50692 0x3e2da8097001e 0x49402e809f0001) (w 0xcc10980eb01de 0x72c000406d801e 0x8f4043812500ba 0x1a4403681f503e6))))))))) (q (q (q (q (q (q (q (q (w 0x3c01982130692 0x1b6081800f812e 0x19a204dc1d10ead 0x1d5c348811d024a) (w 0x934127828d011a 0xd2404d823d0472 0x3e04b800f00da 0x10f419282c9068d)) (q (w 0x68c0c6406d887e 0x47c0c7409782a6 0x1b7c0c7409b8352 0x2c021409f823e) (w 0x8dc33280fc8087 0x7643b840b38dda 0x8340cd40b988b6 0x5ca074c1f5042e))) (q (q (w 0xf1c0b140eb84b6 0xa74075834f007e 0x2ac22e823908be 0xfe3da836104ba) (w 0x7ca075c2d7079d 0x1c00580f381f6 0x8ec0b0807481ef 0xbe43a2849c80eb)) (q (w 0x3a616e80e88207 0x46e12d81570475 0x36e003800d01b5 0x3ca07bc48d01ed) (w 0xf542fe40f381fe 0x3424b41578bf6 0x1542003c00b000e 0x29c2c241638192)))) (q (q (q (w 0x5ce0b78042814f 0x146a0c6c2650609 0x3da0ccc0c901a6 0x4440de40f7801a) (w 0x167c28e419d821a 0x1bdc2ec41998332 0x2bc08d805e8353 0x2cc33080870c7a)) (q (w 0x17e109869104a6 0x11c0bc83490b21 0x6ce02e80008167 0x81c3db81b5824a) (w 0x73e09280008397 0x81c14a825305c2 0x2cc2c741d18cfa 0x4d402f81f7027e))) (q (q (w 0x49402e8001033a 0x72c0e880ef051e 0x19fc103821d0cfa 0x1c041a6815080bf) (w 0xf2c11786d88167 0xa941c083830042 0x93412780f70202 0x1bb433280c48043)) (q (w 0x1624330800e82a3 0x54405981c305ba 0x1a4401082950526 0x874109805f0cfa) (w 0xb5c082400f8cfe 0x3ac07a80408043 0x17408280af02c2 0x1a44010810b04a6))))) (q (q (q (q (w 0x1cd2010c11d0426 0x49429085ad0c76 0x162c05780748083 0x73c05c83d30082) (w 0x5440fb80990e2a 0x64c0dc8149027e 0x8414a82930186 0x11a402d867d0d22)) (q (w 0x3c086810b023a 0x19fc02f821d0426 0x86036845c801f 0x10606a80cf0a7d) (w 0x16e06a80e50a69 0x17e06780c90a65 0x17c29a80d90a91 0x1e308800680bf))) (q (q (w 0x117a036c3410bb5 0x83c3a44075816e 0x276021809c8167 0x14f205cc52d01b5) (w 0x8c0b3406d80da 0x34c07185348047 0x1474067851881a7 0x84432040d381a6)) (q (w 0x38e28f848c81b7 0x124a072c1110319 0x70c09840eb81da 0x844086801281eb) (w 0x7dc09f82dc8027 0x94c33087b703ea 0x4760bc81bc820b 0x173a098c0850d85)))) (q (q (q (w 0x65209fc53d066a 0x1e40724151870a 0x1c6038812081cb 0x1a1a009c0790025) (w 0x36418a41218f9e 0x276246809c81b3 0x3820b3c39f0e8d 0x71c07f40e18416)) (q (w 0x65609582c2831b 0x175429281670ba1 0x17420b3c0770bb2 0x15ca0cec5cf0666) (w 0x93c2c741b984ee 0x4820dec67b049a 0x6f409c401d803a 0x6bc35d80d68273))) (q (q (w 0x176206bc0db0272 0x98c32940db8372 0x10541b880248273 0x4340c0402587aa) (w 0x98c0d082928303 0x6f610584c88373 0x1c8a0c0c2110301 0xccc04641cb873e)) (q (w 0x1b420e8c5890176 0x6742ed41d38422 0x64c0d68166833b 0x94c09a829682cf) (w 0x1bc3e4413581c2 0x60c11b41df8116 0x54c02141e583e6 0x7c616e81e483cf)))))) (q (q (q (q (q (w 0x16e020805b0ac1 0x3242a880a5014d 0x71c07e40a58ac2 0x125a053c23b0472) (w 0x15820fec0af015a 0x57c09d416382c6 0x5740e3823c8277 0x37c06a854882bf)) (q (w 0x47c0c540d582c6 0x29a0b1c1ab01bf 0x7641d140a781f2 0x6ae2f685e081f3) (w 0x63c0c8814703cd 0x80616c86b483ff 0x34c2a180cb0ad1 0x34e0d885268197))) (q (q (w 0x17942a980c70ad1 0x3b409340c781aa 0x3b6096835281ab 0x17fc2fd8157077d) (w 0xb743c081f4824f 0x1e0c0fb412d8336 0x2a096c12d023e 0x1812005c151009e)) (q (w 0x2c08f84ad0292 0x3fc00b81908017 0x372027c1c703de 0x34424340dd802e) (w 0x34126807081a3 0x7d430180370116 0x23c009868f05ba 0x87c38e4037842a)))) (q (q (q (w 0x79a047c7b704a6 0x1c5c047821f0cc2 0x10fa047c7b704a6 0x8b207fc20f0a8e) (w 0x68c076818b0fa2 0xc004808a81db 0x66e17c867082af 0x11ea0f3c1ab0599)) (q (w 0x7c1cd85eb0a82 0x15840ff820f040e 0x1dc2e5867f0bc6 0x16d40fc85b50bd2) (w 0x81612185e08407 0x7c102859b0bd5 0xcdc2c2807f03f2 0x17bc2f880ad0bc6))) (q (q (w 0x6c416e820f09fa 0x63c04d81ff02b6 0x15842f48191012e 0x7ec33f847d0b6a) (w 0x1dc2e582070a7e 0x25e0298096815b 0x77c05181170405 0x16c293819709fa)) (q (w 0x7cc10380ad03fe 0x17842f285b50bd2 0x1dc2e5867f08fa 0x12c3c740ad80fa) (w 0xe6c29387c70356 0x45c04d870300b6 0x70c246862b003e 0x17a405681eb0c7a))))) (q (q (q (q (w 0x17842f285b50ac2 0x6440ad815308fa 0x26e33f80770b96 0x26c0fc809f05b9) (w 0x172c2f4819102a6 0x26e2da867f00ee 0x45c3d4805503cd 0x5740ad818501fa)) (q (w 0x1242f080770b96 0x131c23780c0813f 0x69411d86f50146 0x4b40c581770346) (w 0x16c03f8335013e 0x7dc01682070a7e 0x158403b85cb0bd2 0x178c2f285b50cfe))) (q (q (w 0x5c2016c09b0092 0x1cc027806f04b6 0x54c0688107033e 0x172c2f481110216) (w 0x1ce2da867f00ee 0x17b2015c1c70055 0x17c204fc2ab0cee 0x1b1c19883330016)) (q (w 0x123417d8149013e 0x7cc0cb852705ca 0x1614103848700a6 0x17a40c5802b0116) (w 0x16d433f80770b96 0x1f42f085e30bca 0xb404d801700e6 0x14e17a85068017)))) (q (q (q (w 0x52c04f86c70336 0x16c27e8335001a 0x5ac042806f0a7e 0x2c0ad818501fa) (w 0xb403e801700e6 0x172c2f4809b0092 0x17942da867f00ee 0x1f12005c5e10bc6)) (q (w 0x1612006c27300a6 0x1a440748527012e 0x2fc29f878f040e 0x172c2f4807d00fe) (w 0x178c2f2856100ee 0x6ac08f81290bc2 0x16d433f800b0256 0xbec069800c805b))) (q (q (w 0x9cc3e2839d0bde 0x178c2f2802d0cea 0x6ac2f581190bc2 0x16d433f800b0256) (w 0xe4191834e801b 0x29c3c4811b01ce 0x161418380af02a2 0x17c41038691087e)) (q (w 0xcc419a83330a7e 0x178c2f280770b96 0x19fc005811f0252 0x1df40cf402d8b6a) (w 0x3406380a500a2 0x2c094811f005a 0x1dc2e585e90bca 0x22a005c5b50cfe))))))) (q (q (q (q (q (q (w 0x71c07d400d81ba 0xb60fb81f50252 0xcb2028c15b0105 0x76c22e40538cb2) (w 0x2e091800a80e7 0x75a03fc0a9031d 0x7c414940838422 0x934042c2e90106)) (q (w 0x94406a4097822a 0x93c0d082208137 0x5a43b8409f82a6 0xa540a381728147) (w 0x11d426040a5852e 0x7d2030c06106d6 0x184416e800703b6 0x93c00540a9823e))) (q (q (w 0x4a405340a98152 0x29e09481fd0152 0x7da01ec3890079 0x5dc00340a9814e) (w 0x2b60ed818b0f06 0x29c0ad80a9090e 0x84412780068153 0x2a4016800b03b6)) (q (w 0x20c04f86d0805b 0x7e40e381c30ea6 0x29c308802d0016 0x5ac04f81d2805b) (w 0x1c108800a814f 0x2a4105800a8153 0x54c05682368153 0xb40f681eb0152)))) (q (q (q (w 0x1a056c1f30153 0x47c005824d0cc6 0x15ca056c0a9015a 0x62c3a985ef04e2) (w 0x184405681c303de 0x13a015c02d0056 0x13e0f78191006a 0x8ea056c7530015)) (q (w 0xb40158237009e 0x2c12681ba8057 0x13e01581530c22 0x13c0c3818502d5) (w 0x7ca027c02b0152 0x2a40c380170c7a 0x2b2016c02d02b6 0x63c0f981c70386))) (q (q (w 0xac01680a90c22 0x125c01e800a805b 0x56c027802d0252 0x1792015c02b0152) (w 0x2243c9402d8082 0x43408f80a6807b 0x106296809f007a 0x4ba027c20b012d)) (q (w 0xba40d08153049e 0x2e40d38040812f 0x42020c04f012e 0x1a400a409f84f6) (w 0x1a6347848d023e 0x8c431e8039069d 0x1edc14982010646 0x4c38f81490766))))) (q (q (q (q (w 0x7ac34780170386 0x8ea053c6ef0f76 0x5bc03d8057006a 0x123439682e9049e) (w 0x1a3c00b81c3014e 0x13434940a783d6 0x1cb417486c900f6 0x5c0e181c7091a)) (q (w 0x13605381eb0d1e 0x186c02b80350ccd 0x1a3c0e7871700f6 0x5c026801303d6) (w 0x1edc11780688027 0x42c00981a70496 0x4e0f581c3009a 0x58c0c581a50919))) (q (q (w 0x1fc00540178386 0x63400c81ef0386 0x3c2026c1eb0d1e 0x1edc349811d00ea) (w 0x11e12d8079008e 0xb202bc07b0531 0x16c2a18569019a 0xb606180cb00ae)) (q (w 0x19fc13980370b59 0x169429c85a3066a 0x1a3c01681250b56 0x634043804d03d6) (w 0x4942d0402d80fa 0x11a016c04d005a 0x19fc00087b700f6 0x4041d381250d1e)))) (q (q (q (w 0xb41cd8399075a 0x7bc0f581c3009a 0xb60c6801f010e 0xc63a980310311) (w 0x22a00bc15b002d 0xde00181c7001e 0xb40f5868f002e 0x71c045401783de)) (q (w 0x1d3a001c02d0006 0xe740a48103023a 0x64c03d80990882 0x94c3db80c90e7a) (w 0x152c2d685a10ab6 0x89401885a50002 0x7bc0e181c70026 0xc0f5868f002e))) (q (q (w 0xdc01640038016 0x1822001c00302fa 0x52009c0bd04da 0x7da00bc2190762) (w 0x123410c80170046 0x169200bc0030386 0x25c0da40238f1a 0xe7c39185a0805b)) (q (w 0x14e42d685ab0682 0x49400785af0b4a 0x4d408b80c30586 0x854051871907a6) (w 0x25c127810b03d2 0x11c3b8403181ca 0xc4396817900f6 0x93c089810b0386)))))) (q (q (q (q (q (w 0xb60168097001e 0x1ec001803f01e1 0x3c14a8293020a 0x198424680830422) (w 0xe01681c304a6 0x18341cf81d10dd1 0x181c05c81950606 0xac1bf86130266)) (q (w 0x404281ad034e 0xc01681c3024a 0x614982950186 0x5940d781250b1d) (w 0xb40e182930002 0x16bc32e82ae8003 0x169429c80230a96 0xc00781250b62))) (q (q (w 0x222007c251047e 0x3c0d781630f9e 0x9401d400f845e 0x38c0ca80a10c1a) (w 0x6fc24685970202 0x8c0d380de8047 0x3c0e781c30056 0xb4000823f045e)) (q (w 0x5741e540018006 0x145c20783710c1e 0x1834230842f09f2 0xe0c1ca81250682) (w 0x2ec0e480290702 0x8442468101011a 0x40fd81e90426 0xc01681c3037e)))) (q (q (q (w 0x85428f80168003 0xb40018001084e 0x13c08f80f68003 0x58403881088007) (w 0x3dc346824d01ea 0x854213851f0006 0x4340a28014801f 0x198c0fa86ed001e)) (q (w 0x3e10a80010c06 0x5633280710189 0x1bb4001800f04a6 0x180c28f866303ea) (w 0x3e0008427042a 0x4376801503e9 0x5412981b4802b 0x40f986630006))) (q (q (w 0xec03386108007 0x9c0af8183003a 0x45430a811900de 0x563068613021e) (w 0x8fc00a805101f5 0x198c37681f503e6 0xbc1c28383016a 0xa4a00ac1250b52)) (q (w 0x4942d4801503ca 0xe00780010006 0x155200ac1af0f9d 0x1e4402080d90136) (w 0x18d430680150c22 0x4940e4861508c2 0x184c3038545016a 0xe1408983810706))))) (q (q (q (q (w 0x84c0fd800f06fe 0x5600182110416 0xf4021828b046d 0x5e108820b012e) (w 0x117a00ec12508c1 0x16bc1a0845b0602 0x4942d285390366 0x8dc0ba80a50186)) (q (w 0x5400b801d049e 0xc0fd82130416 0x119a000c001001e 0x7ec10980c300da) (w 0xe03b87bf0caa 0xbc007c19d02cd 0x76400ac0770002 0x5a43b480c30cda))) (q (q (w 0x1dc001843701c2 0x116c20980830002 0x5aa001c45f06a2 0x5e0d3811f0422) (w 0x76368828b01ed 0x5c13282610129 0x72001c0010006 0xe0c13282610302)) (q (w 0x2e43cf8028802f 0x6bc0d68213000e 0x1e36880f70326 0x30c1e980bd0e6d) (w 0x3843b481ad0326 0x400180170cda 0x82c0f980f906a2 0xc00b866d01b6)))) (q (q (q (w 0x11200ec20b0002 0x1bc03581e308aa 0x71409881f501e2 0x3e400a402381e6) (w 0x1da407080c305d6 0x20c003820b0cda 0x400b838307a6 0xdd409d40158006)) (q (w 0x8c095801507de 0x6b400e81290cda 0x1c070820b0ed2 0x5c1c183d30106) (w 0x1732003c0030002 0x17542ec806d0396 0x4dc10980c300ee 0x1c3df865507d2))) (q (q (w 0xe000800307a6 0x1e00080770bb5 0x6b40cc40038006 0x17c06182130532) (w 0x1764159819a802b 0x17542e785cd033a 0x18a4090804900ee 0x6e4149801502f6)) (q (w 0x5e0d080010302 0x33c159805306cd 0x157c2e6853d0162 0x5200ec5d50b9e) (w 0x5a011c0c30272 0x1dc0ce801d0426 0x66c06d40178002 0xe6420382ab024e)))))))) (q (q (q (q (w 0x1a6430e8431073a 0x15041b384bb097e 0x5540fd821306de 0x5ac0248143029e) (w 0x4dc095807f0316 0x44c0888007002e 0x400180230342 0xbd420480bc802f)) (q (w 0x10c430e84bf06d6 0x15400d8677073a 0x6e095816b03f6 0x4dc00d80ed00b1) (w 0x4ac03f81a10c0a 0x150401181110226 0x4ac0d0816b0426 0x9603b85d08037))) (q (q (w 0x1b3429e40278002 0x17640fd8213017a 0x175402e81b901d6 0x5c1ac801b0a9e) (w 0xc00380230bba 0x173200bc0770002 0x1144289863f093a 0xd641e685d90826)) (q (w 0x8c2ee854f00ba 0x1efc0dc816b047e 0x1dc00b82150e12 0x401281a10002) (w 0x3fc35c817e802f 0x1dc007401b8256 0x1c343c38007001f 0x1a5c0a681d903aa)))) (q (q (q (w 0x8e105800103ea 0x400381af001d 0x173413985ce801f 0x4fa012c0770bb2) (w 0xd64081402980ee 0x17642ee85cd0a9e 0x1eec22c839d00ee 0x401283310052)) (q (w 0x3c0d78193004e 0x96061802300fa 0x2cc20f80990041 0xa603b85d48043) (w 0xa3c0078021004a 0x30c011820b0002 0x9600080288043 0x1f14077805d0179))) (q (w 0x153c1ac85cd003a 0x1dc2ee85cf033a 0x9401380010186 0x843b4829304be) (w 0x82c061802300fa 0x7402e8740803b 0x8414981e1032e 0x1d8416))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12953542839),(1,9335169500119775436897),(3,136352395354232),(5,192),(6,6752296554381175873682),(7,74961887187676260501676064),(8,30),(9,16107307089),(10,7121267467401432932385),(11,106115154436269),(12,101167351849095),(13,4868350298463297330203047931003019),(14,8486371569251938328737),(17,7121267470701243318304),(19,12953509984),(23,1040432681274720431),(25,2064566),(46,1974465),(48,240186966941090537341242687500),(50,846779546699481258),(57,1139544860908789941),(59,59),(64,828762948898177171),(71,76473745438471547291828399),(73,76473708756678421285118124),(74,102266662387880),(78,76472970675220451356410024),(79,55),(94,131951059804241),(107,8892199938872944361518),(127,1121515066753458342),(129,34155991763780352463994912),(132,99515601338502),(139,1917155),(171,10201784459),(172,1040432681274704047),(192,869296994946244777),(202,74962256293718160435437736),(203,103916131229862),(212,911196411325873973292039536657),(219,990908479811305618),(222,869295345544462493),(224,7121285487298574753916),(260,2028399433919380983149711151349784),(270,1491118),(362,69823878667341090608521391),(403,1135039055613829232),(443,1058449279075868826),(505,1135039063399170220),(545,8633913992245169733770),(563,36574286124867380446691360),(565,3481969),(597,1139544860908855483),(638,102816753819802),(664,1134986279055695888),(672,16644243545),(703,76473413397078220452782240),(712,1139540462862344379),(738,16107618416),(789,828762948495417479),(811,136351656386614),(816,16980418748),(827,1044962120432017583),(830,1523886),(872,8412526042313250930856),(884,36574286156395326617550880),(887,1121530462130938039),(922,34156139337730741036646417),(928,9187577558973266985127),(931,34155991763778151360233489),(939,1491040),(949,1523894),(950,6936818046562150334610),(962,9334894774494990540970),(973,9335151511563211866284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 5 s1779136 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0xfcc15382eb036d 0x61401c8117079e 0x6c01a8003032a 0x18ac04c810901fe) (w 0x8c0868027002e 0x5640d780810186 0xe105801d0256 0x1ba42988747064d)) (q (w 0x9c0038541017a 0x6a42924007873a 0x130423580770b9a 0x1bbc19880bd06d6) (w 0xe741e2845b000e 0x7c22186770736 0x22c0ab800d0032 0x45416a80270002))) (q (q (w 0x7640d781930102 0x30c0118003005e 0x740958159035a 0x1d0400740038416) (w 0x540cb81e105aa 0x6f406b8299052a 0x5f408a820b0006 0x252001c027002e)) (q (w 0xc00b80010302 0xc000867c8007 0x9ec2db800b0003 0x4443c240038022) (w 0x171402e800a800f 0x94c330809c801b 0x140048058801f 0x2c000876a800b)))) (q (q (q (w 0x560ee80728013 0x5e291804b0b6d 0xdda00cc7350a45 0x94c255879b0692) (w 0x5b4104401b835e 0x119c09e80610e6a 0x16f42e38523002e 0x27c3ab81030afa)) (q (w 0xa040088003001a 0x27c32b40038002 0x3c404880030023 0xd4405b80c30002) (w 0x27c00c87568007 0x16441e98011001a 0x64c00080130006 0x15fc06181cd035a))) (q (q (w 0x76411c841f0826 0x3c00d81af04a6 0xd2400a4003834e 0x2ac3b6400d89fa) (w 0x63c03180f1000a 0x1b440a581410816 0x7040ae8093001a 0xa4c14b808f00ca)) (q (w 0x198422280010006 0x54c003400384a6 0x872001c0010006 0xcc00580030002) (w 0x580010012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 5 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h31 h55 h57 h59 h61 h95 h97 h109 h111 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have good : Claims4 f s1779136 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1410,Z2898,(R (R Z4115 u107 107) u112 112)⟩,⟨Z522,Z1606,Z3489,Z522⟩,⟨(R u82 (R u65 Z866 65) 82),Z2028,Z3862,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u31 Z1140 31),(R u98 (R u82 Z2583 82) 98),Z3986,(R u31 Z1140 31)⟩⟩,⟨⟨(R u65 Z130 65),Z1437,(R Z3013 u121 121),(R u65 Z130 65)⟩,⟨Z617,(R u98 Z1735 98),Z3620,Z617⟩,⟨Z949,(R u34 Z2128 34),Z3900,Z949⟩,⟨Z1210,Z2653,(R Z4022 u103 103),Z1210⟩⟩,⟨⟨Z244,Z1504,(R (R Z3122 u123 123) u128 128),Z244⟩,⟨(R Z746 u47 47),(R u98 Z1827 98),Z3761,(R Z746 u47 47)⟩,⟨(R u82 Z998 82),Z2242,(R Z3929 u107 107),(R u82 Z998 82)⟩,⟨Z1256,(R (R Z2724 u55 55) u61 61),Z4044,Z1256⟩⟩,⟨⟨Z377,Z1539,Z3317,Z377⟩,⟨Z794,(R u98 Z1932 98),Z3827,Z794⟩,⟨Z1069,(R u109 Z2365 109),(R Z3966 u79 79),Z1069⟩,⟨(R u82 Z1332 82),Z2783,(R Z4067 u103 103),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1415,(R (R Z2909 u119 119) u128 128),(R Z4137 u112 112)⟩,⟨(R Z559 u79 79),(R Z1632 u64 64),Z3500,(R Z559 u79 79)⟩,⟨(R u82 Z903 82),(R (R Z2061 u103 103) u112 112),Z3868,(R u82 Z903 82)⟩,⟨(R Z1176 u95 95),Z2597,(R Z3996 u107 107),(R Z1176 u95 95)⟩⟩,⟨⟨(R Z191 u66 66),Z1444,Z3085,(R Z191 u66 66)⟩,⟨(R u109 Z653 109),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3641,(R u109 Z653 109)⟩,⟨Z960,(R u98 Z2160 98),(R Z3906 u103 103),Z960⟩,⟨Z1214,Z2680,Z4027,Z1214⟩⟩,⟨⟨Z300,Z1520,Z3196,Z300⟩,⟨Z781,(R u98 Z1839 98),Z3774,Z781⟩,⟨(R u82 Z1009 82),(R u111 (R u109 Z2306 109) 111),(R Z3940 u79 79),(R u82 Z1009 82)⟩,⟨(R Z1285 u121 121),(R (R Z2747 u119 119) u125 125),Z4049,(R Z1285 u121 121)⟩⟩,⟨⟨Z405,Z1552,Z3333,Z405⟩,⟨Z814,(R u98 Z1943 98),Z3831,Z814⟩,⟨Z1076,(R (R Z2459 u47 47) u64 64),(R (R Z3972 u79 79) u112 112),Z1076⟩,⟨Z1369,Z2794,Z4072,Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1425,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4146⟩,⟨Z565,Z1649,Z3601,Z565⟩,⟨(R u82 Z910 82),(R u57 Z2074 57),Z3876,(R u82 Z910 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2620 u55 55) u59 59),Z4008,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),Z1479,(R (R Z3096 u59 59) u64 64),(R u65 Z226 65)⟩,⟨Z671,Z1754,Z3683,Z671⟩,⟨Z966,Z2223,Z3917,Z966⟩,⟨Z1218,Z2691,Z4033,Z1218⟩⟩,⟨⟨Z318,Z1529,(R (R Z3200 u61 61) u64 64),Z318⟩,⟨Z785,Z1855,Z3789,Z785⟩,⟨Z1038,Z2329,Z3946,Z1038⟩,⟨(R u18 Z1306 18),(R (R Z2752 u119 119) u125 125),(R Z4056 u112 112),(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z446 65),(R u63 (R u31 Z1563 31) 63),Z3341,(R u65 Z446 65)⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z1982 u47 47) u55 55),Z3837,(R (R Z825 u79 79) u112 112)⟩,⟨(R u82 Z1107 82),(R u57 Z2499 57),(R Z3976 u79 79),(R u82 Z1107 82)⟩,⟨(R Z1388 u95 95),Z2804,Z4077,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1429,Z2977,(R u65 Z126 65)⟩,⟨Z598,(R (R Z1657 u95 95) u128 128),Z3614,Z598⟩,⟨Z917,(R u34 Z2119 34),Z3895,Z917⟩,⟨Z1192,(R (R Z2645 u119 119) u123 123),Z4017,Z1192⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1496 u95 95) u125 125),Z3117,(R u65 Z233 65)⟩,⟨Z713,(R u34 Z1800 34),Z3745,Z713⟩,⟨(R u18 Z981 18),Z2235,Z3922,(R u18 Z981 18)⟩,⟨Z1226,Z2697,(R Z4039 u107 107),Z1226⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1534,Z3222,(R (R Z348 u79 79) u103 103)⟩,⟨Z790,(R (R Z1901 u97 97) u103 103),Z3805,Z790⟩,⟨Z1058,Z2345,(R Z3962 u79 79),Z1058⟩,⟨(R u82 Z1323 82),Z2762,Z4061,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z509 u66 66),(R u63 (R u31 Z1571 31) 63),Z3458,(R Z509 u66 66)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2019,Z3858,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1115 82),Z2541,Z3981,(R u82 Z1115 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2881 u55 55) u64 64),(R Z4107 u103 103),(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1412,Z2901,(R Z4117 u107 107)⟩,⟨Z525,(R u31 Z1609 31),Z3491,Z525⟩,⟨(R u18 (R Z900 u2 2) 18),Z2031,Z3863,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1156,(R u98 (R u82 Z2586 82) 98),Z3987,Z1156⟩⟩,⟨⟨Z173,Z1438,(R Z3015 u121 121),Z173⟩,⟨Z618,(R u98 Z1736 98),Z3632,Z618⟩,⟨Z950,(R u98 Z2151 98),Z3901,Z950⟩,⟨Z1211,Z2664,(R Z4023 u107 107),Z1211⟩⟩,⟨⟨(R Z270 u2 2),Z1510,(R Z3123 u128 128),(R Z270 u2 2)⟩,⟨Z777,(R u98 Z1828 98),Z3762,Z777⟩,⟨(R u82 Z999 82),Z2265,(R Z3931 u112 112),(R u82 Z999 82)⟩,⟨Z1262,(R (R Z2726 u55 55) u61 61),Z4045,Z1262⟩⟩,⟨⟨Z388,Z1540,Z3327,Z388⟩,⟨Z795,(R u98 Z1937 98),Z3828,Z795⟩,⟨Z1072,Z2453,(R Z3967 u79 79),Z1072⟩,⟨Z1337,Z2787,(R Z4068 u107 107),Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1421,(R (R Z2910 u119 119) u128 128),(R Z4139 u112 112)⟩,⟨(R (R Z560 u79 79) u107 107),Z1643,Z3546,(R (R Z560 u79 79) u107 107)⟩,⟨(R u82 Z906 82),(R (R Z2062 u103 103) u112 112),Z3873,(R u82 Z906 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2615 u55 55) u59 59),(R Z4000 u112 112),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z194,Z1446,(R (R Z3092 u59 59) u64 64),Z194⟩,⟨(R u109 Z654 109),Z1746,Z3661,(R u109 Z654 109)⟩,⟨Z961,(R (R Z2193 u47 47) u59 59),(R Z3909 u112 112),Z961⟩,⟨Z1215,Z2681,Z4028,Z1215⟩⟩,⟨⟨Z309,Z1521,Z3197,Z309⟩,⟨Z782,(R u98 Z1840 98),Z3784,Z782⟩,⟨(R u82 Z1011 82),(R u109 Z2311 109),Z3943,(R u82 Z1011 82)⟩,⟨(R Z1286 u121 121),(R (R Z2748 u119 119) u125 125),Z4050,(R Z1286 u121 121)⟩⟩,⟨⟨(R u65 Z434 65),(R u63 (R u31 Z1557 31) 63),Z3335,(R u65 Z434 65)⟩,⟨Z815,(R u98 Z1948 98),Z3832,Z815⟩,⟨(R u18 Z1087 18),(R (R Z2460 u47 47) u64 64),(R Z3973 u79 79),(R u18 Z1087 18)⟩,⟨Z1370,Z2799,Z4073,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1426,Z2965,Z4150⟩,⟨Z588,(R (R Z1654 u95 95) u128 128),Z3602,Z588⟩,⟨(R u82 Z912 82),(R u57 Z2080 57),Z3878,(R u82 Z912 82)⟩,⟨Z1182,(R (R Z2641 u119 119) u123 123),Z4010,Z1182⟩⟩,⟨⟨(R u65 Z227 65),Z1490,Z3111,(R u65 Z227 65)⟩,⟨Z690,Z1763,Z3716,Z690⟩,⟨Z967,Z2229,Z3918,Z967⟩,⟨Z1222,Z2693,Z4034,Z1222⟩⟩,⟨⟨Z329,Z1530,(R (R Z3201 u61 61) u64 64),Z329⟩,⟨Z786,(R Z1874 u45 45),Z3791,Z786⟩,⟨Z1051,Z2341,(R Z3952 u112 112),Z1051⟩,⟨(R u82 Z1316 82),Z2753,Z4058,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z449 65),(R u63 (R u31 Z1566 31) 63),Z3380,(R u65 Z449 65)⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z1983 u47 47) u55 55),Z3839,(R (R Z827 u79 79) u112 112)⟩,⟨(R u82 Z1108 82),Z2511,(R Z3977 u79 79),(R u82 Z1108 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2805,Z4078,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1430,Z2978,(R u65 Z127 65)⟩,⟨Z604,(R u34 (R u1 Z1666 1) 34),Z3616,Z604⟩,⟨Z935,(R u34 Z2122 34),Z3896,Z935⟩,⟨Z1201,(R (R Z2646 u119 119) u123 123),Z4018,Z1201⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1497 u95 95) u125 125),(R (R Z3118 u123 123) u128 128),(R u65 Z237 65)⟩,⟨Z720,(R u34 Z1803 34),Z3758,Z720⟩,⟨(R u18 Z983 18),Z2236,Z3923,(R u18 Z983 18)⟩,⟨Z1229,Z2699,(R Z4041 u112 112),Z1229⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1535,(R (R Z3225 u125 125) u128 128),(R (R Z350 u79 79) u103 103)⟩,⟨Z791,Z1905,Z3806,Z791⟩,⟨Z1063,(R Z2354 u45 45),(R Z3963 u79 79),Z1063⟩,⟨(R u82 Z1325 82),Z2767,Z4063,(R u82 Z1325 82)⟩⟩,⟨⟨(R Z510 u66 66),(R u63 (R u31 Z1572 31) 63),Z3463,(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2020,Z3859,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1120 82),(R u34 (R u18 Z2551 18) 34),Z3982,(R u82 Z1120 82)⟩,⟨Z1394,(R (R Z2883 u55 55) u64 64),(R Z4109 u103 103),Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1413,(R (R Z2906 u119 119) u128 128),(R Z4122 u107 107)⟩,⟨Z541,(R u31 Z1611 31),Z3493,Z541⟩,⟨(R u82 Z901 82),Z2056,Z3864,(R u82 Z901 82)⟩,⟨Z1158,(R u98 (R u82 Z2587 82) 98),Z3988,Z1158⟩⟩,⟨⟨Z174,Z1439,(R Z3016 u121 121),Z174⟩,⟨Z650,(R u98 Z1737 98),Z3633,Z650⟩,⟨Z951,(R u98 Z2154 98),Z3902,Z951⟩,⟨Z1212,Z2665,(R Z4025 u112 112),Z1212⟩⟩,⟨⟨(R Z296 u66 66),Z1516,Z3177,(R Z296 u66 66)⟩,⟨Z778,(R u98 Z1836 98),Z3763,Z778⟩,⟨(R u82 Z1000 82),Z2269,Z3933,(R u82 Z1000 82)⟩,⟨Z1264,Z2733,Z4046,Z1264⟩⟩,⟨⟨Z402,Z1541,Z3328,Z402⟩,⟨Z796,(R u98 Z1938 98),Z3829,Z796⟩,⟨Z1074,(R (R Z2456 u47 47) u64 64),(R (R Z3969 u79 79) u103 103),Z1074⟩,⟨Z1341,Z2788,(R Z4070 u112 112),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1423,(R (R (R u57 Z2933 57) u59 59) u61 61),Z4142⟩,⟨(R (R Z561 u79 79) u107 107),Z1644,Z3553,(R (R Z561 u79 79) u107 107)⟩,⟨(R u82 Z907 82),Z2064,Z3874,(R u82 Z907 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2616 u55 55) u59 59),Z4002,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z207 1),Z1447,(R (R Z3093 u59 59) u64 64),(R u1 Z207 1)⟩,⟨(R u109 Z663 109),Z1751,Z3670,(R u109 Z663 109)⟩,⟨Z962,(R (R Z2195 u47 47) u59 59),Z3911,Z962⟩,⟨Z1216,Z2682,Z4030,Z1216⟩⟩,⟨⟨Z310,Z1527,(R (R Z3198 u61 61) u64 64),Z310⟩,⟨Z783,(R u98 Z1841 98),Z3786,Z783⟩,⟨Z1021,(R u111 (R u109 Z2317 109) 111),Z3944,Z1021⟩,⟨Z1288,(R Z2749 u119 119),(R Z4053 u103 103),Z1288⟩⟩,⟨⟨(R u65 Z440 65),(R u63 (R u31 Z1560 31) 63),Z3337,(R u65 Z440 65)⟩,⟨Z817,(R u98 Z1950 98),Z3833,Z817⟩,⟨(R u18 Z1095 18),(R Z2461 u64 64),(R Z3974 u79 79),(R u18 Z1095 18)⟩,⟨Z1375,Z2801,Z4074,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1427,(R u57 Z2966 57),Z4152⟩,⟨Z590,(R (R Z1655 u95 95) u128 128),Z3609,Z590⟩,⟨(R u82 Z914 82),(R u109 Z2097 109),Z3879,(R u82 Z914 82)⟩,⟨Z1189,(R (R Z2642 u119 119) u123 123),Z4014,Z1189⟩⟩,⟨⟨(R u65 Z231 65),(R Z1494 u95 95),Z3112,(R u65 Z231 65)⟩,⟨Z697,Z1764,Z3719,Z697⟩,⟨Z970,Z2230,(R Z3919 u79 79),Z970⟩,⟨Z1223,Z2695,Z4035,Z1223⟩⟩,⟨⟨Z332,Z1532,Z3220,Z332⟩,⟨Z787,(R Z1877 u45 45),Z3801,Z787⟩,⟨Z1053,Z2342,Z3954,Z1053⟩,⟨(R u82 Z1319 82),Z2755,Z4059,(R u82 Z1319 82)⟩⟩,⟨⟨Z471,(R u63 (R u31 Z1568 31) 63),Z3395,Z471⟩,⟨(R u18 (R u1 Z833 1) 18),Z2011,Z3840,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1109 82),(R (R Z2538 u97 97) u121 121),(R Z3979 u79 79),(R u82 Z1109 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2859,Z4088,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1432,Z3003,(R u65 Z128 65)⟩,⟨Z614,(R u34 (R u1 Z1669 1) 34),Z3618,Z614⟩,⟨Z938,(R u34 Z2125 34),(R Z3897 u79 79),Z938⟩,⟨Z1202,Z2647,Z4019,Z1202⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1499 u95 95) u125 125),(R (R Z3119 u123 123) u128 128),(R u65 Z238 65)⟩,⟨Z722,(R u34 Z1810 34),Z3759,Z722⟩,⟨(R u18 Z985 18),Z2240,Z3924,(R u18 Z985 18)⟩,⟨Z1231,(R (R Z2721 u55 55) u61 61),Z4042,Z1231⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1536,(R (R Z3226 u125 125) u128 128),(R (R Z351 u79 79) u103 103)⟩,⟨Z792,(R u34 Z1911 34),Z3823,Z792⟩,⟨Z1064,(R u109 Z2361 109),(R Z3964 u79 79),Z1064⟩,⟨(R u82 Z1329 82),Z2768,Z4064,(R u82 Z1329 82)⟩⟩,⟨⟨Z512,(R u63 (R u31 Z1573 31) 63),Z3467,Z512⟩,⟨(R u82 (R u65 Z862 65) 82),Z2021,Z3860,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1129,(R u34 (R u18 Z2560 18) 34),Z3983,Z1129⟩,⟨Z1404,(R (R Z2884 u55 55) u64 64),(R Z4110 u103 103),Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1414,(R (R Z2907 u119 119) u128 128),(R Z4134 u112 112)⟩,⟨Z546,(R u31 Z1614 31),Z3496,Z546⟩,⟨(R u82 Z902 82),(R (R Z2059 u103 103) u112 112),Z3866,(R u82 Z902 82)⟩,⟨Z1167,Z2594,(R Z3994 u103 103),Z1167⟩⟩,⟨⟨(R Z190 u66 66),Z1440,Z3071,(R Z190 u66 66)⟩,⟨Z652,(R u98 Z1739 98),Z3635,Z652⟩,⟨Z952,(R u98 Z2157 98),Z3903,Z952⟩,⟨Z1213,Z2678,Z4026,Z1213⟩⟩,⟨⟨(R Z298 u66 66),Z1519,Z3195,(R Z298 u66 66)⟩,⟨Z780,(R u98 Z1837 98),Z3764,Z780⟩,⟨(R u82 Z1007 82),(R (R Z2271 u107 107) u112 112),Z3938,(R u82 Z1007 82)⟩,⟨Z1273,Z2736,Z4048,Z1273⟩⟩,⟨⟨Z403,Z1551,Z3331,Z403⟩,⟨Z797,(R u98 Z1942 98),Z3830,Z797⟩,⟨Z1075,(R (R Z2458 u47 47) u64 64),(R (R Z3970 u79 79) u107 107),Z1075⟩,⟨(R u31 Z1342 31),Z2793,Z4071,(R u31 Z1342 31)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1424,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4144⟩,⟨(R (R Z563 u79 79) u107 107),Z1646,Z3582,(R (R Z563 u79 79) u107 107)⟩,⟨(R u82 Z909 82),(R u57 Z2067 57),Z3875,(R u82 Z909 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2619 u55 55) u59 59),Z4006,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z213 1),Z1478,(R (R Z3094 u59 59) u64 64),(R u1 Z213 1)⟩,⟨(R u109 Z664 109),Z1752,Z3680,(R u109 Z664 109)⟩,⟨Z963,(R (R Z2196 u47 47) u59 59),Z3914,Z963⟩,⟨Z1217,Z2690,Z4032,Z1217⟩⟩,⟨⟨Z315,Z1528,(R (R Z3199 u61 61) u64 64),Z315⟩,⟨Z784,Z1852,Z3787,Z784⟩,⟨Z1023,(R (R u109 Z2327 109) u125 125),Z3945,Z1023⟩,⟨(R u18 Z1299 18),(R (R Z2750 u119 119) u125 125),(R Z4054 u107 107),(R u18 Z1299 18)⟩⟩,⟨⟨(R u65 Z443 65),(R u63 (R u31 Z1562 31) 63),Z3339,(R u65 Z443 65)⟩,⟨Z820,(R (R Z1979 u47 47) u55 55),Z3835,Z820⟩,⟨(R u82 Z1103 82),Z2488,(R Z3975 u79 79),(R u82 Z1103 82)⟩,⟨Z1381,Z2802,Z4075,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1428,(R u57 Z2972 57),Z4164⟩,⟨Z592,(R (R Z1656 u95 95) u128 128),Z3613,Z592⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R Z2114 u97 97) u107 107) u121 121),Z3881,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1190,(R Z2644 u123 123),Z4016,Z1190⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1495 u95 95) u125 125),Z3113,(R u65 Z232 65)⟩,⟨Z701,(R (R (R Z1794 u97 97) u103 103) u107 107),Z3721,Z701⟩,⟨(R u18 Z973 18),Z2233,Z3921,(R u18 Z973 18)⟩,⟨Z1225,Z2696,(R Z4038 u103 103),Z1225⟩⟩,⟨⟨(R Z347 u79 79),Z1533,Z3221,(R Z347 u79 79)⟩,⟨Z789,(R u109 Z1898 109),Z3803,Z789⟩,⟨Z1057,Z2343,(R Z3961 u79 79),Z1057⟩,⟨(R u82 Z1322 82),Z2757,Z4060,(R u82 Z1322 82)⟩⟩,⟨⟨Z497,(R u63 (R u31 Z1569 31) 63),Z3439,Z497⟩,⟨(R u18 (R u1 Z838 1) 18),Z2014,Z3854,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1113 82),(R (R Z2539 u97 97) u121 121),(R Z3980 u79 79),(R u82 Z1113 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2880 u55 55) u64 64),(R (R Z4105 u103 103) u112 112),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1433,Z3004,(R u65 Z129 65)⟩,⟨Z616,(R u34 (R Z1729 u2 2) 34),Z3619,Z616⟩,⟨Z948,(R u34 Z2126 34),Z3899,Z948⟩,⟨Z1203,Z2652,Z4020,Z1203⟩⟩,⟨⟨(R u65 Z239 65),Z1500,(R (R Z3120 u123 123) u128 128),(R u65 Z239 65)⟩,⟨(R u31 Z741 31),(R u98 Z1826 98),Z3760,(R u31 Z741 31)⟩,⟨(R u82 Z997 82),Z2241,Z3925,(R u82 Z997 82)⟩,⟨Z1235,(R (R Z2722 u55 55) u61 61),Z4043,Z1235⟩⟩,⟨⟨Z353,Z1538,(R (R Z3227 u125 125) u128 128),Z353⟩,⟨Z793,(R u34 Z1916 34),Z3826,Z793⟩,⟨Z1065,(R u109 Z2363 109),(R Z3965 u79 79),Z1065⟩,⟨(R u82 Z1331 82),Z2781,Z4065,(R u82 Z1331 82)⟩⟩,⟨⟨Z519,(R u31 Z1574 31),Z3488,Z519⟩,⟨(R u82 (R u65 Z864 65) 82),Z2025,Z3861,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u31 Z1134 31),(R u98 (R u82 Z2577 82) 98),Z3984,(R u31 Z1134 31)⟩,⟨Z1407,Z2897,(R Z4113 u103 103),Z1407⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=5) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 5 217 checked1 prog2 ready2)
