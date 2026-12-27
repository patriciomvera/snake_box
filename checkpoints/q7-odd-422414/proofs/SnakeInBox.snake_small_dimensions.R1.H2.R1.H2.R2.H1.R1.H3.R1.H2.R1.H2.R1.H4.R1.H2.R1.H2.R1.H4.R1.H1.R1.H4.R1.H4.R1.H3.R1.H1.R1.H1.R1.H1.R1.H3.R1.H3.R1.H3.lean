import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2577931 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 102816619602099) (lf 139103322218701) (lf 10940022812)) (node (lf 97316511015053) (lf 12685058205) (lf 136905372803241) (lf 12482797626)) (node (lf 119309428007049) (lf 129206509478091) (lf 139104933028083) (lf 131956428636256)) (node (lf 53328528777233) (lf 14564368595) (lf 778303) (lf 53328528777233))) (node (node (lf 13355786375) (lf 16443154611) (lf 6376087583) (lf 100066161770526)) (node (lf 10403094675) (lf 614467) (lf 129758144512170) (lf 14362001475)) (node (lf 87421711769739) (lf 44535523139599) (lf 1990839) (lf 131957099724906)) (node (lf 10847144904496058220550) (lf 119311441748119) (lf 3162419) (lf 10847144904496058220550))) (node (node (lf 13624254603) (lf 1515577) (lf 123709823844560) (lf 12215148598)) (node (lf 954862087250813074) (lf 1876181) (lf 7584211023) (lf 16912449603)) (node (lf 121506572230805) (lf 53331750412305) (lf 1121530463204868280) (lf 121506572230805)) (node (lf 15637881001) (lf 119311441764505) (lf 102264245534736) (lf 15637881001))) (node (node (lf 9731956875) (lf 103916399648939) (lf 495453140528185382) (lf 16912769148)) (node (lf 118208171532435) (lf 7047028745) (lf 132506990739632) (lf 128657222615126)) (node (lf 3468267126078467915790) (lf 132506252353737) (lf 139104664527069) (lf 3468267126078467915790)) (node (lf 11812552846) (lf 67626206978131) (lf 100065759117336) (lf 11812552846)))) (node (node (node (lf 1597575) (lf 133602810945683) (lf 139103053652125) (lf 113260167282716)) (node (lf 97316510998665) (lf 1135011022429913244) (lf 8855486620552901755048) (lf 12482986042)) (node (lf 7969822186296669536392) (lf 14027432139) (lf 139104933028021) (lf 15436914790)) (node (lf 417827) (lf 16443449557) (lf 8658067553) (lf 417827))) (node (node (lf 11208417415) (lf 12685058197) (lf 1843297) (lf 113260301500446)) (node (lf 14161207443) (lf 1663171) (lf 1941613) (lf 15033172035)) (node (lf 102815008776339) (lf 4058707078016750108686) (lf 1117025763931635894) (lf 133057014022256)) (node (lf 15503646887) (lf 14430134423) (lf 3260741) (lf 15503646887))) (node (node (lf 11476885643) (lf 12416639129) (lf 8634112179769926238370) (lf 1597603)) (node (lf 47830836387863) (lf 56630687948871) (lf 13503521126143666995278) (lf 123159127523406)) (node (lf 121508719730837) (lf 62128917192721) (lf 8389615675) (lf 121508719730837)) (node (lf 12550758539) (lf 136903762043081) (lf 9664413712) (lf 12550758539))) (node (node (lf 10671497359) (lf 103366643826858) (lf 15638257831) (lf 113261912113206)) (node (lf 6715326495144419672198) (lf 13490512009) (lf 67627817787443) (lf 138552827412566)) (node (lf 10671571094) (lf 8265082710607389065360) (lf 139104597409980) (lf 10671571094)) (node (lf 1450153) (lf 4501428942383386017818) (lf 113259898847256) (lf 1450153)))) (node (node (node (lf 1335443) (lf 6863008549520194945170) (lf 1135030266232406172) (lf 15369207836)) (node (lf 792713258540826760) (lf 12685090993) (lf 59930565173323) (lf 126456320278586)) (node (lf 32437673631771) (lf 14832771277) (lf 9298262528114529304756) (lf 16242221170)) (node (lf 1859747) (lf 16443416725) (lf 3162371) (lf 1859747))) (node (node (lf 92919001325703) (lf 279253966913945638) (lf 4722803383716721328160) (lf 15369224222)) (node (lf 10182981059645553156114) (lf 1646787) (lf 139104127639757) (lf 15436636262)) (node (lf 837756402579759242) (lf 113813078204559) (lf 576527280542253112) (lf 138554706460786)) (node (lf 11879653543) (lf 53332287348821) (lf 3285391) (lf 11879653543))) (node (node (lf 86321394720907) (lf 12416524441) (lf 1876195) (lf 15033720928)) (node (lf 100615582834835) (lf 113812943986823) (lf 4722875450107926216752) (lf 131955220676686)) (node (lf 990895282651873428) (lf 123709085573321) (lf 8255266907) (lf 990895282651873428)) (node (lf 1053944578863022218) (lf 136904298930377) (lf 128652524994576) (lf 1053944578863022218))) (node (node (lf 113810124955787) (lf 1548349) (lf 127008828350631) (lf 12214640694)) (node (lf 7896026205551422750854) (lf 15638143177) (lf 549502933931802674) (lf 15704342618)) (node (lf 18144022470681) (lf 50033618231379) (lf 1056879) (lf 18144022470681)) (node (lf 1974449) (lf 68725987057755) (lf 15369175064) (lf 1974449)))) (node (node (node (lf 2617368583) (lf 7852171315) (lf 6510338127) (lf 133051376877596)) (node (lf 936845489248239752) (lf 1540272) (lf 130307900334251) (lf 136351925076026)) (node (lf 32437673615371) (lf 14832738445) (lf 2040023) (lf 131956831289446)) (node (lf 1876137) (lf 423386749323591702) (lf 3277077) (lf 1876137))) (node (node (lf 900812294652559497) (lf 12416639143) (lf 123709823844560) (lf 133051511095326)) (node (lf 117108525670547) (lf 1745097) (lf 1135037413930598604) (lf 16107724912)) (node (lf 33537319477275) (lf 114363102445710) (lf 16712016057) (lf 33537319477275)) (node (lf 12416589993) (lf 66526426882073) (lf 85771570872336) (lf 12416589993))) (node (node (lf 1171471) (lf 1531963) (lf 1892455) (lf 15704809578)) (node (lf 118208171548823) (lf 127007486173319) (lf 132507057856689) (lf 14362034262)) (node (lf 2287540397372235497486) (lf 132505178595473) (lf 4722929499901061333084) (lf 2287540397372235497486)) (node (lf 11879637135) (lf 8265118743802991411352) (lf 138548129792016) (lf 11879637135))) (node (node (lf 13892706439) (lf 16980091067) (lf 66528037642343) (lf 131953610063926)) (node (lf 84122774184073) (lf 50033081294923) (lf 1099011914909499570) (lf 16912449626)) (node (lf 53328528793625) (lf 963886882651390098) (lf 1007711) (lf 53328528793625)) (node (lf 16174686353) (lf 68725987057749) (lf 133051108442136) (lf 16174686353))))) (node (node (node (node (lf 1138823) (lf 100617462112403) (lf 123709890863261) (lf 100066027552796)) (node (lf 114908697059469) (lf 16980091061) (lf 132506789159081) (lf 13087752250)) (node (lf 828746454143238280) (lf 129206509461643) (lf 139104664576213) (lf 133055940280416)) (node (lf 53328528744465) (lf 14832804051) (lf 576527829895462974) (lf 53328528744465))) (node (node (lf 10134610055) (lf 12685090997) (lf 6376054863) (lf 102265185058846)) (node (lf 12013707411) (lf 680003) (lf 1062978719843958954) (lf 14362894422)) (node (lf 102815008792731) (lf 4058707078566841499718) (lf 1892567) (lf 133056611369066)) (node (lf 12282306727) (lf 14564384967) (lf 3309875) (lf 12282306727))) (node (node (lf 10403045515) (lf 66524279136281) (lf 1859683) (lf 12482723875)) (node (lf 954862087519248530) (lf 1026937276964864194) (lf 7449960551) (lf 16913031292)) (node (lf 103914386186381) (lf 62127843434513) (lf 8389615731) (lf 103914386186381)) (node (lf 15637749897) (lf 123709622509769) (lf 13087408144) (lf 15637749897))) (node (node (lf 87420906365063) (lf 103916399583387) (lf 495452590436827174) (lf 102266795671606)) (node (lf 100615985488007) (lf 14027399367) (lf 132506990543024) (lf 131955757547606)) (node (lf 87421577519247) (lf 123709085524113) (lf 139104664395965) (lf 87421577519247)) (node (lf 11812520078) (lf 4501428942933745877066) (lf 102264782405656) (lf 11812520078)))) (node (node (node (lf 1204363) (lf 102816619585683) (lf 1135030266232471756) (lf 117658213859356)) (node (lf 114908697043081) (lf 4228341815) (lf 9150634525732254580904) (lf 123157785346106)) (node (lf 972878684850667656) (lf 14832738507) (lf 139104664330421) (lf 15704342629)) (node (lf 1368227) (lf 14564368533) (lf 8658034801) (lf 1368227))) (node (node (lf 13355901063) (lf 16443220149) (lf 4722803383716721393744) (lf 117658348077086)) (node (lf 12013756563) (lf 1728707) (lf 68727060930667) (lf 15033983072)) (node (lf 102815008776331) (lf 114912858300615) (lf 2039929) (lf 136355548954736)) (node (lf 15503515783) (lf 14430036119) (lf 3342667) (lf 15503515783))) (node (node (lf 13624369291) (lf 16711622839) (lf 8929260084949279064226) (lf 13825761358)) (node (lf 47832447000599) (lf 47834057990151) (lf 1974385) (lf 15369617486)) (node (lf 121508719730829) (lf 123709085573325) (lf 8255332459) (lf 121508719730829)) (node (lf 15772115115) (lf 119311441666201) (lf 123154966773776) (lf 15772115115))) (node (node (lf 113810124972175) (lf 103366643826842) (lf 128108608413863) (lf 117659958689846)) (node (lf 7896026205551489900690) (lf 14564335817) (lf 64329148424243) (lf 15033172058)) (node (lf 10671571086) (lf 8855378520966094717072) (lf 139104597278908) (lf 10671571086)) (node (lf 11879653521) (lf 1810525) (lf 117657945423896) (lf 11879653521)))) (node (node (node (lf 1597587) (lf 8929061901273753084066) (lf 1135028616360984732) (lf 126454307012636)) (node (lf 936828446616682632) (lf 12617973936) (lf 4501501009324950700074) (lf 128655343566906)) (node (lf 50029859676187) (lf 15906513101) (lf 9298276040562678857908) (lf 16644874360)) (node (lf 1384611) (lf 9003002018649834406036) (lf 3187075) (lf 1384611))) (node (node (lf 92919001391241) (lf 279253966913945622) (lf 4722803383716452892704) (lf 126454441230366)) (node (lf 86321931657363) (lf 1679555) (lf 139104396091597) (lf 15704342595)) (node (lf 837755303000948874) (lf 114363102478534) (lf 576527279736946744) (lf 138555109113976)) (node (lf 12416524455) (lf 53332287348809) (lf 3309941) (lf 12416524455))) (node (node (lf 112710479126669) (lf 16711622825) (lf 1908965) (lf 1876131)) (node (lf 118207768879251) (lf 118210990497927) (lf 4722875450107926020144) (lf 133054732320846)) (node (lf 990895282651873420) (lf 132505178595529) (lf 8255266875) (lf 990895282651873420)) (node (lf 3020251149) (lf 123709622395033) (lf 131951059927056) (lf 3020251149))) (node (node (lf 13892706443) (lf 68723570860061) (lf 15503777959) (lf 15369420854)) (node (lf 1253401) (lf 14564270217) (lf 549502383035138098) (lf 16107044954)) (node (lf 18144022470673) (lf 63228026216531) (lf 1056863) (lf 18144022470673)) (node (lf 16174686353) (lf 53332555816989) (lf 126454038577176) (lf 16174686353)))) (node (node (node (lf 9597689991) (lf 12416622771) (lf 6510338079) (lf 136349911810076)) (node (lf 1204243) (lf 1507504) (lf 130307900137643) (lf 138550948364346)) (node (lf 50029859659787) (lf 15906480269) (lf 2039991) (lf 133056342933606)) (node (lf 1876149) (lf 423386749323493398) (lf 3293461) (lf 1876149))) (node (node (lf 2885787659) (lf 12416639127) (lf 15101296856) (lf 136350046027806)) (node (lf 99516339658901) (lf 1876169) (lf 1135039063399366860) (lf 16241942642)) (node (lf 51129505521691) (lf 113813011087502) (lf 16711884985) (lf 51129505521691)) (node (lf 11879653513) (lf 66526963769369) (lf 86871082516496) (lf 11879653513))) (node (node (lf 43431850270727) (lf 4501284810151336230938) (lf 61029808136231) (lf 16107462768)) (node (lf 100615582834823) (lf 7896134315035445444742) (lf 132507057660081) (lf 123159664394326)) (node (lf 3468267126628559306774) (lf 132506252353741) (lf 4722929499901061333052) (lf 3468267126628559306774)) (node (lf 11476983951) (lf 9150593986187843240088) (lf 85772107743256) (lf 11476983951))) (node (node (lf 13892837519) (lf 103916399665309) (lf 136905372803303) (lf 133053121708086)) (node (lf 101715094462613) (lf 58829979639883) (lf 2007157) (lf 15369764960)) (node (lf 53328528793617) (lf 1089987672217763986) (lf 1007679) (lf 53328528793617)) (node (lf 1466419) (lf 68725987057693) (lf 136349643374616) (lf 1466419))))) (node (node (node (node (lf 1204359) (lf 102816485367955) (lf 139103322218653) (lf 102265050841116)) (node (lf 97316511015049) (lf 16980091037) (lf 136904835670185) (lf 113262180548666)) (node (lf 972861642219094152) (lf 927853687049044106) (lf 139104664576181) (lf 136354475212896)) (node (lf 319523) (lf 14295916693) (lf 8658067577) (lf 319523))) (node (node (lf 11208351879) (lf 12416622741) (lf 6376054815) (lf 10603749406)) (node (lf 10403111059) (lf 811075) (lf 129758144315562) (lf 737347)) (node (lf 102814874558611) (lf 4058707078566841499662) (lf 1892535) (lf 136355146301546)) (node (lf 11342766215) (lf 14564384919) (lf 3350935) (lf 11342766215))) (node (node (lf 11476787339) (lf 12416639157) (lf 63229100089443) (lf 12483584058)) (node (lf 1237015) (lf 1630279) (lf 7449960527) (lf 117661569302606)) (node (lf 121508719730843) (lf 53331750395921) (lf 8389615723) (lf 121508719730843)) (node (lf 1400875) (lf 136904298930391) (lf 113259361976336) (lf 1400875))) (node (node (lf 9731956871) (lf 102816351084699) (lf 128108608643271) (lf 12214362166)) (node (lf 118208171532423) (lf 14564270279) (lf 132506722107568) (lf 133055269191766)) (node (lf 87421510402190) (lf 132505178546321) (lf 139104127525053) (lf 87421510402190)) (node (lf 11409866894) (lf 4501428942933745877018) (lf 10201096216) (lf 11409866894)))) (node (node (node (lf 1335435) (lf 133603213631667) (lf 1008927826794610844) (lf 10469720092)) (node (lf 114910844559501) (lf 4228341791) (lf 9150666052578913616040) (lf 12483076154)) (node (lf 972878684850651272) (lf 15906480331) (lf 9298276040563618513076) (lf 15705350250)) (node (lf 1400995) (lf 16443482325) (lf 8658034785) (lf 1400995))) (node (node (lf 13356032135) (lf 1499191) (lf 3579091739248066953248) (lf 10603937822)) (node (lf 14161240211) (lf 1859779) (lf 139104396091627) (lf 1876163)) (node (lf 711654513434574986) (lf 114912858300559) (lf 576527280542384216) (lf 138554572243056)) (node (lf 8486322021408760414342) (lf 972895731106496662) (lf 3318163) (lf 8486322021408760414342))) (node (node (lf 13624500363) (lf 12416622745) (lf 8929278099347788546210) (lf 14362632278)) (node (lf 47832447049751) (lf 118211393167559) (lf 62129856946257) (lf 126457662455886)) (node (lf 846763051944411276) (lf 132505178595533) (lf 8255332443) (lf 846763051944411276)) (node (lf 15771984011) (lf 136904298930389) (lf 15369109520) (lf 15771984011))) (node (node (lf 13892722831) (lf 103366643761306) (lf 15504007367) (lf 12214550582)) (node (lf 7896026202252887867526) (lf 15638077641) (lf 549502933931933778) (lf 1876058)) (node (lf 10671538318) (lf 8855446076609772716176) (lf 139104060407996) (lf 10671538318)) (node (lf 16174686377) (lf 53332555817045) (lf 10201284632) (lf 16174686377)))) (node (node (node (lf 873787397950750854) (lf 8929043885775664726162) (lf 6510338139) (lf 128653330300956)) (node (lf 936845489248256140) (lf 12617973936) (lf 4501501008774590709802) (lf 131953878499386)) (node (lf 50031738724379) (lf 14027432077) (lf 2040051) (lf 16913309820)) (node (lf 1482915) (lf 1761367) (lf 3293443) (lf 1482915))) (node (node (lf 110512261243017) (lf 279253966913847318) (lf 4722803382616941264928) (lf 128653464518686)) (node (lf 117108257235091) (lf 1745091) (lf 1135039063399416036) (lf 15705071722)) (node (lf 837756402512576650) (lf 936862535504150670) (lf 16712114361) (lf 837756402512576650)) (node (lf 11342766217) (lf 66526963769431) (lf 3187075) (lf 11342766217))) (node (node (lf 112159850864778) (lf 16711622809) (lf 1941733) (lf 15436374118)) (node (lf 87421443301511) (lf 127008023109831) (lf 4722875450107657584688) (lf 136353267253326)) (node (lf 990895282651824268) (lf 132506252353743) (lf 8255135803) (lf 990895282651824268)) (node (lf 11879669927) (lf 136904298930329) (lf 133050571571216) (lf 11879669927))) (node (node (lf 10671480967) (lf 12685107381) (lf 1044962122311188646) (lf 126456051843126)) (node (lf 3246879176145877778452) (lf 15638012041) (lf 16443662563) (lf 16241279066)) (node (lf 53328528793629) (lf 50033618214931) (lf 1056831) (lf 53328528793629)) (node (lf 11879653521) (lf 51133398294557) (lf 128653061865496) (lf 11879653521)))) (node (node (node (lf 10134560903) (lf 12685058227) (lf 6376087639) (lf 138548935098396)) (node (lf 3422724115) (lf 1597507) (lf 129207851638955) (lf 13825065027)) (node (lf 50031738740763) (lf 1695823) (lf 1990887) (lf 136354877866086)) (node (lf 125356406538402) (lf 423386199232135190) (lf 3309863) (lf 125356406538402))) (node (node (lf 9597722763) (lf 12282290327) (lf 15101296848) (lf 138549069316126)) (node (lf 117108525703317) (lf 1745101) (lf 7584211051) (lf 16643981379)) (node (lf 3394471143134332141580) (lf 1712209) (lf 136905641238745) (lf 3394471143134332141580)) (node (lf 15637815465) (lf 123709622509781) (lf 10939924496) (lf 15637815465))) (node (node (lf 43432789811215) (lf 4501284810151336165402) (lf 495453140528414790) (lf 16241680498)) (node (lf 118207768879239) (lf 8486430125394151096454) (lf 132506789224625) (lf 15369683030)) (node (lf 3468267126628559306766) (lf 123709085556881) (lf 4722929499901061201980) (lf 3468267126628559306766)) (node (lf 96768433111182) (lf 9150562459341049888920) (lf 86871619387416) (lf 96768433111182))) (node (node (lf 7600770206283894702214) (lf 139100906021045) (lf 132506789404873) (lf 136351656640566)) (node (lf 101715094462601) (lf 50033081278475) (lf 68727597867123) (lf 126458870415456)) (node (lf 18143888220177) (lf 1089988771729391762) (lf 909407) (lf 18143888220177)) (node (lf 63225878470707) (lf 139103322218709) (lf 138548666662936) (lf 63225878470707))))) (node (node (node (node (lf 1335431) (lf 133603213615283) (lf 139103053717661) (lf 13087506460)) (node (lf 114908697059465) (lf 139100905971869) (lf 9150666052579048063144) (lf 117660227125306)) (node (lf 972878684850667668) (lf 1053954476615417994) (lf 139104933028053) (lf 138553498501216)) (node (lf 352291) (lf 14832836821) (lf 8658067569) (lf 352291))) (node (node (lf 13355835527) (lf 16443187381) (lf 6375989279) (lf 13087522846)) (node (lf 12013723795) (lf 1630403) (lf 129207784521898) (lf 1597530)) (node (lf 102814874558603) (lf 4058707078566841466894) (lf 1761463) (lf 138554169589866)) (node (lf 15503532199) (lf 118211661586583) (lf 3178821) (lf 15503532199))) (node (node (lf 13624270987) (lf 12416639145) (lf 133606435250403) (lf 1335363)) (node (lf 30238650343447) (lf 47834058006599) (lf 7449927759) (lf 13825163342)) (node (lf 103914386137229) (lf 53331750363153) (lf 8389615707) (lf 103914386137229)) (node (lf 10994736873683535806474) (lf 123709622509721) (lf 117657408552976) (lf 10994736873683535806474))) (node (node (lf 113809185431687) (lf 846779546229620890) (lf 15638257863) (lf 13087719478)) (node (lf 118209782210711) (lf 15638012103) (lf 1990771) (lf 136353804124246)) (node (lf 87421510402190) (lf 132506252353681) (lf 139104597410012) (lf 87421510402190)) (node (lf 1450033) (lf 4501428942933745811482) (lf 13087473688) (lf 1450033)))) (node (node (node (lf 1597579) (lf 133603213598867) (lf 1135030266232471708) (lf 123155772080156)) (node (lf 114910844559497) (lf 4228309023) (lf 1925227) (lf 15369453626)) (node (lf 1269787) (lf 13758980237) (lf 9150688575524852891828) (lf 16108003440)) (node (lf 1466531) (lf 14832803989) (lf 8657969249) (lf 1466531))) (node (node (lf 7305658333200028598407) (lf 34638441930775) (lf 4722803383716721393696) (lf 123155906297886)) (node (lf 7748434236364146507923) (lf 11953940565911115726914) (lf 132507057873101) (lf 15435874371)) (node (lf 837756402579759250) (lf 114912858267791) (lf 576527280542384184) (lf 136355683172466)) (node (lf 3825541159) (lf 1777753) (lf 3162479) (lf 3825541159))) (node (node (lf 42333143965709) (lf 16711622837) (lf 958565) (lf 1335386)) (node (lf 87421443301523) (lf 127007486189767) (lf 4722875450107926216784) (lf 128656685744206)) (node (lf 990878240020267148) (lf 114912858316945) (lf 8255332411) (lf 990878240020267148)) (node (lf 129205167022219) (lf 123709622493337) (lf 126453501706256) (lf 129205167022219))) (node (node (lf 10671480971) (lf 102816283967642) (lf 15504007335) (lf 123157516910646)) (node (lf 7896026205551489900678) (lf 14027399305) (lf 549502933931933746) (lf 15435874394)) (node (lf 87421510402190) (lf 1728595) (lf 1056891) (lf 87421510402190)) (node (lf 1450129) (lf 53332555817037) (lf 123155503644696) (lf 1450129)))) (node (node (node (lf 2617319431) (lf 8929061900174174208146) (lf 6510338135) (lf 131951865233436)) (node (lf 936845489248256136) (lf 1540280) (lf 130307900334283) (lf 133053390143546)) (node (lf 32437673615379) (lf 15906611405) (lf 2040039) (lf 128658296356966)) (node (lf 1482921) (lf 423386749323591750) (lf 3178773) (lf 1482921))) (node (node (lf 900812294115631238) (lf 279253416822489110) (lf 123709890961617) (lf 131951999451166)) (node (lf 99516339626131) (lf 1679561) (lf 1080994218402152652) (lf 16107044931)) (node (lf 1286173) (lf 114363102478478) (lf 16712016089) (lf 1286173)) (node (lf 15637749927) (lf 53332287348761) (lf 83572547584016) (lf 15637749927))) (node (node (lf 112160656171146) (lf 9150418326558640242840) (lf 2007269) (lf 15704342563)) (node (lf 100615985504407) (lf 118211393151111) (lf 132507057856721) (lf 138552290541646)) (node (lf 1302559) (lf 123709085573265) (lf 2072701) (lf 1302559)) (node (lf 11879669903) (lf 9150593986187843240136) (lf 136349106503696) (lf 11879669903))) (node (node (lf 113810124955783) (lf 12685107357) (lf 1908841) (lf 128655075131446)) (node (lf 3246879176145877778440) (lf 1663051) (lf 16309313715) (lf 16643981402)) (node (lf 18144022437905) (lf 118211795902611) (lf 1007727) (lf 18144022437905)) (node (lf 16174686377) (lf 68725718605853) (lf 131951596797976) (lf 16174686377)))) (node (node (node (lf 11208302727) (lf 12148170901) (lf 6376087631) (lf 10940039198)) (node (lf 10134659219) (lf 581699) (lf 129758144512202) (lf 13826023502)) (node (lf 87421711769747) (lf 61028331806795) (lf 1990871) (lf 138553901154406)) (node (lf 1368103) (lf 14564384979) (lf 3326251) (lf 1368103))) (node (node (lf 10403029131) (lf 828762948696850582) (lf 15101264080) (lf 12214255651)) (node (lf 117110136348821) (lf 1876173) (lf 7584211047) (lf 16644595832)) (node (lf 103914386186389) (lf 62128917192783) (lf 136905641107641) (lf 103914386186389)) (node (lf 12416524425) (lf 136903762043093) (lf 100065222246416) (lf 12416524425))) (node (node (lf 87420906365067) (lf 4501284809600976371738) (lf 495453140528414758) (lf 16644333688)) (node (lf 100615985488019) (lf 8486466154191170060422) (lf 132506990739664) (lf 126458199326806)) (node (lf 3468267126628559273998) (lf 132505178579089) (lf 4722929499900524331068) (lf 3468267126628559273998)) (node (lf 11812552870) (lf 9150593986187843141784) (lf 10939990040) (lf 11812552870))) (node (node (lf 1187857) (lf 139100906021021) (lf 132506789404841) (lf 138550679928886)) (node (lf 119309428007061) (lf 99740291179273090748661770) (lf 112434676543674628493180980) (lf 128657893703776)) (node (lf 53328528777241) (lf 7852433429) (lf 909375) (lf 53328528777241)) (node (lf 92487031319405306755432466) (lf 123709890928797) (lf 86871887822876) (lf 92487031319405306755432466))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd625f84c10d99 0xcda39bc2eb0585 0x1a2a39cc33b05c6 0xf2c161473b823a) (w 0x1cfe23c852c8e7b 0x1d06377811d0d21 0x173a3a1c5550b05 0x16ea3a2c7190692)) (q (w 0x160a3a3c6370692 0xab424f4749897e 0xc2439b474b8552 0x7923a7c3390e9b) (w 0xfcc30b47518396 0x2940b547538de6 0x72c311475582da 0x1d6606a816c8eaf))) (q (q (w 0x1d6e1a481830865 0x1d762a885530d11 0x1d7e25e84c30e31 0x1d8620a84170db1) (w 0x1d8436d841d0dd5 0x1d8e08e815c8ec3 0x18b23a7c74f0675 0x18ba20dc4150836)) (q (w 0x106e20d86eb0842 0x523b2c3b50865 0x16823b3c18f041e 0x11e429945a18b6a) (w 0x8423b5c5850ed3 0x12b426f476d8436 0x1dc61aa84de8edf 0x6723b9c4ad093d)))) (q (q (q (w 0xf540864775849a 0x1de61e9843e8eef 0x10fa3bdc1f10535 0x9fc135477d86aa) (w 0x1e0606c816c8eff 0x1b123c1c0d902d1 0x5a40b580d900f6 0x1e1e03d816a8f0b)) (q (w 0x1e26351864d0029 0x1e2e1e380d90209 0x523c6c07b0cd1 0x199c320878f80de) (w 0x1984361878e8f23 0x1e4e142863c8f1f 0x1c4c12a83d50a81 0xa6a3cac45308ae))) (q (q (w 0xd8421f479783ee 0x1e6e20e862c8f33 0x5523cec28b0c45 0x1a6a3cfc405050a) (w 0x523d0c6890a8e 0x1d823d1c6a70c9e 0x107437447a58f06 0x1b0c00a47a78df2)) (q (w 0x1aac00a47a98cc2 0x191400a47ab8ca2 0xa2414b47ad8d06 0xff41a882c28f5f) (w 0x1ec621d843f0802 0x10f23d9c2d50665 0xb0c20087b58696 0x1ede3d883d3079e))))) (q (q (q (q (w 0x1ee620083fd0585 0x1cf23bac2510ee9 0x1ec36343c18782 0x107c21186d88e7b) (w 0x1eac03886c88f77 0x1efe03d86c88f7b 0x4be098800b025d 0x1bb2098c34b0585)) (q (w 0x523e0c6dd083a 0x1f0e16186538ca6 0x1f1637d84150dd9 0x1f1e38384150df1) (w 0x1f2622a84570acd 0x1f2e33386410029 0x1f3612480d70205 0x19bc33583b50cf9))) (q (q (w 0x9d40f4819c8f9f 0x198c33986410fa3 0x1b7432687d08fa7 0x1c40b547d18d0e) (w 0x1dd23ebc12b0fab 0x1f6613c87150cc2 0x198638a86610339 0x1f6e33986410ee9)) (q (w 0x1dd23eec07b03c1 0x15723efc6450d1e 0x7a433047e18a86 0x1b74326819c8fc7) (w 0x1f962d382ae8c9b 0x1f9e0c6818f04d1 0x1fa622a84570ad1 0x19843bac7e70eea)))) (q (q (q (w 0x6723f3c24d04a2 0x18a2322c6450d1e 0x7923f5c6370982 0x1bc0b547ed847a) (w 0x1fc606781688fdf 0x9e413547f38252 0x1fde13c82968feb 0x199c32087f30029)) (q (w 0x7243d546418cc6 0x4ac09487a28ff3 0x1ff60e581de8ff7 0x4ac3ffc06f02dd) (w 0x4ac09480149003 0x20160e584a49007 0xa52403c07b02dd 0x1ec2f4480983e2))) (q (q (w 0x203620b84309017 0x18f2407c3610f71 0x203c31b48118b0a 0x1dda409c6310c7a) (w 0x203c33c477784aa 0x203e33386730cfe 0x20562c485850e09 0x205e2c5858f0e09)) (q (w 0x206632886fb0339 0xd2c19b830b0879 0x161c2fb481b80f6 0x524061481d8bfa) (w 0xb7a0a4c229071e 0xc2c161481f854e 0x208621e83330552 0x1d7434985550de1)))))) (q (q (q (q (q (w 0x1ac425f86b88ebb 0x209604f81489047 0x209e086810b0876 0x20a6050813f0185) (w 0x209c0b4838b0452 0x92414b80d70f9a 0x1e6e3cd862a904f 0x1e6c21284210db1)) (q (w 0x18dc25e86348f37 0x20b60d481e49057 0x20be31984c70c51 0x20c631484c50c69) (w 0x20ce31d84210ded 0x2841c781410185 0x1b1426386de8283 0x1a7c3258014906b))) (q (q (w 0x18e422286348c97 0x20e60e481e0906f 0x138c27082ed0915 0x130c25f87209077) (w 0x18cc0888612907b 0x1634395483f8d22 0x9a240bc8170e02 0x1392420c2750402)) (q (w 0x1132421c2eb05e2 0x2116007804b094a 0x183c38383f70dd5 0x115418984ba908f) (w 0xae415e836c9093 0x21360dc82989097 0x213e113853504ae 0xce2428c4fd0a61)))) (q (q (q (w 0xee4298485385b2 0x215e0fe825a90ab 0x111442cc57909dd 0xcec184830690b7) (w 0xc4425c485d8672 0x12e242fc4e509c2 0x70427284e10626 0x11e426748618332)) (q (w 0x4ca432c4ab10c7 0xaac1d64867800a 0xeec2984869854e 0x21b6255855890d7) (w 0x21be2bc81fd09dd 0xa22438c12902d1 0x38400a48738446 0x1ca243bc0e510eb))) (q (q (w 0x12e243cc6e30a3e 0x147c38d44b988aa 0x1474372487b8a46 0x219243dc87b0dbe) (w 0x9aa432c57d0ae6 0x193243ec21b0446 0x107c375487f8372 0x1642441c6c91103)) (q (w 0xcb427248858b6a 0x222627e863a910f 0x1cf23dfc8810f7d 0x106c3df84150832) (w 0x2206293866c8f7f 0x30a445c19f08c5 0xbcc01b488d8716 0x22460b4841a911f))))) (q (q (q (q (w 0x224e38e85230dcd 0x224c28b85190dbd 0x2226444863c9127 0x225628a85190dc9) (w 0x2254397851f0dcd 0x1d8428f86f4912f 0x19ac29086e49133 0x149c28f867a9137)) (q (w 0x9cc3f0489b9136 0x22064408760913b 0x16462c985910001 0x10d22c9c2e3103d) (w 0x90c43544358776 0x227e255855e90d7 0x13c2450c02b0671 0x90c11a48a389fa))) (q (q (w 0xcec2c98336914b 0x229e0e2825c8b27 0x7440f248a983c2 0x62c0c681e49157) (w 0xa52455c8ab115b 0x22be0cb81f70512 0x220c20a84190d8d 0x22c643585ec9107)) (q (w 0x19b42b988b38f02 0x146437b84fd0a4e 0x22d628f84150dea 0x146438284fd10b1) (w 0x148c37e86ff088a 0x1f1c45a851f0e06 0x217242cc7bf0ec2 0x2176401812b05ae)))) (q (q (q (w 0x38419d804d0f55 0x5bc13783ab01ca 0x1a2c42c81fb10ba 0x1c0c22284fd10de) (w 0x1bfc33787050dfa 0x220c45a86ab0ca2 0x146429387bf0f8e 0x106c3b0851f0a46)) (q (w 0x2176121853090b3 0x97a45ac3530585 0x22de2c0857903fa 0x15cc1fd82730ab9) (w 0x1dc43a455d8af2 0x1a9c0b58169008a 0x63420d84151106 0x71445b810f0ec2))) (q (q (w 0x1fec03b88b290eb 0x105437b84fd0ae6 0x1e9445848b38a32 0x1a2427e88b30f4b) (w 0x14643e388830dee 0x10542b988750ec2 0x226420a88810836 0x105444c4875882a)) (q (w 0x644228844a9133 0x22de03b816c9163 0x1574306811f0f46 0x1bdc27e88b30d12) (w 0x1a9c32788770a32 0xfec2ac455d882a 0xc0c2ae87a49167 0x112c37b84a709fa))))))) (q (q (q (q (q (q (w 0x193c44085190a46 0x1f143e388830d4e 0x21d444c84e70ec2 0x21642b984150836) (w 0x1ef4181833a8abb 0xeac07280e110ee 0x1e9618e86510d56 0x1ef6024804b094d)) (q (w 0x47c423889d0c1d 0x15cc401868b0f56 0x106c38386510d56 0x106c3d2816c8f8f) (w 0x1d84441855d10b2 0x22443de87c700ee 0x22c438184fd0f4a 0x1464291851f0e0a))) (q (q (w 0x21643b0841b1106 0x15762ae87070d56 0x1f1e0228047094d 0x5a2401c4ad0941) (w 0x216644187610f4a 0x1054327887702d1 0xaa4441830310b2 0x72c0f048598ec2)) (q (w 0x220603d816c90eb 0x12c328889190ee 0x106c154876110b2 0x1cf40b646519106) (w 0x105420c864f10ee 0x1d8442c804b0ca2 0xe2327c41b0552 0xe8c01782f30376)))) (q (q (q (w 0x216625685668ca3 0x19aa44cc2f50a81 0x13ca45cc51b0a32 0x145422548bb83fa) (w 0x149422548bd8a2e 0xab422548bf8a42 0x12444848c18322 0x1c443b4891831a)) (q (w 0x634448816b02d2 0x220c20d84150d4e 0x148c28f88c1094e 0x193e32787c50ec2) (w 0x106c32787a51101 0x1a7a327c7611106 0x8ca3d2c6ab0832 0x22461218877818e))) (q (q (w 0x4c1e080d30759 0x230e0fe82329183 0x15aa462c1f10c6d 0x6c40f048c78442) (w 0x6c401481ac9193 0x5b2465c1e103ca 0x792466c41b0756 0x234645588cf8092)) (q (w 0x15b42b3822b0a1d 0xc1c15e830b061a 0x1464327855d0f8a 0x106c0b5804b0a3e) (w 0x106c19d88828837 0xcec3d2441b919a 0x106e466841b0552 0x12da2aec1f50121))))) (q (q (q (q (w 0x106c3b0464f89b6 0x1d8623e84de8837 0x106a3d2c0e102d1 0x13f436b441b8f7e) (w 0x1f161aa84388f7f 0x14ca3acc0770eb1 0x9e42b5488388ee 0x234e1dc8532919b)) (q (w 0x134a46ac5730ed1 0xb5419d48d78956 0x236e23c852e91b3 0xcda46ec3870585) (w 0x6f424548df80f6 0xb0a470c4df09c6 0xf0c16148e38712 0xd5427148e5877a))) (q (q (w 0x23a61e882c291cf 0x13b2475c2e50585 0x239421f48ed89fa 0x23c647283ac91df) (w 0x1182479c4a90ab1 0x11e426848f588ee 0x15f42b984d489a3 0x23e60e681e491ef)) (q (w 0x4c247dc4ab099d 0x1ec19d413186a2 0x23fe1aa833291fb 0x1e22480c2a711f9) (w 0x52481c7a3083a 0x24022efc5e70bbe 0x107c37649018552 0x88c14c49058d96)))) (q (q (q (w 0x22142d349078536 0xa5a2d3c2af0002 0x8463b68211043a 0x1db636a841f0ded) (w 0x221613c82770825 0x192a0c9c1930029 0x95a484c7a3083e 0x242e14c82970372)) (q (w 0x5aa486c3610585 0x107c334490f80be 0x107c2f649118cda 0xc4421d49138bd2) (w 0xaf41ee8915887e 0x10743624917856e 0x135248cc7bb0d8e 0x2940b6491b88f2))) (q (q (w 0x247e1a184d2923b 0x248621e82eb0875 0x10fa491c3890acd 0x1074344492585da) (w 0x45430549278d0e 0x10742f649298db2 0x1074379492b8bd6 0x1144224492d8dc6)) (q (w 0x103c15e84108893 0x10461a48432881f 0x56a497c5550de5 0x22c2498c4250192) (w 0xd7421e493388e2 0x10542c48582926b 0x147c291844a926f 0x24e61b983e48897)))))) (q (q (q (q (q (w 0xbf42d3493b8aaa 0x44449842f985f2 0x169e0fb84e085fb 0x24f6260833f0649) (w 0x47449fc28d02b5 0x250e08e83e69283 0x25161e983cf0585 0x2432474c3cd11d1)) (q (w 0x8ac134490d86b6 0x1740ae49478442 0xa34088815a9293 0x11e41dd85329297) (w 0x16dc0b985da929b 0x232646481e4929f 0x25460258043066d 0xe6a4a9c1bf006d))) (q (q (w 0x1740af49558196 0x2566066839a92af 0x256e14780cd02b5 0x10ba4aec3bb085d) (w 0xd04219495f87e2 0x258e142829692c3 0x15624b2c2c90735 0xfec217496787e2)) (q (w 0x25ae13b829692d3 0x11724b6c5490b05 0x3f4048445d88f2 0x21de147887692df) (w 0x10aa4b8c33d0861 0x5ec217497387e2 0x25de0bd843292eb 0xc8a4bcc5470b05)))) (q (q (q (w 0x45412d497b8592 0x1ee421d497d84e6 0xcdc013833292ff 0x260e120852e9303) (w 0xa6a4c2c3b910b9 0x70414d49878482 0x262e0fb84e51313 0x5b24c6c2430a65)) (q (w 0xebc21d498f8056 0xccc4c082de9323 0x264e08e83e485bf 0x10e24cac2c9072d) (w 0x9724cbc3170626 0x5fc2174999823a 0x2676063815a9337 0x4c44cfc30105bd))) (q (q (w 0x10842c149a18586 0x162c29649a38a8e 0xfc421849a588f2 0x250e2aa8942934f) (w 0xf9a4d4c97109c5 0xc124d5c555022a 0x26b6250849f009a 0x26be28183fd0acd)) (q (w 0x26c621e8387087d 0x160a4d9c27704d5 0x10c0b649b58b0e 0xab445849b782d2) (w 0x24ce15389329163 0x85a224c1910891 0xaac1bc4217831e 0x143e22b850e86f3))))) (q (q (q (q (w 0x1132288c4570a21 0xa9c16d444d8322 0x8560c7821485b7 0x7421bdc2ab06f5) (w 0xaa418241d1831a 0xdf6155837c860b 0xb720d6c18b0359 0x115c28642dd854e)) (q (w 0x84e0c782128a1b 0xc1a289c4570a25 0x115425b43078552 0x1d36154874c896f) (w 0x1222243c453090d 0x114c246448988a6 0x12ee22a84ba891b 0x122a25ac4550969))) (q (q (w 0x64445e448b88a6 0x22fe0c888be917b 0x71a225c1910895 0x113c27f4187830e) (w 0xbfe15082fe838f 0x6820c4c18903fd 0x9243ed41a1830a 0x113e2c6886a83ff)) (q (w 0x250227fc4550c9d 0x1bc47c464f8842 0x1d6e2c7875a90d7 0x204a3ecc7d90fcd) (w 0x22b446547e78c4e 0x8460c782109027 0x24da208c58f0821 0x64442248ad8a8e)))) (q (q (q (w 0x232e1458236908b 0x1942448c28f1121 0xa3c1194651874a 0x24de20b839a8467) (w 0xbf217cc2a105f1 0x109c4a442fd851a 0x252620a895e9283 0xf924afc4bf099d)) (q (w 0x16344a649b9882a 0x25561db8954929b 0xaba000c5950001 0x16bc26442af8b52) (w 0x16c415744c98b6a 0x16562d6859a855f 0x167a000c5ad0001 0x62c00a459b8b4a))) (q (q (w 0x6560ca80148317 0x520c8c1910029 0x63c00a418d831a 0x167e3238014831f) (w 0x522d2c61f0029 0x197400a45a98caa 0x16be32d80148b5b 0x522d8c6010029)) (q (w 0x196400a45b58cbe 0x562de80148c03 0x672003c0070339 0x440ce400d801a) (w 0x676324819c8023 0x11222dec6ad0ca5 0x1144226461f855a 0x191e15688bc889b)))))))) (q (q (q (q (q (q (q (w 0x112a324c2ad117d 0xab40c8444b855a 0x167e14e859e8323 0x13fa0cec6ad0339) (w 0x189c2d244ff8626 0x16a635885a88b4b 0x16ba2d6c6bb0b59 0x181c2d845af8d72)) (q (w 0x16d635f85b48b63 0x52300c6b50c01 0x9e43ba40158b86 0x1956212895a8ca7) (w 0x250a32cc4191279 0x124422465b8842 0xbf60b882fc8cbb 0x252232fc17b1281))) (q (q (w 0x10944ac47758b12 0x22f620e893a908b 0x10ea45fc5891345 0xcca49dc3830702) (w 0xbec4bd493d858a 0x130c2c149438986 0x256625c88e09293 0x256e0068007031d)) (q (w 0x138a4bdc5510b05 0x47412d49a3862e 0x26f606583989377 0x26fe13b812302a1) (w 0x23824e0c1130ca9 0x33411949c38966 0x271e262897a938b 0xccc4e4c047060d)))) (q (q (q (w 0x12e426f49cb8672 0x5ac01e814e939b 0x2a41bc49cf8242 0x27c11480c093a3) (w 0x274e0b4814f02a6 0xfa24eac4031269 0x44c49849d7821e 0x276e066815e93b3)) (q (w 0x24e24a0c1731281 0x90c29749dd8a9a 0x13b4248855893bf 0x4541f2449187c6) (w 0xc40f833893c3 0x279618389e3808e 0xa624f3c54d0b05 0x23613b8153011a))) (q (q (w 0x27a61dc80c90731 0x15aa3ecc7d9052d 0x13042c149eb84fe 0x27be012818a93db) (w 0x27c616582c705f1 0x5b24cac3731329 0x13f44d249f380c6 0x27de02c833a93eb)) (q (w 0x156a4fcc1771261 0xfdc44e49fb8956 0x13b61b984ec913b 0x159a4fec0c902bd) (w 0x141e28389ff896e 0x280608983f707c9 0x143a501c22b0ad9 0x15341f14a058456))))) (q (q (q (q (w 0x28261248296940f 0x159e2b38a050ad9 0x10aa502c30b093d 0xdcc2c183e3063e) (w 0x101c20482c2863f 0x248e1c389229417 0x148c4704a0d8ace 0x28460fc8298941f)) (q (w 0x284e17382e309bd 0x285627182ed09c1 0x3250bc447093d 0x13f44364a198502) (w 0x286e19f843290db 0x26b250ec27904d9 0x287e2238a170616 0x9bc136821d0429))) (q (q (w 0xbac178876e9443 0x2896121894c9447 0x10f2513c12704d9 0x12ec24f4a29921a) (w 0x42c412810c9457 0xef421d4825852e 0x288c3cc4a2d9452 0x28c62598566945f)) (q (w 0x42c086809f0185 0x28d617d83249467 0xa6a51bc3fb0861 0xc5c25d4a3983f2) (w 0xcfc2184a3b893e 0x28fe257849e947b 0xefe1e483bf0585 0xec61fc83b10855)))) (q (q (q (w 0x1cda1e4c2550535 0x137a1fcc3870622 0x2ac10a4737895e 0x1442520c26904da) (w 0x24343b745118456 0x1cde48687369487 0x5aa49ec2f71279 0x24f41f14a4580d6)) (q (w 0xdcc1cb43e3872e 0xccc17282de927b 0x26f61db89bc948f 0x10c2283c5070585) (w 0x292e1a48a498302 0xf8a4a4c54b1291 0x12c42b343e386e6 0x248c1eb45678586))) (q (q (w 0x28fa526c4ad1446 0x2d40574a3f8602 0x1f8627e87e0949f 0x15623ecc2790fb1) (w 0x133627e842b099a 0xcda528c30b11b9 0xc3426f4a538606 0x295e180833294ab)) (q (w 0x267a45ac34d1169 0x248c161499f856e 0xce252cc4ad1446 0x272616a87b31392) (w 0x296e15b82bd07ad 0xcec52ec04b02d5 0x2986066864e94bf 0x12e2531c2cd1395)))))) (q (q (q (q (q (w 0x29544e64a65861a 0x299653288e094ab 0x9ba533c47f0b4d 0x12a424f4a69841e) (w 0x29b6042803694d7 0x14b2537c2d90675 0xaf4518452d89fa 0x29c615e84b69463)) (q (w 0xe62168c2d10671 0x47c0b34a7386e6 0x29d60648a7282cf 0x217253bc0df02d1) (w 0xa040a64a7989fa 0x29f6209843c94f7 0x272a2b3c7b90acd 0x288c4e54a7f85ca))) (q (q (w 0x15a2511c2b705ca 0xfcc1f34a818a12 0x2a1608a88bc9507 0x10fc21e83d10f71) (w 0x2a263dc843c950f 0x281a545c5050ad1 0xc5c26f4a0786e6 0xfcc2164a8d8586)) (q (w 0x23a43dc87b4885b 0x7f446547b587a2 0x2a461a588e8951f 0x117a549c227052d) (w 0x3fc0aa4a958886 0x2a662ba87e0952f 0x2a6e17881bd0919 0x19b254ec575085d)))) (q (q (q (w 0x154433b4a9f8a8e 0x2a8e0e684a49543 0x10c552c11f0f95 0x2aa63ad85e0954f) (w 0x1782555c4c10f19 0xfcc2184aad81b2 0x2ac60e5826e955f 0x1dd2559c0490319)) (q (w 0xeec5564ab58776 0x2ab6214867d0f9e 0x78a223c447094d 0xce43344ab783de) (w 0x2aee1dd84109573 0x235a55ec3f10cd9 0x48455248d7897a 0xedc20b8432954b))) (q (q (w 0x2b062a48662957f 0xb0a44fc545113d 0x9ba561c40307fe 0x1f2a562c26d043a) (w 0x2b1e3398011001a 0x2ae62608aab1571 0x16fa479c4fd11e5 0x7c44214ac98682)) (q (w 0x2b3626086791597 0x139426081f10cf1 0x11d2567c4c10cf2 0x14743a7844d03b2) (w 0x19dc42184c30cea 0xae433986670ede 0x19a417582e505e2 0x5ec2084ad1959a))))) (q (q (q (q (w 0x188456ac5bf15a7 0x199c3a78ab900da 0xae42be83af0ce6 0x19e4566866905d6) (w 0xb9455e867f15a2 0x18844ba85be95a3 0x25d63a7878d00da 0x11d433c81d909c9)) (q (w 0x199c33b844d097a 0x19cc333897495af 0xae42be8571075e 0x2b44566866905ca) (w 0x2b460f884e492eb 0x29d628e8a750cf5 0x12fc55586750c42 0x15f43368ad10cf2))) (q (q (w 0xf0c2f0866b0e9e 0x19a44ba866f07a6 0xbc417282eb159a 0xebc33986670572) (w 0x19d428e8ad692eb 0x19a419c86770986 0x272a566c677098a 0x2b3423d852314b6)) (q (w 0x12f433c84c30cea 0x2b3633b84c50cd2 0x77a56bc9b11041 0x19cc56b4ad983e2) (w 0x19dc262866912ea 0x1c5634acd959a 0xa0414d825115af 0x16fc30181f90532)))) (q (q (q (w 0x5e40bd81750bc2 0x281442c4adb8ce6 0x296423d853d1162 0x137a29ec76f095a) (w 0xf8c3344add8a6e 0x19bc33583f1063e 0x2b7425788e9077e 0x19cc333853d0cfe)) (q (w 0x15dc2bf8571075e 0xc7e33d8acd0afa 0x13f42bb857112cd 0xefc21e866e877f) (w 0x12b4161867f070e 0x19cc33384a9095e 0xefe33d8acd12ea 0x19ec2b883af0a59))) (q (q (w 0x19f41df84df08ee 0x283c52643e3863e 0x19fc52c8a310f72 0xc7c33e83bf07c6) (w 0x2b344ba86730cce 0x6dc0ef431f8cda 0x82456381ed09ca 0x238424b849b09f2)) (q (w 0x1f2c1c483810a2a 0xc0418180790586 0x19cc33383330672 0x19a4566831f12ea) (w 0xc7c28e8675098e 0x130452b86688413 0xa1c4648ad6863f 0x180c491856b0936))))))) (q (q (q (q (q (q (w 0x19cc1f883f30cfe 0xefe3368389070e 0x17844a28ad30cdd 0x19f4335837313d2) (w 0x18842df85170a46 0x19b419c8ab900da 0x19ec2be83af063e 0x19d426086690a3a)) (q (w 0x2b341048679097e 0x78a104c6670ce6 0x15c44b9406580ca 0x19bc336833d0afa) (w 0x824260867906b6 0x145c518431f875e 0xfe428e831f0cfe 0x131c33a86670ce6))) (q (q (w 0xc7e10484c10cf2 0x15f42b883af12e5 0x19e442c867f067a 0xc7c16183890982) (w 0x19cc10483f912ea 0x9043bd43e38cce 0x19ec27e85310a5b 0x131c33a85710a3a)) (q (w 0xf3433e84c10cf2 0x19fc33683e30cde 0x8241fc83af10b2 0xb0c1c484c10cf2) (w 0x199c3398975063e 0xf8e0f981e0863f 0x122a29ec1cb04d9 0x138429b8469036e)))) (q (q (q (w 0x7c40f181e10936 0x19a44ba807b11fa 0xefc2154537863e 0xefe2be8571075e) (w 0x1d3c19d8209067a 0x19cc29b86791556 0x248e18f86690cce 0x19ac0b5837313ad)) (q (w 0x19ec491866f11ca 0xaf417b851d0cda 0x2aac33a874f0676 0x199c29b8679097e) (w 0x19a42be85770ce6 0x29d433a4537863e 0xf3c25f866b0bc2 0xd540988679077a))) (q (q (w 0x19cc104857d075e 0x188418f86690cce 0xcb41df474f8a6e 0x16fa1dfc669067a) (w 0x15f42b8835912ee 0xdb2491c669067a 0xefc19d892300da 0x19a41048975075e)) (q (w 0x19bc29b8621063e 0x19e21dfc2bd0e9e 0xb0c1a6834f15aa 0x15f41d786730cce) (w 0xc7c334820912ea 0x19bc1df85370c42 0x78a18fc66d0e9e 0xebc4bb43bf89ba))))) (q (q (q (q (w 0x19bc19e857d0ae2 0x19e41ac85bf06aa 0x13143348209097a 0xc1a29bc31f0cee) (w 0x18843c688fd14ba 0x12f433c834d0a6e 0xc7c33b84c50cd2 0x11a41df42098412)) (q (w 0xefe039833a863f 0x19ea29bc38106f1 0x6b40f2474f927a 0x9c412e49239192) (w 0x25ce23981e492cf 0x25de33d893d0cd9 0x15f41d7851d0e9d 0xebc49e474f858a))) (q (q (w 0x19ac2be8209058a 0x12bc32388e093af 0x12fc33c8a3f069a 0x25da526c6730cea) (w 0x19ac1628977942e 0x10f41eb4a5d85aa 0x15f452e83170a2e 0x293416a8301057a)) (q (w 0xf5e10483af12ea 0x19ac1eb831312ed 0xebc1808a4d05aa 0x82416289750afa) (w 0x25de24d81e487af 0xe8c33d89d70cd9 0xe8c10449d78412 0x15c456d842e949b)))) (q (q (q (w 0x19fc1d783f10afa 0x19d425f867914b2 0x19cc33689d70a3a 0x25da52ec3d70cce) (w 0x238440f8331005a 0x23a4472835505be 0x19d425f86790412 0x25d41eb89d70a3a)) (q (w 0x207a1ebc6670ce6 0x1884526878d131e 0x14741eb866f14ba 0xc74104897513ae) (w 0x25de273893287af 0x15aa4ebc56d0cfd 0x1d3c3354287850e 0x19dc261867505aa))) (q (q (w 0xf5e336820907ae 0x131c3a7c5170ce9 0x19a2526c3d70cd2 0x14c252ec3d7159e) (w 0x19ec27e8571130e 0x131c33a83af0a3a 0x216433f8a4d0cfa 0x19cc16183870712)) (q (w 0x7cc26286770cce 0x10a44ba8a5d06d2 0xf5c33484c10cf2 0x131c33a820908ce) (w 0x138a4c3c3d70cd2 0x19dc2608679095e 0x130433c81f1098a 0x1384232849e949b)))))) (q (q (q (q (q (w 0x824526830903e2 0x130433c8987095e 0x131433b84c70cea 0x1382232c3d70cd2) (w 0x130433c846703e2 0xf5c33484c70cea 0x7c40f149878412 0x239416d8027005a)) (q (w 0x11943378987095e 0x131426086770cf2 0x25d410483d70cd2 0x5aa104c6730cce) (w 0x1ec19c43d78246 0x25d61c089d088cb 0x261e22484f90a51 0xcec4e8c309060d))) (q (q (w 0x81c1344a4d88ca 0x4ac09487ca94bb 0x1284186830494eb 0x12c0b74ab9894e) (w 0xe940b64acd80de 0xf6c15c83de959f 0xf7e3398ad687b7 0xa6a56ac3570879)) (q (w 0x2b6e0fa8ad784a2 0xa5a563c281158d 0x2b7e1408add849a 0x23aa570c20f04d5) (w 0x23ae19b83390616 0x19f2571c281052d 0x2b961dd83b71172 0xf7a573c06d03c5)))) (q (q (q (w 0x11cc0d64ae98502 0x54c050815488e7 0xac1d580ec95d7 0x2bb60db81ac8757) (w 0x77a50bc4bb142d 0x9d41ef4aef834e 0x9b4055826895e3 0x1e340348ac895e7)) (q (w 0x2bd602a814e9593 0x2bde33c83430b7d 0x1f2a57cc2fb07cd 0x57257dc0a512a2) (w 0x71a57ec1130842 0x168c2d981890a92 0x6fc01c41c78432 0x6042ff40398202))) (q (q (w 0x29c011818e8203 0x16ce07287aa8b47 0x248a57fc0a7031d 0x2c06491804903a2) (w 0x28824e8c9d10671 0x13f42274b038392 0x6340c581e4960b 0x297e0388a5e960f)) (q (w 0x2c2607280e10f45 0x136c585c8730531 0x3940b64b0d9092 0x11861628460961f) (w 0x171a24ac2f70929 0x3842ef4b118692 0xc441b64b138bd6 0x14462b18510962b))))) (q (q (q (q (w 0x2c5e07180df0f11 0x2c66001800b01d9 0xd4c4e682e70671 0x10fc1ff813086a7) (w 0x1e8a58ec43b1637 0x229258fc0cf01aa 0x1dc42948a58196 0x2c8e28e86f49643)) (q (w 0x2b5421f89b111d5 0x5aa592c06b06ae 0x2c9e3d1813300ee 0x240a3dac7b50f61) (w 0x2ca63cd80e301be 0x2cae37a84fd0df1 0x106c21d8a910879 0x2cbe173881e965b))) (q (q (w 0x5aa10bc21d042d 0x25cc40f4b318242 0x2c7c06a8a5f0092 0x1eec39e816b02da) (w 0x106c1a8841d0f36 0x20b440f4b1f9232 0xc52f80491632 0x552599c16b02da)) (q (w 0xffc21d838b12ce 0x72c4938b2700aa 0xac0f28a4d038a 0x2c7c59987a30052) (w 0x29408785790b02 0x1e6c39e816d02d6 0x4c41a583570f76 0xd443e0841d0d4e)))) (q (q (q (w 0x1e8a493c9190836 0x249c19c89510056 0x1cf40b6816b014a 0x24643cd87bb083a) (w 0x15ac20084b68e7b 0xc3425349278ad2 0x161c4b649678942 0x2c7e164832692db)) (q (w 0x286a593c34309a9 0x3341cc4a1b8b1e 0x2cde0918168966b 0x1a5431b81110c2d) (w 0x133e2c384ce9673 0x2a0e2c0857b1505 0x2cee331851b0d31 0x16b259ec1ef0ba9))) (q (q (w 0x2cfe388800d000e 0x2cfa5a0c1e9000d 0x7a44ad4b4383d2 0x2d1e3f98630968b) (w 0x34003818d03bd 0x34003818b033a 0x3400387ac9693 0x1c3d14b4b8d1e)) (q (w 0xa2c3d64b4d801a 0x2d460378791169f 0x2d4e0b4816b01aa 0x3545aac07502d9) (w 0x2d3e5a787ca96af 0x2d66344828b0cd9 0xf9a3cec79d0c41 0x22725adc5810af6))))))))) (q (q (q (q (q (q (q (q (w 0x6745a44b5d89fa 0x78403786309693 0x18c25afc1c9001a 0x2d225b0c00716ae) (w 0xa3c5b08b5f0b7a 0x2d1c0084b5f87be 0x2d1e1ef828f16be 0x7840ef804313dd)) (q (w 0x2d7e1b989b893df 0x9441268249168d 0xa3c1468662968f 0x7fc14587de96c3) (w 0xa2c3ed4b47968e 0x63c13347db8492 0x2d5c0b581d700de 0x9a25b1c7f3033a))) (q (q (w 0x2d96095818d031e 0x2d92541c2fb1505 0x6743f98b6316ae 0x3400885a496c7) (w 0xa3c5b186311682 0x944126824907be 0x2d1c3ed87df0522 0x1f7e48d86748fb7)) (q (w 0x275e1f583f713ad 0x1e725a3c12b04d9 0x2bcc4f74b6396c2 0x2d260088b4896cb) (w 0x13c25b2cb6504d9 0xe0c1bd44f186e6 0x1c00685a496cf 0x236c3194b698c62)))) (q (q (q (w 0x2db61a188d696d7 0x2da6318801116d1 0x15b42b4838d0a1d 0x236e2ba88da96df) (w 0x12e25b8c57516d9 0x2dce27084e50626 0x2dd6067812902dd 0x2dde03780750329)) (q (w 0x28d25bcc3410861 0x2dee2c0857f0682 0x9a254ac4791529 0x6cc0ef4b7d8446) (w 0x2d7a5c0c1b916ff 0xe0c1bc4b5f8af6 0x1b5c5bd87269707 0x1d40b74b858df2))) (q (q (w 0x2df610d8b7c970f 0x2e260dc81b303b9 0x2e2e1a083490da1 0x2e361f883f30c39) (w 0xf925c7c07503c5 0x13921f2c5810af6 0x1d6c34a4b91921a 0x25864b086849727)) (q (w 0x2e5603788cf02dd 0x4ca5a8c07516a1 0xa2c1ef4b978092 0xfcc3024b4b9696) (w 0xa2c3474b998d16 0x1d6a5cdc01107be 0x148c0d6475b8776 0x1245c48b9d83ca))))) (q (q (q (q (w 0x5ac07080e5169e 0x1f7a5c4c52702da 0xd0c291857f0aea 0xa640f381f10cf2) (w 0x1e3428c867d0446 0xa2c5c480690b7e 0x12c447847df8a4e 0xc9c17b82c5093e)) (q (w 0x23c62c0857f064a 0x112c333894d0cde 0xa2c29186750ce6 0x2e8625684e0973f) (w 0x2e8433c8343173d 0xa245bf828b03a2 0x95c0f481c10532 0x5a455380ad0fbe))) (q (q (w 0x1bc3c680e10b7e 0x16403a879100d2 0x1f6c2f082411712 0xa2c29385190cfa) (w 0x1d40d981ac8fbf 0x2582553c1e103be 0xeec2c0857500f6 0x12b4428869a92c3)) (q (w 0x6b441d800303a2 0x2a9c4b081e30366 0x1a5c348894d0d2a 0x9042ba851f0a46) (w 0x1a641dd85270d1e 0x1f6c3ef85e30a32 0x21440f88b9290a3 0x146434c83bb0b02)))) (q (q (q (w 0x21463ed87df0bc6 0x217e0f8885f1459 0x14c427e851f0d2d 0x14643ef86990482) (w 0xff45c849618aea 0x1a545bfc1f1145a 0x2e26291869108f2 0x14cc23b89610d36)) (q (w 0x1a3c34182410aea 0x25863ef85190d32 0x11e45c9c5230d21 0x1a0c23b8b88973f) (w 0x5aa5c4c6990d1e 0xd0c51a4ba391a2 0x2e8c02c807b0d0a 0x1a4c222845f033e))) (q (q (w 0x23c222fc5810afe 0x3841a18169015a 0x16403d8b510d0a 0x204a478c68f0d06) (w 0x3945a78a358092 0x2e960b6816b01c2 0x2e94478845f16b1 0x148c34886971162)) (q (w 0x1a0c3478b7f0d2a 0x7c4291848688bf 0x70412b82230532 0x1f6c5c4851f08be) (w 0x117e29387df0a32 0x7c42468a9b1249 0x70412b82230532 0x79c5cf84d491e3)))))) (q (q (q (q (q (w 0x15fc2ba82230532 0x2d440a287a4924b 0x6cc14c81e30512 0xcf4492825703d2) (w 0x1a643ed843b087e 0x5163ef85270a32 0x2d44492c11f0f49 0x6cc14c81e30512)) (q (w 0x1f6c28c825703d2 0x25843454a9b8a4e 0x2e724b0c7df10a2 0x38407287ad0092) (w 0x1a525bfc16d02d6 0x88c14c81f1028a 0x1a2c4b083af1536 0x1a2c22f87df10a2))) (q (q (w 0x1a2a0a2c7df10a2 0x178c0a2818308be 0x55222fc7df0fb6 0x2146201843d062a) (w 0x2d4402a811f0299 0x88c4288b7f00de 0x117c54d8197044a 0x60c0be868b0c0a)) (q (w 0x1f7c3ed85e3028a 0x7820a2c07f0a4e 0x38407287ad0092 0x7bc034816d02d6) (w 0x5163ef81450b82 0x78422fc2630531 0x394095801503de 0x5140b6816b01c2)))) (q (q (q (w 0x1e9609487a48fbf 0x1d4034806f0029 0x5143d287df12c3 0x2a6e54185c48fbf) (w 0x2dfe3088a830df5 0x17d437f894d0e41 0x1a4a6c7170e4a 0xe25c4c24f04a6)) (q (w 0xe9421d403985e6 0x2dec3fc8299110a 0x117c15a82b302d2 0x63430087a30c96) (w 0x16403a807b03ae 0x2e760e487a50396 0xdac3fc83a5087d 0xacc480869f1506))) (q (q (w 0x18042d881f10562 0x43c091845f031a 0x5b40b580e51612 0x7240e587a5173a) (w 0x1f7e3ef807f028a 0x148c12b81e9154d 0x1f6c3ef8b7d0a32 0x1be23efc1450a4e)) (q (w 0x1fe65c6860d07f6 0x1b5430d8a830e49 0x1efe3df86d29613 0x2e362ec84fd0ba9) (w 0x14c25cec5750a61 0x1141364b9f875e 0x104a5d3c12b02d6 0x29e25d4c43b122a))))) (q (q (q (q (w 0x9aa53cc3b90aea 0x2a722d1c16b0b46 0xc5402b4a9d8b02 0x168a5d5c091012e) (w 0x15d426a45a3974e 0x22340814bad8afe 0x223606a80310216 0x77614c826303b9)) (q (w 0x17a25d7c275052d 0x72c52685f515f2 0xac01483f703ca 0x43c2f685db0bfa) (w 0x15ec0b58b5702da 0x2be603a80030b02 0x72c25bc317096d 0x2ec65be856b0ad2))) (q (q (w 0x7c45a08bb3844e 0xa413c81dd052e 0x5ac5ab816d0be2 0xa6a0eecaf900ea) (w 0x1f6c3e9c2970fa6 0x2ed612c8af98bc2 0xa6c3188baf1681 0x2ed414785dd0fb6)) (q (w 0x1f6c14d41dd83ba 0x2ede5d78b68976b 0x17743ed8bb503d2 0x2ed41478af8976b) (w 0x29d40b54af984b2 0x2ed40378640976b 0x2ed60dd81028c83 0x2c1a5dcc12b02d5)))) (q (q (q (w 0xa5c0f48275033a 0x2dd45ddcbb90536 0x63c1374bbd8fb6 0x75c14b8275033a) (w 0xa6c5dfc06f03d2 0x2dc43fb878e9783 0x75c2d78ab90c02 0x192c14d81e703e2)) (q (w 0x1bc3ed89610322 0x1fde5de87f300f6 0x4413a820504cd 0x17da133c1d703d2) (w 0x245c25c84e1113e 0x17b41fb8b7b0bde 0x17f42f480590aea 0x94c13781cb0bea))) (q (q (w 0x88c13c80110382 0x1e9403d829904e2 0x17c409482670536 0x5a25dec0690b6e) (w 0x177c0948bbd15fe 0x1fdc2ed85e700de 0x5aa5dec1dd15f2 0x2ee42ef4bc38252)) (q (w 0x2ef40ee8af90fee 0x77657c8bbd1786 0x1bc2ef82670531 0x48c13b816b00ea) (w 0x17842f8828f0bba 0x9dc14947f783ba 0x2da414783de95f3 0x1f6c4b581dc977b))))))) (q (q (q (q (q (q (w 0xd244d341dd8fee 0x54418c80548fef 0x2efc1494319829a 0x75c13649a780ea) (w 0x3b40b44bbf8532 0x5ac03a89a70fbe 0x774079812304ee 0x2f160e58ab8934f)) (q (w 0x5a407687df1781 0x5ac0ee80f300ea 0x2a761db8a9c9783 0x1d445e3c02902d9) (w 0x2f2e0e584a69793 0x2c1a5e4c0751791 0x129c55c82a900f6 0x2f260e58bc90322))) (q (q (w 0x1c8a5e6c07503c9 0xfcc5af894d0a3a 0x14744c3494d8852 0xf94391836f16bf) (w 0x249c39383f714f2 0x2e24392894d0dfe 0x3cc14b884f0482 0x1b8438686b50cee)) (q (w 0x9940f181f103ba 0x3940148bcd04c6 0x1804378807502da 0x43c4d38bc90c2a) (w 0x1c1a1f2cbc10256 0x1b2438085cb16da 0x15a437c494d8aea 0xd0c26984a90956)))) (q (q (q (w 0x2db62e486f30d8e 0x247e2bf8575123d 0x1b3428e844d08e9 0x23c449386d70ed6) (w 0x104448f86c90daa 0x123c0ee80f30b02 0xa5c12081f103ce 0x113423a85289793)) (q (w 0x261c1b783e8979b 0x1c1c4788bcd0a3a 0x187436b82fb1506 0x2f2425484ab0ad2) (w 0x77407985810af6 0xdaa5e4c297091e 0x245c21f8ba90572 0xeec5844bcf924e))) (q (q (w 0x2f344ba8b5e9613 0x77407988f1179e 0x23c614b81f103de 0x185c3688a830e01) (w 0x60c5848bc892eb 0x247a541c48f03ba 0x253436485690952 0x7bc0f389751506)) (q (w 0x2a6c2e5491f83e2 0x2db4478891f0b72 0x5b40158029149a 0x43c4d3857f0aea) (w 0xf942478bc10256 0x7bc0f380750012 0x86c5c487df03e2 0x2d0413a8297044e))))) (q (q (q (q (w 0x247e065893691e3 0xdb45bf88df0d95 0x29f21b6c2bf0576 0x7941b58263124e) (w 0x5b40158029149a 0xb04376830706da 0x23c415d8457057e 0x43c4d381ef03e2)) (q (w 0xf942478bc10256 0x117c4f7436d80ea 0xdb60048bc106da 0x58c07687df1775) (w 0x2f041b681dd01e6 0x15ac427829688bf 0x2d6c3c783eb04f2 0x1ec32582fb16e2))) (q (q (w 0x7c400a85af02da 0x77407981e703de 0xdb43d183e5021e 0xf9622f8bc10256) (w 0x117e13a8b811691 0x16f414d829904c6 0x2f041b683e50256 0x104a1f2cbc306db)) (q (w 0x5a23c7c2b70572 0x75c14c48f1814e 0x253613c8a1d124f 0x211a4bac129177d) (w 0x227c38348478ff2 0x1bba4d3c6ff0e02 0x1bdc1648a991646 0x32c1db8253126e)))) (q (q (q (w 0x1be433686d90022 0x1b4253ec6ed0d8e 0x440e0889f16e6 0x2a0e2ba8b7b0d96) (w 0x2e145418a9d0dc1 0x2dcc2e94a838306 0xbec00886590382 0x2a0c2e885cd0b8a)) (q (w 0x1e3c490465994fa 0xb0c1b589b094fb 0x245c25c84e114fa 0x2a0c5b989a69507) (w 0x4c00881c104a6 0x221429d843a934f 0xafc16086fb04ae 0x9d40ee80f30332))) (q (q (w 0x75c14d836d12ea 0x19644d3853b87ca 0x1e940ee80f30aea 0x9c44a6806900b2) (w 0x72c4ba827504ee 0xa6c1b6812900f6 0x2a0a32cc3e503ae 0x14ec00881c104a6)) (q (w 0xa6c32c87f9108e 0x77407981cb03ae 0x1ec03487a50026 0x9d413b8129129a) (w 0xf961b683e512ea 0x4a41f288f104dd 0xa3c31b436d86da 0x15d44ae43e58cf2)))))) (q (q (q (q (q (w 0xfec0ee81710b02 0xa3c30182790cfe 0xa6a29dc29904ee 0xe44289465984a6) (w 0x14740778987015e 0xe4600980050a3e 0x19d442f88db07c9 0x19aa289c67d130e)) (q (w 0x13f4289852310aa 0x15d41c8850d0cf6 0x2ef40cc801301e6 0xe46147867d0cfe) (w 0xe7e1cf83771751 0xdbc1cf89e90cd5 0x2e0413182610722 0x9dc13c85810ffa))) (q (q (w 0x7040d9824103ba 0x19f429d866f0536 0x9d45de828f0cb2 0x19b21c8c36d0532) (w 0x27ec1f2439f87ee 0x2e040e5863516e6 0x15ec2ba86391112 0x124a286c1c10c7a)) (q (w 0x15d42ad45138886 0x18aa29dc4ab0af6 0x18cc23c851f11a6 0x72c5b983e50a3a) (w 0x18ec12185751702 0xe4428681c10c42 0x9e413a8bbd0cb2 0x7741b6829904e2)))) (q (q (q (w 0x147422443918536 0x2b457984f90396 0xc62224c01315c2 0x18ca286c00b024a) (w 0xee423c862b0a46 0x18e444485310a5e 0x93c113863b0892 0xa5c10282750482)) (q (w 0x7c41f281dd0aea 0xe440f48bbd04ea 0x12dc2b5455b86da 0x215611384b78ad2) (w 0x9d457982970396 0x12ac4eb855890bf 0x72c33b84b50cda 0x13f42bd857515e6))) (q (q (w 0x19ec301828f0cfe 0x89433e84490a1a 0x9d41f2824f044e 0x217c2ad828f040a) (w 0x7bc0f881e9177a 0xa3c3e9836d0722 0x7a45de885f0ab6 0xdb412c839103e2)) (q (w 0xa3c12c87d28723 0xd0c4298668896b 0x1dac33a84d3067a 0x1436255857f0aea) (w 0x148c19e88630ce9 0xebc1dc866b087e 0x12ac55d866f0a1a 0x7240eb818d0cee))))) (q (q (q (q (w 0x15fc2ba8b7d0396 0x199c1c881dd0b02 0x79c127867d0482 0x7c41f281ef0b7e) (w 0xfac4c8450d86da 0x14345d8867e8ab7 0x7bc0f885bf02ee 0x12d4113828f03ba)) (q (w 0x12d613a829904ea 0x14360ef81cb16e5 0x72c33b839f113d 0x180c13885751702) (w 0x70428683e504ee 0x155c14c8af10366 0x9643e9828f06da 0x9e414c439f851e))) (q (q (w 0xa3c1cf867f0fa7 0xe7c0f48bbc873f 0xa5a1cfc36d096a 0x2e0a25ac2751766) (w 0x144c42fc4f90a3e 0x15d41f5886d0c72 0x18d4255857f0af6 0xbc16c836a8a27)) (q (w 0x1dac07589170c66 0x24841d780390ca2 0x3cc289843b087a 0x18bc113821b0482) (w 0x774127863b0eb6 0x6340ea81d70b02 0x7140e486270722 0x9d414b84b50c7a)))) (q (q (q (w 0x7c41f281e9177a 0xdb41cf81ef0b76 0x9d414b821b04d2 0xe61b681e9177a) (w 0xe40eec75704d1 0xe7c12c82970436 0xdb40f48bbd04ea 0xe460d581e28073)) (q (w 0x18b2032c1a500c9 0x72c31a889f07ee 0x77c31e82710aea 0x70428683e50366) (w 0x9d45b485ff0366 0xa6414d827704f2 0xe61b6839f0072 0xdb61ae83630585))) (q (q (w 0xf96011802903c5 0x1032289c1ed16d1 0xe3450583110f72 0x1d6e15e83688ca3) (w 0x234e31e85470c59 0x236e31886270f72 0x23c60f1804503a1 0x25360dc81b31702)) (q (w 0x21624aec2790529 0x15b242cc4ad1406 0x2782328c5690ca2 0x94c4ae49758aaa) (w 0x26462568568930f 0x15aa4d3c37312e9 0x7dc32c49d78506 0x275e28489d693c3)))))))) (q (q (q (q (q (q (q (w 0xb0a4f4c5510c59 0x161c47d436586ca 0x280e178848c91f7 0xcda541c3f10c59) (w 0x18f254cc35700da 0x1cca54dc6230a92 0x205640a87070b1a 0x178a54ec7db020d)) (q (w 0x1b5255dc6990772 0x1ec19e871d163e 0x5b421f852500b2 0xee4382867d0c76) (w 0xc9a578c3af076e 0x17a421f82c9067a 0x16403d85f30bde 0x17ec0b68525076a))) (q (q (w 0xebc57885dd0bc2 0x17aa578c28b051a 0x2c32584c5e10a4e 0x75c11f82990aca) (w 0x1b844d684a703b6 0xc1436c8b5b05f6 0x1e2436280ab023e 0x1d4037807b021e)) (q (w 0x149c351816d02d2 0x1bc5d149ad87d6 0x8f458b8b0d90d6 0x245421f843b135a) (w 0x1b9c45883bb0db6 0xebc29385250c56 0xdac1418a7c935b 0x7a40f88ae90022)))) (q (q (q (w 0xa6c5a8807b00d2 0x245421f8ba5052e 0x2b9429181450cde 0x26b4339866b16c6) (w 0xebc44d84e71612 0x19f41dc85e0828b 0x8f458685b4935b 0x18ec57880df01c6)) (q (w 0x26b42c0857f0772 0xa2c12c828d028a 0x8f458685de9613 0x177457880df01c6) (w 0x9640a289ad1612 0xa2c14685810afe 0xa5c5748132828b 0xa40f18b8903d2))) (q (q (w 0x5ac58c80a5160e 0x199c339851902da 0x2c7c3c64af18a36 0x10fc19e8af100b2) (w 0x17845b18ae50cde 0x145c28d88b90cea 0x15fc12c83af028a 0xdaa0a2c28b0b02)) (q (w 0x1232578c07b00d2 0xee42f74b0985da 0xedc3824b0d876a 0x17aa586cb0d0bf6) (w 0x177258fc6db0776 0x91c14d4b238776 0x1b9a5b6c1e916b7 0x25d2586cb0d163e))))) (q (q (q (q (w 0xedc2fa4b1f87e6 0xedc3814b7b8dfe 0x1140ef4b7f8bf2 0x2e160d18b689707) (w 0x4345568899006d 0xf7c114822b153a 0x22663ed83af0cde 0x28409f82b90185)) (q (w 0x42c0b48229006e 0x2d5c44c80d7153a 0xa5c14d81e903de 0x5143ed828b075e) (w 0x2ab617780369133 0xa6c41281e903de 0x1f6c5ab843f0876 0x5141d788991747))) (q (q (w 0xbbc20984409133 0x36c01b82b70572 0xa0c1148a9d021a 0x7a40f78b690502) (w 0x2a763ed82970536 0x18aa5d8c51b0c75 0x146c293863b076a 0x5141d78a9d0c5e)) (q (w 0x96444c828d0f3a 0x1e761408b68828b 0x1e6244ccb8303c5 0x2da254ec2b7128a) (w 0x18e25c1c253049e 0x6dc0f14bb38a3a 0xadc1a94bbb837a 0xadc183873886a7)))) (q (q (q (w 0x2f062408b72977f 0xa5a4cec1711339 0x1bc41c4bc984aa 0x62c480864a9073) (w 0x9b40e48afe979b 0x166c2d54bcf84d6 0x16ae12a896a8b37 0x15a5e8c1f707bd)) (q (w 0x7d41ef40418082 0x10f41de813097a7 0x9cc088825a97ab 0x2f6605d810c97af) (w 0x2f6e06780d50f95 0x2d0402a828102a9 0x11325eec67303c6 0x1144323444d855a))) (q (q (w 0x192622886488c8f 0x1cf2225c4510895 0xe34288473d872a 0xe7e1cf8b60871b) (w 0x2c5a288c0ad16cd 0xb423940e781ce 0x29461548a5088e7 0x235a58bc0d717b5)) (q (w 0x444ad48d78b0e 0x71e27481c692b7 0x227a274c5850fc1 0x109459a47e18b0e) (w 0x2cd620e8a72913f 0x2d8a5b0c0d513e5 0x2e6c5a54b5196a2 0x1976228865c9697)))))) (q (q (q (q (q (w 0x28024a1c41f1285 0x151c4be4a018842 0xec620b83b092fb 0x26523b1c4210ec5) (w 0x5c44ec4995883e 0x288e1758a2293b3 0x10d24edc42513b5 0x163c51e44358b1a)) (q (w 0x2c9e2608b26947b 0x27724aac41712a9 0x146450749dd883a 0x21b62a5886c941f) (w 0x2232475c38711d5 0x16142c1488d832e 0x27b62c789ec96cf 0x10c25cdc41d07d1))) (q (q (w 0x10944fe4bdb882a 0x27f65d28b62884b 0x13325d2c58d0865 0x105421744cd8afa) (w 0x3ac00280ee97bf 0x1284026830481d7 0x6744ad40ef893e 0x28062a38a0092b7)) (q (w 0x26f21d8c5890761 0xa343b149bd882e 0x24f620e893c8ec7 0x28f24edc28f13b5) (w 0x83c2244a3d8832 0x11262c5886c841f 0x23aa436c4191435 0x2c58148eb87f2)))) (q (q (q (w 0x2236002888c9437 0x27b2581c54316cd 0x107c4e344198832 0x27b62c48a36938f) (w 0x27f251bc07b1499 0x107450349fd8a46 0x13362b884cc883b 0x2d6222ec4bf08b9)) (q (w 0x7a45634571966a 0x180c3ed829b052e 0x10cc0c181810bc2 0x1d40a285810aea) (w 0x9645b180690b7e 0xa40764a078516 0x1f7c14d81e30fb6 0x5b40b580a50536))) (q (q (w 0x6044f64a4d96c6 0x2ba414186030cfe 0x16fc2c087db052e 0xa2c0f48b4b03de) (w 0x16fc33c8aa904b2 0x5142c081ef03e2 0x281c12c8a4d0516 0x1292503c28b0cde)) (q (w 0x160419282f703ae 0xc62554c4a90afe 0x2c14080b7023e 0x19dc55484d2816f) (w 0x15d4192866d05f6 0x19e40f385810afe 0x9645b1875503e2 0x2d8c3aa80590516))))) (q (q (q (q (w 0x1d3c33e431984b2 0x1e7c50b86748e9f 0xc1416488ab0cf6 0x245c1cd8b3500aa) (w 0xa45c482250cd6 0x484336829701ca 0x5142c08281154a 0x2d2c0f881ef0ce6)) (q (w 0x5ac18e828b03d2 0x9645b1816d018a 0x285e58c81328f3f 0x2d8c0b6816b072a) (w 0x281c18c8b510f3e 0x27f4335479f84b2 0x96418c8b510f3e 0xa0450b43198516))) (q (q (w 0x93c45c8297072a 0x5b414581e91696 0x9645b1875502d6 0x2fc1ff8bdc8f3f) (w 0xa419c81310266 0x3b458c8917058a 0x5142c083950736 0x7a45a581ef0ce6)) (q (w 0x1d540b5828b1202 0x9645b1816d018a 0xb5449140bf8f3e 0x3945a78a5f0092) (w 0x5ac3aa80bf0cd6 0xc64334878d02da 0x9645b18a070516 0x19a44f883e6817f)))) (q (q (q (w 0x297c1b8837507ee 0x2d4c162866d021e 0x2c5c06783990736 0x180c081867f018a) (w 0xa0411482830cd6 0xa5c1e383d3006e 0x2fc3ed8ba316ae 0x15ec0f781e91696)) (q (w 0x19c431f81450b02 0x9645b18a070516 0xb561b882f8817f 0x514062839916b2) (w 0xb2c16386710c7e 0xc9c1928b510136 0x1e342bf858100b2 0xa6c3ef866b149a))) (q (q (w 0xa2c12c8b63017e 0xb541fa89748633 0x47c301866d05f2 0xb2c04d831902d2) (w 0x19ac1938325058e 0x1f7c02c878d16a2 0x15fc05f829b149a 0x2d8c338863f0b02)) (q (w 0x219a05fc28b04b2 0x23ac21e42c78006 0x19e41a4866f087e 0x78c0f781f10b7e) (w 0xb2e19e86731202 0xb560f781f115ed 0x2d8c165866903c6 0xb2e05f828b04b2))))))) (q (q (q (q (q (q (w 0x96405f82d51499 0x11ac57643198516 0x2bec0b54371805a 0x19a419c802d02da) (w 0x9645b182cb0632 0xb2e05f833d0516 0x139418cc1c11691 0xd0c33c829b120e)) (q (w 0x1e3403482d50b7e 0x19cc05f833d0596 0x2fe145825916c6 0xa2e36b83410bb1) (w 0xb2e2dc83410c11 0x126c1bac04d03a1 0x11ae47881de87eb 0x18fe12382451691))) (q (q (w 0x13a2338c2b70971 0x15d4215478d84e6 0x1154077479f8b02 0x23c62288867857e) (w 0x27c6229845509c1 0x27f64f889071691 0x85a503c0bf16b6 0x14011823f0a42)) (q (w 0x19c6338848a842f 0x207a50bc11f14ed 0x2aa651b8a4d977e 0x27ba563c51b017d) (w 0x149405f4af78092 0x18ec3b4863295f7 0x51414685750c6e 0x192a3b4cac7140e)))) (q (q (q (w 0x37c073839b0592 0x219c0e84a07818a 0x9043b4807b0c7e 0x77c44c86490536) (w 0x2bec05f825903c6 0x219e2c089648ed3 0x1cca4b2ca510879 0x2cc2563c71f08f2)) (q (w 0x8e414d4b5380de 0x2da23b4c0bf0ed2 0x149c3154ba38506 0x2f7606b8168977f) (w 0x2eb25f0c2910ad1 0x5b25d6c76903ce 0x38c5834be380d2 0x1fb44034be581be))) (q (q (w 0x237c03d8951009a 0x2f9e5f2816c8fdb 0x240403d80bf0fda 0xa343b481ef0b76) (w 0xd2419f81ef0b8a 0x2f9a3f6c33d0ed2 0x525f4c07b1202 0x2fae0b6875501c6)) (q (w 0x5b43aa80e30c95 0xd0c3644bed97d2 0x8f44674bef8b96 0x2fc037816d02d6) (w 0x2fac1a18bec847b 0xb2449e85c8919f 0xd0c2e385cf0baa 0x2ac122823e927b))))) (q (q (q (q (w 0x192c06f8a770022 0x1d40ec893d0d96 0x14940a28be9119e 0x8f405f85270a42) (w 0x37e3b481e903de 0x15ec11ec3731735 0x7642308338919f 0x15fc101823f033e)) (q (w 0x7a45b48245067a 0x7bc2dd83430c52 0x146c31d84790ed2 0x37c05f85250c66) (w 0x1cc2d24203851a 0x10142b5446180f2 0x22242ff8283127b 0x233c4d2811509f6))) (q (q (w 0x118419b82f70c5a 0x7a45b4833d028a 0x7bc2dd83430c52 0x18cc3f6862f0ed2) (w 0x18ec29086390a4a 0x2fc293862b0a36 0x18b23f6c28d01be 0x1fb410180c5166a)) (q (w 0x148429386390c56 0xa3406f80bf028a 0x80e03c88a081bf 0x146c319891b0c75) (w 0xa0c14b47ed8a4a 0x15fc2ba87ec9143 0x1da40f380bf051a 0x7345f347ed81be)))) (q (q (q (w 0x259c25d48cf83ae 0x192446784bb8942 0x1c6c23c872e919f 0x233c154849e9737) (w 0x11e439248cf8c92 0x12a446b88cf0e2e 0x15d426a84d3158e 0x132c3b481e70afe)) (q (w 0x146c29287ed01be 0x281c11f48cf817e 0x1bc03a807b03b2 0x1da405f81450b02) (w 0xa5c14188ce83b3 0x281e0088b06919f 0x7a40ce8b41001a 0x2b1c0ec85a8958f))) (q (q (w 0x2d04006895b0022 0x233c05f85250fda 0x1c4a0ecc76903d2 0x15d40ec87091236) (w 0x37c3b481e70afe 0x76605f851b0a4a 0x16a2467c0df1759 0x7a45a0800d0022)) (q (w 0x16a448d85b4975b 0x1da40f3857f0aea 0x2e5428d852501be 0x2fc0ec82390476) (w 0x76411d8b550fda 0x2eb206fc7ed017e 0x233a11cc709048a 0x14940ec823908f2)))))) (q (q (q (q (q (w 0x4211dc0bf0ed2 0x37c11d8713048a 0x2fc28d81d90372 0x442da40df8ed2) (w 0x7663898007001a 0x8ee0dc82450496 0x1fb600183030b25 0x233e37284fd0dd1)) (q (w 0x164a48dcbe9017d 0x246c001804b0a4e 0x5ac05f807b15f6 0x2654394491b80f6) (w 0x149c29086e30de6 0x1b4457d8719028a 0x1da406f81f11236 0x1da406f88c5017e))) (q (q (w 0xe8c19940bf851a 0x5161dd8b9c81bf 0x27c401c863f0535 0xa3605f862303e2) (w 0xe7a3b4c2711011 0x7c44f8829b0c7e 0x10c03e428d851a 0x246e13a8b48918b)) (q (w 0x2bee271832d093d 0x23925aac3f709d1 0x11e45934b958806 0x27761fb89dc973b) (w 0x18fa5f3c34311ad 0x13f438a463f88a2 0x2cfa5f4c7130e22 0x442da87a909fa)))) (q (q (q (w 0x2fae5f48007001a 0x6425f6c0050259 0x1144003800d0022 0x2fce100895a97e3) (w 0x1b4a5fac0110315 0x13ca5fbc5d50686 0x13f43944bf9888a 0xfdc37b4bfb8e5a)) (q (w 0xfdc37a4bfd8c36 0x13f433e4bff8c32 0x18e2601c67b1803 0xb543344c059112) (w 0x94c0f4829485ab 0x9b4025812c980f 0x26b43354c0995e6 0x291c1538332935b))) (q (q (w 0x29be03c8a6e948f 0x28aa605c1cb16c9 0x28ae15682a90566 0xcd2606c03916c5) (w 0x292a238c84908e2 0x2da22c0c5810aea 0xa5c14d827503ea 0x3012525c1810b76)) (q (w 0x18d2602c5210a36 0x9c43f04c0f8a76 0x304e59385ba9823 0x15fc2bd88370925) (w 0x124e31e86350956 0x20de123824516d1 0x305605f80390c45 0xee45df4837906e))))) (q (q (q (q (w 0xee459a4bbf8bba 0x2dbc538850e982f 0x3c2d2450f896e 0x144c0ef4a718012) (w 0x303e25d8c0e96df 0x2da260cc51b1829 0x18e45aa863d04fa 0x17fc31685210346)) (q (w 0x9c40528125047e 0x18ec41b8af304de 0x188c60a820b1832 0x9dc311420b817e) (w 0x2d543164c1b817e 0x9c460c863b0c7a 0x17fc60a85210c72 0x9f45c24c1b9836))) (q (q (w 0x305405f86231836 0x118401188c4970b 0x27bc0f28b6903d6 0x29c405f862304fa) (w 0x303c31b4a718416 0x29c431e8c05051a 0x20dc3248b85047e 0x188c1378271182a)) (q (w 0x304c3144a71817e 0x11840f381eb08f2 0x14940f281df0c66 0x2fcc0d18b6f0c6e) (w 0x306431d85750c62 0x29c460a82010416 0x18da105c0bf0c46 0x13f4138828d0a76)))) (q (q (w 0x29c61fb84488a77 0x82c5c2c837052d 0x19c63388b728417 0xa6a5f9c5211829) (w 0x2e1413a8b690362 0x2e1641b80bf0c46 0x3445dfcbbf1349 0x1494319828d0c6e)) (q (w 0x305428d88890c76 0x169406d8bbe980b 0x18dc13c8889180a 0x8fc5f98639051a) (w 0x149431980bf0c46 0x20dc5c2851b0c76 0x2e1641b8297182a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048975366),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,657604719695413264),(28,12550848575),(32,112163810410637),(50,96768365830279),(70,8117508747569197695121),(91,815238954265763984),(95,516155),(111,977399330599723210),(115,824246153117778006),(117,963870386419859607),(119,1062978719843991756),(128,5829873742162616893457),(151,102265185861787),(152,8412728724089973891266),(160,121508115734677),(162,4464634536725028732953),(164,121508719665298),(179,716158662482223246),(195,1342130966025822218),(196,11289920815357093109778),(197,873790146729820294),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(201,873791246241448070),(202,873797843311214726),(206,13087703208),(208,1324114368224616454),(214,1035927981128999046),(227,14905523218638552064018),(232,128655344099466),(236,136351522816120),(238,71031328720402176262225950),(255,12416393270),(257,114363102060679),(260,119309226336310),(261,93469092077598),(263,1099011912359174291),(264,102266796662930),(265,1089973376620331187),(266,1089971177462849682),(267,57128607994349596349423751),(281,252231819058208790),(284,1035929631403155558),(285,101717107941496),(286,4501523517975896342554),(307,8412557568058988847247),(323,1139544860908757149),(325,9298086833846011830353),(326,16174530623),(343,14794739153262386675778),(355,102265051635847),(357,7600761199081552486428),(360,936862535436583047),(362,927841590675382326),(365,963883583378350214),(366,1035941177416278150),(367,69521130771167260737863874),(380,2028466290842674116885172300431366),(382,391845605254864921),(383,12175328513094859710474),(386,113263389532298),(387,128656552321162),(396,1049464069919506608),(399,1085495618804785294),(425,9298244509316563935374),(434,72846193301957052991029393),(438,8412728724089973784721),(440,128106460790951),(442,128656485073067),(444,117661972979858),(445,133055135768722),(446,133055269986450),(454,134706416558269),(456,127005405331591),(463,12214329375),(469,896316391606640786),(472,563003285574426704),(479,113813011087499),(480,8412692696941886718105),(484,16711549081),(491,102815008792718),(493,1117015867454570648),(495,100067639099446),(497,132502560841870),(498,11812397191),(506,130305752514731),(508,1026942225639678146),(519,138553499295900),(520,4169401061505165950993),(524,549501283456376894),(525,1835103),(526,517964540790104138),(530,3210012709596625575950),(534,29319919523416564853637149),(538,4464548965584470278169),(547,1094503917571096746),(548,4612231017211802509404),(549,1859799),(550,16242262243),(551,544999333096251417),(558,544997684231815238),(559,8412566580757882339498),(560,932331994083352606),(562,114363102445727),(565,128655344140454),(568,5111761502976456159726419741827214),(569,109413622153383),(579,1117024664621465768),(580,1080992019110232232),(581,1117020816129196200),(582,1117024664621220008),(584,21270183535851543102898591488895836242),(585,5111766453827225198434244408721438),(586,7489927593560938135594),(602,139104328573109),(603,1139544862251368636),(604,138554371817676),(605,1135039063265132714),(612,14352071353534306369614),(614,2535603294400293739227754827317336),(615,4612194985665668907088),(616,38690090848701209583083568),(628,563016481593065532),(630,4501528034770401583191),(632,4501528034769931788338),(639,130307833077937),(643,5132066196407620016681475903127746),(646,9298244508215709925542),(647,76473708765688922161774772),(648,133055739748507),(649,1085466478122352670),(662,1974329),(667,119311374639250),(669,467989092031979538975669346334),(670,129205234262170),(685,15100256345),(686,761188061149233288),(691,5132063721132041249219137427275970),(696,56221765744885428398841878),(704,4169401060403976577041),(712,14351864145614343323654),(713,8486466158039661658246),(714,3318037),(717,2711851),(719,80273610948675),(720,3186995),(721,7158183480144260448407),(722,711649014735487006),(723,132506990739625),(724,1035908187906162790),(725,136901748301977),(726,1089951383434608754),(727,1080944184179867760),(728,702641815480746012),(729,67707778714526292569571424),(730,1116972981198831736),(734,125903880405126),(751,684627416971264024),(768,1053922586415644778),(783,15705358563),(799,124806986391728),(800,56523997397983206578798646),(802,102266662355002),(803,2040035),(804,1859767),(805,927821796849270862),(806,117659825143894),(807,409860003831472150),(808,76473265980763713637466300),(809,139100771786905),(810,391843406298734618),(812,16711549097),(813,414381198463688735),(814,1090000867430719627),(815,3579024168757156331537),(816,138550546071676),(824,623996742093045890855978008744),(922,126457662546031),(923,596758131887771846590951170242),(924,113813011112078),(925,8264979067335235330075),(926,778327),(927,4722911482203815600216),(928,1035930175721955355),(929,4722861930511809888315),(930,8855473062466563088465),(931,8855148803293056737310),(932,4722915984153504366654),(933,15839617219),(934,1026940026280878283),(935,100063612026934),(936,129205166981262),(937,1080949679992873053),(938,10671513742),(939,1058439931279917086),(940,113810125037703),(941,8265100726655300206736),(942,15704998011),(943,131956831281259),(944,1085497268072218825),(945,409860003831472142),(946,38690090776634818042658848),(947,8965991420966902775942),(948,16174743613),(949,4612231016111619637304),(950,136353267253343),(951,1139543212648366288),(952,1085497268139466959),(953,1139543212648317130),(954,563003285842886688),(955,1121520012542247048),(956,123709018415257),(957,1974456),(958,132506252411087),(959,1139513522008596634),(960,118208171548814),(961,118208171557017),(962,716157013415608398),(963,13892837530),(964,963850593868234838),(965,8302003194510626160776),(966,4612231017210392829981),(967,138553297805468),(968,6715330995444975190070),(969,851267201528725534),(970,125909182128248),(971,16174743721),(972,132506252411081),(973,14362591327),(974,851272699154243614),(975,436899747296051263),(976,138550948356154),(977,80273610948698),(978,118210050646163),(979,138552827412575),(980,1134987379708313724),(981,1008886590141939808),(982,837749804301860922),(983,1135009373028253852),(984,9335079445721628926146),(985,1040449725382910154),(986,9335174022963675128002),(987,9335079445721024839833),(988,9335079445721964413122),(989,14362075215),(990,129207784136843),(991,9298248997517256466510),(992,15369683039),(993,64080595611984007657504902),(994,1085491220020134095),(995,129207784038539),(996,16980418780),(997,819735405792378934),(998,824246153252077704),(999,9150593984536427307062),(1000,963874235985084474),(1001,16980074672),(1002,113810125045899),(1003,113812004135051),(1004,139100771524732),(1005,12416393279),(1006,113811266027679),(1007,118209916428351),(1008,563012083009683516),(1009,138550546145404),(1010,14315123807345938333762),(1011,68010231755542662560481310),(1012,16980418748),(1013,1080977170870689822),(1014,8671005660219421343883),(1015,10671571083),(1016,87421510426771),(1017,102815008759955),(1018,139100771729562),(1019,316950433158321369041252646929),(1020,138548934877277),(1021,842260551895662682),(1022,129205167063206),(1023,87421510402187),(1024,102815008735371),(1025,1139543212648317098),(1026,129758144315579),(1027,113810125045910),(1028,16174776504),(1029,716155913232826392),(1030,4722803382616874156064),(1031,68010231755555856700014646),(1032,1134993976173994014),(1033,1035927981263085710),(1034,138555109933185),(1035,136355549806721),(1036,123157383282784),(1037,123708951339167),(1038,1135039057694302232),(1039,1035945575462789254),(1040,68917073707744516361486534),(1041,131956831969391),(1042,995414277253963912),(1043,1013410532143865992),(1044,954867036932235413),(1045,1080992564033478686),(1046,127005875323022),(1047,1035941174596984862),(1048,1053955573106466846),(1049,136350046027871),(1050,1035945575864721494),(1051,101715429285918),(1052,102816149659787),(1053,74962293209726508034556072),(1054,131957099716711),(1055,8486340030308973068315),(1056,102816619602090),(1057,132505715417264),(1058,396364600662482975),(1059,138553498763357),(1060,138554573168849),(1061,1080987070167130256),(1062,12617982121),(1063,1103485275215413400),(1064,1013422628717961364),(1065,1040445877024571527),(1066,9335133493863080468661),(1067,36876480528639309231087642),(1068,1139543212648267957),(1069,4280162597888548659250),(1070,4722911482202137485337),(1071,9003105606939358675090),(1072,9298244509315087335593),(1073,38690090848701209583083600),(1074,37783396483988588099002448),(1075,3800425643785434161174),(1076,118761685803158),(1077,129203757637771),(1078,508960090113040416),(1079,4280162592940209168439),(1080,102815008735379),(1081,1135011022429954204),(1082,129205167063182),(1083,252231819058208793),(1084,131949046661206),(1085,7651246166),(1086,102816753819802),(1087,963872037163901014),(1088,13892837526),(1089,1049409090042396728),(1090,995412079573180603),(1091,8892375592454631850127),(1092,9298275992726473170974),(1093,752161617823416390),(1094,6789163014883785252999),(1095,977373487780929670),(1096,544965794837291033),(1097,8053899350),(1098,16711041110),(1099,8053997654),(1100,11812520075),(1101,7651115062),(1102,38690238436167345779466269),(1103,396364601467789343),(1104,16980050101),(1105,4612235524110098776114),(1106,4464503913093844484121),(1107,6309335946452093329434),(1108,53197975487833860626407450),(1109,1053944578527314058),(1110,563010433071145022),(1111,9298244482926741102748),(1112,16242229475),(1113,38690238463189494440665117),(1114,8892357580805304344770),(1115,113810125013127),(1116,16710811702),(1117,4501523521823851372599),(1118,4243165518152532975642),(1119,4612181467718820020255),(1120,68916704763853643288092819),(1121,4243030392569445408790),(1122,7600770212331275804806),(1123,1139531664621740211),(1124,11409891470),(1125,265742617940377622),(1126,139104597278907),(1127,9298249001915302977622),(1128,1053944578527420558),(1129,138549069307934),(1130,4464621029226829250616),(1131,563012083009585200),(1132,1040449725315760270),(1133,8302030238648714092574),(1134,8412710712439907877058),(1135,114363102478495),(1136,74962293209726508034818248),(1137,9039931536143424225474),(1138,8412728726839155589314),(1139,1085497267669557424),(1140,9187505493132019597506),(1141,8412710712440109154446),(1142,4612235524110098907218),(1143,8412728725739174199490),(1144,15772459214),(1145,71633577741666679998275676),(1146,1049399193229639718),(1147,508963938873507888),(1148,129203757498507),(1149,4612194985665601798224),(1150,113813011087519),(1151,1085491219147604166),(1152,13893132447),(1153,963850593868234847),(1154,15369617503),(1155,1482928),(1156,927821796849270879),(1157,1116996073896181912),(1158,8892357587952331268290),(1159,87421510361227),(1160,113261912252470),(1161,113259898986520),(1162,15101264077),(1163,1117016417008984216),(1164,14362984543),(1165,1026924631440097448),(1166,87421577486478),(1167,3579064714900315496473),(1168,15101296841),(1169,1035927981263011974),(1170,118208171581587),(1171,12617867407),(1172,963856087936098331),(1173,117657945497624),(1174,131955757547615),(1175,131949650640955),(1176,3210012709596625584153),(1177,133056142303399),(1178,123709823754385),(1179,436897548205604886),(1180,36876480672772091640733722),(1181,15101239507),(1182,1139544861244358813),(1183,3468253615829677195286),(1184,2914864803867382726673),(1185,3948067152569081397327),(1186,8412728726838417309849),(1187,134702725243050),(1188,4722884455657577889854),(1189,3468253615829677219862),(1190,128655344214185),(1191,5756068777307792465944),(1192,114363102093451),(1193,900821639964467334),(1194,436896997308817433),(1195,28412671625748202878320657),(1196,5111781311226121239412233716990152),(1197,125356406628520),(1198,139100771778736),(1199,4722875449008146145360),(1200,87420973473808),(1201,16980050077),(1202,8412728726838685819080),(1203,129207784546474),(1204,38690238350587407785787421),(1205,12550865053),(1206,4612194985664729038907),(1207,55919313100224310939861132),(1208,7711315536895518933024),(1209,127006949064846),(1210,3468402267056396263453),(1211,124807925784691),(1212,4722929493302515032126),(1213,4722861937658837033022),(1214,4612095880082298912797),(1215,9335079445721628868802),(1216,114363102478471),(1217,833236307928842344),(1218,4722911482202070376473),(1219,1139547607473193129),(1220,15637807273),(1221,16174940329),(1222,4722911475605067718681),(1223,109412078436487),(1224,1139544862318485692),(1225,36875705900513246224801823),(1226,4243215057748501389391),(1227,130307229155533),(1228,36875595084923771172503583),(1229,38689205319407381657133081),(1230,28412044404923949471973401),(1231,71032878368518053767520450),(1232,4766935778193287541307972288839874),(1233,1085489020191482032),(1234,544999334170386520),(1235,34760085716187645504610333),(1236,596758432052740983653374066720),(1237,3468402267055859392541),(1238,9150548930945954291766),(1239,1139544312227045589),(1240,15101239504),(1241,102816283861146),(1242,4612235519711716819006),(1243,10671538315),(1244,4501442453732627988506),(1245,36875595084923771172569119),(1246,436896998114123801),(1247,990894733030301844),(1248,3357699264821437128733),(1249,626472622171585122908373622984),(1250,391843957598208031),(1251,576519582283063358),(1252,8634116676221453066444),(1253,1053956675907190982),(1254,9298244509318241714380),(1255,990879339733221515),(1256,8634008583232654786698),(1257,66498742214450520209424524),(1258,123708816728209),(1259,139104932823221),(1260,3357699268669660700697),(1261,391843406298734606),(1262,4612203982418153283610),(1263,4722911482203211227161),(1264,16712081577),(1265,69521130771167260804972683),(1266,579425459516329135913662243016),(1267,4722884457306241327166),(1268,86869673861150),(1269,1139544860908806301),(1270,4612122919273658318877),(1271,873795096142897298),(1272,16175112368),(1273,87421241925767),(1274,4612231017211802476632),(1275,113813011087375),(1276,3210012709046534217745),(1277,38690238463189494776291388),(1278,16174678184),(1279,9335151511563212128460),(1280,562999986703556637),(1281,1117024664621359272),(1282,1062978719844114637),(1283,68915929865474763698290822),(1284,12617965721),(1285,9335079443521531822237),(1286,9335169527061367455961),(1287,8892393618398818992328),(1288,16174776465),(1289,132506990485703),(1290,132506990485680),(1291,100615985537171),(1292,1026924630164873355),(1293,1089973926375932043),(1294,139100771664026),(1295,73450951463264434129584322),(1296,8929066404872709161106),(1297,1139543211440201929),(1298,4464621029226963197977),(1299,846779545692643467),(1300,8892357587952868163778),(1301,138554573152451),(1302,8892357587952868188354),(1303,1139543212648308937),(1304,9335169527061703000269),(1305,65289816507438526236926088),(1306,8486322014260860928139),(1307,1053956125547028618),(1308,16174743697),(1309,9298240006267967611082),(1310,508960090381475872),(1311,1085496717980852429),(1312,8929070911221921120426),(1313,626470506330048875623198916802),(1314,113810125045905),(1315,8486479672687237652682),(1316,38689205319407381120262161),(1317,56524071180425108685832221),(1318,579425459516324627911827079302),(1319,64383048328715367900954771),(1320,1026942225639629000),(1321,1058460275534053515),(1322,9298244509318241714379),(1323,1058460275534569670),(1324,76473450479740094625972418),(1325,1117015867454570701),(1326,1094478076094881962),(1327,113812742332555),(1328,3357699267022003896351),(1329,8634044614779057307849),(1330,5111781311226121239412233716981960),(1331,132506990731433),(1332,1094477525197996179),(1333,129207784521837),(1334,7379494858986439647366),(1335,127007486197895),(1336,37783396492999086157029405),(1337,4243174525351855054870),(1338,6899902026121131114550),(1339,100615985512595),(1340,37783396492984789552783385),(1341,815237854552817804),(1342,138553566240924),(1343,8634053621978312048841),(1344,1139547610761625781),(1345,711637467111596062),(1346,4243165518152532975645),(1347,9335174022963675136194),(1348,9335079445721091997890),(1349,1139544312226742453),(1350,596757225045801650684908077250),(1351,517946396431925270),(1352,75264044999737504878420162),(1353,16443211957),(1354,8375366807148838051878),(1355,66498926812511039862808716),(1356,123708951314577),(1357,1135009371282956318),(1358,8892357587951592947865),(1359,100063947743286),(1360,1053942376617959478),(1361,129758144315531),(1362,6715331001493094449206),(1363,8486335539904827965599),(1364,579425459516324605921594523782),(1365,6715330993793694294070),(1366,941344690761965702),(1367,38689205319406831364472861),(1368,129205167079578),(1369,873792346357121158),(1370,4612231007314720849945),(1371,11141259406),(1372,1058470171071824010),(1373,9150422813659485626426),(1374,819723858168487990),(1375,4722803379867624931353),(1376,837769594638655542),(1377,8412728729037172129949),(1378,102816485294234),(1379,125356406612110),(1380,6715330993792620306486),(1381,16175014089),(1382,111611101757579),(1383,119311441322126),(1384,16175136976),(1385,4169401061505165942801),(1386,123709823770769),(1387,11812544665),(1388,16174629030),(1389,11342651537),(1390,12617949337),(1391,12147990681),(1392,1094478076094660755),(1393,12349513885),(1394,819708464468508697),(1395,113811265994897),(1396,851280396406726710),(1397,990895282651816076),(1398,1049465169229701254),(1399,127005405561001),(1400,8855378519866314317967),(1401,103366643761299),(1402,66498447057536491931697290),(1403,873795095136190603),(1404,102816686669981),(1405,72846488553454369823391887),(1406,3357586662186302021646),(1407,873796744135131270),(1408,70730646787499309766131846),(1409,4612231017211601076286),(1410,4612231017210728341529),(1411,873778601589293190),(1412,1117024664621293736),(1413,1135009373095329948),(1414,1117015867252736089),(1415,118208171458695),(1416,7895855044022946676817),(1417,48060409819999336426815512),(1418,8855446083207178027152),(1419,716156463526002742),(1420,963870386017198219),(1421,68917073748281311054282909),(1422,8412728726288862822557),(1423,3579091738697908314141),(1424,1040445877024710791),(1425,5829855740962542395422),(1426,8412728721340187795601),(1427,4722875446807444717585),(1428,963870935705796703),(1429,1135040155125456986),(1430,9187505490382569357407),(1431,1049465171377447046),(1432,87421711663243),(1433,64685169202236523451367563),(1434,517963990832963606),(1435,102815008792726),(1436,8855274911783164182555),(1437,102262634922038),(1438,133052786163728),(1439,1089970077145645170),(1440,125356406612103),(1441,1089970077749624946),(1442,8412589094907325849746),(1443,846779545692659851),(1444,125356406603944),(1445,837769598330011711),(1446,1026919682362458202),(1447,6863008530825745580095),(1448,837769596048105535),(1449,10671595659),(1450,4612231017210325729309),(1451,10671562887),(1452,102266795933759),(1453,12282364073),(1454,38690238458685343916318749),(1455,5030641769895663112414069523923122),(1456,87421443252359),(1457,102266796490815),(1458,873801694353686698),(1459,4612235524109763330110),(1460,98967322083358),(1461,569500175364061186509813252126),(1462,1499305),(1463,8892141384930560294942),(1464,37783101309046415134425105),(1465,1135039612953886896),(1466,842260551761551502),(1467,873797844183695503),(1468,38689205319407381053177873),(1469,8634085116382599127127),(1470,102816753819818),(1471,8929233021562488823895),(1472,12416532649),(1473,136901614092318),(1474,801727604352081950),(1475,87421510402183),(1476,136904499994759),(1477,1080977166776803345),(1478,9298248963432396005392),(1479,96768164618375),(1480,72846340947976033335263408),(1481,118209983070266),(1482,68917073748281861346967709),(1483,837763549405339794),(1484,8264979100320718872634),(1485,9150675058121249792105),(1486,38690090848697359345778705),(1487,977351496004698168),(1488,1139543212648366256),(1489,1139514620849143838),(1490,4464548966684519170080),(1491,103366643671179),(1492,1135030815652741276),(1493,6493956555211755569288),(1494,1035953270701826150),(1495,12550865077),(1496,100615918125086),(1497,127004197142558),(1498,6789199049178161004692),(1499,842274296663621662),(1500,102815008669835),(1501,15637749902),(1502,819754099503513663),(1504,9298280541963685331113),(1505,102815008710798),(1506,1058470171071963274),(1507,91819892392071),(1508,16711647385),(1509,129207784521915),(1510,6161928673233353097294),(1511,7158183480143924879494),(1512,1085467577835462710),(1513,819754100107386934),(1514,68917073743778261719703746),(1515,37783433147766762685849629),(1516,7969822201690302128264),(1517,4722803382617142591520),(1518,100615985512601),(1519,4722803382617142657056),(1520,1139544861982531761),(1521,10671538321),(1522,7158160946752423837834),(1523,4612194984014454849553),(1524,1135043461781430389),(1525,9298276038910189830261),(1526,711654513434509447),(1527,8265069165717538734161),(1528,15235186856),(1530,68915929865474765376012422),(1531,8929151952371149840465),(1532,4501523526773063172146),(1533,9298249016208954138736),(1534,1116978477884440669),(1535,1089956880120168541),(1536,9150404784419448447030),(1537,9150675031733708955702),(1539,16711647401),(1540,7490224873471770607772),(1541,1058452577677959344),(1542,12215107647),(1544,851249056633938012),(1546,100066161844254),(1547,4464630029828476837910)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577931,get4 s2577931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188c5c28261052d 0x20de1058837017e 0x18f4290853b0c71 0x12460a826b04f2) (w 0x188c41b81cf0c6a 0x18ca29dc20b017e 0x714292850f0926 0x20dc0e7828d0c6e)) (q (w 0x98460a8201041a 0x14ec05f86230416 0x73e60a8bb10a56 0x239a100c3b91349) (w 0x27d431b420b83ee 0x986274863a841b 0x1d5c146c1e915dd 0x9442ee44939056))) (q (q (w 0x9dc2ff817f1496 0x18ca29dc27516d2 0x18dc2498837897e 0x18d40e58b6e8927) (w 0x6dc23f86330986 0x239c4b884e491cf 0x96429d849303ee 0x162420d827516d2)) (q (w 0x9e431e862f07f6 0x18b2249c2770bfe 0x162420d81cf12f2 0x18bc24982790c7a) (w 0x10ec0dd88248927 0x72c146453b8536 0x2df45c08bf091cf 0x292e13e826a92e3)))) (q (q (q (w 0x2dbe05f80390bc5 0x294421088df0bb9 0x17b4489892b0786 0x24aa5c2c4370be2) (w 0x9c42744bb18a46 0x2fce21f841a977f 0x2f325c2c41b170a 0x5ac3aa80290092)) (q (w 0x1ec0f081e302da 0x177423c88f703ce 0x24ac28c84210bf6 0xcf41aa85f70bda) (w 0xc745d885f3170a 0x2c4a47bc9130836 0x202a495c39501ca 0x442ef480b8982))) (q (q (w 0x17c400385f1001a 0x3400386009627 0x6325c2c70d0022 0x192a5d8c011000e) (w 0x1b2c008800d000e 0x97605f825c980b 0x1d8c607c1110c19 0x63456c4c1382ba)) (q (w 0xa0c0c5c19d0316 0x30560f889f095b3 0x306614b8283000e 0xf6452f80f10205) (w 0x7e421b8369006e 0x207c061854109be 0x114c22a89f10f92 0xaec22b82bf0582))))) (q (q (q (q (w 0x145c1428ad9001a 0xa5c141851b0a32 0x10dc20640c39832 0x11543e4854109be) (w 0x115c15f82c108a6 0xa0c14280c30022 0x10b434440c3852e 0xf6620d86050d16)) (q (w 0x303a216c54f10ad 0x2784061481f823a 0x44003818a8187 0x93c22a818b801a) (w 0x138242bc0c304a6 0x14e429a885717c2 0x9e413440c38186 0x14e613c85688a6b))) (q (q (w 0x17aa42bc9f11691 0x1e8a56cc0cd018e 0x1c2d887ab07e6 0x525f0c00d0022) (w 0x16da607c5b10302 0x15260cc18102fe 0x306e0aa8151007e 0x9460ec1d103c1)) (q (w 0x4742ff4c1f8006 0x10843144c21822a 0x44c3024c23883e 0x1784064866a984b) (w 0x5e42e54c2795b2 0x3400a4c2982ee 0x163420d842a9857 0x16a2616c4290776)))) (q (q (q (w 0x1c240068011000e 0x2cfe0088b3e985f 0x10a4342834107b1 0xf6630285c10302) (w 0x1392618c41b0b05 0x3343314c3386b2 0x30d628f85210d0e 0x96a4b6c0bf12d9)) (q (w 0xb14017425b817e 0x30de0118168805f 0x30e606980dd0319 0x5440a680530815) (w 0xbbc043803680a7 0x100c3518944810f 0x30ee1e386dd0c16 0x1a1261ec1ef0531))) (q (q (w 0xf7261fc0bf0072 0x1a41f14c418712 0xb24263832687c7 0x1194172843e9887) (w 0x4c403b82d0988b 0x2fc613815a85a3 0x312602c8762988f 0x312e0b581210f11)) (q (w 0x48c2d1c5a302d1 0x313e0928788989b 0x1fc2628c2f70cb5 0x19c4294c53823e) (w 0x3156034816a80cf 0x78262bc11d0db1 0x4844874c59839a 0x313613b8c4c921f)))))) (q (q (q (q (q (w 0x19324ccc0bf1331 0x2fc2c14c5b83da 0x160a62fc54918bb 0x26ec36c4c618f36) (w 0xd5c21f49bb817e 0x10ec1ff836c98c7 0x2514633c43f18cb 0x26ec3154c6993aa)) (q (w 0x204c08788a69377 0x229e05f816d02d6 0x59a635c0490f11 0x24642c14167819e) (w 0x7841f28c6a98db 0x31244544c6b814a 0x1a1c2a480bf023a 0x12fc37186d903e2))) (q (q (w 0x312631584e710f6 0x1b8c637c1f10531 0x9c4273887b097e 0x2d9c44b4c499892) (w 0x1e6c2738549017e 0x31ce128864c98e3 0x193263acadf0536 0x89460d4c778366)) (q (w 0x56602c815898f3 0x5660ac80bf1151 0x22a63438c4918e1 0x312648386590c99) (w 0x31d4638c8730535 0x15244dd4c7b8532 0x2b7c0f4864c9377 0x182c6238c7598ea)))) (q (q (q (w 0x1e6c08e89bb04e6 0x19ac0fe862b0db2 0x19324ddc6870dca 0x31c414c4c7d8502) (w 0x22a645489ba98e3 0x26ee25f851d0dbd 0x17aa63fc1f10dc6 0x5d40bc860b18ea)) (q (w 0x320e28e88349903 0x31f40d981e300da 0x5dc0b885c70c16 0xa6414d8c7b0bd6) (w 0x2b7c3054c7b98fe 0x19340bb81730bd6 0x31fe0f481ef0b8e 0x230a642c55718e1))) (q (q (w 0x1b946428c75184e 0x155c33580bf18f6 0x31fc14d82410d0e 0x318263dc8a90c56) (w 0x2fc1e486e70b0a 0x22a463f86870a92 0x972630cc7b0c56 0x315c0ef8c7b838a)) (q (w 0x182c63e81b30a92 0x1a1c63085eb02e2 0x31fc14c82710536 0x30c2454c8a90c56) (w 0x2e5c0f24c318b0e 0x1eec03d87850eaa 0x2d5c0d6896d1232 0x2b7c37189bb0a3a))))) (q (q (q (q (w 0x193445481f10d0e 0x2c345d2478583d2 0x1eee36d841b0dce 0x2e5e36d83490a2a) (w 0x5ac3aa8b330265 0x2cce53e891900f6 0x1ec630cb270d89 0x1b7c371847903ce)) (q (w 0x139c2c38897114e 0x1b8c0f785c70a3a 0x1a1c454854903e2 0xb0c1688c60914f) (w 0x306c0b683ff01da 0x245c5bb8c6188f2 0x93c11280b70dce 0x9c413982970c16))) (q (q (w 0x2e5c28e86df114e 0x79c34386a30dba 0x7a432681ef0b8e 0x22a40f886e30b0e) (w 0x67c43548a78f0a 0x31406788cb0f12 0x1b1403d875902da 0x2c2424e8474972f)) (q (w 0xa45908a6f03ca 0x1d540b680ed0756 0x19ac537c517172e 0x12fc36f84bd0dc2) (w 0x1b8c26086c500f6 0x1fde2c387f6972f 0x7a40f88b971151 0x19ac45386e503fa)))) (q (q (q (w 0x3144654b978d0e 0x24a412d48cb833e 0x152456f860b04e6 0x2462643c687190b) (w 0xffc2c182c305a2 0x245c0b68c1b01da 0x2dc127822516ee 0x1a8c36e8c7d15c6)) (q (w 0x2ccc4b64c898c9a 0x2fc6438c311912 0x7bc45485490aae 0x1b8c2c381e90c9a) (w 0x229c37281fd03e2 0x229e5cb86870cd6 0x307a599c07b1905 0x6b441d88fd0936))) (q (q (w 0x320c28e851508e6 0x65c59981e103c6 0x22a44dd86e30dba 0x6cc59981e288e7) (w 0x22a4239829b0c9a 0x2cce17182da88e7 0x299c272849908ea 0x19340d98b810382)) (q (w 0x131426086e10dc6 0x1ec03a86c5106a 0x2e5c63b81e2972f 0x22a460fc29b120e) (w 0xd043dd4c31914e 0x161463647bb8db6 0x94c0f186e700f6 0x152405f8c7d0366))))))) (q (q (q (q (q (q (w 0x31b614482990536 0x30c414c89070aae 0x229e45386871152 0x11cc618c1f10dc5) (w 0x1ec53744739376 0x130437086df0d8a 0x7a437184bd097e 0x7f460f866b03e2)) (q (w 0x19ac34384730dca 0x245c63044739152 0x8945bb887b112e 0x31f457180b7049e) (w 0x5f40c1860b0db6 0x1a8c36e87850bd6 0x171c0f388a71152 0x161c0f4864d03de))) (q (q (w 0x1e1627381f10dc6 0x60c3058c890db5 0x32142e385eb02fa 0x161c3c286e503fa) (w 0x7a40f786e30c9a 0x152433580bf03e2 0x11cc45388a90d0e 0x155c63686868f0b)) (q (w 0x241c14c84731152 0xd2c4a244738f0a 0x152405f8bd68f0b 0x7a410d864c914f) (w 0x171a454c299052e 0x2e823ddc6c50f76 0x69c36f49bb88fe 0x12b4370846b0986)))) (q (q (q (w 0xbd417784e488d7 0x2f5e4a2843a94df 0x223a60fc5550db1 0x8a40838103003e) (w 0x307c62e4c618446 0x31b60128aec983f 0x1b8263bc55518b9 0x12fc3718ba10986)) (q (w 0x6de0d381b70dbe 0x10e2641c4bf0dbd 0x153c62e4c858262 0x28a41e6843a990f) (w 0x5b4635816a9913 0x322e1c5815498d7 0xdb2216c0bf0859 0x323621d843d079e))) (q (q (w 0x1042647c07b18d5 0x7c43718c75161a 0x106c63f81ef0b8e 0x2abc36c4c918db6) (w 0xd2420d86e70b16 0x324430586e30db6 0x7c40f785c718fe 0x1ce458a8336955f)) (q (w 0x15ac1418a928e73 0x7a43268b158506 0x24a456e8c469923 0x2abc648879b080a) (w 0x1934141862b18fe 0x60c21a4aaf83d2 0x171c1a48c750bd6 0x2924305443587d6))))) (q (q (q (q (w 0xd2458a83eb086a 0x7a4326841b0db6 0x1b8c2c581ef0b8e 0x1b1221ac6e703e2) (w 0x292619e8343188a 0x134a58ac3511889 0x2c543628c458982 0x1b8c2b484a91492)) (q (w 0xa5c113856b0f72 0x162c1418aaf086a 0x7bc371864d0b8e 0x1b740f381f103d2) (w 0x11cc37486870d46 0x315c62344358dce 0x7045d0894c9493 0x1a1c63a8a48955f))) (q (q (w 0x292636d8c810836 0xa0c14a824d188d 0x317423589a8962b 0x1b64343855507e6) (w 0x3204373858d0836 0x10c2235c64d0db6 0x6dc3628ae71622 0x15541f98c5d0982)) (q (w 0x1b6436d858d0836 0x106c0888b150c9a 0x1b8c37386db1902 0x182c0888b1508d6) (w 0x106c36d8c811492 0x1a1c23986e9086a 0x11ae113856a836f 0xa6a4d4c283052a)))) (q (q (q (w 0x1ec3dd4a49955e 0xa6c635825100d2 0x2b5c2f5817f0c9a 0x6dc31589a90c9a) (w 0x1ba4142860b086a 0x10d414c86db08e6 0x44405f899c836f 0xa1430586870f77)) (q (w 0xa0c3268ad70bd6 0x19ac21a84730dd2 0x26a42bc81589353 0x1a1c0888271017e) (w 0xa143058171184e 0x193456b85eb0c56 0x10d423986e90506 0x78a0acc4350532))) (q (q (w 0x6cc557891715e2 0x248421e864d15ae 0x6dc0ac89070536 0x56621a84730dd2) (w 0x2b5c2f58b0d1335 0xa0c142864d0c16 0x1b6c2c6841b07d6 0x11cc37482990dce)) (q (w 0x26720dbc159086a 0x19ac05f862b0f36 0x2e5c2c145798bd6 0x155414d80bf18d6) (w 0x323c48c499b8db2 0x2abc371858b1336 0x193456b85790536 0x182c21a86e70506)))))) (q (q (q (q (q (w 0x6dc20286871252 0xa640ac84730dd2 0x275c3264159886a 0x12fc44941b783d2) (w 0x307c06186e30a56 0x1b6c06186e30b1e 0x6dc62444358836 0x6de0ac84730dd2)) (q (w 0x193412984850a81 0x1ee41e882830ac6 0x1932242c6dd0d46 0x301c14b8563849e) (w 0x6dc21a84850af3 0x1a1c23986e902b2 0x6de18b82c282b3 0x30ca21ac4e31086))) (q (q (w 0x152412e447383f2 0x210e1278296890b 0x4c4494c8e9087d 0x2cb44cdc3ff0806) (w 0x10fc20188e8933b 0xa0c32649a9887a 0x140e281856a95cf 0x10f2578c4ad09c5)) (q (w 0x309c3154b1186ce 0x10d61c38434962b 0x217a596c3af0871 0x13925cbc4f9015a) (w 0x9c42164c1f86aa 0xd7e1af83649867 0x1d221b2c1ed155d 0x156c4d24aaf817e)))) (q (q (q (w 0x12c41b5455b89d2 0x120c1614c47895a 0x315e474843a9893 0x1ee2635c43d06ba) (w 0x31ae5438c6b06c6 0x31fe1ff890d1351 0x8fa640c3630ef1 0x8fe10e819718c2)) (q (w 0x914630c2470c99 0x2b9a648c159191f 0x324414b829b03ea 0x1d7c41e87169923) (w 0x1c8c26286d28ebf 0x15142a386f0907b 0x1b541a0880c9927 0x1bd2406c42f076a))) (q (q (w 0xfc437b4c958a86 0x7245134c978e66 0x32660628b34944f 0x19ea64dc847085d) (w 0x78a64ec6390caa 0xa8c1ce4c9f80f2 0x1e41c84ca1853e 0x18dc28e88369947)) (q (w 0x227e1d7889e906f 0x1cc4644ca586e6 0x32562a38c94994f 0x32a62a285430e45) (w 0x1be2655c51d105d 0x792656c7310a9a 0x12f43794caf80f2 0x10bc1da85d69963))))) (q (q (q (q (w 0x12f4368480d901a 0xb2c3b24cb3898a 0xa2c3b242cb8c36 0x203416583fb0e66) (w 0xb2e17a80368517 0x2e2c2e2833f0ba5 0x1d9664a8cac85eb 0x1bda2c0c3fb0b01)) (q (w 0x161c380480d876a 0x309c06585dc9717 0x345d84c95872a 0x340964bb1833a) (w 0x15443914cad8022 0x12cc2b64cb58a9a 0x2cfe3888b3e8967 0x32de36385510d9d))) (q (q (w 0x2f6a65cc9c70dfd 0x2a0c31e4bdb87e2 0x32ee021812c9507 0x32f630b81130de5) (w 0x32fe4ad8bb104dd 0x96a278c57709e1 0x152437c4cc1822a 0x1b64066866c9987)) (q (w 0x1bc42a586f4998b 0x49c6274cb5996a 0x331e1da8774989f 0x2425f6c00317d9) (w 0x276c3c44cc98066 0x446154ccb8f96 0x4743314c2b800e 0x330e2aa8cc2999b)))) (q (q (q (w 0x1baa667c3af1669 0x15443934cd18aaa 0x412649cc930df2 0x19b2669c387071e) (w 0x81c1354aa19542 0x1cb42a386f299ab 0x1c00885b099af 0x442d74cd9801a)) (q (w 0x13ca66dc00d000e 0x18b266ec1fd06e6 0xfc43784cdf8aaa 0x5d44e04ce18e4e) (w 0x33962b784f299c7 0x1812673c1bd1761 0x152c3934ce982ea 0xed4164884499d7))) (q (q (w 0x1c84061872499db 0x194c4ae4cef8e4e 0x33c61418bf08ca7 0x33ce0ba817b0b71) (w 0x1bda67ac283096d 0x1bba67bc7250aa2 0x1a4a67cc7170aa2 0x151434d4cfb8a92)) (q (w 0x16243964cfd8aa6 0xa0c56e4cff8b1e 0x33cc08085ba9a03 0x340e2a786388203) (w 0x1e82682cafd0d11 0x341430247a19986 0x337e66f86229987 0x34162a785490e61)))))))) (q (q (q (q (q (q (q (w 0x341434d85430d2d 0x341e0b9860e9a0b 0x33961b9844519c9 0x1bb2684c9c10c29) (w 0x2a7c33f4d0b8a8e 0x15342aa86969a1b 0x1a242a786f49a1f 0x15542f14d0f9a1e)) (q (w 0x15543314d118bda 0x445a64d138cda 0x5e40ba85da969b 0x17740bf85fe9a2b) (w 0x12b45334d159a2a 0x336e3878cda9a2f 0x14d25a6c6ed1699 0x60c2e34d199762))) (q (q (w 0x17346154d1b8bd6 0x176c0c185b89a3b 0x5fc66c4c199832 0xedc3744d1f9626) (w 0x7e466d4d218bfa 0x34960fa86589a47 0x349e0bd81830bb9 0x349c2dd81790b6d)) (q (w 0x34a612387969a4f 0x2cfa695c8d71709 0x48c1364b039606 0x2c4c0bf86109a5b) (w 0xe3c0604d1f9a3e 0x2cfa060c14d02a6 0x33f467d4d2f8502 0x34c61408b4c99f7)))) (q (q (q (w 0x32a66548ceb0e61 0x33ae67e8cfb0e4d 0x76267dc1f71781 0x1752581c6611606) (w 0x103267ec6d30682 0x2fd2206c569050a 0x2fd6006819d000e 0x34ce34285550d8d)) (q (w 0x231a497c92f0d29 0x2e6434448c78506 0x34d623f8b729733 0x2b7c66d4d3783ee) (w 0x173456f8c2a9a73 0x160a615c17b19e6 0x7d466c4cf39a0a 0x252c327860c9a77))) (q (q (w 0x33663088cd89a7b 0xa5c14d82751a75 0x129a69dc96b0c22 0x31743224d3f9812) (w 0x2dee5bd86e09a83 0x1a1a3eac1210fa9 0x182a6a1c5e3076e 0x1a226a2c5db076e)) (q (w 0x21a6a3c60516aa 0x1ec23040878036 0x24ae06c892a88c3 0x348a64ac22d1929) (w 0x2fc12f4d2383ea 0x25f605f897c84bf 0x310a5d6c7091759 0x88c42a44238846))))) (q (q (q (q (w 0x2c7e20a8b1e90ab 0x267a39bc2bf0e6d 0x9410b499f8566 0x2a761588a9c842f) (w 0x22ca29dc2510a75 0x162c26848b38b12 0x1fde20a87f689a3 0x304a41dc9f11075)) (q (w 0x88c11f4c13817e 0x310e2a68cdc847f 0x14ba66ec58d0a61 0x10545394d498b0a) (w 0x29ce2a58bf8882b 0xa2a168c2b905a1 0x150c4da428b882e 0x1cde1598736882f))) (q (q (w 0x230a4dac2bb1539 0x12fc26848c3817e 0x13362bb84cc89a3 0x256a21ac9f10869) (w 0x2104250826908aa 0x1d6e15c875a9083 0x2fac66c84ab1165 0x32a45c28cdb0cc2)) (q (w 0x2a764ad8d189167 0x1fa414b8247048a 0x60c2f14bf984f2 0x7d45ad4d198b82) (w 0x352e12288a096b7 0x184a248c5430921 0x20fc377871f13ba 0x27762a785e2907f)))) (q (q (q (w 0x35362e085550b91 0x1eaa268c4ab09a1 0x26c41ee4d4f921e 0x245c1b583dd887e) (w 0x354655d868686d7 0xa6a6a9c27316a9 0x924413816d010a 0xfdc302408581ae)) (q (w 0x269c34c4d558d12 0x35024d3c6f717fa 0x21401b4bfd9a0a 0x26d4413816d0036) (w 0x1cca042cd2901ae 0x5b24d3c61b134e 0x10ea6a0c0e3042e 0x17b2645c3ff1916))) (q (q (w 0x355e31685c902ee 0x2ff22dcc1770b71 0x253c2ee4d59848e 0x18f40b8861c929f) (w 0x18dc0b886169ab7 0x357e13a81d89abb 0x252a6b0c275167d 0x251421f4d6382e2)) (q (w 0x359e14082929acb 0x16e64a781710b71 0x35a621d83cf1451 0x29fa6b5cd0f0b05) (w 0xff43dc87b10262 0x10fc53f83dc9adb 0x32843504a7f922e 0x2fac0a28b129adf)))))) (q (q (q (q (q (w 0x1c044fa86fc828b 0x21026b8c7070e06 0x104434548418396 0x35ce05f86950b82) (w 0x35d634383b50d15 0x1b8a6b9c0bf1ae6 0x160c64d83b51906 0x2d743074c839a0a)) (q (w 0x1c1c38186eb0d16 0x131c3684c839906 0x2d9239ac7350e32 0x2cd264dc1cb1456) (w 0x13f41004d77876a 0x35ee27e85fc9af3 0x1a6c34a84d10d21 0x27d26becc5d0d26))) (q (q (w 0x1a5c34a86911576 0x35fe05f86870d36 0x317434c4d818b06 0x1a546bc86909b07) (w 0x178c343869b0d2e 0x20fc36f46878d32 0x20fe68287490e36 0x17dc59c89f90c6d)) (q (w 0x2fc41f86e30ba6 0x160430246878d0e 0x1a6c34a868b0b82 0x72c25d4581817e) (w 0x12fc6828d82907f 0x336a4fcc72b0e3a 0x2e145f5866113f6 0x27ee654827104ea)))) (q (q (q (w 0x2ce63af8ca91b02 0x1d7c59c8d5f1b05 0x20fc3434b399952 0x1c6a343c8b11672) (w 0x20ea59cc7230986 0x131c36446718ce2 0x131c36b4ca98dfa 0x29be53780369af3)) (q (w 0x1d7c58181451031 0x210412082450476 0x21060f488b1052e 0x21044fdc83f13f5) (w 0x2c0a420c8b103d2 0x20640ec875f028a 0xa6c41f8241048e 0x5164588841120e))) (q (q (w 0x9d441f88b31031 0x92414d829703d2 0x336a0a2c8b1028a 0x8e458687e30ed6) (w 0x90412281b90476 0x9dc14b82991412 0x336a0a2c525028a 0x8e45fe8841897e)) (q (w 0x320a459c1e9048a 0x27e42c08d711832 0x18ba2c0cb0d03de 0x2c0e08085cb1a0e) (w 0x27e45818d731905 0xa5c144823f01ae 0x7bc29285810492 0x26945d6458198e2))))) (q (q (q (q (w 0xa0466d81d917d6 0x160458688b3052e 0x26924fcc52503d2 0x7645f58bad076a) (w 0x31d456f8d391032 0x16040f4852513f2 0x12fc3848b488b03 0x356466d852513f3)) (q (w 0x1604483829b048e 0xee43b54145828a 0x1f8c5898cdb0c9a 0x904122823b0472) (w 0x7a44fd81e9052e 0xfac22442399162 0x8e629282388477 0x2eb441f84d11709))) (q (q (w 0x7a466d81e71162 0x7a46af852504ea 0x92414b82750fc6 0x18fc4fd42398472) (w 0x8e414c829b048e 0x34143af8d7c8473 0x14946bf8cf289a3 0x1fb458345818472)) (q (w 0x208c39a807b0eaa 0xa5c2688d410b02 0x8e40f385251166 0xa5c0f481ef0d0e) (w 0x134611c85251166 0x134439789a70dcd 0x2fac10044d18472 0x2eb45898cdb03b2)))) (q (q (q (w 0xa5c268828118fa 0x8e429281e91166 0x1a5c4fa86948403 0x1cc3f644d18d36) (w 0x160c3af87350b03 0x134405f87490b5e 0x2ab408644d19a0a 0x268439a463f887e)) (q (w 0x2fc2c1800f0ebe 0xf4c26886910b52 0x36c31f83af079e 0x66c114823f01a2) (w 0x7bc0f48d050512 0x2cfa068c249052e 0x1f8c5d68beb0ab6 0x51406882811a72))) (q (q (w 0x9c411c852503d2 0x3461008249052e 0x1cac38e8aaf1675 0x3414116852501a2) (w 0x27e466d40d18472 0x241c11c82471ab2 0x34629280d10536 0x36e69481f113f9)) (q (w 0xed437440d181a2 0x130c34841458e0e 0x130c37842018d26 0x148406842398dde) (w 0x8fe6ae85f681a3 0x30ba124c1710c1d 0x336c5f5852f08f2 0x12940eb833689a3))))))) (q (q (q (q (q (q (w 0x1a1e1f884cc8ab7 0x1fb62fc81710c31 0x1b32122c24515c5 0x35e438f48b3898a) (w 0x34629380d08e3f 0x1ee42b649a797f2 0x27ee5b5863a93f3 0x155437749fd8c6e)) (q (w 0x5f42dd4aad8d22 0x16e62dc894f0bfe 0x253e34a84bf0d21 0x2cee38084bf0df9) (w 0x19340ec83b51031 0x2fe6681862296d7 0x2ff6322854f167d 0x2aba63ac54f0d21))) (q (q (w 0x153c34a4aaf97fa 0x1b8c1da87009907 0x153c34c4cf38e56 0x341e6ba86989a07) (w 0x191269cc1e90535 0x336c61789a7155e 0x14840688d4b16da 0x1a2c2a986fe934f)) (q (w 0x308440f862c955f 0x35665b68cda9a83 0x15b24d3c0db134d 0xa1421e829909fe) (w 0x14944d34d5f880a 0x35c60fa8292934f 0x35ce39584bf0e39 0x12ea62cc06118b1)))) (q (q (q (w 0x21046174d75831a 0x2ee60378bb89083 0x35e62d784bf0b51 0x1b1a6bec901160d) (w 0x1e8a6bfc6850e86 0x40a6c0c7ad0aaa 0x1bda447c107111e 0x16d26c1c6990aaa)) (q (w 0x18026c2c1290256 0xb0a6c3c5a90986 0xc3447049c39386 0x272c19982b7057e) (w 0x362e3ba869a9b13 0x363615e834d1385 0x363e34884c70d09 0x364617282e90211))) (q (q (w 0x1b3a38bc8b30e2d 0x1c5e38b84c3098e 0x22ce02580430b25 0x1b1a6c9c32d0609) (w 0x109e611862d084e 0x2602611c0791155 0x3656004841b0262 0x1e6c48c8b29116d)) (q (w 0x10843194b298006 0x108431e4d978dde 0x10843764d998df2 0x107c3664d9b8c62) (w 0x107c36846cd8dde 0x107c5954d9d8de6 0x367e2988b2b8f7e 0x35f2594c5271651))))) (q (q (q (q (w 0x10843d14d7d80f6 0x108431b4da18b4a 0x10842ee4da38de6 0x1ee421c4da58bda) (w 0x83431c4da78836 0x108437a420d8c66 0x368c6cb89f5041a 0x1bc42108634841b)) (q (w 0x1bd4210863893eb 0x36ae293879a9b53 0x36b615382a90665 0x1cfe2b98be90e7d) (w 0x2fa600780131b41 0x1c459488b302d5 0x39c4404b299b56 0x149c6d58b290e7a))) (q (q (w 0x2ca429389189653 0xef41e189c29653 0x29942298a549b43 0x2734229895894cb) (w 0xd541e28da092b3 0x238418b8958939b 0x106a6d5cd89059a 0x115426f4daf887a)) (q (w 0x27346d34db188a6 0x369e20d83551b62 0x216e13781fb10b5 0x36ce342841f0d11) (w 0x36d637c841f0dad 0x1832529c07114a5 0x28326dbc609083e 0x10ec1e288e50626)))) (q (q (q (w 0x2ca62928b289b73 0x1c3a6ddc2411185 0x19b239fc7090e7e 0x108659486210842) (w 0xebc1e3885d1b49 0x1e6c20d85730f8a 0x20cc27e8421084e 0x2cb4106485d9b52)) (q (w 0x1e6c20d885d0a46 0x218c6cb420d9066 0xd546d185230956 0x15cc4fa820d067a) (w 0x109c3cd841b0afa 0xc04472485d9066 0x8346cc4b2d8552 0x23946ca8be8841b))) (q (q (w 0x1e6c20d83bd165a 0xd2c21d8d9b084e 0x106c1068d9910ba 0x8363cd8519084e) (w 0x1ec242ec00917d1 0x36561a58be991ca 0x1e6c6cd885d041a 0x836213841b1b5e)) (q (w 0x1e6a58acc951629 0xb0a106c20d0a3e 0xf141e187130d7e 0x6642688712992b) (w 0x277c47b44d18336 0x11e447d49df9872 0x1c5438987090e1a 0x272238ac57d0e1e)))))) (q (q (q (q (q (w 0xd546d587b30616 0x109c3cd820d0836 0xb343dc4c399b36 0x106c1aa8c391b12) (w 0x21746cd8427041a 0x83261cc79b0a46 0x1004531423b8476 0x106c11d8d990f72)) (q (w 0x366c213879b041a 0x366211dc9f510ba 0xcf41a58d6d11f6 0x30e46d184790476) (w 0x83420d857d13ea 0x20cc42e8d9b084e 0x1e6c2918d971b52 0x28fc472877c8477))) (q (q (w 0x21746cd84270836 0x10fa47dc79b0896 0x106c3dc8a3b14a2 0x27d642e8d9b041a) (w 0x10fa297c5730a5d 0x106c4fa8a638786 0x1e6c11d88fb0896 0xeb44ef84a093eb)) (q (w 0x133c181832b0952 0xe0c6cc8a3b09fa 0xcf421b81310f62 0x23ec6d1847913ea) (w 0x112c2918d970476 0x106c2be85731b52 0x366c213879b041a 0x836419885d0842)))) (q (q (q (w 0xebc1e3898d11ed 0x1e6c28f820c8477 0x2422106c79b0a32 0xcae004800f0026) (w 0x274a210c0e513e5 0x15cc6cf4427823e 0x2ca448844cf875e 0x1b3c20f86f08f37)) (q (w 0x1b343b58d9c9067 0x36d418b8523141e 0xcac12187b911ca 0x23dc3cd89050eda) (w 0x106c1d783c71b5e 0x14440b4476b97e6 0x21761dc85e88f37 0x8323b5c76b1231))) (q (q (w 0xe8c41048fb9202 0x1dac20d843f1362 0x90c6d884d09043 0x10fc21e83c711ee) (w 0xafc38986731392 0x2ca420d85731042 0x106a268c51f0ed6 0x13443b588fb1512)) (q (w 0x10fc11d843c9043 0x369c384870f08f2 0xafc38986731392 0x106c2b984d11042) (w 0x8ee3b588fb1652 0xb5c268c0e50759 0x2cb406f4821841a 0x1c2206fc41b0ed6))))) (q (q (q (q (w 0x336c291824311aa 0x1c4c3398db10be2 0xf1c06f819b0332 0x2ca420d8bf3075e) (w 0x1c43c440df8476 0x294410683371302 0x106c1ee843d0fe6 0x1f045f9876b041a)) (q (w 0x37c39e8b2902b2 0x242416984d081bf 0xf0c15c820d06f6 0x1bd211dc41b1232) (w 0x2462169c6d3083e 0x107e20d80df14c6 0x134606f8a630835 0x240c09488850b45))) (q (q (w 0x24841688a7f14a6 0x106c3bc84d102b2 0xadc158820d1652 0x1cf406f82bb0572) (w 0x6446ba40df883e 0x134602b8092883f 0x24623b5c1b30535 0x145c16f47798a32)) (q (w 0x24643e086a314a2 0x10f41e883c50e7a 0x37e06f841b087e 0x21a46ac7ef0419) (w 0x1e043c58107037e 0x106c21b820d01b2 0x9c1d6478b81be 0x23de10680e502da)))) (q (q (q (w 0x4ac0b5804510b5 0x36cc3d288f71212 0xb0c595838310de 0xcac482820d0f72) (w 0x106c21b8b291222 0x11143b680df0622 0x1b34419851f05a6 0xeb242dc9190a46)) (q (w 0x106c21b820d0f36 0x28d446a479b81be 0x8ec1068b2900de 0x216c171879b01c2) (w 0x2464106851f0a46 0x8ee48c851901be 0x367242dc3c70875 0xcf420d8a2d10ca))) (q (q (w 0xcac482891901be 0x106a432cdb50eda 0x394484485b90b6 0x21be48c820d01c2) (w 0x148c3668db910c9 0x246406f841b0a3e 0x8ec19589051066 0x325211dc9190a32)) (q (w 0xebc1de88e50e7e 0x106c1aa85230696 0x10ec20d473f81be 0x182c1c589be9067) (w 0x11241f583f70876 0x4a409585ae8893 0x1ec580816a90cb 0x240e1068b2911ab))))))))) (q (q (q (q (q (q (q (q (w 0x1d54491812b0319 0x2ca403d890302d6 0x4c41c18821041a 0xcf439f88330e2a) (w 0x148c20d80df06aa 0x240a38ac23b0a3e 0x14e4106807b161e 0x1c545f4845708aa)) (q (w 0x8ec1a5852311f6 0x21ea29cc0df0836 0x1b64373820d0892 0x24b43708b2902b2) (w 0x8ec3e0813106aa 0x37c39e86a30836 0x12ac43185390f4e 0xcf42be85730f4e))) (q (q (w 0xd5449686e10dce 0x1cf429c841b0476 0xe243d8444981be 0x4c422487b913fe) (w 0x1cf429c87c10d46 0x8ec1a883550696 0x248a224c0df0836 0x146422445398392)) (q (w 0x1c564ce841a8afb 0x1cfe3aa80ed02d9 0xfdc3f082710af1 0xd5449686e10db2) (w 0x1c5430580df0836 0x8ec22487c10d46 0x141a2bcc57d0e7a 0x1a8c2bc86e90f72)))) (q (q (q (w 0xd44224857d0f82 0x1cf411d834b06aa 0xb0a11dc0df0836 0x2462224c70f0d72) (w 0x13a416945078a3e 0xfac6db850704e6 0x112c07742d39b6a 0xb4c56183611092)) (q (w 0x2414195876d1b66 0xc4420d823b1232 0x19645a442d381be 0xb4a2bec9070af3) (w 0x2e7c41942d38ef2 0x1db412185071656 0x244448982d30ae6 0xf1421d45739652))) (q (q (w 0xb4c20d89190ae6 0x1ef43e3816a85a7 0xe0c47b89090ae7 0x14bc23c8d9d121a) (w 0x1e94291844b0d9a 0x83406f841b086e 0xcac48289190476 0x14be59489110486)) (q (w 0x2cac29784cf1065 0x244c488876d0486 0x1de428382d31652 0x5b4070841e85a7) (w 0x28ec410832d0606 0x23ec21d81310706 0x106c1aa823b041a 0x240447244cf81be))))) (q (q (q (q (w 0x37c1a5820d099e 0x3943e144cf8836 0x127c440830301c2 0x133c16084550d5a) (w 0xd2c11d820d0896 0x37c20d82d306a2 0x2ca439e8159099f 0x1b363eb820c8a5f)) (q (w 0x1e1a38ac0e5116d 0x1b3410687890252 0x1cf426782d30a5e 0x22dc0148750899f) (w 0x14bc10684cf00ee 0x1e2a169c23b05a6 0x37c4868a2d071e 0xc1451d44cf8836))) (q (q (w 0x10c225885b122a 0xf1c11d816d02d2 0x133c10680d90836 0xb4c48c89050656) (w 0x147c288885a899f 0x1e040b4832f075a 0xb4c06f83c701b2 0x1446267841b041a)) (q (w 0x1a8c3f986cd083d 0x2ca43ac851102b2 0xd5411d820d05a6 0x1cf406f841b099e) (w 0x133e25680ee85a7 0xb4c20d8db901bd 0x1e6c2b9886e8a23 0x14443dc844b05c6)))) (q (q (q (w 0x37c106841b0a0e 0x241448c823b05a6 0x98c099432b8656 0xc0c440816b01c2) (w 0x15a424f84a1065a 0x1ec4228845708aa 0x83421b840511f6 0xcac169841b01be)) (q (w 0x365406f420d8476 0xb4c106832b0f92 0x83619588fb0836 0x1a8c36e87b91065) (w 0x106c19580df06a2 0x8ee39e820d05a6 0x1ee411d83891199 0x1a8c36e81590262))) (q (q (w 0xb4c594873d041a 0x37c20d832b06a2 0x95a106c58301bf 0x1614396423b920e) (w 0x130439042d38b16 0x90c2fa432b9966 0x141e06f8d3c8837 0x14462c285870e55)) (q (w 0x1722297c7170b05 0x37c3a1815f00ba 0x264a2c1c0df1afe 0x30a431746cd81be) (w 0x206239ecd270bde 0xa04421476d9856 0x1e2e06f89aa8ef3 0x10ba3cdc0df12d9)))))) (q (q (q (q (q (w 0x1e64561442f81be 0x1f06063864e8f4f 0x1f0e15b82b90815 0x2da23f0c0df16f1) (w 0x3172410c4e50902 0xc444d1483381be 0x1b1c26386ee90b7 0xc4418b88e090c7)) (q (w 0x21be4c484e08623 0x23364f087791031 0x23de659832b0d9d 0x180247dc363087d) (w 0xb4c3994903921e 0x24260f48658920b 0x2446363833f0de5 0x56a489c2511a71))) (q (q (w 0x34c082415b81be 0x37c63b49198166 0x25b62568a14925b 0x2606314833f0c6d) (w 0x24fa366c5550d99 0x162c368493f81be 0x162c379498d8daa 0x16340ec49938dee)) (q (w 0x162c31b499d9032 0x5cc00a49a38c76 0x1c742c587189357 0x162c1a185d6937f) (w 0x277e61e873c9393 0x14ba4f9c3c30f71 0x1444482452f81be 0x12ac2c385588a23)))) (q (q (q (w 0x57606f815c8957 0x642246cbbb0919 0x10c2482c127024a 0x94457c443181be) (w 0x27fe0e4818c93eb 0x285667f8b8b0e0d 0x19da4bdc0df12f5 0x1baa51ac66d138e)) (q (w 0x7dc5d84a639972 0x81c0f4895a94ff 0x1fa40e5853516ca 0x1efc36a4a8984f2) (w 0x57e06f815e8f7f 0x10ca1cbc0df072d 0x37c0b0443381be 0xf9e06f83e682c3))) (q (q (w 0xe6a215c0df0855 0x37c1ce439b81be 0xe6606f8398873b 0xc921f4c0df07d1) (w 0x37c193432581be 0xc8e06f8322864f 0x1042194c0df0651 0x37c4a5441181be)) (q (w 0x2be606f8b669297 0x27b24f3c0df13cd 0x37c64349ed81be 0x25d606f89749603) (w 0x2e924a4c0df1291 0x37c6094b2981be 0x25e606f89789657 0x105a3ddc0df0f75))))) (q (q (q (q (w 0x37c62f441781be 0x1d0e06f874296cf 0x255a5bcc0df1941 0x37c3a4495781be) (w 0x24e606f89388e93 0x358a5c5c0df1ad5 0x37c4b44b9f81be 0x2e9606f8d6e92d3)) (q (w 0x269a248c0df0921 0x37c06849a781be 0x37e06f8ad281a3 0x832569c10f07d1) (w 0x30c3984bf38986 0x304e2c785890e52 0x138c16f830d13c9 0x1de459f49e586aa))) (q (q (w 0x57262ec9e11873 0x278459f4c5f8222 0x188263bc1f1120e 0xe6258acc27162a) (w 0x32c1cd4c878196 0x328658a815e992b 0x330a63bc51518ed 0x940d64b2b9656)) (q (w 0xb2464a4cb383c2 0x330e164839a9973 0x33fe1ad84d701dd 0x34f6129824f1691) (w 0x31b60ef8c6d03c1 0x30960ad864f1849 0x198265fccad197d 0x93c6b1ccdb0b0e)))) (q (q (q (w 0x261c2b14d6b84a6 0x1b424c3c6e912ba 0x72c69f4d6d92ae 0x35be1f886f49a7f) (w 0x1746bac17702bd 0x39407085ac9aff 0x10c26cacb3102da 0x3840b64d979ade)) (q (w 0x366e51e87029b33 0x2cfa6cec2fb0649 0x193c37a4b5b96b6 0x367e21a843e8c9f) (w 0x16b219ac3350da5 0x16b26d1c169023e 0x16b26d2c06300be 0x242a6d3c0d5019e))) (q (q (w 0x258c1428b8908d6 0x1c441f58d6f0e62 0x19c19e8c2c9713 0x1b4c2c787490e36) (w 0x349461c40678832 0x284439480670e5e 0x1a5c05f8d0f0bf2 0x2cfa033c16b0246)) (q (w 0xa040a1855d8aba 0x745c480670287 0x36942d6816b01c6 0x369c2fc81830baa) (w 0x29462a406796a6 0x17e40c185d500ce 0x28e2033cb531b4e 0x782071c1f912de))))))) (q (q (q (q (q (q (w 0x17c0b5804903de 0x17e42ea8da712df 0x19c30c817f0302 0x24407e829a80cf) (w 0x15725c4c5d5167a 0x2e2207cc0f90176 0x17542fc80510086 0x2e261268b3e8abb)) (q (w 0x4d2616c4190da5 0x7d459f824d1a76 0x34ee1288b889873 0x740a18c390526) (w 0x2942ae85ad0046 0x157630c85d50bf2 0x14a61ccd3b0535 0xe1c30c842912c6))) (q (q (w 0x2ec1408bd902a2 0x30e40fa8089167e 0x3322029c6191a76 0x5341408b3f03ea) (w 0x14e30c805301f2 0x7d459f80bb14f5 0x15740298c390102 0x5d42fc85d50c32)) (q (w 0x19c31c817902f6 0x1ca41a78c2c80a7 0xbac1af8d050586 0x42c04c8285017e) (w 0x27d401982930d2e 0x2f405d8b3f03ea 0x19e69d86bb0e22 0x40c0a680331a5d)))) (q (q (q (w 0x2cfa033cd3b00ce 0x2ec0a380819ae2 0x359c59f40bd9a76 0x2f408180330112) (w 0x175430c8d3b00ce 0x5a431c817b02ea 0x2b7c59f406780a6 0xce69d81030066)) (q (w 0xcc09f80bb0101 0x5d42ea86191a76 0xce033805302f6 0x10c08f80750b59) (w 0x1064394408182da 0x343c05f8d3b1472 0x369436981290d2e 0x18640c085d500d6))) (q (q (w 0xcc31c816d0102 0x5b2019c05300ce 0x19e0b4811f1b4a 0x5fc31c85d50c32) (w 0xcc2fc81790306 0x162c106403380a6 0x740a18c3c80a7 0x1a40b587550b5a)) (q (w 0x19e31c890f00ce 0xa040a181bf167d 0xbc2d64081987a 0x84c0d980af108a) (w 0x1440458281167e 0xe2c1c0814f02a2 0xebc21e836d011a 0x269c33d88e50dca))))) (q (q (q (q (w 0x319c474872f0b16 0x1c0c38886bb13aa 0x7bc04b402f8066 0xbc21b8ac305e6) (w 0x162c4d380eb0102 0x1cbc03388e502ae 0x1c0c4ea8c6711d2 0xbe38886bb0066)) (q (w 0xd9c04b82f307b9 0x2394017872903f2 0x1c0c4ea8c6711d2 0xbe38886bb0066) (w 0xd9c028c4350879 0x52c61e408183f2 0x43c0b040898132 0xbcc0f780888117))) (q (q (w 0x2394044c3dd087a 0x1c0c4ea8c6711d2 0x23638886bb0066 0xfe41c5808b029d) (w 0x164046836d0106 0x17e437280c9005e 0x1ca42c589a7073e 0x23a439788e50102)) (q (w 0x1c4435d89d518ce 0xbe03380330e06 0x1d9439780530e51 0x1ca42c589a7073e) (w 0x1b4c26089630e5e 0x275463388e906ae 0x1c4435d80330e06 0x20401780890e52)))) (q (q (q (w 0x19c63388e511d2 0x1c0c35d871113aa 0x20cc34b402f8066 0x19a040c27700cf) (w 0x242c05b8b7707ae 0xb4c3b289a70102 0x26a439784050996 0x18e421e87110d76)) (q (w 0x17e401785d502ee 0x1b4a040c0330e06 0xb9404084c108ca 0x1aec388843d1586) (w 0x5dc31c80330e06 0x2062fc802f0baa 0x306c1f28281158d 0x2cc45f2838b01da))) (q (q (w 0xd2c098875502da 0x2cfa041c3f900f6 0xdaa044c7791212 0x16b2041c2eb0106) (w 0x1bc03a8315084e 0x20c6ca88e5077a 0x18e401987030112 0x17e401785d502ee)) (q (w 0x1aec04083f90996 0x6cc5c740818e22 0x2cfc2d681f70536 0x306c57a8281023e) (w 0x28a448b838b139e 0x317435d8711145a 0xcc38180810e52 0xbc2ea81770c72)))))) (q (q (q (q (q (w 0x7dc21a402f8bf2 0x2cfc0f889068107 0x1ca401784370106 0xcc38186bb0102) (w 0x161c3b2820c805f 0xcc38184050e62 0x269a040c6d30982 0x1a5c01c80898a36)) (q (w 0x1ca42c38081017e 0x2b0c3d3873106a2 0xbc21d843f080a 0xcc38186bb0e22) (w 0x2fc01c8696805f 0x269c045c20d0103 0x19a057c4c1011b 0x1304127829704ea))) (q (q (w 0x19c5ad808a80cf 0x17542ab8765015e 0xbc2fc861902fa 0x232033c6d30982) (w 0x1c0c35d8711150e 0xf34046408b8066 0x22c1b683fd0876 0xcc38186bb0e22)) (q (w 0xbc30c817d0baa 0x22e39884c10bf2 0xe242b582791a1d 0x1c441b683fd0876) (w 0x175401987030d76 0xbc2fc861902fa 0x15c6d28092811b 0x9e42d18ba70252)))) (q (q (q (w 0x1ee420082f31a1e 0x22c046843f087a 0x1aec38880670e62 0x1fb431c80330e06) (w 0xbc30c817d0baa 0x1cc2033c6d30bf2 0x162c2c3872f18d6 0xcc38186bb0e22)) (q (w 0x22c59280668117 0xcc38186bb0e22 0x5f42ea87ed0c72 0x19e2fc802f0c32) (w 0x241c21f8083167d 0x1ca40fc83671622 0x18640be85d500ce 0x1c0c35d85f9005e))) (q (q (w 0x7c4271402f8066 0x10f44a2831700cf 0x1c0c35d8711087e 0x18fa045c02f0066) (w 0x34ec046c10701aa 0x18640b986390a76 0xf3c21d8ac3071e 0x22c1b3890d0baa)) (q (w 0x1c0c35d8711136a 0x1cba045c02f0066 0x1304106405380a6 0xcea057c6d30127) (w 0x1b4c25181e51266 0x8342af84c10952 0x12430c86f507ee 0x1fbc021804b0242))))) (q (q (q (q (w 0x34ec14b808104e2 0x22c394858b01ae 0xbc6d387650e62 0x3e625e820c817b) (w 0x2043b280bd0e46 0x1ca42c5802f01ae 0xa0c5a1408b8116 0xa5c14d872f0116)) (q (w 0x22e01780cf1a76 0x20940a4808f0119 0xf5421d843f0a76 0xa5c14d80cf0116) (w 0xcc381802f1a76 0x14ec04388248117 0x29b2047c43b087e 0x2cfc11481030036))) (q (q (w 0x6ec4148102817b 0xf4c1e780bd032e 0x22c0b68169011e 0x1c0c69d829b052e) (w 0x1bd2019c02f0066 0x34ec017408b823a 0x18640b98b3c811f 0x23c14d80330c72)) (q (w 0x2f60f48b3e8067 0x23c14d803315be 0x2c57b402f805e 0x23e65a820c8067) (w 0x364a06bc51b01a1 0x145c397410b8612 0x148c3724143876a 0x1634609872e828f)))) (q (q (q (w 0x52e02c83288293 0x63a169c3b7085d 0xcea194ccaf00e6 0x111424a434f93a2) (w 0xe260e5892286bf 0xf360e488c90019 0x270a1eec02d069d 0xaf41ad873708fe)) (q (w 0x31245214427856e 0x1256111856a888b 0xc122aec2fb0479 0x43c12f455f8616) (w 0x340038a068b47 0x20a62ba89568fdb 0x77a422cb7d1481 0xdcc64349c39966))) (q (q (w 0x27460fe8cc0939f 0x192627c864916bd 0x10f24fac4011461 0x101421d4a0786da) (w 0x29ee47d897e9487 0x1072414c0c91051 0x1e644bf441d85f6 0x2bde3a586b492ff)) (q (w 0x10e42b087610f71 0x1d8628c86a28ac3 0x141e2838c250d11 0x1946256874b0ca1) (w 0x2c9624f830901dd 0x61e17f859b030d 0x1a6217fc5870419 0xd64271459b982e)))))))) (q (q (q (q (q (q (q (w 0x2d9422f829a9687 0x193222fc1cb03e2 0x2d6e0e58c5b15de 0x2d7e0be8add0bd5) (w 0x3425becad71235 0xa6c12586e70b0a 0x56464881f90dd2 0x2c44041843e81a3)) (q (w 0x17ac0bf86db06ce 0x9dc326860b04a2 0x7e450889070536 0x2c42041c0d10d46) (w 0x269a068c3671b3e 0x8b437485871172 0x1b8c0ac8c910497 0x7bc48340838106))) (q (q (w 0x5c462a862a971f 0x17ac14c82770c16 0x19340fa829b04a2 0x2425d3c083171e) (w 0x4a402b878900c6 0x18ac48b8ba70256 0x17ac0bf81710db6 0x9dc12881bf0c16)) (q (w 0x7d432c82990536 0x18e0418b8f0c9a 0x5ec31581671895 0x346c2e381810c16) (w 0x9b2041c0630db6 0x2f740ac816784ee 0x20c3c48043008a 0x182c0bd862b18a6)))) (q (q (q (w 0x1b6c68d85c70302 0x4fc504404580c6 0x48c00d81590f9a 0x11406a816902da) (w 0x346c0bd860b0c56 0x18c2e386db0302 0x9dc54b896a808b 0x1b8c2c589a702b2)) (q (w 0x1b9c21e8a29062a 0xf541e789451876 0x4dc02286dd0d46 0x20c29d864c8107) (w 0x31ca09bc04515be 0x22323e6c29715ba 0x1f3413a864d04a2 0x5b400d882702b2))) (q (q (w 0x182c0b9862b01aa 0x11403185c7026e 0x48c61b83d6826f 0x914630829687af) (w 0x5dc31583d702b2 0x4dc2f5817d0c16 0x85a122c0630b8e 0x5b41228c7d048e)) (q (w 0x18ac1eb815901ce 0x17ac0be81770c16 0x18c2e38003026e 0x182c142824a81cf) (w 0x171c41385eb02fa 0x34a4371804500c6 0x4de123829b0376 0x182c2f580830a75))))) (q (q (q (q (w 0x4dc315817302ee 0x20e02280630b8e 0x21428d851101ad 0x5cc0be862b0bd6) (w 0x20c63e8ae70c16 0x11602280630b8e 0x1160228c8f052d 0x6e42c585630dcd)) (q (w 0x182c696862a8107 0x17ac5d8817d02ee 0x171c36e8255049e 0x6e4022815900c6) (w 0x1e22042c299052e 0x56407387f3168e 0x182c627826c81af 0x2ec406b862b02e6))) (q (q (w 0x18c2e386dd1216 0x6e4022815901ce 0x2160428299052e 0x18ac0b480b701d9) (w 0x17ac3058177189e 0xa5c042824d16be 0x56407380630b8e 0x1f4456b4085808a)) (q (w 0x182c326817d0bd6 0x964042827704ea 0x18c2e3804502b2 0x26d45618d68808b) (w 0x21602c815c80c7 0xb6a06bc47f09c9 0x9d432640e7804e 0x85e2a2820c826f)))) (q (q (q (w 0x1ba4122c54505fd 0x25ec36c424784f2 0x323464087b88497 0x21f44268bb087af) (w 0x171e0d58cae8ac7 0x3e6370854b01f1 0x9e44c38083052d 0x161c2c586e90dce)) (q (w 0xe40ac408382b2 0x20c01c80f88bd7 0x12f4125408382b2 0xa6425a887e81f3) (w 0x3e4370424b852e 0x91a07cc58f0bd6 0x17ac0ac86e1097a 0x91625e8244848f))) (q (q (w 0xcf4107885f0879 0x1ba45d888d7044e 0x92c13481b903ce 0x91c45482970532) (w 0x147430f80f90db6 0x1b7437080830dca 0x3e60ac80838996 0x12ec44b84bf1529)) (q (w 0x139c28e8a890dbe 0x1a8c07c81cb0996 0x239c458420f82b2 0x72c13c81370976) (w 0x91c4548268848f 0x132c07c81cb041e 0xa3c0ae40f982b2 0x2bcc5bb810f0c56)))))) (q (q (q (q (q (w 0x7a43e8864d0a7a 0x72c3a881df00b2 0x96433580450d46 0x3e607c819f02b2) (w 0x8842878c071761 0x3e4041420f896e 0x142425b408382b2 0x1394197847481f3)) (q (w 0x251c2b4422183c6 0x7c43e9424784fa 0x92e0ac80830dc6 0x1ee41fe847d1721) (w 0x11d417180e6851f 0x11fc0d380d703c6 0xb8e22c889281cf 0x136423ec13716c9))) (q (q (w 0x20c37186a302b2 0x21d43e38d928a1f 0x12844b384a709b6 0x20c61845eb8396) (w 0x143c2f584e48cd7 0x72c250866b15de 0x143e04186e302b2 0x11dc09b89831011)) (q (w 0x143c3358d3516e6 0x5641718585119e 0x92c37480830dc6 0xb8c295852885c7) (w 0x1b1441a83248a1f 0x129c19e832d05ee 0x7845e084e500b2 0xa52192c9c318da)))) (q (q (q (w 0x72c5e08d3d026e 0x7c419281f10dba 0x1b8c0ac850f0dce 0xb8e171824b0106) (w 0x65c351866b08f9 0x20c37188b116b6 0x564171844d0396 0x1b8c0fb898885c7)) (q (w 0x4de0ac81370106 0x34f40e5851d0ce1 0x7c44048b650382 0x20c37186dd0d46) (w 0x4dc125815905c6 0x2dcc36e845e826f 0x19ac351824b026e 0x20e0ac80830dc6))) (q (q (w 0xcc4f7812900f9 0x204431d413783c2 0x19a42ae867682b3 0x19e2125c67b0cda) (w 0xb8e33e858b18de 0x133a192ca130f71 0x9e4524447d9162 0x19e41418bd107be)) (q (w 0x19f42c2867f0b16 0xe8c6c442e385c6 0xe4331450f8a46 0xc2c199455d817e) (w 0x19ae0ff829a8bd7 0x1d44558802915fd 0x1b660dc8bb08d8b 0x25a236dc299052e))))) (q (q (q (q (w 0x19fa36ec67f0b12 0x162417186790186 0x1ba647287c48dbf 0x3940708a1b0f95) (w 0x147440947cd8a3e 0x2aa23e8c1c91436 0xd7a3e9c07b0a3a 0x71433a85930986)) (q (w 0x1f4c33d854b04de 0x1b1433b87cd15fe 0x29d4403807b0fa2 0x2cd4336435f8cce) (w 0x19ec1af8517135a 0x20c3628b170fa6 0x201c06287cd0fa2 0xd7e03d866714ea))) (q (q (w 0x152e28e844d08e9 0x1374362cbbb1611 0x1d223e6c51708ea 0x19e43bc867505c6) (w 0x2d0468981330f9a 0x28dc0e5849d03e2 0x80c2ae8caf0676 0x19cc014802b07ca)) (q (w 0x1e1c002800300f6 0x248a3e9c07b02da 0xdd4408c07b12e6 0xdd603d8339066e) (w 0x20440e880490fdd 0xc1a413c7d306be 0x209c19d830914be 0x1f4c1af807b06ea)))) (q (q (q (w 0xdcc569878686eb 0x20c17b866d1a26 0x1474291833b0cf6 0xd7c03d89231022) (w 0x1ec48e435f8fa6 0xdd41af81cd0f96 0xd7e03d816b0fa6 0x19f21bac3f30f15)) (q (w 0x92c04147d3982e 0x11bc28e85230f7a 0x12468981e51026 0xd7c0b5816d021e) (w 0x2002413c7550f96 0x1f2c4138a750fa2 0x235c33f47d18eaa 0x19e43a884b50cee))) (q (q (w 0x2d040f882d50266 0x19cc01483e503ce 0x1f44002800306be 0x129216ac16d02d6) (w 0x19e433b855f09b6 0x2aac262843b087e 0x19fa3e8c6690412 0xb8c2c3824f1142)) (q (w 0x7c41ef8679041a 0xd7c0eb87d103d2 0x1bc3e581291a26 0x1f4616a855d00ea) (w 0x2272413c55d0419 0x147428b867b1806 0x10ec21f8675101e 0x209c1048aab098e))))))) (q (q (q (q (q (w 0x198c301835f0cd2 0x1f2c0948d130cda 0x203e16a807500de 0x209e339857d05c5) (w 0x283241ac4c70419 0x10ec21e8921188e 0xdcc125897507d6 0x203a125c66d0cf6)) (q (w 0x92a3e8c7d1104e 0x19fa125c1150aaa 0x147433d824b16ba 0x19a42aa88350cea) (w 0x19b4171867d0aba 0x198c5588a348497 0xd7c33482e30496 0x2bfc2ae80690c06))) (q (q (w 0x5a407080830cce 0x1d403787cb0fa2 0xcf4193424b85aa 0xb241cd83af087e) (w 0x92c28b8675098e 0x5a406280e10106 0x1f2c02c835f0cd2 0x1f4416a807500de)) (q (w 0x7a432c87d28497 0x31462a80b707be 0x3840418b170bc2 0x1d43f787cb02d2) (w 0xb56125866d02d6 0x2bd421e8315029d 0x19d41718834864f 0x19ec3e8c51d0a2a)))) (q (q (q (w 0xd7c3348d1305aa 0xb243a742d58aba 0x1d3e1b9839d182e 0x39404187d10cf6) (w 0x344c0b685e1018a 0x2a9403a8b570cda 0x15741af866905aa 0x199c1258c4d0496)) (q (w 0x19a43a785e08497 0x163c36f42d586be 0x2a9458f86028dbf 0x2c5c0b4474f86e6) (w 0x19bc5ab874f0fde 0x1d3a3e8c66d0496 0x3140b6816900ea 0x19bc33687d105aa))) (q (q (w 0xb54336474f8496 0x29d40b482d5818a 0x5b23e8c74f0cc6 0xb563e8807505aa) (w 0x198c16a8b570c81 0x3843c842d58e9e 0x198a320c16b02d2 0x1b7c3208a751602)) (q (w 0x19d4263824b0cde 0x19a416a80830a46 0x1d4587464186be 0xb5404186410e9f) (w 0x14543e7839a85ab 0x19d4164824b0a3e 0xd7c334867b0a3a 0x23d2320c2d51136))))) (q (q (q (w 0x7cc0f184e5033e 0xd0419f85bf0cf2 0x92c337833d1592 0x147433a82c9098e) (w 0x226c1af86690cf6 0x3145f1435f85aa 0x1d455247d18c82 0x6040b4816d0c06)) (q (w 0xd7c3e885bf0866 0x14543e78641018a 0x1b7c16a867b0a3e 0x2012125c24b0cde) (w 0xd1c3f242d5895a 0xb945284345868a 0xd7e19b8339068f 0xfac2b783e70de5))) (q (w 0x43c1af86d10642 0x1c3c0b5843d087e 0x2ec2190c059067a 0x78c14d89070366) (w 0x1742e981ef03c2 0x320c0590e1e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14942159955973048975366),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,657604719695413264),(23,16241279009),(25,106664440324235),(28,12550848575),(32,112163810410637),(34,14362001441),(40,8892344072755134087344),(41,74962329589740518540951614),(49,8892357587951122882713),(50,96768365830279),(51,16175169744),(64,133053121708095),(65,14362787926),(66,644048833722179610),(67,114910240563337),(68,1499264),(69,1089933785946120219),(70,557138306461838824963996549264),(71,1089999761274945598),(73,576527830096666686),(87,73147612721771263569043518),(91,815238954265763984),(94,133052988006514),(95,516155),(96,56826155056903920744022156),(97,16980582641),(104,1085491218274975889),(107,1085494517749383337),(109,1974455),(111,508960090112647185),(113,8892019777293851410572),(115,72846304045474638944665769),(117,963870386419859607),(119,1062978719843991756),(124,9335174029561348718773),(128,711654512695975969),(133,114912589373578),(151,102265185861787),(152,8412728724089973891266),(155,510089935987702993344093356166),(160,121508115734677),(161,8929264525868018638935),(162,9298167937122211668057),(163,133056410042454),(164,133049564938337),(165,644075225155715142),(172,1135043456143466526),(173,279240771163602966),(174,279240771163602958),(175,279240771163570190),(176,279240221072211982),(179,102815746990234),(195,32039412254177978139107338),(196,11289920815357093109778),(197,132506453442728),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(201,873791246241448070),(202,873797843311214726),(206,13087703208),(208,1324114368224616454),(214,1035927981128999046),(219,8744783633163631526082),(227,14905523218638552064018),(231,10603716638),(232,128655344099466),(236,136351522816120),(238,71031328720402176262225950),(255,12416393270),(256,1053968769125048378),(257,114363102060679),(260,119309226336310),(261,1085497267669557417),(262,70376932360254),(263,626470808745980227214359552171),(264,102266796662930),(265,1089973376620331187),(266,1089971177462849682),(267,576529479163011134),(272,72846340961487381637496998),(281,252231819058208790),(284,128658296397914),(285,9150418326558371807384),(286,4501523517975896342554),(287,8855148809893817745441),(290,68727060914238),(291,1139540460647653546),(292,8264843959342521901081),(293,12215115830),(301,549472143847866394),(302,549472143847800858),(303,549471593488007194),(304,74959230550247482564509726),(307,8412557568058988847247),(323,1139544860908757149),(325,5111781300645142238344178762965024),(326,15503540393),(327,626470506182456906985476997296),(343,14794739153262386675778),(355,102265051635847),(357,1049431081818857606),(360,68917073685222669061185671),(361,4722803382616873762841),(362,1139543212648120507),(365,963883583378350214),(366,1035941177416278150),(367,69521130771167260737863874),(369,136351656714294),(378,1080977169931051089),(380,2028466290842674116885172300431366),(382,391845605254864921),(383,563017031214809150),(386,113263389532298),(387,128656552321162),(392,74962293182703810289180872),(396,1049464069919506608),(399,1085495618804785294),(400,72543850927854186549354511),(401,495439944778072134),(402,626470506366924347722572554434),(403,68010194627865137105731722),(404,62569069307995462026018959),(405,1080992567254704207),(410,73147686842055714153578574),(418,117269494288329120636485649),(419,1026942225639628999),(423,1053956125546889354),(425,9298244509316563935374),(431,8412710712440176369806),(434,1139543209359646889),(437,614090803336724210853124178064),(438,8412728724089973784721),(440,128106460790951),(442,436899196600541213),(444,117661972979858),(445,133055135768722),(446,133055269986450),(452,8671005645374336647302),(454,134706416558269),(456,127005405331591),(459,48384350765126),(460,48384350765078),(461,48384350666774),(462,47834259308566),(463,12214329375),(469,896316391606640786),(472,563003285574426704),(479,113813011087499),(480,8412692696941886718105),(484,16711549081),(486,1026923531458429067),(491,9335079445720152088721),(492,62266542601589535667847226),(493,1117015867454570648),(494,8634008563437687357575),(495,100067639099446),(497,132502560956561),(498,11812397191),(499,549489738181591066),(500,549489187821797402),(506,130305752514731),(508,1026942225639678146),(518,76473561164705937755898060),(519,138553499295900),(520,508960090112655377),(522,4243188036150737166358),(523,563013182924111934),(524,549501283456376894),(525,8633760840166997958711),(526,4243233072696968011855),(527,76171182131329593450250374),(528,118208171483271),(529,463918595744325646),(530,3210012709596625575950),(531,5132063720829809794315479663788201),(533,576514084792107088),(534,517946946456313882),(535,576514084792107040),(536,576514084792041504),(537,576514084523606048),(538,8892326058356624605360),(546,5132046387855612801634709605466281),(547,1094503917571096746),(548,1080980472493310064),(549,1859799),(550,16242262243),(551,544999333096251417),(558,544997684231815238),(559,1085496718114963643),(560,113809252540446),(562,114363102445727),(565,1139531664621772981),(568,5111761502976456159726419741827214),(569,132506722099345),(574,76473487400253688972427468),(578,562982942729912346),(579,1117024664621465768),(580,1080992019110232232),(581,1117020816129196200),(582,1117024664621219982),(584,316950433269082905423695798354),(585,1008910232930467870),(586,1139544860908789941),(597,4612235521361185693788),(601,1139543211641512124),(602,139104328573109),(603,1139544862251368636),(604,138554371817676),(605,1135039063265132714),(612,14352071353534306369614),(614,309521584070648515997811310680),(615,9335137998015013961932),(616,62871669594184056575180936),(628,563016481593065532),(630,4501528034770401583191),(632,4280162600086766542898),(639,130307833077937),(641,1139544311153205436),(643,6862891391048831197206),(646,9298244508215709925542),(647,74962293200712161082081487),(648,138555110064257),(649,1085466478122352670),(662,1974329),(663,8634112167668653965374),(666,139100771729578),(667,119311374639250),(668,8486344547101800751238),(669,123709555024025),(670,129205234262170),(677,1053969871657287846),(685,8707921663066442907825),(686,12214329398),(687,121509860958346),(688,5132056293189426508081241330942146),(689,8412562077158254928026),(691,5132063721132041249219137427275970),(696,56221765744885428398841878),(697,129207784169611),(700,136904499953840),(702,16711975088),(704,1058472370632253579),(705,34231393776213283936952025126235529238),(712,14351864145614343323654),(713,8486466158039661658246),(714,3318037),(717,614074478779321708958525366294),(719,80273610948675),(720,3186995),(721,698125016411553834),(722,711649014735487006),(723,132506990739625),(724,1035908187906162790),(725,136901748301977),(726,1089951383434608754),(727,1080944184179867760),(728,702641815480746012),(729,67707778714526292569571424),(730,1116972981198831736),(732,711654513233231905),(734,125903880405126),(739,127007485935751),(751,684627416971264024),(757,995409880751382726),(768,1053922586415644778),(783,15705358563),(799,557138306461838821665126088838),(800,1080925488521928719),(802,102266662355002),(803,2040035),(804,614092012926716688527108096178),(805,927821796849270862),(806,117659825143894),(807,8928737574470683975702),(808,76473450479740094089068732),(809,139100771713177),(810,391843406298734618),(812,16711549097),(813,414381198463688735),(814,1090000867430719627),(815,3579024168757156331537),(816,138550546071676),(821,11812413494),(824,76171477306278366437310632),(835,309521584070648515997811302488),(866,1117024664621293710),(870,414381199000559647),(876,1026922431947088043),(877,125356943507627),(878,76169041687462014273978397),(884,596756016009297069663049056450),(906,118211392823431),(907,128658297176175),(911,1135033563760001135),(922,131956832059503),(923,8892389116998885998797),(924,72543814313632103021019278),(925,8264979067335235330075),(926,1008893188151312417),(927,7896026206101245640838),(928,1035930175721955355),(929,576521231550365755),(930,8855473062466563088465),(931,8855148803293056737310),(932,576527830096863294),(933,15839617219),(934,1026940026280878283),(935,14429708423),(936,129205166981262),(937,1080949679992873053),(938,10671513742),(939,1058439931279917086),(940,113810125037703),(941,1008923428546789520),(942,15704998011),(943,131957100691567),(944,16711704662),(945,409860003831472142),(946,16913416315),(947,8965991420966902775942),(948,16174743613),(949,11812544679),(950,67706487482974628923842591),(951,1139543212648366288),(952,1085497268139466959),(953,1139543212648317130),(954,563003285842886688),(955,1121520012542247048),(956,16711590045),(957,1974456),(958,132506252411087),(959,1139513522008596634),(960,118208171548814),(961,118208171557017),(962,68917073730263064254103705),(963,13892837530),(964,963850593868234838),(965,414381198463688733),(966,4612231017210392829981),(967,138553297805468),(968,6715330995444975190070),(969,851267201528725534),(970,125909182128248),(971,16174743721),(972,132506252411081),(973,68727060938811),(974,851272699154243614),(975,436899747296051263),(976,16912957563),(977,80273610948698),(978,118210050646163),(979,72846193360510446021918877),(980,1134987379708313724),(981,1008886590141939808),(982,837749804301860922),(983,1135009373028253852),(984,9335079445721628926146),(985,1040449725382910154),(986,9335174022963675128002),(987,9335079445721024839833),(988,9335079445721964413122),(989,265742616665235481),(990,129207784136843),(991,9298276038911934242894),(992,3357573164031870754841),(993,138553499295945),(994,1085491220020134095),(995,129207784038539),(996,16980418780),(997,819735405792378934),(998,69823804952427337207824526),(999,9150593984536427307062),(1002,113810125070475),(1003,113812004135051),(1004,139100771524732),(1005,12416393279),(1006,113811266027679),(1007,118209916428351),(1008,4722803382616336891921),(1009,138550546145404),(1011,68010231755542662560481310),(1012,16980418748),(1013,1080977170870689822),(1014,1026927379749339278),(1015,10671571083),(1016,87421510426771),(1017,102815008759955),(1018,139100771729562),(1019,4612194978517701885969),(1020,138548934877277),(1021,842260551895662682),(1022,129205167063206),(1023,87421510402187),(1024,102815008735371),(1025,1139543212648317098),(1027,113810125045910),(1028,16174776504),(1029,5866749241205663326232),(1030,1116946039942357079),(1032,7637848362908569034886),(1033,1035927981263085710),(1034,138555109933185),(1035,136355549806721),(1036,123157383282784),(1037,123708951339167),(1038,1135039057694302232),(1039,85765866643483),(1040,75264524538501884481355806),(1041,131956831969391),(1042,995414277253963912),(1044,38991067771842581175148561),(1045,1080992564033478686),(1046,127005875323022),(1047,1035941174596984862),(1048,1053955573106466846),(1049,70376932360251),(1050,576527829425578046),(1051,1094506661450473502),(1052,102816149659787),(1053,9150670557827942449320),(1054,1089999766509469807),(1055,1135039063265132731),(1056,1080990366487085167),(1057,16711647413),(1058,8929070911222122463402),(1059,138553498763357),(1060,138554573168849),(1061,1080987070167130256),(1063,1103485275215413400),(1064,1013422628717961364),(1065,1040445877024571527),(1066,1139542662825058485),(1067,132503232184488),(1068,1139543212648267957),(1069,132505983885488),(1070,7600743172038122463310),(1072,9298244509315087335593),(1073,126457662529626),(1074,8855279415932480438384),(1075,3800425643785434161174),(1076,118761685803158),(1077,129203757637771),(1078,508960090113040416),(1079,132506990280873),(1080,102815008735379),(1081,1135011022429954204),(1082,129205167063182),(1083,252231819058208793),(1084,131949046661206),(1085,7651246166),(1088,13892837526),(1089,1049409090042396728),(1090,995412079573180603),(1091,8892375592454631850127),(1092,9298275992726473170974),(1093,752161617823416390),(1094,6789163014883785252999),(1095,55616786497414924738887814),(1096,544965794837291033),(1098,16711041110),(1099,8053997654),(1100,11812520075),(1103,977328953398583327),(1105,4612235524110098776114),(1106,4464503913093844484121),(1107,562982392370028573),(1109,1053944578527314058),(1110,563010433071145022),(1111,9298244482926741102748),(1112,16242229475),(1113,8486466158036507517062),(1114,8892357580805304344770),(1115,113810125013127),(1116,16710811702),(1117,4501523521823851372599),(1118,4243165518152532975642),(1119,4612181467718820020255),(1120,68916704763853643288092819),(1121,517946396499173398),(1122,7600770212331275804806),(1123,139102986346675),(1124,11409891470),(1125,752184154858643506),(1126,1121528813400072288),(1128,1053944578527420558),(1129,138549069307934),(1130,70730646882077102776246406),(1131,563012083009585200),(1132,1040449725315760270),(1133,8302030238648714092574),(1134,8412710712439907877058),(1135,114363102478495),(1136,74962293209726508034818248),(1137,9039931536143424225474),(1138,8412728726839155589314),(1139,129208119943337),(1140,9187505493132019597506),(1141,8412710712440109154446),(1142,4612235524110098907218),(1143,8412728725739174199490),(1144,15772459214),(1145,71633577741666679998275676),(1147,131957100494959),(1148,129203757498507),(1149,123709555286161),(1150,113813011087519),(1151,1085491219147604166),(1152,13893132447),(1153,70728027219216661935603818),(1154,1022419930287661190),(1155,1482928),(1156,2039977),(1157,1116996073896181912),(1158,8892357587952331268290),(1159,87421711687819),(1160,1080977166776877137),(1161,1384601),(1162,15101264077),(1163,1117016417008984216),(1164,7969961800084342595720),(1165,1026924631440097448),(1166,87421577486478),(1167,3579064714900315496473),(1168,15101296841),(1169,1035927981263011974),(1170,118208171581587),(1171,12617867407),(1172,9187505493131415617730),(1173,968361341193633816),(1174,70376126898235),(1175,131953878589552),(1176,3210012709596625584153),(1177,133056142303399),(1178,123709823754385),(1179,436897548205604886),(1180,4501523518525920698394),(1181,15101239507),(1182,1139544861244358813),(1183,265729972281491478),(1184,2914864803867382726673),(1185,3948067152569081397327),(1186,8412728726838417309849),(1187,134702725243050),(1188,576523981403512894),(1189,265729972281516054),(1190,128655344214185),(1191,1080990366889271354),(1192,114363102093451),(1193,900821639964467334),(1194,436896997308817433),(1195,2914864804417272725521),(1196,623996742093032377856596476104),(1197,125356406628520),(1198,139100771778736),(1199,4722875449008146145360),(1200,87420973473808),(1201,16980050077),(1202,8412728726838685819080),(1203,129207784546474),(1205,12550865053),(1206,1139543212648112304),(1207,10671497355),(1208,124807120625834),(1210,414381199000559645),(1211,124807925784691),(1212,576529479162880062),(1214,562999985160208413),(1215,9335137994166656237762),(1216,8855364983771751915550),(1218,4722911482202070376473),(1221,16174940329),(1222,1117024662808698958),(1223,109412078436487),(1224,1139544862318485692),(1225,136355549028442),(1226,4243215057748501389391),(1227,130307229155533),(1228,4501415414540529909791),(1229,75264044999739703767351453),(1230,1117015864971165825),(1231,8671005660219488985293),(1232,4766935778193287541307972288839874),(1233,1117024659587473438),(1234,544999334170386520),(1235,16644497536),(1236,9187505493131415535773),(1237,44131105699797611298676765),(1239,1139544312227045589),(1240,15101239504),(1241,102816283861146),(1242,132506252288153),(1243,10671538315),(1244,4501442453732627988506),(1245,9335137998015349260457),(1246,436896998114123801),(1247,1117024664419311718),(1248,3357699264821437128733),(1249,1035927981665894568),(1250,391843957598208031),(1251,576519582283063358),(1252,9150233649832362909775),(1253,1053956675907190982),(1254,5132046386344455527119172654457026),(1255,4243161012903638130713),(1256,36876480659243698424832029),(1257,66498742214450520209424524),(1258,123708816728209),(1259,139104932823221),(1260,3357699268669660700697),(1261,391843406298734606),(1262,837753101829955608),(1263,1008909681228447777),(1264,16712081577),(1265,69521130771167260804972683),(1266,4888640139939974756698420328022192),(1267,576523981604741182),(1268,86869673861150),(1269,1139544860908806301),(1270,563003285104230429),(1271,873795096142897298),(1272,16175112368),(1273,76472970819354333613318338),(1274,9335169527061703041229),(1275,113813011087375),(1276,76473265980772509730488508),(1277,614087778549924109351291125790),(1278,614090803520939407124495532062),(1279,873801143523885190),(1280,562999986703556637),(1281,1117024664621359272),(1282,1062978719844114637),(1283,8412728728488221622417),(1285,9335079443521531822237),(1287,8892393618398818992328),(1288,16174776465),(1290,138554573062273),(1291,100615985537171),(1292,1026924630164873355),(1293,1089973926375932043),(1294,139100771664026),(1295,73450951463264434129584322),(1296,8929066404872709161106),(1297,1139543211440201929),(1298,4464621029226963197977),(1299,103366643654795),(1300,8892357587952868163778),(1301,138554573152451),(1302,8892357587952868188354),(1303,1139543212648308937),(1304,9335169527061703000269),(1305,65289816507438526236926088),(1307,1053956125547028618),(1308,16174743697),(1309,9298240006267967611082),(1310,508960090381475872),(1311,1085496717980852429),(1312,8929070911221921120426),(1313,139103322177693),(1314,113810125045905),(1315,8486479672687237652682),(1316,1139543209359573161),(1317,1139513522210095258),(1318,579425459516324627911827079302),(1319,64383048328715367900954771),(1320,1026942225639629000),(1321,1058460275534192779),(1322,9298244509318241714379),(1323,1058460275534569670),(1324,76473450479740094625972418),(1325,1117015867454570701),(1326,1094478076094881962),(1327,113812742332555),(1328,3357699267022003896351),(1329,8634085103187788423230),(1330,623996742093032377856596467912),(1331,132506990731433),(1332,1094477525197996179),(1333,129207784521837),(1334,7379494858986439647366),(1335,8892123369431062618246),(1336,37783396492999086157029405),(1337,517972787932577842),(1339,100615985512595),(1340,37783396492984789552783385),(1341,9335079445721628819601),(1342,138553566240924),(1343,1085492866602901675),(1344,1139547610761625781),(1345,1134993974026280990),(1346,4243165518152532975645),(1347,9335174022963675136194),(1349,1139544312226742453),(1350,596757225045801650684908077250),(1351,517946396431925270),(1352,75264044999737504878420162),(1353,16443211957),(1356,123708951314577),(1357,1135009371282956318),(1358,1139536062601134248),(1359,100063947743286),(1360,128655075270710),(1361,129758144315531),(1363,8486335539904827965599),(1366,126456320450662),(1367,1053965470590263392),(1368,129205167079578),(1369,873792346357121158),(1370,4612231007314720849945),(1371,11141259406),(1372,1058470171071824010),(1373,9150422813659485626426),(1374,819723858168487990),(1375,4722803379867624931353),(1376,837769594638655542),(1377,8412728729037172129949),(1378,102816485294234),(1379,125356406612110),(1381,16175014089),(1382,111611101757579),(1383,119311441322126),(1384,16175136976),(1386,123709823770769),(1387,11812544665),(1388,963853886832238615),(1389,11342651537),(1390,12617949337),(1391,12147990681),(1392,1094478076094660755),(1393,12349513885),(1394,819708464468508697),(1396,851280396406726710),(1397,990895282651816076),(1398,1049465169229701254),(1399,127005405561001),(1400,1139543212648169648),(1401,103366643761299),(1402,66498447057536491931697290),(1403,15839289450),(1404,563017031751680062),(1405,72846488553454369823391887),(1406,3357586662186302021646),(1407,873796744135131270),(1408,70376462598203),(1409,1008893188419747873),(1410,4612231017210728341529),(1411,873778601589293190),(1412,1117024664621293736),(1413,1135009373095329948),(1414,1117015867252736089),(1415,118208171458695),(1416,132506252443793),(1417,98967322034200),(1418,963870386419859479),(1420,963870386017198219),(1421,68917073748281311054282909),(1422,8412728726288862822557),(1423,436899197137412125),(1424,1040445877024710791),(1425,5829855740962542395422),(1426,1062978719844016334),(1427,4722875446807444717585),(1428,544988887132012576),(1429,6862891391048831197198),(1430,71032804631086303169601739),(1431,1049465171377447046),(1432,87421711663243),(1433,963885233048445062),(1434,517963990832963606),(1435,102815008792726),(1436,1089999768120082543),(1437,1080990369439408224),(1438,133052786163728),(1439,133052987932786),(1440,125356406612103),(1441,1085497266461343889),(1442,8412589094907325849746),(1444,125356406603944),(1445,837769598330011711),(1446,12080971866),(1447,6863008530825745580095),(1448,837769596048105535),(1449,10671595659),(1450,4612231017210325729309),(1451,10671562887),(1452,102266795933759),(1456,87421443252359),(1457,102266796490815),(1459,70377133686843),(1460,98967322083358),(1461,9150593984536293736537),(1462,1499305),(1463,100065759191064),(1464,37783101309046415134425105),(1465,1135039612953886896),(1466,842260551761551502),(1468,5839020054),(1469,8634085150470546735193),(1470,1026924631440097433),(1471,8929233021562488823895),(1472,12416532649),(1473,136901614092318),(1474,128654941421674),(1475,87421510402183),(1476,1089972825924771954),(1477,1089973372995878974),(1478,9298248963432396005392),(1480,72846340947976033335263408),(1481,118209983070266),(1482,68917073748281861346967709),(1483,9003105606939358675099),(1484,1008908581582118970),(1485,9150675058121249792105),(1486,38690090848697359345778705),(1487,265729422391451670),(1488,1139543212648366256),(1489,1139514620849143838),(1490,14361845782),(1492,1135030815652741276),(1493,6493956555211755569288),(1494,126455918239846),(1495,12550865077),(1496,125356406562984),(1497,127004197142558),(1498,6789199049178161004692),(1499,842274296663621662),(1500,12550660235),(1501,15637749902),(1502,819754099503513663),(1503,851249057170874460),(1504,9298280541963685331113),(1505,102815008710798),(1506,1058470171071963274),(1507,91819892392071),(1508,16711647385),(1509,129207784521915),(1510,6161928673233353097294),(1511,7158183480143924879494),(1513,819754100107386934),(1514,68917073743778261719703746),(1515,8412728728487684751513),(1517,4722929486155488034848),(1519,4722803382617142657056),(1520,8412724202895408595037),(1521,10671538321),(1523,4612194984014454849553),(1524,76472970819351034407256258),(1525,9298276038910189830261),(1526,86871888846983),(1527,8265069165717538734161),(1528,15235186856),(1529,576527829694210110),(1530,125356406538407),(1531,8929151952371149840465),(1532,1089973375009251358),(1533,9298249016208954138736),(1534,1089973376486015099),(1535,1089956880120168541),(1536,9150404784419448447030),(1538,113261778632782),(1539,16711647401),(1540,7490224873471770607772),(1541,1058452577677959344),(1542,12215107647),(1543,47153494062834282639663137),(1544,851249056633938012),(1546,1974501),(1547,4464630029828476837910),(1548,702645114417979425),(1549,8117486230120816607376),(1550,1053944579198402698),(1551,1085495068646301872),(1552,711654509138894875),(1553,8634008573884658434183),(1555,963870386016215063),(1556,1008885483583037465),(1557,6198795138680744058911),(1559,126455918166118),(1561,851243555451494426),(1562,1094476967924981783),(1566,1540241),(1567,113261912113215),(1568,9150688561780017922200),(1569,4243192539750297198647),(1570,4722875449006535335984),(1574,106665178554525),(1576,914281307998478367),(1577,87421711753363),(1578,10671571089),(1579,9187505493132220924098),(1580,129204428611723),(1583,2287661995112265916430),(1585,123709555335313),(1586,68917073725759463754014865),(1587,8412728726287990104209),(1588,8412728714190879137937),(1589,9335174022963675021457),(1590,1049465169229775018),(1591,1974460),(1592,138550948790428),(1594,1035930177131929702),(1595,16712081522),(1596,66498447197165125025112208),(1597,770182610516664346),(1599,75264524628598619060584605),(1600,123708548259985),(1601,1080966173405634672),(1602,68917073743777711762563266),(1604,9187564041576979857602),(1605,1013427026764472460),(1606,8412728728487013326993),(1609,16913350779),(1610,396364600662482969),(1611,1135043453593067613),(1612,680106771759169623),(1613,9298240006265417195696),(1614,73146727413159314472566810),(1615,113811265994887),(1616,529893348768790931806861123598),(1617,127007485984903),(1618,8006404891980710993951),(1619,113810863366283),(1620,1035951073422860384),(1621,1094487969752801310),(1622,8412526037914063437979),(1624,131948845293658),(1626,16242262139),(1627,128656685883470),(1628,3800425643785434095641),(1629,711654513434574991),(1630,1080949679992332315),(1631,8412557569709195903132),(1633,463919145969901590),(1634,963870381855465495),(1635,4612231007314721300512),(1637,529893348326006063225467297806),(1638,6863008500583537827867),(1639,977344347165614102),(1640,123153557487675),(1641,995412625906122888),(1642,1094478076094881946),(1643,138554572234864),(1644,98967322066972),(1645,131953476305008),(1646,544999333096521784),(1647,102265185591326),(1648,1135035756072149085),(1649,3579078225698190778397),(1650,38992100915650535166238770),(1651,1049464069583937707),(1652,6862891410292029530143),(1653,138554170097787),(1654,36573806509518714615291935),(1655,1053910490579599466),(1656,139103456174248),(1657,9150666047630171045977),(1658,1139544862251368629),(1659,136355146326136),(1660,128658296496230),(1661,1135044011470176425),(1662,8929151952371149709393),(1663,72846451650959024357777614),(1664,16980025497),(1665,1116994970424639603),(1666,138554706968699),(1667,9150593984536695742522),(1668,579403090403642558215566393375),(1669,15368953979),(1670,138550679920694),(1671,16241868923),(1672,102264782938136),(1673,102266796204086),(1674,711654513232846881),(1675,1139543212648358057),(1676,6862873421734660751393),(1678,98967321968656),(1679,6641584557044945133601),(1680,9298122867041077305433),(1681,98967925956720),(1682,16711491729),(1683,711652313672720417),(1685,70728802031995806617829424),(1688,103915124400218),(1689,113262180917326),(1691,1135039612953878697),(1692,1507497),(1694,136904499994800),(1695,8670987631525918654620),(1696,86871888060443),(1697,7896044216647773003834),(1698,7895909108658951888924),(1699,56220806559247735596744762),(1700,563016481660272696),(1701,16980041909),(1702,102264246067216),(1703,67705712670180088998838368),(1704,9150548933144977547322),(1705,4612231017210325721117),(1706,837755300987248698),(1707,711652313672663073),(1708,131953677729904),(1709,9297870667660967288857),(1710,8855148809891132743705),(1711,139103926231197),(1712,1089975026223218802),(1713,1135039059573670017),(1714,8412728721890614984857),(1716,8892357587952868016281),(1717,1135044011402666113),(1718,594273482669042598636180127761),(1719,1089939836951601245),(1721,1117024664419237999),(1722,2287535890473804767246),(1723,4464630033127280664598),(1724,8855473063568490938479),(1725,9297843626821280489496),(1726,932332543839125638),(1727,2914864803867114258449),(1728,837749804301860987),(1729,136351925100664),(1730,9150427321111833264248),(1731,8634112134683976319087),(1732,74962293200719307437891782),(1733,76169189261416255499747360),(1734,5132063720829625326864846963671234),(1735,1035941176476033082),(1736,7416487435122425118868),(1739,73144735016180566809247776),(1740,118208171499662),(1741,73148276741502573050716192),(1742,4058765631409378418702),(1743,8892344074954157342896),(1744,42041866001036290677757897717763932354),(1745,73145878858448118838509682),(1747,8928940288138948984946),(1750,13960339651),(1752,16175112400),(1757,833229156942012438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xce421e8347087d 0x1c3c32086d1066e 0xcf4190863700b2 0x10144d485108643) (w 0xd1e21e870f0d72 0x1ae41e289f30a21 0x8fc21246418e1e 0x109236fc3d50bee)) (q (w 0xc840ab85751aba 0x19aa212c33d068e 0x5cc06685d31a46 0x32f4680815d02c2) (w 0xd1c30b84250bee 0xcf419085750a22 0x15d436f843e82c3 0x58419e832102ae))) (q (q (w 0x1c3c35c81611352 0x190421f4161867a 0x32e43684321887a 0x19e428b8719148e) (w 0xc841d786e30a36 0x23a418583d50bee 0x10f421f870f0d72 0x10966a58d588617)) (q (w 0xa6c08a8c7b1701 0x9c413c81e90d2a 0x14442b7890b19b6 0x147466187188c83) (w 0x1a5408a88bd0e52 0x11943688641096a 0x19e40658511067a 0x251417284250bee)))) (q (q (q (w 0xc2c28884010f72 0xfac1d786170de6 0x18dc21e843f068e 0x1ae419086e302c2) (w 0x586380833d0e1e 0x832185c5750111 0x9d456e43219056 0xbc4ed4347997e)) (q (w 0x1a52212c67b0c72 0x832320c6f3023a 0x161c3a4466b981a 0x1c660f68aee8dbf) (w 0x21123e8c3b91929 0xa6414b84b50db2 0xed421746d984f2 0x51a3f2c6e50fa7))) (q (q (w 0x7342534147819a 0x31dc39748058606 0x203e2c385850e52 0x1dba413ca2f0f71) (w 0x10f23b7caf1037a 0x12d45a2484d880a 0x14d46058af303e2 0x1aec388885f84f2)) (q (w 0x11bc458487d8396 0x1d42449c75110ff 0x6c60e581e10362 0x1d9465a887d1a1d) (w 0x226e4588ab890fb 0x1946578896d0ca1 0x1d9468781cb10bd 0x153435386ed196a))))) (q (q (q (q (w 0x2ac65d454d90fa 0xa5c10d86da8157 0x41c17988dc8ecb 0x11c085485f8206) (w 0xf3c1e98566808f 0x10d61fc84348217 0x130c43ec4ad15ed 0x22762d488231b0e)) (q (w 0x17ca450c54d0419 0x22a631986fd02f2 0x233e2fe85430bf1 0x237656189d518ad) (w 0x18ba020c30f0081 0x2fbc380430f9506 0x72c25042f585ea 0x23d620a86f291d3))) (q (q (w 0x1b22297cceb0a5d 0xdcc539496994c6 0x1b2c34f82c292db 0x1a7a4b9c36306ae) (w 0x7bc14d497b9b5a 0x11d424c854a9307 0x299c0d3847f15de 0x178c6a1891e930f)) (q (w 0x2c1c0248810923f 0x1e1c0b680a50056 0x23f403d8901045a 0x8b401c4989839e) (w 0x282601488b6935b 0x283605f83030f5a 0x5b402580290f59 0x284e03d80bf0f0e)))) (q (q (q (w 0x4cc571828118f1 0x1340e883010f0e 0x1a3c5638a1303ca 0x284e05f81ef00f6) (w 0x247603d891d0f0d 0xf9c3444a139426 0x284c1f58787021e 0x15ee05f82f70af6)) (q (w 0x28343d6802d146d 0x78402681e3017e 0x26b448e807b0af6 0x8b461f81cf1312) (w 0x15ec185855c8af7 0x7bc01987868617 0x20b4459457b9202 0xe7c18548b38092))) (q (q (w 0x834044c5750112 0xa9c154833a8617 0xcec18483389313 0x140628084b6941b) (w 0x284e66d858b03b1 0x28d60ec85850cc1 0x1ee2407c80f0e61 0x36c43d8843d1446)) (q (w 0xd544bd8a2386aa 0x29ce2c286d494c7 0x279253ac3551b61 0x120427244838906) (w 0x2a0e1da872493cb 0xa4a544c4551761 0x12d254ac1f504a2 0xa643f486db03e2)))))) (q (q (q (q (q (w 0x324c3ae82790a6a 0x18042a287a8952f 0xcae18e832a954b 0x25ca39bc2bd0e6d) (w 0x3c019435d86ba 0x2276004889c8067 0x269a4b9c0bf18bd 0x27c421a458d8b1a)) (q (w 0x23866d888e0886b 0x278c16fcdad05bd 0x2aa65b8808893c7 0xb42433c8670111) (w 0x153c12d42d18562 0xc4615b83109557 0x109a222c1990889 0x6743f64427857e))) (q (q (w 0x143e28c850e9593 0x22ca085c3d50215 0x7b407348b38086 0x158622b856081cf) (w 0x83a569c2591715 0x1ac19b420f8396 0x35ac288406b86ae 0x2276007889c95cf)) (q (w 0x228a2c6c52b0b19 0xaec16848a38a86 0x2c5e2c5874885a3 0x109a188c2bf0621) (w 0xc45944278566 0x2d161598d8c9167 0xf325a3c35519fd 0x2fc56943cd80de)))) (q (q (q (w 0x944126800695a7 0x1fec2a8860096b7 0x154c3404b5d8252 0xab427c4b5f8d66) (w 0x154435a46498c92 0x195433e4b658d4e 0x9f613e8bf096e3 0x1b6a4f4c9e90c69)) (q (w 0x27240b04b7795be 0x17642c285d682c3 0x352c5b68a129393 0x36e4d380db0a22) (w 0x269e13c87e91539 0x228a060c03d0181 0x228e316863b06e6 0x2a7630d858b0c2d))) (q (q (w 0x2db634a858b0d31 0x185a5c5c51b01b5 0x1a2a5c7c61d0b0e 0x17b25d3c7070a92) (w 0x10c41db8d2107e2 0x17ba5e8c3950866 0x3032124cd150492 0x1f1c0d84bd99716)) (q (w 0x244c4544bdd978a 0x138c67384de97cb 0x2c964b384af164a 0x1f6002800b00f9) (w 0x19fa4b4ca1512d1 0x3034310866d117e 0x2fbe59284ce917f 0x19aa5b1cb8b16c5))))) (q (q (q (q (w 0x19ae316863d0a8e 0xa1a601c3f10dad 0x300c36342878a0a 0x300e0f6895a8a0b) (w 0x303636a84c70e39 0x1c32609c51f0a99 0x792612c6ed0aa2 0x2b7c58143298652)) (q (w 0x2f2a618c73d185b 0x2a242534c378602 0x25946314a89893e 0x1ae53e835700d6) (w 0x259647083c30871 0x21d43ee83f509c1 0x7543e643f580f6 0x11bc25041d5893a))) (q (q (w 0xfd426d81d503ca 0x1ec232831f11fa 0xc7e5ff873083ab 0x1aea1fac19f03c9) (w 0x28ca250c6830a9e 0x2b0433f4035806a 0xe1c1fc8a8c89c3 0x28ce5c58082870f)) (q (w 0x2a3637685550d1d 0x2b062fe85490bc5 0x2ffe36185490d05 0x30e606a801b02d9) (w 0x17624f2c1ed13c9 0x153261dc5c10a92 0x311e6c18c3f8a2a 0x3400380111b01)))) (q (q (q (w 0x312e489873c9893 0x313e0e782450c69 0x18f262bcb8b1215 0x2e02627c637189e) (w 0x7042868c4f0eae 0x7bc4c18b690366 0x8323abc25904ea 0x9e43ab4c4f905e)) (q (w 0x26a41b188dc8eaf 0x7bc3ab829891bb 0x18e41f582608eaf 0x32346408a5098b7) (w 0x79262eca9918c6 0x73c41a4c5f8356 0x290c49088e298c3 0x239463248e3880a))) (q (q (w 0x25f24eac9d511de 0x31dc0ac4c6583fa 0x18dc41b82fe98e7 0x236c0e7832085ff) (w 0x1ee431e86370b0e 0x188a190c6310c4e 0x77241bc37312ea 0x77631184e904e2)) (q (w 0x18ac0ee81fb1145 0x145c31d8d530a46 0x2b0c2ff862d07d6 0x1ee431e851d0c72) (w 0x77619086310c4e 0x18f428e851718b5 0xc8631886270f72 0xc8462dc27118dd))))))) (q (q (q (q (q (q (w 0x2efc14c41dd83ba 0x18f41f581f10c76 0x18c431386390f72 0x7742ee824313fa) (w 0x1ee444481590c76 0x188431c86310c4e 0x27f60e787488643 0x2efe56e85130531)) (q (w 0x9d42898ad716d1 0xc844fe8637177e 0x18b446d8d530c46 0x18cc56185ff0c7a) (w 0x1ee40ac863b03ba 0x2e2c31c86310c4e 0x73c36f86368643 0x189c3dc863d11b6))) (q (q (w 0x27f60ee86330c62 0x188c4f08b83176d 0x1464315837312ea 0x2b0c2ff862d07d6) (w 0xc8431c86310c4e 0x278628a832193fa 0x31cc46d81cf189d 0x139c31886270f72)) (q (w 0x23824fec1dd0642 0x27f41aa89b1036e 0x27840ee86270c62 0x18f419082ff036f) (w 0x18c40e787b911b6 0x12fc38441cf8c4e 0xff43dc844903bb 0x23ea17fc8230802)))) (q (q (q (w 0xd4415d806d06be 0xf9a384c73505fe 0x1ec246dc6330226 0x1cd417f82bb05ca) (w 0x1bcc57e863685cb 0xa9c17249e18c2e 0xb941538a2285cb 0x12b4478832493fb)) (q (w 0xa9c17289fd0e2e 0x23c457b882685cb 0xc9638b848f095a 0x15dc37788db0c25) (w 0xc9418e8a62904f 0x209c25f89e0864b 0x11942bf840507d6 0xce402c833305ee))) (q (q (w 0x1cd417282ff06a2 0x1edc2dc4827864a 0xaec1a88465104e 0x1cd441182ff0e12) (w 0xb9620282e5064a 0x189c17fc9ab0b61 0xc96004800f0026 0x18c42e681730c21)) (q (w 0x11962dc83250f6e 0x2a6402081ef0129 0x1014232835700da 0x162c546820c8083) (w 0x2e2c3ca89a7177a 0x184438781710be2 0x10140cd81990c62 0x244c5a4409585ca))))) (q (q (q (q (w 0x119661e828303de 0x25c04c806100ad 0x179c589836d037e 0x7bc4c1828308ca) (w 0x10041fe8405187a 0x20d202bc09502e2 0x33642aa8659153a 0xe7c13c82830c0a)) (q (w 0x184c5c58c3d03de 0x101402b860d0c12 0x268c63040578082 0x1d5c66f89831706) (w 0x15c31980410c52 0x34740b98cd88083 0x16e44898d0116d2 0x1ee2020c4050082))) (q (q (w 0x6641288945006a 0x10041fe8405032e 0xbb426e8488806b 0x186001834e80af) (w 0x25634a84bd0d25 0x25e13680ab04d1 0x2660898c210c09 0x101430886070f71)) (q (w 0x1a3c34187b88157 0x207c04c868885db 0x17440b986148133 0x35e0fb80d688cb) (w 0x242a244c58b0e5d 0x1112384cb8b050a 0x2e12222c4ad135e 0x33343364795898a)))) (q (q (q (w 0x145f68a20903f 0x280c584843e904f 0x23c65c5803891b7 0x12524d5c0bf0a0d) (w 0xaa42534495844e 0x27f60e589e1855a 0x9ac13682070db5 0x298e1278bae9407)) (q (w 0xe8e47283a314ad 0x1562281c4070a05 0xb403045898b12 0xb603d81e51246) (w 0x2bea030c44b094d 0x10f252bc49b03ae 0x33c5594a8d9586 0x2f8c62a83e316ae))) (q (q (w 0x2ace3b38ab09533 0x133e2568a05099d 0x2972502c27519a9 0x70c1654a5d84ea) (w 0xb2e1b986cc8387 0x13c2366c303077d 0xe4257bc4fd03fa 0xed4594439180ea)) (q (w 0x4161c0810495fb 0x121c24582f10ef9 0xe061da839685e3 0x18e2243c88913f5) (w 0x32466749fb82b6 0x22d645a8d888193 0x1a2a082c3850209 0x151c2fe4b2999a2)))))) (q (q (q (q (q (w 0xc0c5514baf8bda 0xc03985389547 0x2ede2aa860c8a73 0x7c0da858d0359) (w 0x12fc2918612977b 0x182c57b860c977f 0x12fc29286129843 0x30863028c210c06)) (q (w 0x183427e854309d9 0x30840e584bb0886 0x12f430a8bbf0c16 0x155c30d84cb082e) (w 0x10f43c2843a882f 0x39407085b489db 0x24ac0c180148c17 0x138a3c2c0e101ca))) (q (q (w 0xd3418084af0ab6 0x24ae14080108ab7 0x5ac3f780750f59 0x15d40bf82d2977f) (w 0x354163816485a7 0x604217416580ea 0x1f6c2ba89830b82 0x2fc1f882d30bc6)) (q (w 0xb4c28b8d0685a7 0xe41ca8429017e 0xe434842d39716 0xb4e5c580bf05a6) (w 0xb4c04188f11725 0x2cd2169cb8b017e 0x341c27e8531045e 0x20c21485750d32)))) (q (q (q (w 0x8be05f8b8b0cc6 0x147405f86970a2e 0x2e4e05f88f10d22 0x4840b680e5169d) (w 0x18144928bbf16a2 0x2fc1698b9311e2 0x1eb2169cb8b17b2 0x2d445878923039a)) (q (w 0x2f625c9cb8b017e 0x6043f04bbf9b32 0x1f8604483f10aea 0x17043f089250c09) (w 0x2fc5c98bbf00d2 0x1f86169845917b2 0xbe25dfc4230111 0xb242bf83230762))) (q (q (w 0xecc4ca42f98112 0xd045df805b05f2 0x7bc2be405b8112 0xb4c117805b0b82) (w 0x2fc347868d0c86 0x26c5c587e10106 0x78c3b581ac80b7 0x145c581ef00d2)) (q (w 0x8be05f891e8137 0xd043cf85151a0d 0x16c34b809b0b82 0x11641f8842917b2) (w 0x22416987e1017e 0x4340e1854080b7 0x1de4114822b02ca 0x341c1e48297158e))))) (q (q (q (q (w 0x1f6c3cf868f075e 0x2f6403f8341045e 0x2fc33183f10852 0xb4c3f080830592) (w 0x2e2c02d8b510112 0x694483864480ff 0x7bc62c81e3169e 0x16c5a8807f0b82)) (q (w 0x22c202dcb8b017e 0x7c456384bb14ba 0x16a03fc1cb10ea 0x2c6202dcb8b0072) (w 0x2e2c14b8add0fbe 0x2d543bb869882cb 0xdc3028b8b01da 0x734464812114fa))) (q (q (w 0x594114827103de 0x1eb40198ac702da 0x1a2c5ec816b0eaa 0x155c02d88f10d1e) (w 0x1a5c291805b817e 0x59647880bf0a3a 0x70e3bc859b0bc5 0x2d041638b570106)) (q (w 0x1a5c0b283e5161e 0x5ac3478b8b0a3a 0x2fc478816d018a 0x2d5c0e1416597b2) (w 0x16c1f28b41058e 0x5b4062816b0d1e 0x1d540b28b930106 0x2e2c5ec80bf11e2)))) (q (q (q (w 0x2d5c55d886680b7 0x145440981cd031a 0x2e4c041805b0d2e 0x1d5406281650d22) (w 0x23c43418b8b02da 0x1a5202dcbd9017e 0x5960f381f1173a 0x2aec0e1c0cb10cd)) (q (w 0x59414d87db0bc6 0x1a64348851f0106 0x2242ba85150a3a 0x2fc2e08b8b0cc6) (w 0x20c53c85e282cb 0x1a5c33187df0fb6 0x2f640348b8b02ca 0x8be47880bf00b6))) (q (q (w 0x7a4138892b1a8d 0x1a64117829b052e 0x2d440b286970d1e 0x16c5ec80691716) (w 0x226a117c8f1017e 0x1bc18e81d70a2e 0xbe628b89c285a7 0x59411782d30af9)) (q (w 0x23c4347805b00d2 0x16e0448bd9017e 0x596129824f1695 0x34e45a5422f9716) (w 0x146404142d39716 0x355460882968763 0x1dec34a82d30ef2 0x2fc02d8693045e)))))))) (q (q (q (q (q (q (q (w 0x7bc55485c0845f 0x1a4c14d82d383ce 0x1a521d9c0bf00b6 0xece05f83b30ef6) (w 0x155c0f8888316e5 0x253411d459b8482 0x8bc5c587db00b6 0x166c34a82d30766)) (q (w 0xecc3ef87db1aa2 0x2fc349822f0d32 0x16e02d8bd90aea 0x8be1dd85190e49) (w 0xb4e5c5803900b5 0xc621d9cb7d0531 0x2dcc4f8829b120e 0x16b22cdc5570633))) (q (q (w 0x190e210890f124a 0x832346c2d3138d 0x24c394477785a6 0x25044b586188f3f) (w 0x79403a863917b2 0x1f862e381ab0da6 0x212449989410669 0x197447c863917b2)) (q (w 0x186409580430096 0x43c3f089050322 0x326c579826d167a 0x72c47389711ac2) (w 0x16b2136c83f1162 0x1bc2d643358252 0x2e2c040465d80ea 0x1f865c5867a8103)))) (q (q (q (w 0x832433c21b052d 0x226e2a688838102 0x247e04081491141 0x16b24b5c1bb0535) (w 0x210c36d499585b2 0x2aa6112814c94f3 0x1cbc38187b50e61 0x1c442c581490b0e)) (q (w 0x29644bf4add8d76 0x340429d8b3e969f 0x5ac31c4b5187aa 0x1b925aac10f023a) (w 0x1443be4b7d993a 0x2e4e6cf843c80a3 0xa5a5cecda71b45 0x2e2613889131712))) (q (q (w 0x1b4a5dfc2711879 0x11d446f88db1b36 0x79424c849b0f9a 0xeac07280290a52) (w 0xbc394865d0b5a 0x2fdc62240e59716 0x39448e83ab8da6 0x162c25483eb03ce)) (q (w 0xeaa072c7290e5e 0x162c072816d00f6 0x15a412784a90e5e 0x213c0f38b3f0ad6) (w 0x2e2c14b82990372 0x2e245df872904e2 0x1fbc43f87bc81cb 0x1ffa072c0e510d6))))) (q (q (q (q (w 0x148c2378b190f7a 0x21ac0018b8b1246 0x1bd21d5c06f039a 0x12743e647ff925a) (w 0x6ac2e388530676 0x1f3603c8ca305b2 0x43c29e864f0d2d 0xbc13880cd0caa)) (q (w 0x149443d86390cf6 0x39439484bf0e36 0x1cbc2c5889a81cb 0x193e07287290a2e) (w 0x21fe5ab8b531739 0x7240058b8b1441 0x20b429180f091b7 0x7b4110482d9672))) (q (q (w 0x166a110c47f034e 0x7cc394459b83e2 0x11d426e872883e7 0x20f459c84bd0406) (w 0xa40158723089a 0x8c3a84b8987ca 0x2945584b9d8052 0x2e7435d85ad15fe)) (q (w 0x1ef246dc8db177f 0x2efc46d80431126 0x43c09589fa9127 0x236e062802f0102) (w 0x20f4039816b1059 0x236c0e4800b1126 0x220c50e880e905b 0x32d40e488db105a)))) (q (q (q (w 0x32d444141c99126 0x236e3fa880e905b 0x2bfc2d680a5041a 0x32d441e86bb0392) (w 0x20b24fdc0811126 0x16b405288db1126 0x236e35d81c915fe 0x12f439482211ac1)) (q (w 0x2f3c4fd88db1672 0x1aec0e485ad014a 0x2964498723089a 0x20b405288931711) (w 0x122439441c99126 0xf9456381f101f2 0x203c13c80230e22 0x8e44980a50392))) (q (q (w 0x20436984c11141 0x1c6a052c72f0b16 0x2942a68b170f9a 0x16b20e4c72f0102) (w 0x7260e480e910d6 0x294491830311b1 0x16b4076865d039a 0x7260e4802901d2)) (q (w 0x3414244c80f1105 0x12f411087289127 0x1134391883d167e 0x1644b942218396) (w 0x25ce08a86f491b7 0x74c01d804f030d 0xee09e825d07ce 0x5b2027c15d0c71)))))) (q (q (q (q (q (w 0x1ec027413d8392 0x10fa027c08100b2 0x1ec5be418786be 0x2b0c1a8818711de) (w 0x89405288511836 0x7a43948b3f049e 0xa5c61e861903e2 0x121413882730532)) (q (w 0x72635d87111716 0x9c414c81f10f3d 0x152404086d3090a 0x56a0e9c557101e) (w 0x365a1f3c081028e 0x1ca41a48557101e 0x72438181f1167a 0x69c4838b3e890b))) (q (q (w 0xa043b58b3e8f3f 0x31c402781e30532 0x12140e9855704b2 0x121662d825c83a7) (w 0x162c419476b8a9a 0x12f465a85090e5e 0x1cc43b587290e46 0x33d40f48b3f03a6)) (q (w 0x74c39881e9167e 0x12fc26a45098ed6 0x9724fdc71b1736 0x14243b5864f0a9a) (w 0x27ea284c1d30e62 0x1c6c25f8833187e 0x210c397464f8e52 0x1ca45fb864f0b16)))) (q (q (q (w 0xa0c0f781e70ed6 0x74c39881e9167e 0x2b74394464f8a12 0x1c6c25f864f15a6) (w 0x14263b587290a12 0x1ca438d84bf0ffd 0x1dac3948add0ed6 0x1ffe04586968c9f)) (q (w 0x8860e582211671 0x7140e581c90d2d 0x2dfc32186e48393 0x1341a7464390fe) (w 0x16421248438676 0x27ee0f087dd084b 0xce223dc47b16e5 0x7ca1b8c1e306e2))) (q (q (w 0x7ce18e8cfd067e 0x24ce47e8933094d 0x24cc17b83750de9 0x1ca21bac07b03ca) (w 0x1b4c2608ad383e2 0xdd648f837515bb 0x2b4e39184bd15a5 0x247a1bac91f06ea)) (q (w 0x2dc09e4b7d95a6 0x7bc56387790e52 0x1c4403d8b8b03e2 0xdd430c887f16fa) (w 0x2b740178509038a 0x171c19a40b7923e 0x12fc369871b100e 0x72c0f887290982))))) (q (q (q (q (w 0x4f60118801123e 0x201c0948995069d 0x4f441e8b3900f6 0x4f648f80231002) (w 0x2dc1bac10f0f0d 0x10ca284c13d0d2e 0x2dfc28486d303e6 0xbc06780e10dca)) (q (w 0x2b720f9c1490852 0x43c48f81f3100e 0x7ce09e8697016e 0x43c0f9865d02d5) (w 0x2de09e8697016e 0x47c3278ca30b59 0x1a5c0e681c5021e 0x2dc3c387dd0396))) (q (q (w 0x1cc4072825c827b 0x18644b981d3090a 0xbc0e58697027a 0x247c3ee81c50aee) (w 0x25cc3b540e5816e 0x20e419a8806827b 0xdc427241d38046 0x1a5c1ba876a83e7)) (q (w 0x12f4651872903a6 0x71407287231672 0x39605b891f0fba 0x33f20e9c4691741) (w 0xbc21784310c86 0x3946b781490852 0x20f405b81d30e62 0x131c38d84c10e52)))) (q (q (q (w 0xcd648f80e50da6 0x169c1b8c49901cd 0x249414d892b0382 0x77c44c85ad0532) (w 0x20f405b8711066a 0x131c38d84c10e52 0xcd648f80e50da6 0x2dc0ef81c50279)) (q (w 0x130439483350c32 0x1e7c48f80e50da6 0x1b4c263871b016e 0x2e1a09ec0e5123e) (w 0x4f605b813d07ca 0x47c39889ed0c31 0xf8c4f781d319fa 0x43c24281c503be))) (q (q (w 0x15dc01786bb027a 0x1304394883d016e 0x39436984c70e36 0x4dc0b4413d923e) (w 0x21d40e5806900ea 0x20f409e86970046 0x2dc48f86bb01ca 0x1a5c045876a816f)) (q (w 0xfc43f2408b838a 0x11ec37a85230e5e 0x8841028a4b0e62 0x18e40a4802f0116) (w 0x1c8c25e8729016e 0x20f459c8ca30b5a 0x50c49b408b923e 0x19ec37282c5028e))))))) (q (q (q (q (q (q (w 0x1340d485230676 0x18e4045889900e6 0x247c59c883d016e 0x6a44fd887a8117) (w 0x2ce4261808b03be 0x22e48f8723107a 0x57c02c88750ffd 0x21ec33d80cd0caa)) (q (w 0x18e401780810a4a 0x39622c808b016e 0x71437a811d0c9d 0x2dc31c81e1026f) (w 0x39438d84c70da6 0x2bb4443413d923e 0x1ff443a8bcb004a 0xcb463684e4804b))) (q (q (w 0x4dc253414394ae 0x9434b813d0286 0x1b4c45880b70c72 0x1c6c25f8729098e) (w 0x22e045891f01ca 0x22c28d858d0e5d 0x71432786968117 0x1b4c02781e110ea)) (q (w 0xbc38d8b39098e 0x39648f808b021e 0xbc29283e70cf5 0x43c09bc0b70c72) (w 0x7c4045c0e50116 0x12fc09b871a81cb 0x39648f80e50e52 0x14f4137821d0179)))) (q (q (q (w 0x394087808b0396 0x39405b86390ffe 0x22e045891f15a6 0x83205bc45910f5) (w 0x149464e40bd901e 0xc0446f8639023a 0x224c26086d30262 0x2dc37a8697005e)) (q (w 0x1c0c15e86bb0ace 0x145c38882b70116 0x12ec23781e481cb 0x1cc40178b550392) (w 0x29209bc08b0e06 0x4f608e863900f6 0x4dc02384a50392 0x145c34b8729005e))) (q (q (w 0x1c0c21f88490e62 0xc7401d41378116 0xc7c53e811506d6 0x9c459f82810c32) (w 0xa5c4c18b3d03d2 0x1c444a2802f0536 0x50e04587030d76 0x186418f82730075)) (q (w 0xee18e8731005e 0x306c1fc804f030d 0xbc35d87110076 0x7bc052808b0e06) (w 0x241c1118225167a 0xbc0e48b81167e 0x1a5c68281430e62 0x145c05b8395091e))))) (q (q (q (q (w 0x1c0c39480e5026e 0x4f45aa403b8116 0x145c39486970076 0x1e1c31c403b8dea) (w 0x3272052c10f023a 0x1edc1ca802f0e7e 0x149405b87110d76 0xbc027808b0e06)) (q (w 0xec34b87cd014a 0x1a5c0408555015e 0x1ca428b872f0b16 0x9e4579403b8dea) (w 0x11b41df804f8b5a 0x13a052c1cb1796 0x72c3e680a50606 0x9e401d404f8076))) (q (q (w 0x12c2af88c6814b 0x29429e82691482 0x13c01d85250396 0x16b42028826809f) (w 0x2bcc02188c70cba 0x72c29e82691482 0x1d4413c808b0e06 0x14940278bcb08de)) (q (w 0xee01d826d0076 0x358435d81f11815 0x13e01d81cb0e32 0xdc2052c9f5169d) (w 0x2e0423f8a67183e 0xe541408b3f0536 0x7c40458703016e 0x26ec59f40af8076)))) (q (q (q (w 0xec0f8804f0512 0xec0f88907015e 0x145c052404f8532 0xec0f8804e814b) (w 0x13e21a87a68077 0x19740e8802310e1 0xec0f181df1132 0x8c0d38b3e8047)) (q (w 0x10940f14023920e 0x8c05b8b8b0f3e 0x20414180bc8047 0xa5c1278052815f) (w 0x2cfc65a8081015e 0x7c439484bd03d2 0x8e01d87230046 0x235c398828313f1))) (q (q (w 0x7c40f48729167e 0x1aec38881e709fe 0xcf4391808b0e06 0x1cbc58b87288077) (w 0x9e459f865906ca 0xa64011871b0102 0x2f4029c29b120e 0xee01d8cb50102)) (q (w 0x1aec38887b90179 0x32d404587030102 0x22c381803b087a 0x1bd44a188968077) (w 0x1ca2057c0230e36 0x2a1c397858b1596 0x203c35d8711087e 0x2ba05bc08b0e06)))))) (q (q (q (q (q (w 0xd4439486d30b16 0x20b405b833d06c2 0x22c38187230076 0x3bc2b28a788077) (w 0x18e41d589211572 0x22545a885f91052 0x1c44407858b0e5e 0xadc01188b1005e)) (q (w 0xd4436983610e52 0x22c38183630baa 0x14a2017c03b1136 0x1c443cc88ef07a2) (w 0x8c04587030d76 0x2be01782b7045a 0x15344948b170e5d 0xadc01780af0e52))) (q (q (w 0x1c0c04086bb0e22 0xbe011871b0116 0x8c38d8081162d 0x2bc45a38ba08103) (w 0x8c458808b0e06 0x204394848903e2 0x2cfa01dc54d0076 0x1ee402981e913ae)) (q (w 0x22c38186bb0e22 0x1cbc0178883101e 0x2cba017c54d0076 0x12bc24d833311de) (w 0x307c271807918da 0x1aec38881f103e6 0x1b4c1aa8b39045a 0x1ca40458703098e)))) (q (q (q (w 0x8c38d802f097e 0xbe26c8c6c8047 0x5aa011c0230fc1 0x4e4274403b8182) (w 0x35ec4d240538276 0x179c1d140818ace 0xc2a045c5e90be2 0x17dc2c585f50986)) (q (w 0x179c2f885e9139a 0x304c2f983c50bf6 0x17f42a28af8815f 0x17d42618089015e) (w 0x148c1e285fb0be6 0x2de28f8022815f 0x17a4098808b015d 0x22e1de85f10bce))) (q (q (w 0x179c2f880810045 0xf0c1d7851f0bf6 0x2061e285f3077a 0x243418884af12c9) (w 0x23941e280810bee 0x148c1de85f10bce 0x2fc47885e28103 0x22c262820d015f)) (q (w 0x17ec2fb858b0117 0x17d428f8cb5078a 0x148c6d040bd8102 0xef405e890d078a) (w 0x22a05ec5f10bce 0x161404085f50a8a 0xf142fd80bd0bfa 0x22e0f88b728103))))) (q (q (q (q (w 0x17cc2fa84c3042d 0x2bc2fe85fb0b0a 0x147c467820c817b 0x2bc2fd85fd0b0a) (w 0x8c47988e88183 0x1f1428f844b07d6 0x3042bb84c70bd2 0x16142f98081017a)) (q (w 0x1df205ec5fd0bf6 0x20d42f440c18102 0x17ec2fe85850182 0x178c56085f3017e) (w 0x25fc2918519017a 0x20604085e70be2 0x2be0578c130419 0x10b205ec5230be5))) (q (q (w 0x162c05740c1822a 0x17cc25f85190bf6 0x20604085f70a46 0x632057c51d0045) (w 0x177a072c121023e 0x4de4878421124a 0x204a09cc5150045 0x1240b68b8b0a46)) (q (w 0x10842ef805f02d6 0x4f60708be28277 0x4ee2f78d150276 0x269a0a1cb350bd9) (w 0xa640f881e9096a 0x174334414784f2 0x1b6c520405d8b7e 0x9e43f485151716)))) (q (q (q (w 0x9a20a4c27910ce 0x9e43f4814914f2 0x6a612089c48293 0x7262fb80cb0cf1) (w 0xdcc2f683b90ded 0x74e162839b073a 0x7864bf89f31459 0x85e36185850d7d)) (q (w 0x8760cd81991469 0x8860658b351699 0xa6a136ca730dad 0x10fa18fc1f710c2) (w 0xa6c1c6854100ae 0x7dc437432d852e 0xe340de8540866b 0x2b9c14d8297065a))) (q (q (w 0x174a1b5c5110a2e 0x19e21bac5d90b0e 0xe365c5867f0b0e 0x144428a836b0875) (w 0x18f42c3863686d7 0x19e42c5867c8737 0x16142fd43a39716 0x8401b43bf8bfa)) (q (w 0x861d681091b22 0xf4628a8b350045 0xf8e33f85850cf9 0xa6a1f3c0c70101) (w 0x2e2c1f1442595ce 0x10d64838a3487c7 0xcda028c35500a1 0x23fc34f433786aa))))))))) (q (q (q (q (q (q (q (q (w 0x22d2234c2a70552 0xb9e24582b905ce 0x206223fc5870de5 0x264a242ccdb0b1e) (w 0x2a4c5094489822a 0x1266163873e8917 0x284a24dc48b096d 0x2b8c6b144b78506)) (q (w 0x6646b144ff95ce 0x145c19645098336 0x1d54099816a8a8b 0x1a542c3869a8b0b) (w 0x11fe23f86f88b0f 0x1ae22c6c58b0bed 0x1afc10b858b10fa 0x287c011458b891e))) (q (q (w 0x3460fc80d08b1f 0x135e26b84d91725 0xa6a2c6c58d0bf5 0x1eec1d145ad9b76) (w 0x177e0fb8ad68bab 0x12122fcc01d0c7d 0x7e45a14619849e 0x186612986188c73)) (q (w 0x284a321cc6f102d 0xa640f881e9096a 0x7c40f4849a8c9f 0x7a4245449b8532) (w 0x1632245c29903e2 0x101454e8d010baa 0x122c3278b6d0ad6 0x7c40f48a130c86)))) (q (q (q (w 0x108c4df458d8532 0x20c45e80230a3a 0x2634182816100c2 0x161402c81d700f6) (w 0x4542c689a30756 0xfac2008405153a 0x126c245856b1326 0x34040f784291716)) (q (w 0x2db432181e91426 0x58614c81f10c9e 0x3e2182c3e715b1 0x290c66c43e78186) (w 0xf9e0b08c0707ce 0x30c60380f90909 0x2c5459a40f982c2 0xf1411080828847))) (q (q (w 0xec2110c3df075e 0xfac5a68115117a 0x191411083e70876 0x93c0118b13134e) (w 0x3e45e482970a02 0x5840618c071716 0x129c0238a8681f3 0x2fc40ce8ac71762)) (q (w 0x301c1278d3d0c32 0x3e43f481610186 0x22f404140f9852e 0x2d3428c8023022a) (w 0x196428a8cd90c8a 0x9e414182851716 0x31ea0b0c0f907d6 0x2a74110cb810912))))) (q (q (q (q (w 0xa14138856f096e 0xec60b080f90536 0x27c41b2828f1075 0xa3e07c856504f2) (w 0x9e414783b116d9 0xa6c07c85650e96 0xd9440b428f82c2 0xa6c0b0828f133a)) (q (w 0x58607c82790506 0x205a147c4f50045 0x1f245a482791492 0xec607c828302c2) (w 0x345c105844508f9 0x1f245a48427095a 0x162c07c828302c2 0x88414d43b18762))) (q (q (w 0x15bc1d88a9d16da 0x2d2413c828504e2 0x3e414181610f92 0x5843e485788443) (w 0x58611080f90506 0x14545a680c10045 0x12dc66c83df0c8a 0x2e2c0b081f103d2)) (q (w 0x9e4141828504e2 0x25b45a640c181f2 0x146428b8083175a 0x8c0608b851716) (w 0x7c40f484b70a2a 0x8c0fe80f90506 0x7c40f484b70a2a 0x3394617416181f2)))) (q (q (q (w 0x146428b8083169a 0xa0c0608b851716 0x7f428a802301f2 0x1962110c5150046) (w 0xa6a110c22102c2 0x195404143b182c2 0xa0c42b84b687cf 0x25341d8447d81f2)) (q (w 0x11f406080f904f2 0xb8a060c1610442 0xe8a0b0cb8b0186 0xf7c0f481610cb2) (w 0x3e41418b8b0182 0xa0c48486448183 0x58607c82790182 0x7a40b08a4916d9))) (q (q (w 0xa0c13c80c10c8a 0x135c10540c181f2 0x7c440a8217183e 0x144207cc0c10a22) (w 0x53a0b0c0c10ef6 0x634072804f0172 0x2e445c0807518e2 0x78c286821d042e)) (q (w 0x2264045873700aa 0x70427283670366 0x205428881f102c2 0xc146bf408b8182) (w 0xd9c4e4808b02b2 0x9b40b081c109ca 0x205456b83bf01f2 0x30428881f107c6)))))) (q (q (q (q (q (w 0x7c421a408b8aea 0x22e04580c10a22 0x8a404640b98792 0xe6c6b183d51792) (w 0x7c40f481ef142a 0x22c06082550172 0x14542a2843a811b 0xebc1e840b98116)) (q (w 0x28541e280830196 0x3041c68b8b0116 0x7a457380b908fe 0x2e606081f1142a) (w 0x207207cc49902d5 0x23406081f10172 0x2e2c32c82f8811b 0x23604680b98116))) (q (q (w 0x15f20a7c5170115 0x22c0acc1f113e2 0x9d4547858682c3 0x358c573838d052e) (w 0xf1461380b903d2 0x3040b08a1507aa 0x82e5c5808d0116 0x7a40b080c109fd)) (q (w 0x145404542178172 0xfd446d8586843b 0x2e3c0b98d6304ea 0x2340f78375042e) (w 0x30410e80230416 0xa5c0b080b903d2 0x82e060816115ce 0x161c0668b9f1039)))) (q (q (q (w 0x8ac4a380831792 0x22c5c585410a32 0x358c573838d011a 0x85c5c780b903d2) (w 0x23610580c102c2 0x23402b832d0881 0x2b9c0a7821d0416 0x58450a80b903d2)) (q (w 0x285202bc08b0182 0x2360b080c106d6 0x161c17e80f90735 0x20c1408275171e) (w 0x28541ea881d1716 0x2e6060808b011a 0x3e606081610849 0x2ec40eb80b9052d))) (q (q (w 0x1424573805703d2 0x22c0468a15078a 0x15e06080f903e2 0xb04209408b841a) (w 0x1ae0358ad5057e 0xb5c03c81cb1085 0x1c9465a8bf2811b 0x15c28f831d0112)) (q (w 0x136c3a4872a8173 0x147c05c88e90a9a 0x1afc04689ef0896 0x1418e80890e3a) (w 0x15c16b80790672 0x4d430588b6811b 0x23604680050006 0x18ec18e80890109))))) (q (q (q (q (w 0x2145c58922810b 0x4a40878459000a 0x1c1462e85d6810b 0x5c40ba81730bf6) (w 0x2e630d86bf0e26 0x494094863b010a 0x14945b886e6810b 0x2e4042871d0a46)) (q (w 0x43c09481250c76 0x1b9c05c8b70810b 0x148c31d81271166 0x43c2e38d850b6a) (w 0x43c5c58b708183 0x25245e5872481f3 0x14e429080231162 0x1c7418e80890096))) (q (q (w 0x3e4373414f80ae 0x3040a785b5011a 0x21413381de811b 0x329c03c85b50e26) (w 0x130c4f340c19192 0xf0461b86f70e4a 0x31c37385fb0212 0x22435f8713019a)) (q (w 0x8dc02b80a3063a 0x1afc13781fb15fe 0x18ec5c0831d0112 0x6d40cf802300f6) (w 0x29a40d388b10e3a 0x232403c85b5010a 0x3040d1867d194e 0x30656281d88147)))) (q (q (q (w 0x302042c0a3010a 0x2e404640c18146 0x21405181d904f6 0x236042808c81f3) (w 0x17ec0bb81ef0bad 0x16d4014801f0206 0x87c04680b9144e 0x27bc05181d90436)) (q (w 0x30407c82690652 0x792046c0850d7e 0x18ec2308d851412 0x21604280c1011a) (w 0x8a046c0570eed 0x13044bc40a394d2 0x15c4bc40b980ae 0x16e02d869a8183))) (q (q (w 0x2da207cc0bf16b2 0x7bc1e4414f9856 0x68e2608d9c82c3 0x19a434287bb0c11) (w 0x13520dac6290bd2 0x306a0ecc0570982 0x8941118155062a 0x24e02b80928417)) (q (w 0x20ca106c5210105 0x15c580421780ae 0x87602b830a8437 0x8a10fcb230c75) (w 0x81c01142218a42 0x8ae27c8022840f 0x1132133c7670045 0x13dc011426d89ce))))))) (q (q (q (q (q (q (w 0x856273821485c7 0x10ca17cc4e706f5 0x15c21742fd80ae 0xc5602b85308617) (w 0xdf2196c0570a65 0x15c269436b89ce 0xdee02b855886eb 0x10aa1bec0570861)) (q (w 0x139c294438d80ae 0x84e27382128737 0x257a1d1c4e71161 0x26bc01143b180ae) (w 0xf0602b89c6877f 0x279a1e4c0571309 0x139c2b343d180ae 0xf8e2738a3087ab))) (q (q (w 0x286a1fac05717bd 0x2e5c011442589ce 0x10be57080228857 0x2e32218c057164d) (w 0x139c5fd443389ce 0x11062738bea886b 0x2d9a226cc350045 0x15c496447d80ae)) (q (w 0x111e223802288ff 0xa2a242ccab0045 0x139c682428b80ae 0x122e02b84908913) (w 0x2fe2248c4e717f9 0x15c2c1449989ce 0x12de27387be8937 0x2112269c4e713e9)))) (q (q (q (w 0x139c52044d589ce 0x13d6324802289af 0x2afa27bc4e70db1 0x15c41a44f980ae) (w 0x83e273820e89ff 0x1d0a280c0570fa5 0x15c5e8450980ae 0x1456273854c8a23)) (q (w 0x23a28ec4e71441 0x32d2047c05709ce 0x139c085451f89ce 0x148602b852e8217) (w 0x8a222c4450045 0x280c0114287850e 0x15c27388a08a53 0xc8627383208a5f))) (q (q (w 0x1282298c0570cd5 0x140c01144a189ce 0x14ce02b8bda8a07 0x8a2a0ca050045) (w 0x15c3a4454594ba 0x121e02b84868a9b 0x1a322accab30045 0x139c499405780ae)) (q (w 0x29627380a48acf 0x8a273ca8b0045 0x7741614023841a 0x1cd454483010892) (w 0xb4c38341dd8ebe 0x14d441f420d8dd6 0x27bc0c7819103e2 0x27f40e581290256))))) (q (q (q (q (w 0x239c1d185588603 0x27f42288bf1079a 0x14d60e58301158a 0x7c41e687dd1789) (w 0x14d4474883f08aa 0x72c1808a1d158a 0x7c418c43cd8e9e 0x257229ac3cd0633)) (q (w 0x14d450e82790ac6 0x2da29ac1f113e2 0x9e43f487f5041e 0x22a107c535143a) (w 0x23dc04545638e6a 0xe43d28aa50adf 0x1d3c0b5806f00f6 0x83c29a83cd1716))) (q (q (w 0x236262808c841f 0x16f45c586db09ad 0x31bc25a453584f2 0x2343d4853504f2) (w 0xf343008b5d0ff6 0x1d3c0958d7d0c96 0x83e05b820f0252 0x1c5a1e6c4c50115)) (q (w 0x73449145358a46 0xdf20e6c00300de 0x13143494575867a 0x203437545798d0a) (w 0x160e08e825e8afb 0x1a222c2c2410ed1 0x1bc202dc0bf00b6 0x4d40a945879962)))) (q (q (q (w 0x12f433c413595d6 0x1f7c5b141538cee 0x16362108d4e8b17 0x1a54345886d0d09) (w 0x18540ba86348b7b 0x17ee104808a8bab 0x8241e8460b8aba 0xd7a30cc55d0cda)) (q (w 0x100452d416382c6 0x190e1f9830a8c53 0x1e321a0c34105f9 0x157404543fb87f6) (w 0x349457482988c93 0x7ac03481e28c9f 0x7fc14b465d834e 0x5fc337466b850a))) (q (q (w 0x19cc50587b90c06 0xa1461e467b8cce 0x5fc2df86030d1b 0x344c04546978306) (w 0x16fc47d8209028e 0x19bc202860302fa 0x15742f0867b0d2e 0xa5c1418bd28cf7)) (q (w 0x19d234bc1ff0536 0x34041ef46bb815e 0x16fc0c0866f006a 0x1b4e33d86670d2e) (w 0x1b4c301866b0cf5 0x19ae33586028cf7 0x2bc33a84790761 0xcf430c83bf0952)))))) (q (q (q (q (q (w 0x29ec50386790cfa 0x19bc5888c6b087a 0x199c339860302fe 0xec634b85e10cf6) (w 0x258c14c846b17a5 0xec61d8867b050a 0xefe14288e30ad5 0x14fc11380ff0e11)) (q (w 0xa1421d856b10a2 0x89e0ff85e081ff 0x89c0c180ff0cdd 0x258c1d885bf0cf6) (w 0x19bc0c1822681ff 0x19cc4b180ff077e 0xec42df867b0cce 0x340448983de81ff))) (q (q (w 0x3fc301817d0bc2 0x22a07fc3b10b7e 0x245410482279a1a 0x19fa1d8c0ff0aba) (w 0x7fc4c143bf8182 0x17840c085bf08d7 0x180c1d8866f02fe 0x14fe04986788763)) (q (w 0x15742b5c0c10cd9 0x82407f867b8cfe 0x5fc337843b0d2f 0x1b4e301846b0bc2) (w 0x6042f08bd70cdd 0x19cc36985bf02fa 0xec61d886030cce 0x103e1d880ff081d)))) (q (q (q (w 0x245a29fc3670a7d 0x245430c80b70272 0x26c2235c46b081e 0x19b420985470a7e) (w 0xec407f867f0aba 0x1ac334846b081e 0x2092035c40f01fe 0xfe429d803703fe)) (q (w 0x1e3c06a86670ce6 0x16fc0be85e102da 0xec407f840f00d6 0x163c33b446b8c06) (w 0x19a427f808d0cea 0x10fc0b183170c32 0x2a7c336846b1aca 0x199c339816d02d6))) (q (q (w 0x178407f867f0aba 0x103c03585bf02fa 0x15aa18bc6030762 0x19fc2ae843f0412) (w 0x1e42235c40f01fe 0x2ea466980cf01aa 0xc5c29d808701fe 0x19cc333846b07f2)) (q (w 0x1ac2df817d0bc2 0x1ae30183b1081e 0x19a433c80b90cd9 0x19fc2ae835706ce) (w 0x10fc0b985bf01fe 0x1ac3108603081e 0x19fc33685470bf6 0x217a035c55d01fe))))) (q (q (q (q (w 0x2ba2043c2bd071e 0x7fc03582971226 0x19b405c8668862f 0x151c30540b986a2) (w 0x10fc05c8ac28763 0x157433386730876 0x1a5c03580ff0cfe 0x19cc3d3843a8173)) (q (w 0x19e2207c06b0cce 0x2e634b840f0172 0x157458b865d0ce9 0x9dc2708ae90cfa) (w 0x16fc5e9864f1216 0x19bc0bc86210306 0x1ac18b85e10172 0x1384324440f81fe))) (q (q (w 0x193c48580ff04ee 0x1ac0c185bf17a6 0xc5c2f080b90cde 0x11ac26386ba88d7) (w 0x103c33c84730cd2 0x242c574829b0382 0x60c2df8bd30c9e 0x178405c866f00d6)) (q (w 0x2af4274440f862e 0x242c33e8271081e 0x60c2df8bd30c9e 0x3fc33f80b90cde) (w 0x2e618b85e100d6 0xa040bb8c3d0b7d 0xc5c2f0824b0c42 0x89a035c06b0172)))) (q (q (q (w 0xfe4104855d13d6 0x237463482eb1882 0x19cc3338c6713aa 0x8243cd867e8173) (w 0x140a113c6630cf2 0xdb405c8227050a 0x199c633861906ce 0xec433f40b98ce6)) (q (w 0x2e421e866d080a 0x2e6339866718ce 0x22c2a381470cfd 0xc74044847f0cc6) (w 0x87618e821c844f 0x10ea113c2270cd9 0xd4447742eb97aa 0xbae1758ac30806))) (q (q (w 0x82433386731635 0xc5c104843a862f 0x92c3104227844e 0xec625f852e862f) (w 0x100e33a855d0cf2 0x14543be84ff0cd1 0x18642ae86750806 0x103e2ae852e8807)) (q (w 0x255a201c5230805 0x19cc0318403162a 0x16fc2ae806b0cce 0x19a426086790172) (w 0x100e1258621081e 0x186433386731639 0x2a4458e44038806 0x2e402e440f9352)))))))) (q (q (q (q (q (q (q (w 0x92c310806b0ec6 0x11ae33682270cc6 0x242c2b684b11289 0x1014142843b1abe) (w 0x2134189856c88e7 0x8244a283bf04fe 0x199c336855d0876 0x18a1dfc46b0ce6)) (q (w 0x19a2235c6730cce 0x11ac33c82270126 0xefc202867f0a8e 0x32821dfc66d0aba) (w 0x1ac113805d016e 0x2e4125855d0c42 0x14a202ec3bf0806 0x360410b40b984ee))) (q (q (w 0x41c4a98cd28497 0x7c432843bf871e 0x2fc0a3869088d7 0x93412880108963) (w 0x32270c01310be 0x52281c24d04a2 0x2da2294c7ab02f6 0x15764ef853f9226)) (q (w 0x15722b5cb830c75 0x15761428c3d1862 0x15b630682cb0c09 0xebc2b681710285) (w 0x3fc18285b911f6 0x51c02282491716 0x5c42f3414382ae 0xfac0a180ab0f72)))) (q (q (q (w 0x18420a1c1570492 0x23ba2b6c5f102e2 0x2040b8860706da 0xff4200856d0286) (w 0x50e0ab85b90492 0x50c202828513bd 0x2dbc297414382ae 0x1f346be456d9716)) (q (w 0xb3c48e8a5f0b1f 0x13042f985f50bd2 0x17dc2b684bf097a 0xb0c142829903e2) (w 0xb3e2ee85f10bce 0x230c2b6cd190d15 0xa1461e82970482 0x2e2c07f80cb028e))) (q (q (w 0x101c20482cf008a 0x2152167c143080a 0x7c423081d71572 0x1eaa203cb8b1216) (w 0x1026587816d0f0a 0xa142258519080d 0xa6420281430812 0x1a344b18925050a)) (q (w 0x2aa401d4407859e 0x101c0908b31007a 0xa14167892512c6 0xee20281430aba) (w 0x134201ec0e10b65 0x23945f180691632 0x1ee453d836d05e6 0xff45c5803b01c3))))) (q (q (q (q (w 0x9c42b442cf8802 0x191408a81fd04b6 0x115c22a8611134e 0x3fc01d819b0332) (w 0x4ca12dc5151716 0x4c0078c55041e 0x51c54282ec85e7 0x181c17983eb008a)) (q (w 0xec12d82cf0562 0x1bb435380e084b7 0xff45c5803b04b6 0x5f42f640e18802) (w 0x170212dc5c90c1a 0x5f40228147150a 0xbce05f8b16859f 0x173c2eb84f70b82))) (q (q (w 0x78429185190ba6 0x5f42e685c3059e 0x96c28a8b8b07d6 0xbcc30242cf8076) (w 0x185c309861b09ee 0x2e2c0f085230a32 0xec30386110a2a 0x145c30d41e1859e)) (q (w 0x22c17288c30486 0x51c0658605017e 0x3fc16781e1008a 0xec07085151716) (w 0xdcc4ba85e283c3 0x2042ed8045028e 0xfac070825b03c2 0x51c41b40e18076)))) (q (q (q (w 0x17fc1b188ef008a 0x189c318862d0b72 0xfac20080e10642 0x18ba070c03b0286) (w 0xa0c61e41e19a2a 0x2440df829a859f 0xfc1678d1f03ea 0x4f42d8805f02d6)) (q (w 0x273a048c17f0842 0x183404880451a8a 0x7845c580ff02fe 0x2460a1803b01c2) (w 0x51c3458a850dd5 0x4f630783eb008a 0x7d601d80e10122 0x25bc167c03d17c5))) (q (q (w 0x3840f0809103ea 0x17b2048c1430076 0x1140a385e3150a 0xfac04885db0276) (w 0x183a048c03b01c2 0x30642e585ef02fa 0xee01d80e10122 0x246128824d1031)) (q (w 0xa0c40c81411769 0x5a404882970536 0x24601d813d01b2 0x38668e818119b1) (w 0xfe40b1842d07b1 0x40c0678c0f001e 0x4f61d7810f0282 0x303c03882f50719)))))) (q (q (q (q (q (w 0x4f40b4816b019e 0x6ec0fb8825075e 0xa0c0708199111a 0xa5c14d827104f2) (w 0x2e2c07f803b07d6 0x170209ecb030122 0x3820a0c6050302 0x4f412880e1849a)) (q (w 0x24601d8b030122 0x1e1c402891d0265 0x12f42608b85180a 0x2d2c66d808b17e2) (w 0x2e2c680891303e2 0x191209ec03b0a2a 0x9c45a68cd913a2 0x340409e829915ae))) (q (q (w 0xec28a8b8b01fe 0x3fe01d85570fb2 0x191209ec12b0849 0x9345b48b4d0596) (w 0x148c0228147104a 0xfac4da82ef0082 0x3fc01d8325006a 0x1732020c091086e)) (q (w 0x2ac3dc81cf02e6 0xaec0208d648287 0x100407f83250286 0x1122020c03b0122) (w 0x10fc36583670126 0xb2c02283c718c6 0x66c37689a70c8a 0xff41f5803507ae)))) (q (q (q (w 0x2e2c1cf85150802 0x1ae201ac03b1902 0xff41b3835d0126 0xb2c17640918a2a) (w 0x10fc1e38045028e 0xe7c01a86a70122 0xfac64081cf1716 0x2e8a01ac0410076)) (q (w 0xbf2020cc3d1226 0x2eec5644091867a 0x3fe26086948127 0x2f343d4808d0c01) (w 0x50e5ba883f0ff6 0xf220b1c20d12d1 0x130433c41bb89fa 0xc6018810283eb))) (q (q (w 0x1c12106c07518bd 0x12f404542ed992e 0xc863ca8c0485e7 0x8f430082fb0c95) (w 0x147c08781290ff6 0x13740de8b0885f7 0x6f659082d908ea 0x5bc06281d3146d)) (q (w 0x4f403d8b750252 0x328c0d581bc83a7 0x145c13681d31afa 0x20fa0dec525027a) (w 0x834408846f03aa 0x149403d81cb0ea2 0x6f62928083037a 0x2e2c01c81f10add))))) (q (q (q (q (w 0x2e7418041d38a2a 0x74e0b5816d03a6 0x74a0eac2fb02dd 0x3b20e9c147037a) (w 0x78c0d581d51786 0x21d45c58bb90106 0x7540a1816a83ab 0x78c0d5851f04da)) (q (w 0xc640de8bb910ea 0x50e0a381d310ea 0x31bc48d88e71a6d 0x22a0e9c1f113e2) (w 0x239c28f88f70072 0x68c37641d59716 0x336c41f8343170a 0x2d246028bf11a3a))) (q (q (w 0x1a402c81bd03aa 0x34aa0d1c27503a6 0x336c41f81d58686 0x1f8c6028bf11a3a) (w 0x9d40d181e703d2 0x50c0e98069037a 0x135414b41a3828e 0x50c0d189271716)) (q (w 0x68e4fe8c0a8287 0x6f647b80e70641 0x28cc0658abb0ae1 0x74e05f86630bc6) (w 0x244c14b82831695 0x145c0e987db00b6 0x1dc436541d38286 0xaec22884c703ba)))) (q (q (q (w 0x1ab422a84530582 0x8360cd8199185e 0x6640cd88f11695 0x4743c3863085f7) (w 0xbdc347823d021e 0x20c54488e90dda 0x149429186cb0e1a 0x83426084bd015e)) (q (w 0x66422a84510aee 0x342c04543018336 0x66c0cc83218cc2 0x305438743018602) (w 0xb4c37643018602 0x66c330830105a7 0x107438643018332 0x88429380ef0c9a))) (q (q (w 0x66c04482fb063a 0x115415f819908a2 0xc0437687c907d6 0x3bc1e086ec81df) (w 0xbcc38742fb8e1a 0x1c3417d86cb14ea 0x1a3a179c51501de 0x2a2417b878b134e)) (q (w 0x11440cd82f305f7 0xfac15d80ab0332 0xbce18086ed0f92 0xaec055845105f5) (w 0xc0437687c907d6 0x22a055c19b0332 0x2bc10680ab184a 0x1032055c0ef05e6))))))) (q (q (w 0x1f24055845508ae 0x772077c2bf0582 0xb0415d8451182a 0x8360cd81990d5a) (w 0x2dac26683f10dd9 0x1c3c0ee80af0a46 0x1ab416082bb08a2 0x66433080ab0df6)) (w 0x3bc60a87130336 0x55c20d0a2e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14942159955973048975366),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,657604719695413264),(16,4381532852081048213366829793575056),(17,14362230870),(18,596758131813975853199575662768),(22,8634112168222034051231),(23,8892398124748231852202),(24,6789163011584847675527),(25,11812429963),(26,76472860120840854135791649),(28,12550848575),(29,1139532211961094177),(30,8265109706363072757856),(32,1139497577412173854),(34,14362001441),(35,14027415695),(39,72846193360510444545376413),(40,1085491219147538608),(41,4612231017206433161243),(43,68726658129999),(45,16912957503),(46,123707273224246),(48,129207046324394),(49,8892357587951122882713),(50,96768365830279),(51,16175169744),(53,12214255649),(62,927828394523099279),(63,9298217485521185628302),(64,123709487775768),(65,14362787926),(66,1117006519592108152),(67,68916926138287828187160726),(68,639039),(69,8188182590),(70,563017030812000335),(71,128650578870334),(72,114905475383328),(73,128108406931598),(74,1080992565912526906),(75,6936818038314202529935),(76,837756402578743323),(77,126454508707985),(81,842266599142613106),(82,626470506330044372023571398771),(85,1876079),(87,1892466),(91,1761394),(92,1026923529915023474),(94,118207701368856),(95,516155),(96,68726859456574),(97,16980582641),(100,8006404891980710797337),(104,132506252230801),(107,132506654998697),(109,2031799),(111,508960090112647185),(112,55919017965831029913296929),(113,8892019777293851410572),(114,7158106903557298151558),(115,8892371099301103386793),(117,963870386419859607),(119,2072805),(124,138550948839487),(127,1080966172600033338),(128,711654512695975969),(130,959382729375531144),(133,626468692683033505400716730483),(151,102265185861787),(152,8412728724089973891266),(154,66497856892332722046992522),(155,7932816110357723619352),(156,2039922),(157,67707778701016043375304728),(158,842273196547858547),(160,6862891436133170233377),(161,1040449174217416819),(162,9298167937122211668057),(163,2072763),(164,16980582587),(165,644075225155715142),(167,54407860700319942699655201),(169,1080992565644091446),(172,2040049),(173,279240771163602966),(174,279240771163602958),(175,279240771163570190),(176,16711360657),(177,9298240005718077456480),(178,1121498574213267519),(179,102815746990234),(195,8412728729037709107342),(196,11289920815357093109778),(197,132506453442728),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(201,873791246241448070),(202,873797843311214726),(206,13087703208),(208,1324114368224616454),(209,129205234262192),(212,833213763510747167),(214,1035927981128999046),(216,129205167005838),(218,62266542718690826520821838),(219,8892344074953620176926),(221,4612231017210057252889),(222,70730683861149037888962671),(225,3800425643784360353817),(227,14905523218638552064018),(228,8855256894083166822423),(230,1058472368484376715),(231,1013431425616298014),(232,128655344099466),(233,8523359632440299511871),(234,579410346246109647813191532561),(236,508963937866866736),(240,8264852999535111446558),(249,8892267506062165672078),(250,1080963973576777782),(255,12416393270),(256,1053968769125048378),(257,114363102060679),(259,102816485367922),(260,119309226336310),(261,8117508746471296704656),(263,14429937823),(264,102266796662930),(265,837769598330101875),(266,819754100241612915),(267,8188182587),(269,7718420539),(270,13892534382),(271,9150296712870456139806),(272,1499250),(275,1013423727826935862),(277,1099002567986659442),(279,8634044558696581373977),(281,252231819058208790),(284,128658296397914),(285,9150418326558371807384),(286,4501523517975896342554),(287,8855148809893817745441),(290,68727060914238),(291,1139540460647653546),(292,8264852999535111446559),(293,6862846396840845099067),(301,702645114417922081),(302,549472143847800858),(303,549471593488007194),(304,74959230550247482564509726),(307,7158178972145177116786),(310,15705333875),(318,1139535512979595432),(323,1139531664151781490),(325,623996740801408964639542927392),(326,15503540393),(327,16443531378),(343,14794739153262386675778),(355,102265051635847),(357,4243165518152532975647),(359,8265109706362670104672),(360,1013423729102020743),(361,15368953919),(362,1139543212648120507),(365,963883583378350214),(366,1035941177416278150),(367,8486466158589753508040),(369,15235178610),(370,1139537164663234671),(371,5030634339535307484578847582077096),(373,8412728725739107008669),(374,1135043460572577885),(376,9150634525732053311656),(378,1080987069696835665),(380,116562393710707),(382,53332220182560),(383,47153494062834282639138847),(386,1013393482733314071),(387,128656552321162),(389,53332488683552),(391,1135030262003638302),(392,1117025214175879373),(394,66528238829624),(395,12214255646),(396,16913408234),(399,138554640253097),(400,9298190436431603548222),(401,495439944778072134),(402,878288799226003489),(403,68010194627865137105731722),(404,7637825843261164798098),(405,131957099716687),(406,66527433523256),(410,16175169705),(411,1085491219147604110),(416,436897547668422673),(418,117269494288329120636485649),(419,8412557563111455031449),(423,1053956125546889354),(425,9298244509316563935374),(431,8412710712440176369806),(434,1139543209359646889),(437,117661905338483),(440,596758736461375623098961060009),(442,508967238280806448),(444,117661972979858),(445,563017031416119388),(446,53332488618016),(448,544988887064920134),(451,72846340947973834647601346),(452,8671005645374336647302),(456,127005405470855),(459,48384350765126),(460,48384350765078),(461,1117019165787865203),(462,47834259308566),(465,15436898419),(469,129203287818379),(472,63229502742590),(473,125356876365977),(479,547234787217611050929297162374),(480,58829979639870),(484,544999332425162777),(486,67077390590014),(488,63229301317694),(490,5132063719016162796958557924769907),(491,9335079445720152088721),(493,1117015867454570648),(494,8634008563437687357575),(495,100067639099446),(497,9335169526510537777267),(498,11812397191),(499,7896026148918587023386),(500,549489187821797402),(506,436899747497443360),(508,1026942225639678146),(509,4612231017210728374301),(513,1013409982253522998),(516,554662123229376869632549404705),(519,9187505493131348426909),(520,508960090112655377),(522,4243188036150737166358),(523,74959156763271189135605788),(524,549501283456376894),(525,8633760840166997958711),(527,76171182131329593450250374),(529,529893348768790960947879149655),(530,842273196212314227),(531,76473708761182573151494313),(533,9003029042994028437618),(534,517946946456313882),(535,846779544618819698),(536,508963937799503889),(537,9297807598024261525520),(538,9298239943588489093232),(544,9298276004824523645043),(546,626470506330017337229587062898),(547,1058472919582457970),(549,1859799),(550,837732206746263575),(551,544999333096251417),(558,544997684231815238),(559,1085496718114963643),(560,113809252540446),(562,8633778867209890963487),(564,132506252238926),(565,1139543212648333500),(568,5111761502976456159726419741827214),(569,626472621691947240300345720989),(573,9298280541963685781680),(574,8389509179),(575,7382720571),(577,40047740033817425005720157930313351337),(578,927828392308236318),(579,623996741686861671435011031070),(580,138550948356211),(581,37783212025555049519997010),(582,1117024664621219982),(584,837768498012708979),(585,1008910232930467870),(586,139102986379445),(588,837756400364838942),(589,4178636935572246337873877267636246),(592,107214866964595),(597,4612235521361185693788),(600,139103656788031),(601,1139543211641512124),(602,139104328573109),(603,9298276019114752237646),(604,138554371817676),(605,1135039063265132714),(612,14352071353534306369614),(615,9335137998015014084814),(617,9335169526510873321587),(619,6936818044912748806259),(624,68916926097732889270714515),(627,1139540460714762354),(628,563016481593065532),(630,8412728728487886078105),(632,4280162600086766542898),(634,74962403881174953736159346),(636,436896997979717657),(639,67077122154558),(640,544988887400505376),(641,125356741959819),(642,1135020362305347662),(643,6862891391048831197206),(644,60479246942267),(646,9298244508215709925542),(647,8892384605152250298575),(648,9297843613625127403552),(649,1085466478122352670),(650,1007731),(654,6899902032168378056819),(655,15704481907),(656,9298212981920081854526),(660,67705232996282978609143839),(662,1974329),(663,7718420542),(664,1135007172259594270),(665,563003285842821152),(666,128657290543215),(667,119311374639250),(668,1035941726299537547),(669,123709555024025),(670,129205234262170),(671,98966650953758),(672,102816485163122),(674,102816485294194),(677,1053969871657287846),(678,67077793439806),(684,71031550081317865295757426),(685,132506923425997),(687,121509860958346),(688,626471715477224913887389417666),(689,1080990368231538750),(691,71032029764226574194040947),(693,101715429752862),(694,8264979098125117898785),(697,129207784169611),(698,114905475416096),(700,1053955574985515066),(701,113810124972171),(702,1117015858930720855),(704,1058472370632253579),(705,4501415413990170116127),(706,16173735993),(707,131957099716698),(708,4612235521360850067548),(709,118209983750207),(710,67707778714529591104512096),(711,8671010159967536824458),(712,14351864145614343323654),(713,8486466158039661658246),(714,3318037),(717,16175153277),(719,80273610948675),(720,3186995),(721,698125016411553834),(722,711649014735487006),(723,132506990739625),(724,1035908187906162790),(725,136901748301977),(726,792696760295677974),(727,1080944184179867760),(728,702641815480746012),(730,1116972981198831736),(732,711654513233231905),(734,72543814246066556087255072),(739,127007485935751),(746,8633787881006215995425),(751,16174620825),(757,995409880751382726),(764,4564077006535383627082362455720073),(768,1053922586415644778),(780,119309226369078),(783,15705358563),(788,9335169515515220246733),(796,132506990534801),(799,557138306461838821665126088838),(800,1080966172666748955),(801,436899197539844125),(802,102266662355002),(803,2040035),(805,927821796849270862),(808,9335137998015148032176),(809,139100771713177),(810,391843406298734618),(812,16711549097),(813,414381198463688735),(814,127004935708817),(815,3579024168757156331537),(816,138550546071676),(821,1139510771550961692),(824,76171477306278366437310632),(829,138550679814198),(835,309521584070648515997811302488),(866,1117024664621293710),(870,129206509420683),(877,125356943507627),(878,76169041687462014273978397),(879,563017031214751806),(884,596756016009297069663049056450),(900,1139547057247461528),(906,118211392823431),(907,128658297176175),(911,1135033563760001135),(922,131956832059503),(924,72543814313632103021019278),(925,8264979067335235330075),(926,1008893188151312417),(927,7896026206101245640838),(928,1035930175721955355),(930,8855473062466563088465),(931,8855148803293056737310),(934,1026940026280878283),(935,14429708423),(936,129205166981262),(937,1080949679992873053),(939,102814941585438),(940,113810125037703),(941,1008923428546789520),(942,15704998011),(943,131957100691567),(944,16711704662),(945,409860003831472142),(946,125356943499435),(950,67706487482974628923842591),(951,1139543212648169641),(953,1139543212648317130),(954,563003285842886688),(956,16711590045),(957,1974456),(958,132506252411087),(959,1139513522008596634),(960,118208171548814),(961,118208171557017),(963,13892837530),(964,963850593868234838),(966,4612231017210392829981),(967,138553297805468),(969,851267201528725534),(971,16174743721),(974,851272699154243614),(976,16912957563),(977,80273610948698),(980,1134987379708313724),(981,1008886590141939808),(982,837749804301860922),(983,1135009373028253852),(984,9335079445721628926146),(985,1040449725382910154),(986,9335174022963675128002),(987,9335079445721024839833),(988,9335079445721964413122),(990,129207784136843),(992,3357573164031870754841),(993,138553499295945),(994,1085491220020134095),(995,129207784038539),(997,819735405792378934),(998,129208120107143),(999,9150593984536427307062),(1000,544983388365709337),(1002,113810125070475),(1003,113812004135051),(1005,12416393279),(1011,68010231755542662560481310),(1013,1080977170870689822),(1014,1026927379749339278),(1015,10671571083),(1016,87421510426771),(1017,102815008759955),(1018,139100771729562),(1019,4612194978517701885969),(1020,138548934877277),(1025,1139543212648317098),(1026,129207784562827),(1027,113810125045910),(1028,16174776504),(1029,5866749241205663326232),(1032,7637848362908569034886),(1033,1035927981263085710),(1036,123157383282784),(1037,123708951339167),(1039,837769589873172507),(1040,75264524538501884481355806),(1041,131956831969391),(1042,995414277253963912),(1045,1080992564033478686),(1047,1035941174596984862),(1048,1053955573106466846),(1053,9150670557827942449320),(1055,1135039063265132731),(1056,1080990366487085167),(1059,138553498763357),(1060,138554573168849),(1061,1080987070167130256),(1063,1103485275215413400),(1064,1013422628717961364),(1065,1040445877024571527),(1068,1139543212648267957),(1069,132505983885488),(1070,7600743172038122463310),(1072,9298244509315087335593),(1073,126457662529626),(1074,8855279415932480438384),(1076,118761685803158),(1077,129203757637771),(1078,508960090113040416),(1081,1135011022429954204),(1083,252231819058208793),(1084,131949046661206),(1085,7651246166),(1088,13892837526),(1090,995412079573180603),(1092,9298275992726473170974),(1093,752161617823416390),(1094,6789163014883785252999),(1095,55616786497414924738887814),(1096,544965794837291033),(1102,1139537162649354351),(1103,977328953398583327),(1105,74959230550247482228883486),(1106,4464503913093844484121),(1107,562982392370028573),(1108,8486511167094544711713),(1109,1053944578527314058),(1110,563010433071145022),(1111,9298244482926741102748),(1115,113810125013127),(1116,16710811702),(1117,4501523521823851372599),(1118,4243165518152532975642),(1119,9297978755150596808758),(1120,68916704763853643288092819),(1121,517946396499173398),(1122,7600770212331275804806),(1124,11409891470),(1125,752184154858643506),(1126,1121528813400072288),(1128,1053944578527420558),(1129,138549069307934),(1130,70730646882077102776246406),(1131,563012083009585200),(1132,1040449725315760270),(1136,9150670557827942711496),(1138,8412728726839155589314),(1140,129758144512187),(1141,8412710712440109154446),(1142,4612235524110098907218),(1143,8412728725739174199490),(1144,1531967),(1146,72539792432471194164977686),(1147,131957100494959),(1148,129203757498507),(1150,113813011087519),(1151,1085491219147604166),(1152,13893132447),(1153,70728027219216661935603818),(1154,1022419930287661190),(1155,1482928),(1156,2039977),(1158,8892357587952331268290),(1160,1080977166776877137),(1161,1384601),(1162,15101264077),(1163,1117016417008984216),(1164,7969961800084342595720),(1165,1026924631440097448),(1166,13892837523),(1169,1035927981263011974),(1170,118208171581587),(1175,131953878589552),(1176,3210012709596625584153),(1178,123709823754385),(1179,436897548205604886),(1180,4501523518525920698394),(1181,15101239507),(1182,1139544861244358813),(1183,265729972281491478),(1184,2914864803867382726673),(1186,8412728726838417309849),(1187,134702725243050),(1189,265729972281516054),(1190,128655344214185),(1191,1080990366889271354),(1192,114363102093451),(1194,436896997308817433),(1196,623996742093032377856596476104),(1197,125356406628520),(1200,87420973473808),(1201,16980050077),(1203,129207784546474),(1205,12349415561),(1208,124807120625834),(1211,124807925784691),(1213,13960241230),(1214,562999985160208413),(1215,9335137994166656237762),(1216,8855364983771751915550),(1217,1507473),(1219,1085494517078294697),(1220,13893132430),(1221,16174940329),(1223,109412078436487),(1224,1139544862318485692),(1227,130307229155533),(1228,4501415414540529909791),(1229,75264044999739703767351453),(1231,8671005660219488985293),(1232,4766935778193287541307972288839874),(1235,139100771745960),(1237,6862891389399563755542),(1238,12549873719),(1240,15101239504),(1241,102816283861146),(1242,132506252288153),(1243,10671538315),(1244,4501442453732627988506),(1246,436896998114123801),(1248,3357699264821437128733),(1249,1035927981665894568),(1253,1053956675907190982),(1255,4243161012903638130713),(1257,66498742214450520209424524),(1258,8412728725738234290321),(1260,3357699268669660700697),(1261,391843406298734606),(1262,837753101829955608),(1263,1008909681228447777),(1264,15772180650),(1265,8486466158589753491595),(1266,136905372598441),(1268,128653464657950),(1271,873795096142897298),(1273,76472970819354333613318338),(1275,113813011087375),(1278,15772180667),(1279,873801143523885190),(1280,562999986703556637),(1286,113813212414094),(1287,8892393618398818992328),(1288,16174776465),(1291,100615985537171),(1292,1026924630164873355),(1294,139100771664026),(1297,1139543211977072834),(1298,4464621029226963197977),(1300,8892357587952868163778),(1301,138554573152451),(1302,8892357587952868188354),(1303,1139543212648308937),(1305,1753174),(1307,1053956125547028618),(1308,16174743697),(1309,9298240006267967611082),(1310,508960090381475872),(1311,1085496717980852429),(1314,113810125045905),(1315,8486479672687237652682),(1317,1139513522210095258),(1318,579425459516324627911827079302),(1319,64383048328715367900954771),(1320,1026942225639629000),(1321,1058460275534192779),(1322,9298244509318241714379),(1324,76473450479740094625972418),(1328,3357699267022003896351),(1329,16711639221),(1330,623996742093032377856596467912),(1331,132506990731433),(1333,129207784521837),(1334,7379494858986439647366),(1335,8892123369431062618246),(1336,37783396492999086157029405),(1339,100615985512595),(1340,136904500019371),(1341,9335079445721628819601),(1342,138553566240924),(1343,1085492866602901675),(1344,1139547610761625781),(1345,9150638961153368858711),(1350,8412728721890346549405),(1354,103365435662481),(1355,15704932475),(1356,1085474173495746705),(1357,1135009371282956318),(1360,128655075270710),(1361,129758144356491),(1363,8486335539904827965599),(1365,517946946456272922),(1366,126456320450662),(1367,1053965470590263392),(1368,129205167079578),(1370,4612231007314720849945),(1371,11141259406),(1372,1058470171071824010),(1377,8412728729037172129949),(1378,102816485294234),(1379,125356406612110),(1380,125356406538382),(1382,111611101757579),(1383,119311441322126),(1384,16175136976),(1386,123709823770769),(1387,11812544665),(1389,11342651537),(1391,12147990681),(1393,12349513885),(1394,819708464468508697),(1399,127005405561001),(1401,103366643761299),(1402,66498447057536491931697290),(1403,309521584070639497802768932919),(1405,72846488553454369823391887),(1406,544988887064903712),(1409,1008893188419747873),(1410,4612231017210728341529),(1411,873778601589293190),(1412,1117024664621293736),(1413,1135009373095329948),(1414,1117015867252736089),(1417,98967322034200),(1418,963870386419859479),(1419,549505682576826430),(1420,963870386017198219),(1422,8412728726288862822557),(1423,436899197137412125),(1426,72846451628441024945823924),(1428,123157785567328),(1429,6862891391048831197198),(1430,71032804631086303169601739),(1431,1049465171377447046),(1432,87421711663243),(1433,963885233048445062),(1434,517963990832963606),(1435,102815008792726),(1437,1080990369439408224),(1440,125356406612103),(1442,626472622171585122908306514120),(1444,125356406603944),(1445,837769598330011711),(1446,12080971866),(1449,10671595659),(1451,10671562887),(1453,125356741959815),(1455,128655343706179),(1456,87421443252359),(1458,15705071739),(1460,98967322083358),(1461,9150593984536293736537),(1465,1135039612953886896),(1467,1026924080610386073),(1468,5839020054),(1469,8634085150470546735193),(1472,12416532649),(1473,136901614092318),(1474,128654941421674),(1477,183),(1481,1085491219214647472),(1482,68917073748281861346967709),(1484,1008908581582118970),(1486,129205166858375),(1488,1139543212648366256),(1490,14361845782),(1491,1135030263882932320),(1492,1135030815652741276),(1493,6493956555211755569288),(1495,138548666654744),(1496,125356406562984),(1497,127004197142558),(1498,6789199049178161004692),(1499,85770161840156),(1501,15637749902),(1502,1035919732711039073),(1504,9298280541963685331113),(1506,1058470171071963274),(1507,91819892392071),(1516,1294399),(1518,1058470171071963305),(1520,8412724202895408595037),(1521,10671538321),(1522,8486511173142261317665),(1523,4612194984014454849553),(1524,76472970819351034407256258),(1526,86871888846983),(1527,76473450479740095229968564),(1528,15235186856),(1530,125356406538407),(1535,138551552852091),(1536,9150404784419448447030),(1537,1085492866602918065),(1538,113261778632782),(1540,7490224873471770607772),(1541,1058452577677959344),(1542,1117019165250486383),(1543,47153494062834282639663137),(1545,1761403),(1547,4464630029828476837910),(1548,702645114417979425),(1549,8117486230120816607376),(1550,1053944579198402698),(1551,1085495068646301872),(1553,8634008573884658434183),(1556,1008885483583037465),(1557,6198795138680744058911),(1558,8264956583426120613921),(1559,126455918166118),(1560,1008905832937685025),(1561,851243555451494426),(1564,87421443186823),(1565,1135009370343432208),(1566,1540241),(1567,2039931),(1569,4243192539750297198647),(1571,12483256440),(1572,1026922981702828155),(1573,1008899235867918369),(1574,106665178554525),(1576,914281307998478367),(1577,87421711753363),(1578,10671571089),(1579,136352059785368),(1580,129204428611723),(1582,8412728721340187746449),(1585,123709555335313),(1586,4612203982416274448413),(1587,8412728726287990104209),(1588,8412728714190879137937),(1590,1049465169229775018),(1591,1974460),(1592,138550948790428),(1594,1035930177131929702),(1596,66498447197165125025112208),(1597,770182610516664346),(1599,75264524628598619060584605),(1601,1080966173405634672),(1602,68917073743777711762563266),(1604,9187564041576979857602),(1605,1013427026764472460),(1606,8412728728487013326993),(1609,16913350779),(1612,680106771759169623),(1615,113811265994887),(1617,127007485984903),(1618,8006404891980710993951),(1619,113810863366283),(1620,1035951073422860384),(1622,8412526037914063437979),(1627,128656685883470),(1630,1080949679992332315),(1634,963870381855465495),(1635,4612231007314721300512),(1637,529893348326006063225467297806),(1639,977344347165614102),(1643,138554572234864),(1644,98967322066972),(1645,131953476305008),(1646,544999333096521784),(1647,102265185591326),(1648,1135035756072149085),(1649,3579078225698190778397),(1652,6862891410292029530143),(1654,36573806509518714615291935),(1655,1053910490579599466),(1656,139103456174248),(1657,9150666047630171045977),(1659,136355146326136),(1660,128658296496230),(1661,1135044011470176425),(1664,16980025497),(1665,1116994970424639603),(1667,9150593984536695742522),(1668,579403090403642558215566393375),(1672,102264782938136),(1673,102266796204086),(1674,711654513232846881),(1675,1139543212648358057),(1678,98967321968656),(1681,98967925956720),(1682,16711491729),(1683,711652313672720417),(1688,103915124400218),(1689,113262180917326),(1691,1135039612953878697),(1692,1507497),(1694,136904499994800),(1695,8670987631525918654620),(1696,86871888060443),(1700,563016481660272696),(1702,102264246067216),(1704,9150548933144977547322),(1705,4612231017210325721117),(1707,711652313672663073),(1709,9297870667660967288857),(1714,8412728721890614984857),(1716,8892357587952868016281),(1718,594273482669042598636180127761),(1721,1117024664419237999),(1722,2287535890473804767246),(1723,4464630033127280664598),(1724,8855473063568490938479),(1726,932332543839125638),(1728,837749804301860987),(1731,8634112134683976319087),(1732,74962293200719307437891782),(1733,76169189261416255499747360),(1735,1035941176476033082)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6640cd80ef0641 0xb4c33040ab8156 0x1a3c0cc819b134e 0x10b2055c0ab017e) (w 0xdac11040ef823a 0x66e58683988333 0x6661d480a90331 0x2e20a2c1450e65)) (q (w 0x2ac27640b98156 0x1bcc25f86ee83bb 0x3ac5ad810c841b 0xde429b8385003a) (w 0x2ac0cc80a901e2 0x3ae3d0808a803b 0x7215dc5290b49 0x5e42f1401d8752))) (q (q (w 0xe0c09842bf8c46 0x2ac15584ed087e 0xaac49d81308583 0x14dc21f42d38156) (w 0xe8421f42f38152 0x1baa169c2d305e6 0xaf41bc42f38a22 0x31409c819a85f7)) (q (w 0x66404182d306de 0x22b20cdc0a906d6 0xea40cd43019b0e 0x4e45b583988337) (w 0xc0c1b58193032a 0x2a41b782ab018a 0x36404180d505a6 0xaae0cc801d0336)))) (q (q (q (w 0xdac0cc80af1025 0xbec183804d00e2 0x66c15580a901b2 0xe74041404d803a) (w 0xdbc06282c5074e 0x7402688fd0332 0xc1d280f0803b 0x3f44b5404d9716)) (q (w 0x1c65c5800301d2 0xa5c054c0ab1431 0xc07480fd00e2 0x140c08640719716) (w 0x2e2c00180e900e2 0x32026c0ab009a 0x2ec07d829303d2 0x2e2c00180e9009a))) (q (q (w 0x244c054404d8156 0x1345c5800301d2 0x1c605589d4809b 0x19c2054c0ab1691) (w 0x283a05dc83b095e 0x284410581550636 0xadc12b8281044a 0x3a605585191716)) (q (w 0x7dc43084af0b4d 0x9340c540f18382 0x2dc1f180f101d2 0x2ea074c0ab0a32) (w 0x146429180bb83e2 0x28fc0558b2481f7 0x3a43cb80fa81fb 0x3a628c80b707c6))))) (q (q (q (q (w 0x198440c83011699 0x29542408011000e 0xe6c4f182df0186 0x2241a68b8b056e) (w 0x19a07dc0ab063a 0x1622033c34d061a 0x110433084a907e2 0x119c26f8819169a)) (q (w 0x145c1f180670666 0xd3428f80fb01ae 0x2d1453282de80cf 0xd3415b80af0272) (w 0x3012033c0670156 0x2e145a6866100ae 0x145c1f18d3700af 0x30c67d805681af))) (q (q (w 0x15e5c580d70736 0x12ca05dc31f0175 0x2ee05d80fb850a 0x19c05d80570271) (w 0x15c06b80ae80af 0x299c5f8405780ce 0x20ec078829a80cf 0x238418484a514fe)) (q (w 0x12bc07e864700ce 0x2ac07d82b700ae 0x15c1408c6e80af 0x19e67083f480af) (w 0x216a02bc0e900ad 0x15e48a805703e2 0x1d3205dc0ab0585 0x2ac3db40d78156)))) (q (q (q (w 0x3ee05587b081d3 0x230207ec0ab0f71 0x2ac098410d8156 0x62e05588e48263) (w 0x24320ccc0ab1341 0x2ac4a2419b8156 0x4605580108557 0x1a006c0ab0019)) (q (w 0x2ac52c40078156 0xb4e0558a2c8587 0xfe216fc0ab1451 0x2ac1ea42fb8156) (w 0xc1e05588ea8603 0x2d02186c0ab12b5 0x2ac528431b8156 0xc860558ac6863f))) (q (q (w 0x2f821a6c0ab1235 0x2ac4cd435d8156 0xdae0558c8c86c7 0x32b21b6c0ab18d1) (w 0x2ac5d8436f8156 0xe160558b2c86f3 0x2e521c6c0ab13e5 0x2ac5f4439d8156)) (q (w 0xe860558ac2873f 0x2b221d2c0ab0fd9 0x2ac69e43a78156 0xf560558a7a8753) (w 0x25fa1ecc0ab18cd 0x2ac03143e38156 0xd1e055834680c7 0x23ba1afc0ab06bd)))))) (q (q (q (q (q (w 0x2ac22f43f98156 0x103605586da880f 0x2fd21ebc0ab07ad 0x2ac5bb441d8156) (w 0x110605587b48843 0x2d6a085c0ab0215 0x2ac1c344498156 0x11460558c48870f)) (q (w 0x3172229c0ab1805 0x2ac5f744558156 0x61e055818688af 0x32121d9c0ab0765) (w 0x2ac546445f8156 0x1fe055807e88cf 0x29e2240c0ab0ec9 0x2ac64444af8156))) (q (q (w 0x13360558d688967 0x292173c0ab05cd 0x2ac02740a58156 0x13460558650809f) (w 0x359226ac0ab18fd 0x2ac04344dd8156 0xbae05582ea810f 0x103a26fc0ab1639)) (q (w 0x2ac239440f8156 0x11ae055846a88e7 0x1382276c0ab0dd1 0x2ac28144e18156) (w 0x24e055809289ef 0xaf415b83a105bd 0x253405440ab8566 0x206215ec9070536)))) (q (q (q (w 0xb7e0f8894d120e 0x30c5e0847b0359 0xb7c14d447b9716 0x2abc04542df83e2) (w 0x1c0425e868b017e 0x1c1a16fc6ff05be 0x1c0418e8089048a 0x51c16f45038dfe)) (q (w 0x1c1c2cd850285bf 0x166c0b1450385be 0x2f9a0b1c5030e0e 0xb7c0b1450383ce) (w 0xa6413c831882c7 0x13e431542df83e2 0x2b7c29f43198bba 0x18cc25f85308a23))) (q (q (w 0x20240a486370a2e 0x188c2498b8b1706 0x14fe2a886a48a4f 0x1a842aec0cd1749) (w 0xa8c15288ec8ad3 0x147c0a386c10adf 0x1af22b8c48f015e 0x1aa22b8c5710a2e)) (q (w 0x11ec1aa86bd0702 0xa7c03d81e303e6 0x2de21c0c1f10546 0x8b41c08625019a) (w 0xe0429186a08703 0x1a721c0c1f11946 0x2d7c05f8381079a 0xe0624785710d02))))) (q (q (q (q (w 0x123c1e6cb5f0115 0x15a4312447b898a 0x15c656f80a8891f 0x15ba2c4c1f11226) (w 0x145445d456f8a86 0x1aa22d3c2a3054a 0xe5c14e83b5014a 0x145c35e82a3053e)) (q (w 0x1acc05785230d42 0x15bc36040a58702 0x2bc28b86bd014a 0xee449b86a8814b) (w 0x1d6410185e506aa 0x24740b6859f018a 0x4e435e807b053e 0xa76052822d039a))) (q (q (w 0x1a8414e855d0c49 0xa840a5816c853b 0x2e94062829f098e 0xa7434e85690c4a) (w 0xa7605b80a50d5e 0xbc56843818b4e 0x29414e83a311d2 0x8b41c086810396)) (q (w 0xe5e2d386808703 0x9434e84c70645 0xa8414f88e909b6 0xe5c19e83a30d5e) (w 0x294116829d0702 0x11ea14ec2df004b 0x1acc14e8681017e 0xa741e64323804a)))) (q (q (q (w 0x1acc26183230112 0x9605286af004a 0x1aca052c45d0d79 0x224284429d8a7e) (w 0x12fc10e4323863a 0x87601286b70d5e 0x1544359888b0ea1 0x1a941918681043a)) (q (w 0x1abc25f82a5053e 0x87603d80250d6e 0x123a052cc3f0149 0x1ada10ec0b7043a) (w 0xc7404480250762 0x85a10ec6af043a 0x9435b86af097e 0xa9414f8681014a))) (q (q (w 0x29601286b70d5e 0x9435b854d0d5d 0xa840a58750842f 0x67c052821d0d3a) (w 0x9435b84bf08c6 0xa74357829f054a 0x29605289ad042e 0x1a042a181470d81)) (q (w 0x52e05280af0a9e 0x85e05f89ad0d01 0x8762d380af0149 0x2ac40948523091d) (w 0x29405784f303f6 0x12f435982a3054a 0x1adc10b814b0116 0xa7610e8681004a))))))) (q (q (q (q (q (q (w 0x329c3a8827d08e1 0x1cc55188050606 0x7ec134829d0b3e 0x72c05785c709e6) (w 0x1acc34e821d0d02 0xa9404584bd0982 0x85c01286b70546 0x78a012c14b014a)) (q (w 0x2e2c332407383da 0x69c0394025804a 0x6c456283a680e7 0xddc52740a58396) (w 0x85e49a818a8297 0x5dc38380710bb1 0x1b0c31e8d5b02f2 0xa6c1b28b4a843b))) (q (q (w 0x16c5c581f1120e 0x2d2a13ecb8b0072 0xa6c141829d83d2 0x170214fcb8b052e) (w 0x2240f381ef0862 0xa8613e80bf0d2a 0x2e2c2c5829f01f1 0x1a62151cb8b0072)) (q (w 0xdd423c84a91502 0x7bc2e083430542 0x1a54044857f03ce 0x12c4141827d017e) (w 0xa8c0a38bd903a6 0x22614182991716 0x178c0e1cd510385 0x2d2c25881e915ae)))) (q (q (q (w 0x198c0418bd903a6 0x2e2c05f82a3028e 0x19645a541d38112 0x74c14e8b8b028e) (w 0x2265c581470112 0x16a0e9c7db053d 0xe65c580390112 0x16e5c588f101f1)) (q (w 0xa7c2c581c30105 0x2fc0e985e30cc6 0x23c401c80af0962 0xa7c0b2805b1716) (w 0xe65c588f100b6 0x13fa02dc4cf10b1 0xe404540898072 0x30207cc717017f))) (q (q (w 0x2bf431d40c18072 0x16e02d845682cb 0x2920e1c0390a5d 0x276c32a8059021e) (w 0x24640df810683a7 0x14020dfc0b3078e 0xe42b1427d87d6 0xa7e558832a853b)) (q (w 0x2fa150c4350e55 0x149439a42a38ebe 0x9441268cda854b 0xc8e12188c28607) (w 0x1cd2195c3d30741 0x42c0574343923a 0x10ec14e80bf11ee 0x1d4c396870101d2))))) (q (q (q (q (w 0x1bcc00983eb07ee 0x185c0028865125e 0x1bca1bac7f1023e 0x148c37143819272) (w 0x43c39a80af0702 0x1fc40028865125e 0x2194497808b06ea 0x247401c87f1000a)) (q (w 0xe06057873486eb 0xd0a1cbc5230e69 0x26f433c4343815e 0xdcc1ba85f7142e) (w 0xec637983430dc6 0x1bcc0098ccf09bd 0xdd408f8a770392 0x101457a43b98686))) (q (q (w 0x14ac0dd89170e5a 0x1caa1e6c5f70dc6 0x5a404f83cd0a2e 0x19e400583b90e6a) (w 0xec4380811f14ee 0x31541ba83430dc6 0x30cc14b43b1823e 0x45446182410773)) (q (w 0x247436841158cf2 0x1a540b480a7053e 0x185c5c581c9022a 0xdd41a186e30762) (w 0x32c08a40a78de6 0x1ec2c940cb845a 0xa941f482f70a4a 0x219434a80cb0cf2)))) (q (q (q (w 0xec430b80a7021e 0x1bcc00286e306e6 0xd0c2bb83750bee 0x22c053c91d072e) (w 0x32e01c86f30aaa 0x29c3fa8cd70115 0xe406586950252 0x4542978266822b)) (q (w 0x29c0058013000a 0x29e01c80cb0d2a 0x10bc13c8cd7017d 0x11fc34a40cb824a) (w 0x32e37980cb022b 0x72605783890ebd 0x2b52115c84f0455 0x174c1ec835706be))) (q (q (w 0x1bcc2fb87c102ee 0x72434a83810026 0x18dc002822d0196 0xbec0c341c9814e) (w 0x4c0e481dd09be 0x7720e4c0cb0702 0xc146ba41dd8656 0x174c26f81dd0bee)) (q (w 0xe040e4805900da 0x29c31b80130196 0x88433c40cb8072 0x77426f40cb8196) (w 0x7761c080be8393 0x18da14fc01306d9 0x2e2c33c80a7113e 0xa9637980cb06e6)))))) (q (q (q (q (q (w 0x59a17dc3c70dc6 0x49413b89b30902 0x32c1f588bc82cf 0x59c32086950de6) (w 0xbec21d80a70c6e 0xadc17783f882cf 0x34c48c81bf006e 0xa7c17d81670dc6)) (q (w 0x35b20b3c013000a 0x62c1ce843d0696 0x35b20dfc03902ee 0xc1400981bf09be) (w 0x174c0bb8b8b0cf2 0x29c31b81670bee 0xd8c6b641bf8072 0x101439681bb0e56))) (q (q (w 0x2e2c33c83050026 0x59c2fb85d302ee 0x6fc37180a70c6e 0x10ea14fc0390196) (w 0x6fc371829f0192 0x59c2fb80cb0de6 0xf62064c0a70c6e 0x32e0648013054a)) (q (w 0x32406580710dc5 0x32f40ad40c98026 0xe405386370192 0x1cac6a986948197) (w 0x1cb40f781610766 0x8fc0b985d307ae 0x185c37980130196 0x32e05386370192)))) (q (q (q (w 0xdac2af844b1475 0x1c8400983d70016 0x4c1eb872d011a 0x1b8c18285150de6) (w 0x29c31b80cb019a 0x25042e9408d8da2 0x32f430b86d1011a 0xe405386370192)) (q (w 0x84c097814a811b 0xe4c197850b0712 0x117c1bb80b5075a 0x4c1e385230872) (w 0xb941e840b5800a 0x31411686f3016a 0x1b8c182808d0a46 0x29c31b80cb019a))) (q (q (w 0xf42046c0390192 0x1a5441f80b58ebe 0xe8c379872d18ca 0x23405a412f8072) (w 0x32430b86f3025e 0x32c06686e30a46 0x23601c80a70c6e 0x2d60468b8b0cf1)) (q (w 0x32e1fc84010879 0x8840b989c10cf1 0xf1c371836b0ba6 0x185c37980130876) (w 0x2d405386370192 0x51c1c08114825f 0x10fc3798ba90262 0x52e1ab81dc822b))))) (q (q (q (q (w 0x14ec0a583030c7d 0x4541fe838f19ae 0x4bc0648005087e 0xe02002c013016a) (w 0x5cc2e9808b08aa 0xaac3148cd70caa 0x2e2c33c8139000a 0x185c0098879072a)) (q (w 0x29c31b80c9197a 0x1601c812f016a 0x185c37989d910f1 0x3242fb80b50c6e) (w 0x160028039014e 0x57a045c03902b5 0xe40ae40b58072 0x45601c82348193))) (q (q (w 0x8da097c0390461 0xe4498414b8072 0x57601c865e82b7 0xf020afc0390831) (w 0x9400041618072 0x59e01282ae8003 0xf420dfc0250b21 0xe445241dd8072)) (q (w 0x8c601c8b168427 0x141a11ac0390935 0xe412242378072 0x960128344848b) (w 0x23a14fc0390dbd 0xe4290408f8072 0xabe01c8b2a854b 0x105a172c0390a99)))) (q (q (q (w 0xe407542ef8072 0x3ae60980be8073 0x92217dc8f7017d 0x55c04c424982ae) (w 0x136005804c8133 0x2fa0f0c24903c1 0x2e2c10842498986 0xcae5c5873e8423)) (q (w 0x2a2197c4d50965 0x6f438b43439226 0x50e1078142837b 0x2fa11ac2590469) (w 0x130405f4345898a 0xd7e2c0875e8697 0x54a1b1c4bd017d 0x18521b5c82b019a))) (q (q (w 0x30fc05f436d897a 0xdde436872c86eb 0x322089c1130115 0x1fac05f438980b2) (w 0xe5e41780be8727 0x28ca1cecd8f017d 0xf0632a83b18a46 0x46c1f784eb1371)) (q (w 0x6fc0b381c70312 0x165c2cc85950b42 0x5c04e837f0162 0x5e407b80f505c2) (w 0x113c19681150432 0x5e1dd80c710ee 0x2762e781830be5 0x64403a84970e71)))))))) (q (q (q (q (q (q (q (w 0x1f5402a814d0856 0x3d648380a88163 0x95a05ec4c70179 0xa6c48384e50382) (w 0x1d469340f783e2 0x1ec2e2406580ca 0x2f1c6be411580d2 0x171448e87d50237)) (q (w 0x241c68e414d822a 0x2742e981a703e2 0x30640a684c70982 0x95a0a6c18301e6) (w 0xa6c48381b30752 0x3cc0a68b8b03de 0x59e0348ab6829b 0x174c25f87cd0139))) (q (q (w 0x7c46be812311a2 0x78c48e87d50f0e 0x30640c181150b8a 0x626079814d02ce) (w 0x25844c389251665 0x241c0f180a900ca 0x174c28b81f101ee 0xc7426384c1013a)) (q (w 0x59c60c8b8b0312 0x1960c180f3029a 0x1e4c31d830f09d1 0x284428b8271050a) (w 0x1b424287eb105e 0x2760f7842903c6 0x20bc50881a70f39 0x69c07a414d8fd6)))) (q (q (q (w 0x208407b418983de 0x12fc31b8359120e 0x2740a681891152 0x1cf40f08b8b03de) (w 0x5e4079842900ca 0x12fc3e685f280cb 0xf9461181f10bee 0x35f409180d50052)) (q (w 0x1ec48e878702da 0x2c4a04ec0650faa 0x17dc03981f1120e 0x17a426384c10be6) (w 0x78c0d3857081ab 0x3cc56f832081e7 0x35606a85890e6a 0x3ce32584c10b5d))) (q (q (w 0x1624037807518a6 0x2e041b88a668247 0xa6c48380bd04ae 0x17d42f981f10a2e) (w 0x17a42fb84c5098e 0x27406a81231016 0x53a04ecb8b00ca 0x10a439e8adf0bbe)) (q (w 0x2b7c4898d1c817b 0x10a439e817b029b 0x27439e8511013a 0xa0468e409d8852) (w 0x30642ef80e0829f 0x111a070c77b013a 0x12c02488f90ace 0x62648e8787181e))))) (q (q (q (q (w 0x17442e281150eb2 0x12fc25e84c10b9e 0x2740808c190ba6 0x1ec0c4411581c2) (w 0x184c30a86090eb2 0x185c25f84bd0982 0x306407081150302 0x35f204ec09d0202)) (q (w 0x3863ea8759123a 0x45623a85170919 0x11f20c4c91d0b1d 0x5bc31341a7898e) (w 0x52c2d180c5019a 0x6340fe81c5033e 0x78c26c849e82df 0xac408a84751156))) (q (q (w 0x6440b782a9054e 0x1f2c057818d0942 0x14b46a441158f5a 0x11dc3b987a909fa) (w 0x5be0c882a90d7e 0x1e8a0dfc0f3017d 0x12840df84610b06 0x7420e3c7ad03fa)) (q (w 0x11d428b81c702de 0x6440e2811503b6 0xec4116818d054e 0x4542928666822b) (w 0x1ae208ac0af031a 0x51c08a416f88d2 0x12f4262816e838f 0x1afc0668d7683a3)))) (q (q (q (w 0x148c28b80af0f12 0x14943e5818d0f56 0x221421042198f46 0x2cd41d7843b1752) (w 0x33408a82b3056a 0x1afc3d181bb0bce 0x1ea429187890a2e 0x63429287cb038e)) (q (w 0x2cda10cc0af0432 0x1e241fb85b11932 0x1ad2116c3af0a46 0xaa4245837b14d6) (w 0x64411682b18a8e 0xdcc28b86bf09fa 0xac2116c5230f12 0x644116843b07d6))) (q (q (w 0xdcc28b86bf09fa 0x1ea429187890f46 0x1eac1f882b0845b 0x1afc1b984fd045a) (w 0x64429185170f12 0x86431387a90f46 0x71c08a818d015e 0x71e5b280be822b)) (q (w 0x1a9a10cc24b0f59 0x8b63d6818d08fe 0x63411689fd038d 0x88405b8cca838f) (w 0x63434f89010b4a 0x1eac4c4806d013a 0x4540e38d7911fe 0x63415382a90d3e)))))) (q (q (q (q (q (w 0x1a7c15482a713ee 0x1d8c35341c7831a 0xcec02c806d013a 0x72c47f87ad0f56) (w 0xaa41538d871af2 0x1a7c48085a5022a 0x70c0e34221831a 0x4542d480890442)) (q (w 0x36044fe8b64822b 0xa8208ac18d022a 0x4520c6c4b70982 0x130437941c78026) (w 0x7f444842218d8e 0x9040cf812e845b 0x9c40e2829503be 0x4be0fe842d04be))) (q (q (w 0x7bc0808c2b0a21 0x188a125c9130532 0x3bc2f1425f99d2 0x2fa077c27104ee) (w 0x234c05f429580ca 0xac654d80be8543 0x258c159c4950e11 0x3ae03280ea856b)) (q (w 0x177405b80ef1879 0x2e2c035873d1a2a 0x3be21480eb0bda 0x4ee214813b1831) (w 0x4ec09b809d0385 0x3ae05b80ef01d6 0x1632077c0810bdd 0x148c37e4137924a)))) (q (q (q (w 0x1eac03a84088277 0x3ac09b89250242 0x5a45a9803c826f 0x58a01ec0eb026e) (w 0x5f42e581ef18b2 0x3ac077803d0c1e 0x183c0be85cb059e 0xf607580ef007a)) (q (w 0x4de1ea838d042d 0x85e2e0817d0c09 0xc7c0fb87b305e1 0x2e4c1e183c5070e) (w 0x7de1aa877d05a6 0xb3e2e9817d0c2d 0xb862ec817d0c39 0xc740fb835512f5))) (q (q (w 0x186c0be85d685e3 0xe543b086be863f 0x1842a780f886e3 0x4541548523016e) (w 0x1a0c00780130012 0xa6a030c901041e 0x95c3308b850a06 0x64c00a84a30e12)) (q (w 0x64408a864b032a 0xc4c184874f0b5e 0xf140c584670156 0xbac4928b8b0786) (w 0x1d3c0df401596a6 0x2dc1ff819b0a2a 0x2d4c00a843b087e 0xbba00ac92505d6))))) (q (q (q (q (w 0x31c40f882cf0f1a 0xec1708519063e 0x18400a8217016e 0xfac07580ef041e) (w 0xbba01dc03d0876 0x2dc12d80ab9aa6 0x32c07b82e1059e 0xf1418f820f042e)) (q (w 0x3ac0778b8b002a 0x32e01e80610076 0xbea0c9cacf0075 0xc0405b41bf8eba) (w 0x6fc1e283c3077a 0x5f430a41bf841e 0x75c46b84a50ba2 0x6fc1708c7103ce))) (q (q (w 0x35c18982cf0326 0x206c065833d06b6 0x5401d83bd0316 0x83c01e80eb01de) (w 0x4dc439401580c2 0x544c18c3d00e2 0x5601e820f00c2 0xee03881ef18e1)) (q (w 0x143411f82ef016d 0x336469281c10366 0x87401d875702e2 0x7bc00a80eb01de) (w 0x1c44c18c3d0446 0x2e0412b403b826e 0x4c1b881150a56 0x88c01d8009001e)))) (q (q (q (w 0xee5c58983187a 0xf631381770b85 0x71412e811d0b91 0x30ec2e0827103be) (w 0xa6c0d98277050a 0x762030c14f03d2 0xcf429185cf08f2 0x8942eb885107f2)) (q (w 0x7c468e85d3049e 0xa6414b81e703d2 0xbac0bb85c500c2 0x16e407580ef007a) (w 0x121a065c0150076 0x306c05b8523080a 0x2da431b822510a2 0x7a40f882411706))) (q (q (w 0xb4a06bc299052e 0x7a405f87eb009e 0x9dc3ce82851536 0xf417580cb01ae) (w 0x3ac077803b0b72 0x9dc0d1403b802a 0x90c46180b6807b 0x1a2c0778d250e0a)) (q (w 0xf60b181ef007a 0x2e2c466823b1471 0x70c25f813a8197 0xf406580b70e02) (w 0x78431781ef018e 0x2e2c035803b0e7a 0x5600a80eb01de 0xa7201dca97017d))))))) (q (q (q (q (q (q (w 0x2dc291803d8a2a 0x672065c2eb00c6 0xf1c0658adf0a76 0x187417786168197) (w 0x170429d834681af 0x175c2e485d91aa6 0x73c28c80d702e6 0xf1c21d80350f1e)) (q (w 0x18fa01ac0150196 0xbfa075c00309ee 0x82077c2dd021a 0x3ac077844901ba) (w 0x73c48a853b0a46 0xe3c1c182f1136a 0x32c19280350336 0x541e3843b087e))) (q (q (w 0x318c14e4021816e 0x145421f83670a46 0x8401ac3c7016e 0x2b6c00a4021802a) (w 0x3ae14086608197 0x348c25d82451709 0x3ac054837903f2 0x112c56d8c3d050a)) (q (w 0x2062075c01515be 0x3be66c8b6902ea 0x32e01080eb0196 0x32a075cadb01dd) (w 0x30b4065c1ef120e 0x189a077c0150042 0x2400780130a52 0x11240188006821b)))) (q (q (q (w 0x312c447403181ba 0x34c02682ba81bb 0x840658b03002a 0x9443b6879c809b) (w 0x37400a40d39606 0x37602680210196 0x55401f80110575 0x37412880d302a2)) (q (w 0x840658b03002a 0x3bc00a803101de 0x2dc27082f8826f 0xae41e582e9075a) (w 0x94406e413b856e 0x32c00a813b006e 0x206201bc04d026e 0x13401b810304a2))) (q (q (w 0x92c01080ef002a 0x13401b810301a6 0x3bc01080cb002a 0xc600a80ef0062) (w 0xaea01bc3af0629 0x2fa003c007001a 0x3bc003404d813a 0x5458180310166)) (q (w 0x5448980210196 0x2b5c1288bb48043 0x2fa018c0a10022 0xc4099807b0246) (w 0x2dc10789130922 0x1e0c3c0804301b2 0xc600a80211a02 0x28614b813f111d))))) (q (q (q (q (w 0x40c1e58c3914d9 0x241c14b8229020e 0x65c01080d90f02 0x1eba059c015049a) (w 0x260c10789130142 0x77a050c78301b2 0xc0a065c1150522 0x258425d864b03aa)) (q (w 0xa640f3807b03e2 0x6b408a87a90196 0x112c0088b8b04a2 0x1e0c3c080430a46) (w 0xc405980a104a2 0x1e02018c0150042 0x54010803100ea 0x8608282f8802b))) (q (q (w 0x78c0f281b906f1 0x10e3ae80be8063 0x772046c08d0b5d 0xb9438040a18982) (w 0x130400280f28167 0x1d740a38c928197 0x5a4067890281a7 0x48408f860081bb)) (q (w 0x2e1206ecb6101ba 0xa4a077c28115b6 0x2a545c2824d03de 0xa542fa40ef81de) (w 0x34c02680d301de 0x57c2bd86ce81df 0x6042e880d30e42 0x38c07786150baa)))) (q (q (q (w 0x17c0b5816d007e 0x17d40c085d10baa 0xfe077861502fe 0xfc30080cf17c5) (w 0x17440bf85f516c2 0x3bc30a85d50302 0xcc0678132807f 0x31540f78be30766)) (q (w 0x34045c2405f81ba 0xd243908ce10bbe 0x174401f82fd0616 0xd0436740cf80be) (w 0x1ec00e816c81bb 0x1c5c3ac88d4803b 0x145c54186e081c7 0x2e2c06780e30a46))) (q (q (w 0x9643ae80bf04b2 0x2e144468600819f 0x9545318139027a 0x1ad462687f31716) (w 0x6c01083ac81c7 0x2dc0958601004e 0x1b843c080d90f06 0x1fcc0718725076a)) (q (w 0x1f5c06e401b875e 0x6c5ab87f30c02 0x174401f80cf0d26 0x166c393401b80be) (w 0x1a4c088812e8043 0x7c428f801b0c6a 0x148c3af85890c2a 0x194c5c58677011e)))))) (q (q (q (q (q (w 0x148c3af81f10042 0x19a010c0b7011e 0x9e378803f028e 0x342202fca610d25) (w 0x9c1da87250b56 0x19dc01086e1007e 0x1bc400d86351716 0x1b8401f86f100be)) (q (w 0x18d45c586770042 0x640a5401b8036 0x8606980be8033 0x9e0f881470579) (w 0x1bc40138ab50e4d 0x6c2fa886d0e42 0x166c6774027807e 0xfc4368721004e))) (q (q (w 0x132c3ba8cee804f 0x2b3202fc6f1007e 0x19e51b88fd1632 0x1c9402f85170ebd) (w 0x338c530801680bf 0x1f4416280670c6a 0x1c2c32b805f0486 0x17d437086f1007e)) (q (w 0x1b3c5c586770036 0x5e06980bf004e 0x202422c81c105cd 0x13240f880c309ca) (w 0x17441a480250e42 0x33841f68285187a 0x1b3c37886b50e16 0x8401f830b067a)))) (q (q (q (w 0x1852012c03f05fa 0x1bc401f80250c86 0xc7429a8020804b 0x17d200bc017004a) (w 0x5c00d8b7b045e 0x30438340178852 0x961f582ca8037 0x9e268828307bd)) (q (w 0x56a01fc45b0425 0x17431086631a82 0x1054344405d9716 0x224364405f8d16) (w 0x684000859c80cf 0x30639d86ea8003 0x1c9202fc0cd00bd 0x33e67983b5097a))) (q (q (w 0x33c1b58b350b0d 0x3760cf814a81b3 0x38e3448d071b15 0x4c1548115094d) (w 0x40e4a780be81df 0x41631982e50c6d 0x1a083cd070b79 0x12fc33a40078022)) (q (w 0xdb430b41118cf2 0x2ce05986fc8243 0x48e39684bd0e4d 0x2fa095c75d01f1) (w 0x91433c41379926 0x140436a413b8cee 0x26040b2413d947a 0x53e0e180ae827f))))) (q (q (q (q (w 0x54626982c307c5 0x5563458d070ee9 0x178a0afc5eb1395 0x28434a41658fa2) (w 0x1c02050c6890d0a 0x341a0bec6c90696 0x4741e0417f8a46 0x62e57e8a328303)) (q (w 0x2fa0c9c153017d 0x7d4334419d8912 0x1a64280868a833f 0x140409e872a8343) (w 0x1c9425e872a827b 0x19d412486768347 0x6e610d868a835b 0x2fa0dfc75f011d))) (q (q (w 0x47411c41c1841a 0x766263846883ab 0x11120efc201017d 0x195451941e7884e) (w 0xcda100c0b703eb 0x84e1aa835314ca 0x2fa10bc11d0401 0x14cc34d421d955a)) (q (w 0x8d43538070845f 0x614000407188fe 0x1dd44884001835e 0x3404054418585fa) (w 0x2aba0d7c91303de 0x5342db4235802e 0x45c000814a829b 0x1c92000c1fd1186)))) (q (q (q (w 0x46400041178836 0x64ed80190caa 0x6636484c10e01 0x1a1208cc85d0da9) (w 0x19ac33f40ff81fe 0x2cd43ba8b1f162a 0x2e2c3e7866d06e6 0x20a5c42902ae)) (q (w 0x28cc0a581fd019a 0x1be427e86f68003 0x148c000414b89de 0x17c519400188b2) (w 0x17e5c586630852 0x17a11cc6870d35 0x10a4000817f0a46 0x2c1437c4001815e))) (q (q (w 0x19fa02fc6f70bda 0x180c2f08d5301d2 0x148c1138a3300ba 0x198c33e866f0cda) (w 0x17b202ecb8b0cce 0x252c30681c90646 0x1bdc37586a7019a 0x1741d8822794c2)) (q (w 0x8da11dc1570002 0xa1449e423f8392 0x6ec04c84fb0d36 0x8fc2f1815b0792) (w 0x1a2c2918a33019a 0x17411d86830d32 0x17605781570002 0x2e2c0cf81810441))))))))) (q (q (q (q (q (q (q (q (w 0x53c07f814f00ba 0x604375415b80ba 0x6060008b8b0cde 0x199c6a983e30cfd) (w 0x19b45c584030c06 0x53c5c582090cfa 0xe920c0c18102b6 0x2d402c890700e6)) (q (w 0x33453086a703e2 0x6061d8818102b6 0xf242f18589046d 0x13f45c58663019a) (w 0x15e40a8869b0762 0x60434186990d16 0x174000814f02b6 0x1a000c517015e))) (q (q (w 0xa6c0f481ef1862 0x1c0f780a880bb 0x172003cadf1226 0x5402281570352) (w 0x5465c5806b03fa 0xafc04e81af0471 0x1a240bf86950d16 0x55c0e181510d32)) (q (w 0xa44054415b8002 0x954129824f13be 0x40ab815b00ba 0x2b541ab818682b7) (w 0x5cc06b417f80da 0x355c2e480e90392 0x1120c0c1570d4e 0x67e0358015194a)))) (q (q (q (w 0x960cf80250875 0x6a65c58015008a 0x5cc2f181c90c09 0x6be34185c102ee) (w 0x5fc0d781a90301 0x103a0c0c00102b6 0x82604c811d0d4e 0x1aa0c0c5170301)) (q (w 0x88211ccb8b025e 0x2e2c00a8045004a 0x40c0815b0436 0x244c56f8644804b) (w 0x5dc0b985e30c0a 0x60401280a082b7 0x2860a88000804b 0x54612f8007057d))) (q (q (w 0x40ab80a10d16 0x6060f885ac8143 0x355c45381c90c19 0xebc0fc8b350df2) (w 0x55c3be8a2300a2 0x7f400a8045019a 0x4ba10dcb8b00d6 0x3340c0423b83e2)) (q (w 0x540228b8b00d6 0x1420c0c0250002 0x8fe34181af03f2 0x56c5c983670b81) (w 0x2840c0868303e2 0x8d2000c001004a 0x405740258aa6 0x2861d78c628003))))) (q (q (q (q (w 0x30ba00bc0170dfd 0x2c4a0c0cadf1226 0x17412a8253049e 0xc0c2fb423582ae) (w 0x4740e0424580ba 0x1d141be41c18002 0x184c1f9812f03de 0x12fc2f98b3b0302)) (q (w 0x44428c8d73045a 0xc0c1dc42499716 0x14646b9822d0bee 0x8341248b8b0222) (w 0x7045c5811103ea 0x4441008001017e 0x45c581c1017e 0x17242be80de8383))) (q (q (w 0xa1405b8c3d1466 0x153c49787a10132 0x3040e08555187e 0x37c100866c81bf) (w 0x2e2c0e0854f0aaa 0x7060f7823881bf 0x9120c0c1811151 0x2ef45d58181097e)) (q (w 0x78c0e081391ae6 0x7bc1af806d023a 0x2fc04e8735041a 0x54000815702f2) (w 0x2ce00080b301be 0x7820a6c14d1605 0x241c14280a904a2 0x6060f78c3d00ba)))) (q (q (q (w 0x5ec0bc814d0df2 0x1c58141c182ae 0x7045d381810e7a 0x2cc2aa854902ae) (w 0x40ea400781be 0x7c409780b3817e 0x45c581ad000e 0x22c066887a81bf)) (q (w 0x5c05980bf0986 0x2e2c40f40b381be 0x2e2c05981ac81bf 0x1b40f940b38002) (w 0xa14235412f86b2 0xedc04889e48383 0x14644048a331a62 0x17b40e0805f0752))) (q (q (w 0x4740f880990b12 0x2552048c0b3000e 0x1bdc2c485ed007e 0x2dc51980990e82) (w 0x47405f80910272 0x1a01fc001000e 0xfc100803f0476 0x2460448668807f)) (q (w 0x22fa06fc03f01bd 0x55c334805b098e 0x2e2c00083a30cea 0x7d61ca88b883ab) (w 0x8e6274858519b9 0x22bc1398c7b1385 0x17842c481ff0c06 0xfc4600823915ca)))))) (q (q (q (q (q (w 0x19f400081f10cfe 0x2eea0facb8b03ea 0x12b40138ba115f6 0x7540fa81f11716) (w 0xfc05980070cda 0x45c583a301be 0x29bc00f8c9e804f 0x8a40ae81090cd2)) (q (w 0x16240f888af0512 0x7fc51c85bf1012 0x30c1cd401f9716 0x7c58a41099716) (w 0x22c0ab8b8b018a 0x1c30c80270212 0x37c5c58001007e 0x162436e8602803f))) (q (q (w 0x9e5c58157162a 0x2e8414183890125 0x2c540ff8809004e 0x22c0f881571716) (w 0x7c09c80b70f9e 0x2cc5c5803f01be 0x9e060801f800e 0x7c5c5823b0cdd)) (q (w 0x19ba01fc027000e 0x9c00f8b8b0402 0x2242f4401f807e 0x2f946258251025e) (w 0x7c402e89070152 0x5e4013cb8b02ae 0xfe00f80070002 0x9c614812f00cd)))) (q (q (q (w 0xfc37e8b8b03e2 0x7e0038001003e 0x943d081c10131 0x3312013c01f000e) (w 0x22c01fc0b71716 0x7c2aa854f004e 0x19e594801e804f 0x241c0c083430bf9)) (q (w 0x15240ab81f1029a 0x5e40bd8007003e 0x18e2003c067004e 0x1c0ef401f895a) (w 0x408140278002 0xaba049c00700cf 0x198c06385e30b12 0x2ce00380931716))) (q (q (w 0x7cc19e8b9906f9 0x178c2c480b300b2 0x7c43458663018e 0x24c00080bf1b1e) (w 0x8ba059c0071716 0xcf434482370382 0x2cc05a805903e6 0x405f8d8f03e2)) (q (w 0x24c003868b1716 0x1a2c0ab8151004e 0x113428a8027800e 0xf840d04093800e) (w 0x2dc5198d070732 0x24c61f85150d12 0x1142049c007004e 0x1e841428a9515be))))) (q (q (q (q (w 0x97c0bd85c1057e 0x1c0ab868b0126 0xb5c1df4007804e 0x3544121832c804f) (w 0x2dc3d080e90bc6 0x1a6423c8b8b0cc6 0x2fc28a8691187e 0x1a0c000894f0d2a)) (q (w 0x59434c4093800e 0x340422840b39466 0x2cc48987a10183 0x1a4405b8a330592) (w 0x30fc5c586630002 0x24c34285150167 0x24e000894f017e 0xd4409880270759))) (q (q (w 0x10fc21d82c110d2 0xc14519817f078e 0x9e0628007019a 0x9c063c111017d) (w 0xbaa013c0011716 0x1c08e80990d4e 0x2660498027127e 0x37e0038429044d)) (q (w 0x28cc06f82090115 0x9c04980070132 0x9e0008b8b018e 0x28cc05f8a610419) (w 0x45c580b7018e 0x414e80270126 0x10141438472804f 0x1a9c11b808b9716)))) (q (q (q (w 0x30fc2aa803f0f42 0x1c04980270a9e 0x2e2c20780f6804f 0xfe18e846906aa) (w 0x11a4049c1f100a1 0x9c04cc007063a 0x40e000839c81bf 0x11241df410981be)) (q (w 0xf1c01a8ba9010e 0xc144da8063099a 0x18c4d54035818a 0x37c02d80350212) (w 0x400380270746 0xcbc1168c0c823b 0x252c309407180e2 0x1c40da80bf098e))) (q (q (w 0x55c01a811d0102 0xe8c02d8b8b000e 0x42401380df0002 0x45308862806b) (w 0x37c01a8a33017e 0x69c33f40358212 0x42401a86750cd2 0x41d1805b1716)) (q (w 0x3ba01ac02701be 0xe8c01a8009001e 0x85c43140358002 0x37c0008103017e) (w 0x37c0484035806a 0x2e2c00080350cea 0x1e82038c515006b 0xd401380071446))))))) (q (q (q (q (q (q (w 0x33c427384508103 0x1e84256805b03ce 0x30fc01380070102 0x2ffa038c071006a) (w 0x1c415682a90ee6 0x2cd2013c027006a 0x11434481af0142 0x6a41064035802a)) (q (w 0x1c0008035017e 0x1ac00a8045019a 0x414e8b8b004e 0x1c10d823e806b) (w 0x13c5854071804e 0x67c0f8843b0536 0x1c402d80bf10c6 0x400383a3006a))) (q (q (w 0x16e201acb8b004e 0x31e2027c08b01d2 0x2b8c1408917060e 0x1c600a81c909be) (w 0x93404385f91049 0x16e41c789131082 0x20626f843b1752 0x5dc2fb82310be5)) (q (w 0x3144523406180c2 0x18409a83eb086e 0x55c0e4891700aa 0x1c0bf80150002) (w 0x29f41e7819880c3 0x13c04080610b72 0xd7c0bf81391ae6 0x55c03380bf041a)))) (q (q (q (w 0x1c0138015006a 0x196c6ab40358002 0x13740fc83eb05ee 0x14411f843d148e) (w 0xd41aa855b0efa 0x54003800102ae 0xd6000829d004e 0x2662027c15b0b81)) (q (w 0x177c5c08d57038a 0x241c14c80a904e2 0x55c0f8804f0536 0x1c013803501a2) (w 0x2fc0ec8822806b 0x1c00080350d62 0xd40598684806b 0x15540b8860c80a3))) (q (q (w 0x5fc1eb80511a22 0x30fc3d0808b004e 0x14600380350a2a 0x35340278173176d) (w 0x1e84045802700a2 0x1c01a8515187e 0x3c0098d80800f 0x1e01a80070012)) (q (w 0x4013c75d0545 0x1c0214035800e 0x1461fb84aa809f 0x57c0c38331148d) (w 0xd54178877d087a 0xd604c803480c3 0x401a8717009d 0x7bc60e4001800e))))) (q (q (q (q (w 0x6cc1d3400780da 0x7bc0f18983120e 0x88c006403580da 0x260c0038c3d129a) (w 0x247408d88d0800f 0x2c2027c78700f6 0xad42738225141a 0x258c14281c1109e)) (q (w 0x2d5c1f2831b0056 0x5b41088b070266 0x1e1c03d891d039a 0x19e09c80af1716) (w 0x1d643ea8c530f55 0xb4024804e8103 0x1fdc31e402d8f0e 0x21e31685bb0c6e))) (q (q (w 0x24648e81cd1af9 0xed401a84111a99 0x2ca428a80b71466 0x7c0334099988e) (w 0x1d7466f8099125e 0x7e3d080010a2a 0x3404288891306b9 0x1d1c1da831907ea)) (q (w 0x148c01a863b1466 0x18dc25f86330a2e 0x266000862d0c5e 0xa6c48383650151) (w 0x26604c80a183e2 0x982043c035010d 0xa6c14c83a904e2 0x4043863d03e2)))) (q (q (q (w 0x28cc280863a810f 0xc3c04380b70272 0x18bc00f80bf0132 0x12bc1cd40878002) (w 0x4cc38a8813050a 0x1ec48e809102da 0x2e2c1d188050f0e 0x12440886cc8133)) (q (w 0x1263c381890f9a 0x19a054cb8b0132 0x19e04380a9006a 0xc8446c8d0101d9) (w 0xcc025802d02da 0xc00587ef00de 0x21c5c58067009e 0x102c1058ae28007))) (q (q (w 0xf944258a0d0642 0x5b409982030056 0x247401a81cd0122 0x2e5c5878700f6) (w 0x35f452988491545 0x2e005891d0f9a 0x2440f883e502d9 0x2c019cb8b00f6)) (q (w 0x7c403980f48097 0x15c57a406780f6 0x29140b483db013e 0x1f543d4811f18a6) (w 0x5141fa83eb0ff2 0x15e29185170df2 0x1be2da8cc70f45 0x2c34062841500bd)))))) (q (q (q (q (q (w 0x1bc08f8c5302d2 0x183202fca330faa 0x1be34486f707f6 0x7f44be8cc70c35) (w 0x28cc02f806f02aa 0x15e043852300ae 0x6ec30780810bdd 0x1bac38387051aa6)) (q (w 0x28cc28b80570d16 0x2c02580af0a46 0xbca02bc0870006 0xcf408782f7047a) (w 0x80c519816b0676 0x1d6445b80770056 0x12c05780570e2a 0x7e0018087003e))) (q (q (w 0x1fbc4a888470ae9 0x7c0b1804f0faa 0x31a001c0870006 0x2a00fcb8b1a26) (w 0x431080af0152 0x344c0c9801f1716 0xcc310400b9716 0x6b45c5800b0002)) (q (w 0x19c0018b8b1a26 0x2c5c580010c42 0x2e14e80038006 0x277468089130921) (w 0x31d46418d03144a 0x1cd40dc800b187e 0xc39a819d0006 0x2e2c41785308017)))) (q (q (q (w 0x249408a401f8002 0xa6c14c8aa710e6 0x7c0e681f10e9e 0x7e1d1805b1716) (w 0x218c0ac8af71819 0x16c0e18d8f0e3e 0x2c00f8a330746 0x125462b400b8006)) (q (w 0xfac4b1828518a6 0xed458f83f50c12 0xdcc05384c10daa 0x4cc27c80d4803f) (w 0x1d40b3816b05ea 0x21aa025c0f30356 0x7c025857308de 0x409f81c30442))) (q (q (w 0x148c28b81071466 0x1b5200fc51502fa 0x130406b86d71aa6 0x2a025c0a7124a) (w 0x6141bb40578a46 0x4f428282ed076a 0x2c00f80571466 0x5f400585170006)) (q (w 0x52a00fc5150006 0x17e0fe85151886 0x17fc11c8589043d 0xc3c31d88891aa6) (w 0x4311863d0c5a 0x1ce0f8839080df 0x95c2c48a990515 0x241c02f844301ce))))) (q (q (q (q (w 0x28cc07181f10536 0xc5c5806f00ae 0x15e005801f0142 0x1eac1e489251465) (w 0x1cc2c48b530bde 0x1c1427e8d530c1e 0x18bc34586eb0e0e 0x7c050851700ae)) (q (w 0xbea005c00b0002 0x7e005851f0006 0x2e2c0f88aa70535 0x15c483837880af) (w 0x7c415e405f83e2 0x2e00f800b00df 0x121400fccdf017d 0x1de00580030002))) (q (q (w 0x24bc19f80b70315 0xc00580bf1a66 0x2fc59480bf188e 0x264419a8cf08103) (w 0x16e256805b051e 0x2c00180810072 0x20400183808103 0x9f44e940878016)) (q (w 0x1d407280550eb6 0x6cc018887302ce 0xa642ef80f11316 0x15c02f829b120e) (w 0x303451981cd03e2 0x2bc02d80b71952 0x1dc0408139010e 0x1de00580031716)))) (q (q (q (w 0xc03b80af0255 0x418b40038016 0xe0018b8b0017 0x24007811513c1) (w 0x240431340778026 0xd12040c0030002 0x1a7c2538017004a 0xaa434181150102)) (q (w 0xab4004800f0026 0xa7c31e40258006 0x20631b86331536 0x7a043c2c90fa1) (w 0x431b8633097e 0x258c20282b2813f 0x70c04c8734814f 0x2a605b8099813e))) (q (q (w 0x2c604882c70f0d 0x2e2c480808b8116 0x1142059c099013e 0x31e68080bf1226) (w 0x34cc6888087188d 0x31c10e8a33017e 0x9405480b3010f 0x208c04587348153)) (q (w 0x27c5c580990152 0x412045c027004a 0x1102054cc3f0002 0x2a414e80c79202) (w 0x22e012808b187e 0x322a040c0010101 0xc6c02a80bb0502 0x2c416888b707ca)))))))) (q (q (q (q (q (q (w 0xd404881cd1036 0x9404080a99716 0x22c3d0829d0116 0x9e013808b1456) (w 0x2060b582c70655 0x28bc161835b11c1 0x3e2045c4ad07c6 0x94045875d1446)) (q (w 0x227410c40bb804e 0x2ec004800f0026 0xaac01f84128177 0x1df44d8843d133e) (w 0x9401fc35503ee 0x2a6c1cb80bb004e 0xc9a066c0bb0002 0x1d421d80e50716))) (q (q (w 0x6cc43981e30742 0xa6c14c83610336 0x15c02f81cd1726 0x3460688b8b03e2) (w 0x2ec0138025019a 0x18603082a4819b 0x2ec0138025019a 0x226044816e819b)) (q (w 0x2ec06686b117fe 0x2ee01384cb004a 0xcbc2598a7d039d 0x30c06880010186) (w 0x1ac2030c0c300c2 0x2ec61f80610112 0x9e01280270996 0x148c1d784231465)))) (q (q (q (w 0x2ecc5c580e901f6 0x126431683930002 0x28ca044c0011766 0x72417585dd0792) (w 0x18b405f80ab0fd6 0x188c044863d1112 0x2ecc24c863b0c6e 0x2e2c02440898002)) (q (w 0xde40068ab88157 0x42c680853b17e2 0x202c08c89ce801b 0xeac03a808d0196) (w 0x29c04081c30442 0x2bc2918a33001a 0x3c0e3400d8156 0x54022408d8012))) (q (q (w 0x20bc01a809c808b 0x43178025003e 0x1c05e8b02803f 0x8aa003c0010c5e) (w 0x2e2c1088ae30736 0x2c424e8281002a 0xac0f283210676 0x5b43ac802907ca)) (q (w 0x1ec48e801d0122 0x7600f80251716 0x26c61e82850265 0x244c060402998aa) (w 0x2ca46a681831a22 0x2e2c0e6829d0052 0xa600e801f004a 0x4cc0d98281074d))))) (q (q (q (q (w 0x59c0348c3d1306 0x2e2c0e68c550136 0x1cd40148038806b 0xcc02d4029803a) (w 0x9400a8b8b0736 0x7a019c029003e 0x1f0c4e94035806a 0x1d41b4875b01ca)) (q (w 0x3c401880f700aa 0x21cc04689130366 0x17c14d8299120e 0x2e2c0f881cd00ae) (w 0xcc014801f006a 0x1de41d3401d803a 0x2e2c03d89090162 0x30fc00f8159053a))) (q (q (w 0xb4095401d803a 0x7600e801f1716 0x17fc31e80531555 0x177413885110082) (w 0x2fc04e8065187a 0x18bc02e856b03fa 0x2bc01280010c46 0x241c20e401f803a)) (q (w 0xa632e81ef02ce 0x2d5c6298b530f59 0xb6345856d0282 0x2e2c05080490031) (w 0x9400e8029013a 0x3842c480f28033 0x17bc5a98c5316ae 0x1bac6a983c90c1e)))) (q (q (q (w 0x1c1400c870709fa 0x2bc02280bf013a 0x7c00e8029005a 0xa40264019804a) (w 0x7428b8018803f 0x6600e80af0a2a 0x441580071061 0x640698025017e)) (q (w 0x640698163003e 0xa003c01d004a 0x1c5c5806b0cce 0x1e59880808007) (w 0x110451180890165 0xac400086270006 0x53c05940198002 0xc06380771446))) (q (q (w 0x6602180390032 0x76001808b013d 0x21a00fc0890005 0xe401380150032) (w 0x9604580d08033 0x18200cc14f0031 0x145c00f40278a2e 0x431b84bf0c66)) (q (w 0x2ac07f401f8032 0x7c00c894f012a 0xc00680988053 0x3a4003400d803e) (w 0x206c03d804f073e 0x7c00c800d11ee 0x2a43af40078006 0x1a006c0030e6a)))))) (q (q (q (q (q (w 0x7c00680af0a2e 0x232c43540078032 0x12c3a780f3136e 0x20a016c22103fa) (w 0x634110802d09e2 0x7c0068b8b0156 0xa40fe80070032 0x234406280dc800f)) (q (w 0x23dc03d878702da 0x7c01481fd000e 0x2bc00640078032 0xa428b80068053) (w 0x1e00c801f001a 0xb0c3f385611321 0x2da426988590506 0x42ab808b1a2e))) (q (q (w 0x3600384cb0006 0xd840db80370875 0x7c414d8b930482 0x222400080070006) (w 0x36000863b001a 0xc00080931061 0xfa00fc0070032 0x345d98485003a)) (q (w 0x640018001003e 0x940014001800e 0x21ca006c001000e 0x7c414c829b00c6) (w 0xb6c4c3401d8006 0xd8400e82570a46 0x1cc14d89071726 0x19c0018b8b03e2)))) (q (q (q (w 0x4003800d0142 0x1c013800700de 0x1dc35a40018006 0xc00c800103a2) (w 0x104a000cb8b0016 0xd5421e89b10622 0x18cc25f86368007 0x2e451863c800f)) (q (w 0x1ad2006c1c90be9 0x4ec33f401983a2 0x7e526834e803b 0x2012c2590001) (w 0x5d43ab4027828e 0x8d2014c0010202 0x524000402d82f2 0xce10280008063))) (q (q (w 0x201ac2070001 0x9ec000403784ea 0xfe0e580008073 0x2020c2670001) (w 0x49c000404384ca 0x1260948000808b 0x2025c2770001 0x9a4000404d824a)) (q (w 0x14e1358000809f 0x202ac27f0001 0x9e4000405784de 0x176131800080b7) (w 0x202fc9470001 0x2bcc00040618146 0x196212800080c7 0x2033ca1d0001))))) (q (q (q (q (w 0x14340004069896a 0x1be5e2800080d7 0x2039c7510001 0xd3400040819812) (w 0x2262498000810f 0x2045ca4b0001 0x2414000408d92e2 0x25626b80008127)) (q (w 0x204ccd3f0001 0x2ac4000409b8a7a 0x27e1238000813b 0x2050c9b30001) (w 0x23a400040a3880e 0x2a66058000814f 0x2055c2d50001 0x147400040b18362))) (q (q (w 0x2ee5ee80008167 0x204bc0970001 0x151400040bd8a82 0x31e1d980008183) (w 0x2065c5590001 0x20fc00040cd8a72 0x1fe03f800081a3 0x206acb9d0001)) (q (w 0x21400040dd958a 0x37e4ff8000810b 0x205cc0b90001 0x50c00040e1841e) (w 0x39616f800081c7 0x2012c0250a4d 0x74c00040a5814a 0x63bf800081cf)))) (q (q (q (w 0x144a074c8c9074d 0x19a076c0e90712 0xde2077c1bf007e 0xa8a078c24d04a2) (w 0xe8c07780f381a2 0x34c15140ef8a2a 0x107207bc03f01eb 0x15c0c78329034a)) (q (w 0x3dc030c06101ba 0xa7407dc0ef019a 0x33e4676802281ff 0x27a467b8cb71826) (w 0x3ec07780ff1542 0x5843754023807e 0xfc01186c90dfe 0x4da011c06701f6))) (q (q (w 0x334030803f0ebe 0x34207dc02301de 0x8c05f8c9305c6 0x3dc02b80fb0e6a) (w 0x1d7c01d402381de 0x8c01f80ef8086 0x16c034809481f7 0xa8c02dc3a301a2)) (w 0x6981f6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139100167577754),(1,76171477306276167078764700),(2,131956496031856),(3,1080990365010223134),(5,76171476932414166826106910),(6,70730462414640762049085464),(8,12080971923),(10,1761313),(11,15705309290),(12,128657961541743),(13,1135030258782437467),(14,1135039063197663286),(15,70730646913613842355404934),(16,1917038),(17,614090803521236680988215722138),(18,136904231338014),(19,253),(20,711654509541335069),(22,1121519459027394591),(23,8892398124748231852202),(24,2072825),(25,12148170899),(26,12148170866),(27,1548469),(28,12685058205),(29,15704932462),(30,131956832059507),(31,1925291),(32,873796743262683250),(33,12013887643),(34,10537361547),(35,14027415695),(36,10671579283),(37,1548445),(38,10537361555),(39,12617924778),(40,37783433390990833203503133),(41,12617924762),(42,16980091037),(43,11946770586),(45,8855495627749069242483),(46,12684976283),(47,16443154602),(48,7637825838312288501874),(49,12617859219),(50,100065894031475),(51,16979935386),(52,5030631862445970890655463195492467),(53,1135039612819210406),(55,129207784554634),(56,5030594717292362003258135903584289),(57,15771943054),(59,1925315),(62,927828394523099279),(63,138554237567118),(64,914334089859023004),(65,14362787926),(66,136353334771832),(67,12685017256),(68,123157987180574),(69,139100369076378),(70,15235227818),(71,15704416366),(72,8671005656369453064326),(73,124805107114118),(74,846776797584769139),(75,846770199038492815),(76,1058470169863766172),(77,15772123290),(78,15772041370),(79,139104060088490),(80,11946664090),(81,16175161538),(82,15771844750),(83,15839617250),(84,129205636923568),(85,139104396075210),(87,1892466),(88,15771967630),(89,819748601005752435),(90,17594266599438),(91,1761394),(92,10537353330),(93,129207784554665),(94,12147966066),(95,999534),(96,12148097138),(97,16980582641),(99,1441945),(100,17594266632206),(101,8670843497642856595570),(102,126457730220171),(103,5030631863654896800303048160911447),(104,138554573152482),(105,1917051),(106,15771820167),(107,9298276037809067155484),(108,337599989572083012308192130208395701264471),(109,2031799),(110,12148097178),(111,106664104706182),(112,1761439),(113,15503450227),(114,1974506),(115,1058393744879124511),(116,12080988302),(117,67706487437940282522476577),(118,72844422256878546351030298),(119,1080992568865808539),(120,12416540825),(121,1135039062929588346),(122,16108044518),(123,16108011691),(124,128658297176186),(125,614090803521236680988215828638),(126,1139534415615557826),(128,711654512695975969),(130,1080990365010313246),(134,1008913529519079457),(136,1080990366620835894),(137,409845160357371926),(139,9150638986442740015159),(144,1080992563899260956),(145,1135039063197188207),(156,2039922),(169,1080992565644091446),(177,15705309280),(191,15101190289),(200,124804368777350),(202,873797843311214726),(209,1117024664687673455),(222,8634094157673425961071),(223,131957100691571),(225,942190),(230,1058472368484376715),(238,7718420571),(240,1008893188419813409),(265,623996742093032377857737351310),(266,819754100241612915),(281,252231819058208790),(310,15705333875),(326,15503540393),(334,131956832059514),(336,138549069201438),(337,131957100691578),(369,15235178610),(381,131957100494970),(382,53332220182560),(390,12081062056),(404,7637825843261164798098),(433,8188207211),(437,72544183072846247602348055),(439,810740302507901083),(442,2039918),(444,12080996520),(450,8670983143871089336523),(452,78617229123610),(461,1117019165787865203),(465,15436898419),(468,16711622832),(494,8634008563437687357575),(499,7896026148918587023386),(508,1013428127618662594),(518,12617941163),(527,76171182131329593450250374),(533,9003029042994028437618),(537,9297807598024261525520),(553,132503232209073),(562,8633778867209890963487),(577,40047740033817425005720157930313351337),(604,138554371817676),(605,1135039063265132714),(617,9335169526510873321587),(630,72846082657524706488975554),(634,74962403881174953736159346),(647,8892384605152250298575),(650,1007731),(655,15704481907),(667,119311374639250),(677,1053969871657287846),(707,131957099716698),(727,1080944184179867760),(732,711654513233231905),(739,127007485935751),(768,1053922586415644778),(783,15705358563),(803,2040035),(810,391843406298734618),(824,76171477306278366437310632),(829,138550679814198),(866,1117024664621293710),(870,129206509420683),(907,128658297176175),(922,131956832059503),(943,131957100691567),(951,1139543212648169641),(990,129207784136843),(994,1085491220020134095),(995,129207784038539),(1025,1139543212648317098),(1027,113810125045910),(1028,16174776504),(1045,1080992564033478686),(1065,1040445877024571527),(1069,132505983885488),(1076,118761685803158),(1088,13892837526),(1122,7600770212331275804806),(1129,138549069307934),(1146,72539792432471194164977686),(1147,131957100494959),(1152,13893132447),(1161,1384601),(1169,1035927981263011974),(1196,623996742093032377856596476104),(1203,129207784546474),(1211,124807925784691),(1217,1507473),(1223,109412078436487),(1227,130307229155533),(1249,1035927981665894568),(1253,1053956675907190982),(1261,391843406298734606),(1268,128653464657950),(1271,873795096142897298),(1280,562999986703556637),(1297,1139543211977072834),(1307,1053956125547028618),(1336,37783396492999086157029405),(1355,15704932475),(1360,128655075270710),(1387,11812544665),(1399,127005405561001),(1409,1008893188419747873),(1412,1117024664621293736),(1431,1049465171377447046),(1437,1080990369439408224),(1458,15705071739),(1465,1135039612953886896),(1477,183),(1495,138548666654744),(1504,9298280541963685331113),(1526,86871888846983),(1528,15235186856),(1545,1761403),(1547,4464630029828476837910),(1551,1085495068646301872),(1567,2039931),(1590,1049465169229775018),(1609,16913350779),(1656,139103456174248),(1692,1507497),(1731,8634112134683976319087),(1732,74962293200719307437891782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x7a405480c90111 0x3a425d8bf100b2 0x8c08780c1004e 0xf72034c06901f6) (w 0x18c020832900f2 0x1a41514041809e 0x1fc1c488d280d3 0x1a4087802701a6)) (q (w 0x9c07940698046 0x2c0a044c5150746 0x1fc03c806d0126 0x782049c02701a2) (w 0x304025810101d6 0x1a404480930082 0x1a601180cd01f6 0xf2044c7bd00dd))) (q (q (w 0x1a414e403d80d2 0x2a61c4807e8127 0x234c33d80b707cd 0x8c0878093004e) (w 0xf601e80690e6a 0x2a844f48c1307cd 0x244c5f84093817e 0x2240bc80c1175e)) (q (w 0x145406988d3007e 0x1a401e8027053a 0x9c00d40238046 0x6e01186eb1676) (w 0x20c0e180e70221 0x14541518515020a 0xf60ee862c8047 0x8e09c85190045)))) (q (q (q (w 0x196044806500dd 0x92011c0230035 0x8e00d8023005a 0x8c59d83750035) (w 0xc41d180d08037 0x11c3b740238272 0x2ac04f8bf101d2 0x9601f8803095a)) (q (w 0x7c403f804709c9 0x43c054402d805e 0x1a6051801a805f 0x392032c3a300c9) (w 0x2dca00dc01b00d2 0x21c404406998da 0x1be0f88bc10752 0x65200dcb8b0035))) (q (q (w 0xe6a043c045009a 0x7a04fc01b01c2 0x1ec0668a37131e 0x1d405240a981c2) (w 0x2202055c1cd0196 0x6c03d892301aa 0xd45f840cb807e 0x2c403f8cf1009e)) (q (w 0x32c044819100ea 0xfc0e680ab0092 0x2a4024c09f0036 0x34c02480f90036) (w 0x35404840498092 0x1d603d816d0152 0x7a024c0db0091 0x201c0528a370056))))) (q (q (q (q (w 0xae070807b019a 0xae01580650155 0x4e200dc0750035 0x3e400d804900ca) (w 0x146c0248c3f0036 0xe141cd401b8092 0x307a024c5650872 0x344229807b98da)) (q (w 0x29c06e80470092 0x29404e809b094e 0x11e1d1803f00ca 0x12628a801b0546) (w 0x13b44e582cd01f9 0x124048c35509a6 0x3e400d80470736 0x26e00d80470a2a))) (q (q (w 0x2cbc25c850f132d 0x76c0eb806b09c6 0xd541098d8900f2 0x26c00d80470092) (w 0x6c023851501f2 0x1a60f8806880d7 0x11c035804900ce 0xd404540478036)) (q (w 0x1ae2418c1e8093 0x1ac38b803f0041 0xfc024837903da 0x11c00d80f7016e) (w 0x19c403580f88093 0x3e2035cc930036 0x324c03581d70426 0xfc07b80b70092)))) (q (q (q (w 0x182024c0470036 0xc3417180bb0f8e 0x124052805701ba 0x334030408b808e) (w 0x22e04580f480c3 0xb8c05d81bd0041 0x22c22989c3016e 0x12406e805700c2)) (q (w 0xfc0df4047808e 0x75c42d89588093 0x143c10982cd0f8a 0xd541cd80911b12) (w 0x3e401f801b0092 0xe6a024c03f0a3e 0x259c02d835507f2 0xe6a02dc3a30036))) (q (q (w 0x6fc034801b0122 0x3e2024c04900b6 0x12628a804900ca 0xbe0238027005d) (w 0x1a606081e906dd 0x9c01780070541 0x13c01c8002800f 0x9403d80ed006a)) (q (w 0x43c00d803f000e 0x7a001c049008e 0x3bc023400797da 0x288c00d401f8006) (w 0x84c0eb806a804b 0x6c00f80b7004a 0x24a00fc0030092 0xc023810f0ebe)))))) (q (q (q (q (q (w 0x2b429b87c4804b 0xd402f84f50856 0x9403d80b701da 0x6c001861f003e) (w 0xe0248047021e 0x260c0f4807d13dd 0x1fc060808d17e2 0x11c0448027007e)) (q (w 0x24a00fc0030092 0x43c001801f0e2e 0x16c0324003808e 0x34e45f8401f807e) (w 0x34401f80c1011a 0x7e00f80270146 0x961bc89130b71 0x18405e80b902fe))) (q (q (w 0xbe024801b0006 0x10340eb8071000d 0x5fc00a805d0532 0x31c2dc40078036) (w 0x1c020804b00d2 0x124017801b02fe 0xe00f8003019a 0xc003c7170041)) (q (w 0x19c0164003803e 0xfc01184a7014e 0xa8a00ac3a30006 0xc010c03100de) (w 0xc09c80150a3e 0xfc28f8020802b 0x30c03740218006 0x2240f8807a805b)))) (q (q (q (w 0x6fc00dc01b0046 0xc00a83a30042 0xe8c010801b005a 0xc09c80150006) (w 0x1a00ac0750007 0x3e2003c015003e 0xac0014015802a 0x6c03a80888037)) (q (w 0xe00380030c8e 0x1c0018c3f0029 0x27401d40039716 0x58c06c80be800f) (w 0x2742918083152e 0x44c09040158006 0x3406b40018002 0x40918a01182e))) (q (q (w 0xdac2c384bd06e6 0x20c00381a31056 0x1404e80030a46 0xdc0124001802a) (w 0x40bf80530142 0x1b1423a4001802a 0x6ac16c80790672 0x9b400080df000f)) (q (w 0xc057809d0006 0x447b803a8003 0x152a000c057013a 0x1e442981971612) (w 0x37c10a81ab05b2 0x23a006c03f0006 0x12f447a4015807e 0x5e0b18017019e))))) (q (q (q (q (w 0x2b5c25e81170465 0xde40f48017000a 0x20ac1b5800d0066 0x148c041801502a6) (w 0xfc001800103f6 0x2bc01f851f05f6 0x4405940018006 0x16001828d01ba)) (q (w 0x39400180af0002 0xc0578005007e 0x16415803c8003 0x9c00286550039) (w 0xfc00185230106 0x16e2006c001021e 0x58c0bf829701e2 0x9c06b8029007e))) (q (q (w 0xc00380df009a 0xbec01f826d00ba 0x40218a97001a 0xfc0724007807e) (w 0x1e00180af000e 0x65420f80550129 0xcea006c04d008a 0x25c040832912ee)) (q (w 0x5604c804f00c6 0x4b414680370021 0x9c25d846d0d9a 0xc2e3800d002a) (w 0x5600380010023 0x2bbc0f588c50161 0x6e01b8bf0802f 0x1c00a80170112)))) (q (q (q (w 0x1ca00bc0030002 0x3400b809708de 0x5404480070006 0x324005400d8002) (w 0x9c025804f03f6 0x79402c85230106 0xc00681ab17da 0x2e0038001021e)) (q (w 0x171c30083630b5d 0x3602680450a3e 0x19dc33f8a710cd9 0x35c00286550cf2) (w 0x148c041800d004e 0x40878003010a 0x147c17d800b000e 0x394051800b8016))) (q (q (w 0x12c04a400b8016 0x1442ec400d810e 0x172421984650ba6 0x140b1817302fe) (w 0x147c00680d70052 0x171c01380850022 0x400580070006 0x23400d82968003)) (q (w 0xc013828d01a2 0x417d4005800e 0x392000c0050a3e 0xc05780010146) (w 0xc28b80030a4a 0xc07180ae8003 0xe00480018002 0x2002c2a70001))))))) (q (q (q (w 0x4c0004007801e 0x2e15480008013 0x2d94006c0770001 0x1314007c0bf0002) (w 0x434f800d0d6a 0x4e00089010023 0x2c002833b0021 0x440028332802b)) (q (w 0x189c00040058016 0x16400a400b8026 0x540368010802f 0x1619e80048023) (w 0x2d41d780c510d1 0x408686ab05fa 0x4c00280170016 0x276c33340058022))) (q (q (w 0x1a8c0078d870a4a 0x5c005810d000a 0x3400180070002 0xe00980110012) (w 0xc00680190001 0x1e 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h80 h86 h87 h95 h96 h109 h123 h128 h136
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2577931 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1262,Z2369,Z3942⟩,⟨Z382,(R u96 Z1538 96),Z2691,Z4051⟩,⟨Z611,Z1881,Z2992,Z4137⟩,⟨Z792,(R u98 Z2145 98),(R u63 Z3246 63),Z792⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1323 82),(R u63 Z2398 63),Z3964⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2748 u119 119) u125 125),Z4081⟩,⟨Z646,Z1962,(R u127 (R u123 Z3057 123) 127),Z4158⟩,⟨(R Z940 u23 23),Z2200,Z3553,(R Z940 u23 23)⟩⟩,⟨⟨(R u65 Z227 65),Z1394,(R (R Z2487 u80 80) u128 128),Z3984⟩,⟨(R Z509 u66 66),(R u98 Z1742 98),(R u63 Z2814 63),Z4101⟩,⟨Z704,Z2020,(R Z3123 u128 128),Z704⟩,⟨(R u82 Z1011 82),Z2253,Z3902,(R u82 Z1011 82)⟩⟩,⟨⟨(R u87 Z329 87),Z1478,(R (R Z2619 u59 59) u179 179),Z4016⟩,⟨Z551,(R u34 Z1815 34),(R (R Z2907 u119 119) u128 128),Z4119⟩,⟨(R Z750 u143 143),Z2054,Z3220,(R Z750 u143 143)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2282,Z3923,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1271,Z2375,Z3949⟩,⟨Z391,(R Z1551 u86 86),Z2696,(R Z4055 u109 109)⟩,⟨Z615,(R u98 Z1932 98),Z3004,Z4142⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2157 98),(R u63 Z3267 63),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1331 82),Z2435,Z3969⟩,⟨(R u65 Z447 65),(R u98 (R u65 Z1692 65) 98),Z2753,Z4085⟩,⟨Z656,(R Z1984 u167 167),(R u123 Z3068 123),Z4162⟩,⟨(R u87 Z961 87),(R u123 Z2212 123),Z3637,(R u87 Z961 87)⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1426 96),Z2537,Z3992⟩,⟨Z519,Z1763,(R Z2829 u23 23),Z4105⟩,⟨Z716,Z2031,(R u63 Z3128 63),Z716⟩,⟨(R u87 Z1063 87),Z2257,(R Z3908 u109 109),(R u87 Z1063 87)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z1495 u95 95) u125 125),(R u123 Z2629 123),Z4038⟩,⟨Z559,(R u98 Z1829 98),Z2919,Z4123⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2059,(R (R Z3225 u125 125) u128 128),(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R Z2302 u173 173),Z3928,(R u96 (R u87 Z1213 87) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1282,(R Z2379 u109 109),Z3954⟩,⟨(R Z400 u80 80),(R u96 Z1643 96),Z2706,Z4059⟩,⟨Z621,(R u98 Z1942 98),Z3016,Z4148⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2163 98),Z3317,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z175,(R (R Z1363 u59 59) u155 155),(R Z2459 u176 176),Z3974⟩,⟨(R Z484 u2 2),(R u98 Z1730 98),Z2787,Z4092⟩,⟨(R Z668 u109 109),Z1997,(R (R Z3094 u59 59) u188 188),Z4166⟩,⟨(R u82 Z997 82),Z2224,Z3823,(R u82 Z997 82)⟩⟩,⟨⟨Z275,(R u96 Z1437 96),(R u98 (R u82 Z2577 82) 98),Z4000⟩,⟨Z541,Z1779,(R Z2881 u184 184),Z4110⟩,⟨(R Z720 u80 80),Z2042,(R u63 Z3138 63),(R Z720 u80 80)⟩,⟨(R Z1074 u86 86),Z2266,Z3913,(R Z1074 u86 86)⟩⟩,⟨⟨Z341,Z1500,Z2636,Z4042⟩,⟨Z564,(R u98 Z1839 98),(R (R Z2935 u59 59) u185 185),(R Z4128 u109 109)⟩,⟨Z778,Z2065,(R u63 Z3234 63),Z778⟩,⟨(R u96 (R u87 Z1217 87) 96),Z2332,Z3933,(R u96 (R u87 Z1217 87) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1297 18),(R u63 Z2390 63),Z3958⟩,⟨(R Z405 u80 80),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2733,Z4063⟩,⟨Z632,(R u98 Z1949 98),(R u127 (R u123 Z3050 123) 127),Z4154⟩,⟨(R u82 Z909 82),(R (R Z2193 u59 59) u171 171),Z3417,(R u82 Z909 82)⟩⟩,⟨⟨(R Z193 u66 66),(R u123 Z1376 123),(R (R Z2482 u111 111) u128 128),Z3978⟩,⟨Z492,(R u98 Z1736 98),(R Z2804 u86 86),Z4096⟩,⟨Z674,(R (R Z2009 u111 111) u119 119),(R u123 Z3106 123),Z674⟩,⟨(R u82 Z1007 82),Z2233,Z3896,(R u82 Z1007 82)⟩⟩,⟨⟨Z300,Z1447,Z2594,Z4008⟩,⟨Z545,Z1791,Z2898,(R Z4114 u109 109)⟩,⟨(R Z745 u143 143),Z2047,(R Z3198 u190 190),(R Z745 u143 143)⟩,⟨(R u87 Z1161 87),Z2271,Z3917,(R u87 Z1161 87)⟩⟩,⟨⟨(R u87 Z345 87),(R u96 Z1530 96),Z2652,Z4046⟩,⟨Z593,Z1854,(R Z2963 u125 125),(R Z4132 u109 109)⟩,⟨Z784,(R Z2112 u109 109),(R u63 Z3239 63),Z784⟩,⟨(R u96 Z1228 96),Z2341,Z3937,(R u96 Z1228 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1264,Z2370,Z3944⟩,⟨Z383,(R u96 Z1539 96),Z2692,Z4052⟩,⟨(R Z612 u80 80),Z1894,Z2997,Z4138⟩,⟨Z795,(R u98 Z2148 98),(R (R u63 (R Z3247 u59 59) 63) u191 191),Z795⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1325 82),(R u63 Z2399 63),Z3965⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1668 1) 34),(R Z2749 u119 119),Z4082⟩,⟨Z647,(R Z1979 u167 167),(R u127 (R u123 Z3061 123) 127),Z4159⟩,⟨(R u87 Z948 87),(R u123 Z2204 123),Z3560,(R u87 Z948 87)⟩⟩,⟨⟨(R u65 Z231 65),Z1404,Z2488,Z3985⟩,⟨(R Z510 u66 66),(R u98 (R Z1745 u66 66) 98),(R u63 Z2817 63),Z4102⟩,⟨Z705,Z2021,(R u63 Z3125 63),Z705⟩,⟨(R u82 Z1012 82),Z2254,Z3905,(R u82 Z1012 82)⟩⟩,⟨⟨Z331,Z1481,(R (R Z2620 u59 59) u179 179),Z4034⟩,⟨Z555,(R u98 Z1826 98),(R (R Z2909 u119 119) u128 128),Z4120⟩,⟨Z761,Z2055,Z3222,Z761⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R Z2297 u173 173),Z3924,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1273,(R Z2376 u109 109),Z3950⟩,⟨Z392,(R u63 Z1566 63),Z2697,Z4056⟩,⟨(R Z616 u80 80),(R u98 Z1936 98),Z3010,Z4143⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2158 98),(R u63 Z3269 63),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1332 82),(R Z2456 u176 176),Z3970⟩,⟨(R u65 Z449 65),(R u98 (R u65 Z1694 65) 98),Z2755,Z4086⟩,⟨Z658,Z1985,Z3071,Z4163⟩,⟨(R u87 Z962 87),(R u123 Z2216 123),Z3670,(R u87 Z962 87)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1427 96),Z2538,Z3994⟩,⟨Z522,Z1764,Z2859,Z4107⟩,⟨Z717,Z2039,(R u63 Z3135 63),Z717⟩,⟨(R u87 Z1064 87),Z2258,Z3909,(R u87 Z1064 87)⟩⟩,⟨⟨Z335,(R (R Z1496 u95 95) u125 125),Z2630,Z4039⟩,⟨Z561,(R u98 Z1836 98),Z2922,(R Z4124 u109 109)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2060,(R (R Z3226 u125 125) u128 128),(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R u87 Z1214 87),Z2329,Z3929,(R u87 Z1214 87)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1283,(R Z2380 u109 109),Z3955⟩,⟨(R Z401 u80 80),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R Z2722 u181 181),Z4060⟩,⟨Z622,(R u98 Z1943 98),Z3017,Z4150⟩,⟨(R u82 Z901 82),Z2166,Z3318,(R u82 Z901 82)⟩⟩,⟨⟨Z184,(R (R Z1364 u59 59) u155 155),(R Z2460 u176 176),Z3975⟩,⟨Z486,(R u98 Z1731 98),Z2793,Z4093⟩,⟨(R Z669 u109 109),(R (R Z2005 u111 111) u119 119),(R (R Z3096 u59 59) u188 188),Z4167⟩,⟨(R u82 Z998 82),Z2228,Z3848,(R u82 Z998 82)⟩⟩,⟨⟨Z288,(R u96 Z1438 96),(R u98 (R u82 Z2583 82) 98),Z4004⟩,⟨Z542,Z1781,(R Z2883 u184 184),Z4111⟩,⟨(R Z721 u80 80),Z2043,(R u63 Z3139 63),(R Z721 u80 80)⟩,⟨(R u18 Z1082 18),Z2267,Z3914,(R u18 Z1082 18)⟩⟩,⟨⟨(R u87 Z342 87),Z1510,(R u123 Z2640 123),Z4043⟩,⟨Z565,(R u98 Z1840 98),(R (R Z2938 u59 59) u185 185),(R Z4129 u109 109)⟩,⟨Z779,Z2076,(R u63 Z3235 63),Z779⟩,⟨(R u87 Z1218 87),Z2333,Z3934,(R u87 Z1218 87)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1316 82),(R u63 Z2392 63),Z3959⟩,⟨Z406,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2736,Z4064⟩,⟨Z633,(R u98 Z1950 98),(R u127 (R u123 Z3051 123) 127),Z4155⟩,⟨(R u82 Z914 82),(R (R Z2195 u59 59) u171 171),Z3418,(R u82 Z914 82)⟩⟩,⟨⟨(R u1 Z200 1),(R u123 Z1377 123),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3979⟩,⟨Z497,(R u98 Z1737 98),(R Z2805 u86 86),Z4098⟩,⟨Z675,(R (R Z2010 u111 111) u119 119),(R u123 Z3107 123),Z675⟩,⟨(R u82 Z1008 82),Z2242,Z3897,(R u82 Z1008 82)⟩⟩,⟨⟨Z307,(R Z1470 u157 157),Z2613,Z4010⟩,⟨Z546,Z1794,Z2901,Z4115⟩,⟨(R Z747 u143 143),Z2051,(R Z3199 u190 190),(R Z747 u143 143)⟩,⟨(R u87 Z1167 87),Z2272,Z3918,(R u87 Z1167 87)⟩⟩,⟨⟨(R u87 Z346 87),Z1532,Z2678,Z4047⟩,⟨Z594,Z1866,Z2965,Z4134⟩,⟨Z786,(R Z2115 u109 109),(R u63 Z3240 63),Z786⟩,⟨Z1235,Z2345,Z3938,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1267,Z2371,Z3945⟩,⟨Z385,(R u96 Z1542 96),Z2693,Z4053⟩,⟨(R Z613 u80 80),(R Z1900 u109 109),Z2998,Z4139⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2152 98),(R u63 Z3265 63),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1328 82),(R u63 Z2401 63),Z3967⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2750 u119 119) u125 125),(R Z4083 u109 109)⟩,⟨Z650,(R Z1982 u167 167),(R u127 (R u123 Z3062 123) 127),Z4160⟩,⟨(R u87 Z949 87),(R u123 Z2206 123),Z3613,(R u87 Z949 87)⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1421 96),Z2499,Z3986⟩,⟨Z512,Z1746,(R u63 Z2820 63),Z4103⟩,⟨Z707,Z2026,(R u63 Z3126 63),Z707⟩,⟨Z1023,Z2255,Z3906,Z1023⟩⟩,⟨⟨(R u87 Z332 87),Z1490,Z2623,Z4036⟩,⟨Z556,(R u98 Z1827 98),(R (R Z2910 u119 119) u128 128),Z4121⟩,⟨(R (R Z771 u80 80) u95 95),Z2056,Z3223,(R (R Z771 u80 80) u95 95)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R Z2299 u173 173),Z3926,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1274,(R Z2377 u109 109),(R Z3951 u109 109)⟩,⟨Z395,(R u63 Z1569 63),Z2699,Z4057⟩,⟨(R Z617 u80 80),(R u98 Z1937 98),Z3013,Z4144⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2160 98),(R u63 Z3270 63),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1341,(R Z2457 u176 176),(R Z3971 u109 109)⟩,⟨(R u65 Z450 65),(R u98 (R u65 Z1695 65) 98),Z2781,Z4090⟩,⟨(R Z666 u109 109),Z1988,(R (R Z3092 u59 59) u188 188),Z4164⟩,⟨Z967,(R Z2218 u111 111),Z3756,Z967⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1432 96),Z2539,Z3996⟩,⟨Z531,Z1777,Z2862,Z4108⟩,⟨(R Z718 u80 80),Z2040,(R u63 Z3136 63),(R Z718 u80 80)⟩,⟨(R u87 Z1065 87),Z2261,Z3911,(R u87 Z1065 87)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z1497 u95 95) u125 125),(R u123 Z2634 123),(R Z4040 u109 109)⟩,⟨Z562,(R u98 Z1837 98),(R (R Z2933 u59 59) u185 185),(R Z4126 u109 109)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2063,(R (R Z3227 u125 125) u128 128),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R u87 Z1215 87),Z2330,(R Z3930 u109 109),(R u87 Z1215 87)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1285,(R u63 Z2385 63),Z3956⟩,⟨(R Z403 u80 80),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z2726 u181 181),Z4061⟩,⟨Z628,(R u98 Z1944 98),(R u127 (R u123 Z3045 123) 127),Z4152⟩,⟨(R u82 Z903 82),Z2170,Z3325,(R u82 Z903 82)⟩⟩,⟨⟨Z187,(R (R Z1366 u59 59) u155 155),(R Z2461 u176 176),Z3976⟩,⟨Z489,(R u98 Z1732 98),(R Z2801 u86 86),Z4094⟩,⟨(R Z670 u109 109),(R Z2006 u111 111),(R u123 Z3101 123),(R Z670 u109 109)⟩,⟨(R u82 Z999 82),Z2229,Z3866,(R u82 Z999 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u96 Z1439 96),(R u98 (R u82 Z2586 82) 98),Z4006⟩,⟨Z543,Z1789,(R Z2884 u184 184),Z4112⟩,⟨(R Z723 u80 80),Z2045,(R u63 Z3140 63),(R Z723 u80 80)⟩,⟨(R u87 Z1156 87),Z2268,Z3915,(R u87 Z1156 87)⟩⟩,⟨⟨(R u87 Z343 87),(R u96 Z1527 96),(R Z2643 u119 119),Z4044⟩,⟨(R Z588 u140 140),(R u98 Z1841 98),(R u123 Z2940 123),(R Z4130 u109 109)⟩,⟨Z781,Z2077,(R u63 Z3236 63),Z781⟩,⟨(R u96 Z1225 96),Z2336,Z3935,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1319 82),(R u63 Z2394 63),Z3960⟩,⟨(R u1 Z414 1),Z1659,Z2745,Z4079⟩,⟨Z634,Z1958,(R u127 (R u123 Z3055 123) 127),Z4156⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),(R (R Z2196 u59 59) u171 171),Z3505,(R (R u82 (R Z916 u66 66) 82) u86 86)⟩⟩,⟨⟨(R u65 Z221 65),(R u123 Z1387 123),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3980⟩,⟨Z498,(R u98 Z1739 98),(R u63 Z2808 63),Z4099⟩,⟨(R Z695 u142 142),Z2011,Z3111,(R Z695 u142 142)⟩,⟨(R u82 Z1009 82),Z2250,Z3899,(R u82 Z1009 82)⟩⟩,⟨⟨Z309,(R Z1471 u157 157),(R (R Z2615 u59 59) u179 179),Z4012⟩,⟨Z547,Z1795,Z2904,Z4117⟩,⟨(R Z748 u143 143),Z2052,(R Z3200 u190 190),(R Z748 u143 143)⟩,⟨(R (R u87 Z1176 87) u95 95),Z2273,Z3919,(R (R u87 Z1176 87) u95 95)⟩⟩,⟨⟨Z348,Z1533,Z2679,Z4048⟩,⟨Z599,Z1867,Z2966,Z4135⟩,⟨Z788,(R Z2116 u109 109),(R u63 Z3244 63),Z788⟩,⟨Z1248,Z2367,Z3939,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1268,Z2374,Z3948⟩,⟨Z386,Z1545,Z2695,Z4054⟩,⟨(R Z614 u80 80),(R Z1903 u109 109),Z3003,Z4140⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2154 98),(R u63 Z3266 63),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1329 82),(R u63 Z2402 63),Z3968⟩,⟨(R u65 Z446 65),(R u98 (R u65 Z1689 65) 98),(R (R Z2752 u119 119) u125 125),(R Z4084 u109 109)⟩,⟨Z652,(R Z1983 u167 167),(R u127 (R u123 Z3063 123) 127),Z4161⟩,⟨(R u87 Z950 87),Z2211,Z3632,(R u87 Z950 87)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1425 96),Z2525,Z3991⟩,⟨Z518,Z1751,(R u63 Z2823 63),(R Z4104 u109 109)⟩,⟨Z714,Z2029,(R u63 Z3127 63),Z714⟩,⟨(R Z1046 u23 23),Z2256,Z3907,(R Z1046 u23 23)⟩⟩,⟨⟨Z333,(R Z1494 u95 95),(R u123 Z2628 123),Z4037⟩,⟨Z557,(R u98 Z1828 98),Z2912,Z4122⟩,⟨(R (R Z772 u80 80) u111 111),Z2057,(R (R Z3224 u125 125) u128 128),(R (R Z772 u80 80) u111 111)⟩,⟨Z1182,(R Z2300 u173 173),Z3927,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1280,(R Z2378 u109 109),Z3952⟩,⟨Z398,(R u63 Z1572 63),Z2700,Z4058⟩,⟨Z618,(R u98 Z1938 98),Z3015,Z4146⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2161 98),(R u63 Z3272 63),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z139,Z1347,(R Z2458 u176 176),Z3972⟩,⟨Z455,(R u34 (R Z1729 u2 2) 34),Z2782,Z4091⟩,⟨(R Z667 u109 109),Z1991,(R (R Z3093 u59 59) u188 188),Z4165⟩,⟨(R u18 Z972 18),Z2223,Z3818,(R u18 Z972 18)⟩⟩,⟨⟨Z262,(R u96 Z1433 96),(R u34 (R u18 Z2561 18) 34),(R Z3998 u109 109)⟩,⟨Z539,Z1778,(R Z2880 u184 184),Z4109⟩,⟨(R Z719 u80 80),Z2041,(R u63 Z3137 63),(R Z719 u80 80)⟩,⟨Z1069,Z2262,Z3912,Z1069⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z1499 u95 95) u125 125),(R u123 Z2635 123),Z4041⟩,⟨Z563,(R u98 Z1838 98),(R (R Z2934 u59 59) u185 185),(R Z4127 u109 109)⟩,⟨(R (R Z776 u95 95) u111 111),Z2064,(R u63 Z3232 63),(R (R Z776 u95 95) u111 111)⟩,⟨(R u96 (R u87 Z1216 87) 96),Z2331,Z3931,(R u96 (R u87 Z1216 87) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1286,(R u63 Z2388 63),Z3957⟩,⟨(R Z404 u80 80),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2732,Z4062⟩,⟨Z630,(R u98 Z1948 98),(R u127 (R u123 Z3049 123) 127),Z4153⟩,⟨(R u82 Z907 82),(R (R Z2191 u59 59) u171 171),Z3412,(R u82 Z907 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1367 u59 59) u155 155),Z2472,Z3977⟩,⟨Z491,(R u98 Z1735 98),(R Z2802 u86 86),Z4095⟩,⟨Z671,(R (R Z2008 u111 111) u119 119),(R u123 Z3105 123),Z671⟩,⟨(R u82 Z1000 82),Z2230,Z3895,(R u82 Z1000 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1444,(R u98 (R u82 Z2587 82) 98),Z4007⟩,⟨Z544,Z1790,Z2897,Z4113⟩,⟨Z724,Z2046,Z3177,Z724⟩,⟨(R u87 Z1158 87),Z2270,Z3916,(R u87 Z1158 87)⟩⟩,⟨⟨Z344,(R u96 Z1529 96),Z2647,Z4045⟩,⟨(R Z590 u140 140),Z1852,(R u123 Z2953 123),(R Z4131 u109 109)⟩,⟨Z782,Z2094,(R u63 Z3238 63),Z782⟩,⟨(R u96 Z1226 96),Z2339,Z3936,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1322 82),(R u63 Z2396 63),Z3962⟩,⟨(R u65 Z434 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2747 u119 119) u125 125),Z4080⟩,⟨Z645,Z1961,(R u127 (R u123 Z3056 123) 127),Z4157⟩,⟨Z917,(R u123 Z2199 123),Z3525,Z917⟩⟩,⟨⟨(R u65 Z225 65),(R Z1388 u95 95),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3983⟩,⟨Z504,(R u98 Z1740 98),(R u63 Z2811 63),Z4100⟩,⟨Z703,Z2019,Z3113,Z703⟩,⟨(R u82 Z1010 82),Z2252,Z3901,(R u82 Z1010 82)⟩⟩,⟨⟨Z328,(R Z1473 u157 157),(R (R Z2616 u59 59) u179 179),Z4014⟩,⟨Z550,Z1796,(R (R Z2906 u119 119) u128 128),Z4118⟩,⟨(R Z749 u143 143),Z2053,(R Z3201 u190 190),(R Z749 u143 143)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2274,Z3921,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩,⟨⟨Z353,Z1536,Z2680,Z4049⟩,⟨Z607,Z1875,Z2990,Z4136⟩,⟨Z790,(R u34 Z2137 34),(R u63 Z3245 63),Z790⟩,⟨Z1260,Z2368,Z3940,Z1260⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
