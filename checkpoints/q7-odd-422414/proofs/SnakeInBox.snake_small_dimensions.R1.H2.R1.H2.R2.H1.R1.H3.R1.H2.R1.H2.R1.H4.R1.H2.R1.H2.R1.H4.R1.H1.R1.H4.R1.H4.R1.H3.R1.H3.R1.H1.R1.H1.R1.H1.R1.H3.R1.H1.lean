import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2573844 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 132503030849709) (lf 4353854988144777674774) (lf 1007711)) (node (lf 927837190414786694) (lf 31339772715033) (lf 794719) (lf 123155503644696)) (node (lf 102814874558603) (lf 4722659249834531618848) (lf 15772246187) (lf 123158187999296)) (node (lf 127005875364007) (lf 15906480269) (lf 136905641320661) (lf 127005875364007))) (node (node (lf 7305658333200028598407) (lf 8855301943827497320592) (lf 66526963769417) (lf 3162371)) (node (lf 10134659219) (lf 846779546229620890) (lf 123709823844560) (lf 131951865233436)) (node (lf 6936696433977169445004) (lf 56630687883271) (lf 139104127393965) (lf 126458199326806)) (node (lf 58827831894059) (lf 53331750412305) (lf 7986896999) (lf 58827831894059))) (node (node (lf 10403045515) (lf 133603213598867) (lf 136904298930377) (lf 3195205)) (node (lf 954862087250813074) (lf 106115557187741) (lf 531481937547149350) (lf 100067235512366)) (node (lf 53330676293649) (lf 13490512009) (lf 1080992568866095278) (lf 138553901154406)) (node (lf 11879686315) (lf 132506252353681) (lf 16712106200) (lf 11879686315))) (node (node (lf 774704907479523466) (lf 31339772796967) (lf 8389369885) (lf 105562780467216)) (node (lf 84122774184073) (lf 9298010295745849426076) (lf 136905372803273) (lf 131953610063926)) (node (lf 160532187676712) (lf 128656552321162) (lf 134706483716307) (lf 160532187676712)) (node (lf 11879702695) (lf 133055269986450) (lf 4722929499901061201980) (lf 11879702695)))) (node (node (node (lf 9799024774) (lf 106114751783057) (lf 118211661586583) (lf 778303)) (node (lf 2951695242168969052168) (lf 66524279119897) (lf 778319) (lf 136349643374616)) (node (lf 102265051635850) (lf 12953551008) (lf 62129722712141) (lf 133053792796736)) (node (lf 1035927981531652230) (lf 423382350740144142) (lf 139104933028053) (lf 1035927981531652230))) (node (node (lf 110511187370119) (lf 63225878454323) (lf 123709622509781) (lf 3178789)) (node (lf 12013723795) (lf 102816283967642) (lf 1013430876934635680) (lf 1490998)) (node (lf 8117414155484147122316) (lf 118210990497927) (lf 1135037413930401964) (lf 136353804124246)) (node (lf 102816082665643) (lf 114912858316945) (lf 7986798647) (lf 102816082665643))) (node (node (lf 13624369291) (lf 1089973376486105234) (lf 8265118743802991411352) (lf 3318163)) (node (lf 100615582834835) (lf 103916399599773) (lf 128108608643239) (lf 123156980039726)) (node (lf 123705863938201) (lf 15638143177) (lf 16175177905) (lf 138554169589866)) (node (lf 11879686285) (lf 8855446076609906933904) (lf 8389615723) (lf 11879686285))) (node (node (lf 43431850270727) (lf 4353710855362368028694) (lf 139103322218709) (lf 126453501706256)) (node (lf 119307280507017) (lf 4362592303) (lf 1117024664621465800) (lf 105565599039546)) (node (lf 12081004712) (lf 5167996941) (lf 134156727894226) (lf 12081004712)) (node (lf 1450033) (lf 16443416787) (lf 139104664395965) (lf 1450033)))) (node (node (node (lf 11208302727) (lf 132504104607917) (lf 118761685827734) (lf 8658067553)) (node (lf 7674566190327676371080) (lf 4501284810151336230954) (lf 4722803383716721393744) (lf 100066027552796)) (node (lf 103914386186389) (lf 1679561) (lf 62129722466349) (lf 123159127523406)) (node (lf 11342766217) (lf 14027448463) (lf 1135043461982863540) (lf 11342766217))) (node (node (lf 900803498022609030) (lf 102816619602099) (lf 136904298930391) (lf 3162407)) (node (lf 14161436819) (lf 35738222026781) (lf 133606435250403) (lf 1753174)) (node (lf 35736342732825) (lf 963883583378350214) (lf 1974479) (lf 131956428636256)) (node (lf 102816082649227) (lf 123709085573265) (lf 66528440164409) (lf 102816082649227))) (node (node (lf 42334217707533) (lf 12685058227) (lf 549490837760393290) (lf 3187075)) (node (lf 118209782161559) (lf 139101174472885) (lf 15504007335) (lf 138550143057966)) (node (lf 106113677861009) (lf 1663051) (lf 132507057660081) (lf 136355683172466)) (node (lf 8707709976289488486540) (lf 7718199315) (lf 1007731) (lf 8707709976289488486540))) (node (node (lf 113809185431691) (lf 12282380454) (lf 139103322218653) (lf 138548129792016)) (node (lf 7969714099905612644488) (lf 1581121) (lf 549498535348551754) (lf 126456320278586)) (node (lf 10846928735012546469894) (lf 14832738507) (lf 133605831098546) (lf 10846928735012546469894)) (node (lf 26941189333009) (lf 14564368533) (lf 139104597278908) (lf 26941189333009)))) (node (node (node (lf 13355835527) (lf 132503030800529) (lf 53332287348761) (lf 8658034753)) (node (lf 7674638256168252833928) (lf 103916399648939) (lf 123709890961617) (lf 117658213859356)) (node (lf 103914386137229) (lf 1630279) (lf 139104127639725) (lf 133054732320846)) (node (lf 15637749897) (lf 1712209) (lf 8121147507) (lf 15637749897))) (node (node (lf 9597722763) (lf 133603213615283) (lf 136903762043033) (lf 3309867)) (node (lf 117108257235091) (lf 68723839311917) (lf 1892455) (lf 1966192)) (node (lf 53330676293661) (lf 4899528713) (lf 1925295) (lf 128658296356966)) (node (lf 1053937981860438154) (lf 132505178579089) (lf 4722911483302723125304) (lf 1053937981860438154))) (node (node (lf 112710479093899) (lf 16443220149) (lf 1810525) (lf 1179664)) (node (lf 963853893275631750) (lf 139100905971869) (lf 66528037642343) (lf 117659958689846)) (node (lf 864779649611399312) (lf 113813212455051) (lf 4501537042520553046098) (lf 864779649611399312)) (node (lf 279249568330465294) (lf 133605092909203) (lf 1007675) (lf 279249568330465294))) (node (node (lf 113811198697611) (lf 100617260679318) (lf 1008927826794610844) (lf 102264782405656)) (node (lf 972865490711117960) (lf 4722659250934311747632) (lf 15906726115) (lf 136351925076026)) (node (lf 100616656707719) (lf 15906513101) (lf 66528306159669) (lf 100616656707719)) (node (lf 62126769446953) (lf 9003002018649834406036) (lf 1056887) (lf 62126769446953))))) (node (node (node (node (lf 1138823) (lf 106114751783081) (lf 119311441748167) (lf 1007679)) (node (lf 927837190347636870) (lf 66524279136281) (lf 6510338135) (lf 126454038577176)) (node (lf 837755303000948874) (lf 106115557105825) (lf 1062978719843958954) (lf 126456722931776)) (node (lf 127005875298439) (lf 8707854109071898132620) (lf 136905641320629) (lf 127005875298439))) (node (node (lf 84122371432583) (lf 8855301943827497287824) (lf 53332287234073) (lf 3285391)) (node (lf 10403094675) (lf 103366643826858) (lf 123709823844512) (lf 136349911810076)) (node (lf 8117288054694580748428) (lf 118211393167559) (lf 1135039063399416012) (lf 128657222615126)) (node (lf 58827026554891) (lf 62127843434513) (lf 7986896983) (lf 58827026554891))) (node (node (lf 11476787339) (lf 837769598330101906) (lf 123709622395033) (lf 3342661)) (node (lf 954862087519248530) (lf 139101174472891) (lf 531481387455791142) (lf 102266258800686)) (node (lf 10625612834976674545680) (lf 14564335817) (lf 1974385) (lf 131957099724906)) (node (lf 12684992683) (lf 8855446076609906966728) (lf 136905574121688) (lf 12684992683))) (node (node (lf 918828891648401546) (lf 65424633258023) (lf 68725987057749) (lf 113259361976336)) (node (lf 119307280507029) (lf 9298023808193998979228) (lf 136905372803241) (lf 133053121708086)) (node (lf 1417385) (lf 128656686538890) (lf 134706483716275) (lf 1417385)) (node (lf 11745452199) (lf 6241820755) (lf 4722929499900524331068) (lf 11745452199)))) (node (node (node (lf 2617368583) (lf 132504104607919) (lf 118761685926086) (lf 576527830432333886)) (node (lf 97316510998665) (lf 35737953443865) (lf 6376054863) (lf 138548666662936)) (node (lf 102264984453258) (lf 106115489988768) (lf 62129722712109) (lf 136352327729216)) (node (lf 1384489) (lf 423382350740111374) (lf 139104933028021) (lf 1384489))) (node (node (lf 92919001391241) (lf 63225878470707) (lf 136903762043093) (lf 3195173)) (node (lf 14161207443) (lf 1548349) (lf 1859683) (lf 1523770)) (node (lf 8117414157133615890572) (lf 127008023109831) (lf 1135039063399170220) (lf 138552827412566)) (node (lf 96218878664843) (lf 123709085573321) (lf 7986667575) (lf 96218878664843))) (node (node (lf 13624500363) (lf 1482805) (lf 9150562459341049888920) (lf 3309923)) (node (lf 118207768879251) (lf 139100906021037) (lf 15638257831) (lf 128654538260526)) (node (lf 106113677893777) (lf 14564270217) (lf 16175145169) (lf 133057014022256)) (node (lf 15906250925) (lf 1728595) (lf 1024123) (lf 15906250925))) (node (node (lf 43433863553039) (lf 4353710854812276670486) (lf 123709890928797) (lf 128652524994576)) (node (lf 119307817394325) (lf 4228341815) (lf 1080992019110232232) (lf 113262180548666)) (node (lf 1368103) (lf 7315529805) (lf 134156727894194) (lf 1368103)) (node (lf 35737416622125) (lf 14295916693) (lf 139104127525053) (lf 35737416622125)))) (node (node (node (lf 13355786375) (lf 132503030833297) (lf 118211594469526) (lf 8658067521)) (node (lf 7674638247921714299016) (lf 4501284810151336230938) (lf 4722803383716721393696) (lf 102265050841116)) (node (lf 121506572230797) (lf 1745097) (lf 13429788193594314162220) (lf 126457662455886)) (node (lf 15637749927) (lf 13893198023) (lf 1117027414004367540) (lf 15637749927))) (node (node (lf 900812294115631238) (lf 100617462112403) (lf 123709622509721) (lf 3211559)) (node (lf 7748434236364146507923) (lf 68723839311931) (lf 15705358563) (lf 1835104)) (node (lf 53328528777241) (lf 1035941177416278150) (lf 1974447) (lf 133055940280416)) (node (lf 129205167055019) (lf 132505178595473) (lf 4722911483303528562776) (lf 129205167055019))) (node (node (lf 86321394720907) (lf 12148170901) (lf 549490837760393242) (lf 3219847)) (node (lf 118209782145171) (lf 106115557073053) (lf 15503777959) (lf 102266795671606)) (node (lf 123705863905425) (lf 5302231115) (lf 1085497268139327664) (lf 138554706460786)) (node (lf 1433647) (lf 12470512451469814947858) (lf 8255332411) (lf 1433647))) (node (node (lf 96216999387271) (lf 12282380438) (lf 139103053717661) (lf 85772107743256)) (node (lf 972865490711134356) (lf 35738356260897) (lf 549498535348551722) (lf 128655343566906)) (node (lf 10847144912192706764806) (lf 15906480331) (lf 2007157) (lf 10847144912192706764806)) (node (lf 35737416622097) (lf 16443482325) (lf 139104060407996) (lf 35737416622097)))) (node (node (node (lf 11208417415) (lf 132504104607889) (lf 66526426882073) (lf 8657969249)) (node (lf 1204243) (lf 103916399648923) (lf 123709890961569) (lf 123155772080156)) (node (lf 121506572181645) (lf 56630151028807) (lf 139104396091597) (lf 136353267253326)) (node (lf 1044931881915957384) (lf 53331750412365) (lf 8121147495) (lf 1044931881915957384))) (node (node (lf 10403029131) (lf 102816619585683) (lf 136904298930389) (lf 3277107)) (node (lf 99516339658901) (lf 68723839311901) (lf 65427854647335) (lf 1982578)) (node (lf 35736342700049) (lf 14027399367) (lf 1892559) (lf 131956831289446)) (node (lf 1053944578930204810) (lf 132506252353737) (lf 136905641238745) (lf 1053944578930204810))) (node (node (lf 95118293082253) (lf 16443154581) (lf 8389402717) (lf 95667175669776)) (node (lf 963870385950048390) (lf 139100905906333) (lf 136905372803303) (lf 123157516910646)) (node (lf 1008894837687255184) (lf 129206375243915) (lf 4501537042520553046066) (lf 1008894837687255184)) (node (lf 279249018239107086) (lf 133055269994707) (lf 2072701) (lf 279249018239107086))) (node (node (lf 113811198697607) (lf 31339772813337) (lf 1135030266232471708) (lf 105563317338136)) (node (lf 1269787) (lf 4722659250934311747616) (lf 15906726091) (lf 138550948364346)) (node (lf 127005875314855) (lf 14027432077) (lf 68727597867093) (lf 127005875314855)) (node (lf 62126769446929) (lf 1761367) (lf 1056863) (lf 62126769446929))))) (node (node (node (node (lf 1204359) (lf 97318524493969) (lf 119311441748119) (lf 974943)) (node (lf 1187857) (lf 35737953542169) (lf 6510338127) (lf 128653061865496)) (node (lf 85772310036618) (lf 106115489988768) (lf 1941613) (lf 128655746220096)) (node (lf 819750800968704134) (lf 1695823) (lf 139104664576213) (lf 819750800968704134))) (node (node (lf 92918464454791) (lf 1466419) (lf 66526963769369) (lf 3350935)) (node (lf 12013707411) (lf 103366643826842) (lf 123709823778976) (lf 138548935098396)) (node (lf 8117414157133615939732) (lf 113812943986823) (lf 1135039063399415980) (lf 131955757547606)) (node (lf 10994520702001000833034) (lf 62128917192721) (lf 7986896951) (lf 10994520702001000833034))) (node (node (lf 13624270987) (lf 1089973376620331187) (lf 136904298930329) (lf 3293523)) (node (lf 1237015) (lf 103916399665309) (lf 15638257891) (lf 105564793733166)) (node (lf 88521223381137) (lf 15638077641) (lf 70926084186161) (lf 133056611369066)) (node (lf 15906218155) (lf 8855378520966094717072) (lf 16712007896) (lf 15906218155))) (node (node (lf 918828892453732493) (lf 4353710855362368127014) (lf 68725987057741) (lf 117657408552976)) (node (lf 88520954929289) (lf 4362592315) (lf 132506789159081) (lf 136351656640566)) (node (lf 1482921) (lf 1679437) (lf 134706483585203) (lf 1482921)) (node (lf 11745419407) (lf 14564368595) (lf 139104664527069) (lf 11745419407)))) (node (node (node (lf 9597689991) (lf 132503030849681) (lf 972895731106496662) (lf 8658067577)) (node (lf 114910844559497) (lf 66524816023577) (lf 1843297) (lf 1277980)) (node (lf 1286173) (lf 12953452704) (lf 68727060930637) (lf 138551351017536)) (node (lf 3825541159) (lf 14027448523) (lf 136905641074869) (lf 3825541159))) (node (node (lf 110511187435657) (lf 63225610002451) (lf 119311441764505) (lf 3260709)) (node (lf 12013756563) (lf 35738222026805) (lf 63229100089443) (lf 1572928)) (node (lf 1318945) (lf 118211393151111) (lf 1974507) (lf 126458870415456)) (node (lf 102815948431499) (lf 114912858284177) (lf 2039929) (lf 102815948431499))) (node (node (lf 7453250302387237781643) (lf 7852171315) (lf 9150593986187708924056) (lf 3342691)) (node (lf 100615582834823) (lf 139100906021021) (lf 128108608413863) (lf 131953073193006)) (node (lf 123705863938193) (lf 15638012041) (lf 16175145137) (lf 136355548954736)) (node (lf 15906349229) (lf 7718215763) (lf 8389615675) (lf 15906349229))) (node (node (lf 43433863536647) (lf 100617327796375) (lf 139103322218701) (lf 131951059927056)) (node (lf 119307280490633) (lf 4228341807) (lf 1117024664621220008) (lf 117660227125306)) (node (lf 56628540203047) (lf 3984911095072614334476) (lf 134156727763122) (lf 56628540203047)) (node (lf 26941189365777) (lf 14832836821) (lf 139104597410012) (lf 26941189365777)))) (node (node (node (lf 10134610055) (lf 106114751733905) (lf 1777753) (lf 8658034801)) (node (lf 7674638256168252850316) (lf 4501284810151336165402) (lf 4722803383716721328160) (lf 105563585773596)) (node (lf 121508719730843) (lf 1745101) (lf 139104396091627) (lf 128656685744206)) (node (lf 11879653513) (lf 13893165199) (lf 1135041812513849524) (lf 11879653513))) (node (node (lf 900812294652502150) (lf 133602945179827) (lf 136903762043081) (lf 3326247)) (node (lf 29139004497941) (lf 33539064504349) (lf 16242229475) (lf 1884262)) (node (lf 35736342732817) (lf 1035945575462789254) (lf 1925351) (lf 136354475212896)) (node (lf 129205167022219) (lf 132506252353741) (lf 4722911483303528562744) (lf 129205167022219))) (node (node (lf 95117487743115) (lf 16443154611) (lf 549490837760327706) (lf 83572547584016)) (node (lf 118209782145159) (lf 139101174472877) (lf 1044962122311188646) (lf 105565330604086)) (node (lf 123708011454617) (lf 7181295691) (lf 1990771) (lf 138555109113976)) (node (lf 279249568330498086) (lf 133605092925651) (lf 1007723) (lf 279249568330498086))) (node (node (lf 113809185431687) (lf 100617260679318) (lf 139103053652125) (lf 1245208)) (node (lf 972861642219094152) (lf 35737953509409) (lf 549498535348355114) (lf 131953878499386)) (node (lf 100617059377319) (lf 13758980237) (lf 68727597867123) (lf 100617059377319)) (node (lf 62126769446959) (lf 14832803989) (lf 1139544861982818492) (lf 62126769446959)))) (node (node (node (lf 13355901063) (lf 8855301943827497320616) (lf 66526963769429) (lf 8657969217)) (node (lf 3422740499) (lf 103916399583387) (lf 123709890896033) (lf 126454307012636)) (node (lf 121508719730837) (lf 56630687948871) (lf 139104396091565) (lf 138552290541646)) (node (lf 1400875) (lf 53331750412361) (lf 8121147479) (lf 1400875))) (node (node (lf 11476770955) (lf 133603213631667) (lf 123709622493337) (lf 3350935)) (node (lf 117108525703317) (lf 106115557187765) (lf 531481937547378758) (lf 2031736)) (node (lf 53328528744465) (lf 14564270279) (lf 1892527) (lf 133056342933606)) (node (lf 1053944579064422538) (lf 123709085524113) (lf 136905574121688) (lf 1053944579064422538))) (node (node (lf 112710479126669) (lf 1098981675319574676) (lf 6510321693) (lf 100065222246416)) (node (lf 1253401) (lf 7084401006900703232156) (lf 136904835915977) (lf 126456051843126)) (node (lf 1008911880453062808) (lf 128656686547147) (lf 4501537042520552914994) (lf 1008911880453062808)) (node (lf 97318524510375) (lf 117661972979858) (lf 4722929499901061333084) (lf 97318524510375))) (node (node (lf 783705509597364358) (lf 35737953558553) (lf 1135030266232406172) (lf 113259898847256)) (node (lf 3959660571) (lf 4722659250934311682080) (lf 15906726059) (lf 113262583201856)) (node (lf 127004935774343) (lf 15906611405) (lf 68727597867061) (lf 127004935774343)) (node (lf 106114751783085) (lf 4353854988144777773126) (lf 1056831) (lf 106114751783085))))) (node (node (node (node (lf 1204363) (lf 132503030849705) (lf 119311441649815) (lf 974911)) (node (lf 2951695242168969052172) (lf 66524816023605) (lf 778327) (lf 131951596797976)) (node (lf 102265051635858) (lf 12953551024) (lf 68727060930667) (lf 131954281152576)) (node (lf 1035923583082487942) (lf 423382350740144198) (lf 139104664576181) (lf 1035923583082487942))) (node (node (lf 92919001325703) (lf 63225610018867) (lf 103971162662587912732344344) (lf 3293473)) (node (lf 10403111059) (lf 103366643761306) (lf 123709555343520) (lf 1425454)) (node (lf 8117414157133615939724) (lf 127008023060679) (lf 1080994218401956012) (lf 133055269191766)) (node (lf 10994736881380184383498) (lf 123709085573325) (lf 7986798679) (lf 10994736881380184383498))) (node (node (lf 11476885643) (lf 1089971177462849682) (lf 136903761928345) (lf 3211609)) (node (lf 47832447000599) (lf 139100906021045) (lf 128108608643271) (lf 113261375242286)) (node (lf 106113677893785) (lf 14027399305) (lf 16175177937) (lf 136355146301546)) (node (lf 12685025453) (lf 8855446076609906966672) (lf 8389615731) (lf 12685025453))) (node (node (lf 1171471) (lf 4353710855362368126998) (lf 68725987057693) (lf 123154966773776)) (node (lf 119307817394327) (lf 4362592311) (lf 136904835670185) (lf 138550679928886)) (node (lf 1482925) (lf 7315497035) (lf 133605898215603) (lf 1482925)) (node (lf 792729753094504590) (lf 14832804051) (lf 139104664527037) (lf 792729753094504590)))) (node (node (node (lf 10134560903) (lf 106114751766673) (lf 118761685926038) (lf 8658067569)) (node (lf 6493974569610265067656) (lf 1531963) (lf 53332555735073) (lf 95667980976156)) (node (lf 121506840682651) (lf 178126521466952) (lf 68727060930605) (lf 117661569302606)) (node (lf 11879653543) (lf 14027448519) (lf 139104664330421) (lf 11879653543))) (node (node (lf 110512261243017) (lf 11289920815357093109778) (lf 123709622509769) (lf 3326245)) (node (lf 14161240211) (lf 35738222026797) (lf 194621209362531) (lf 1687630)) (node (lf 18143888220177) (lf 127008023044231) (lf 1974503) (lf 128657893703776)) (node (lf 129205167038635) (lf 132506252353743) (lf 66528440393817) (lf 129205167038635))) (node (node (lf 24740957921293) (lf 4279914871868140961812) (lf 6241804363) (lf 3342701)) (node (lf 118207768879239) (lf 106115557138589) (lf 15504007367) (lf 136351119769646)) (node (lf 123708011454621) (lf 8560262142083443769480) (lf 16174948529) (lf 138554572243056)) (node (lf 15906218125) (lf 7718232147) (lf 8255332459) (lf 15906218125))) (node (node (lf 96216999387275) (lf 100617260679318) (lf 123709890863261) (lf 136349106503696)) (node (lf 720660063086346376) (lf 4228309039) (lf 1925227) (lf 123157785346106)) (node (lf 56628540137479) (lf 14027432139) (lf 1099011914909499570) (lf 56628540137479)) (node (lf 35737416622121) (lf 16443449557) (lf 139104597409980) (lf 35737416622121)))) (node (node (node (lf 11208351879) (lf 132504104607913) (lf 66526963769431) (lf 8658034785)) (node (lf 7674638256168252850312) (lf 4501284809600976371738) (lf 4722803383716452892704) (lf 113260167282716)) (node (lf 121508719763613) (lf 14228750536) (lf 139104127639757) (lf 131955220676686)) (node (lf 15637815465) (lf 936862535504150670) (lf 1135043461982617780) (lf 15637815465))) (node (node (lf 1138699) (lf 102816485367955) (lf 119311441666201) (lf 3162411)) (node (lf 86321931657363) (lf 68723570860061) (lf 16242262243) (lf 1917034)) (node (lf 53328528777233) (lf 1646665) (lf 1925327) (lf 138553498501216)) (node (lf 1053944579064430763) (lf 123709085556881) (lf 4722911483303528431672) (lf 1053944579064430763))) (node (node (lf 95118293049483) (lf 12685058197) (lf 549490837089239066) (lf 85771570872336)) (node (lf 819738705199775878) (lf 139101174472861) (lf 1908841) (lf 113261912113206)) (node (lf 123708011454609) (lf 5302214667) (lf 67627817787443) (lf 123708011454609)) (node (lf 279249568330498062) (lf 118211795902611) (lf 8255266875) (lf 279249568330498062))) (node (node (lf 113811198713999) (lf 12282282134) (lf 1135030266232471756) (lf 100065759117336)) (node (lf 972865490711134344) (lf 2398355985748246003744) (lf 549497984988561450) (lf 133053390143546)) (node (lf 96218610196615) (lf 14832771277) (lf 66528306159701) (lf 96218610196615)) (node (lf 62125695688721) (lf 16443416725) (lf 1056891) (lf 62125695688721)))) (node (node (node (lf 13356032135) (lf 8855234388183685070992) (lf 53332287332377) (lf 8657838145)) (node (lf 5570453523) (lf 102816351084699) (lf 123709622460577) (lf 128653330300956)) (node (lf 121508719730829) (lf 56630151012359) (lf 132507057627309) (lf 123159664394326)) (node (lf 58827026571307) (lf 62128917192783) (lf 8121147447) (lf 58827026571307))) (node (node (lf 13624254603) (lf 133602945163411) (lf 136903762026649) (lf 3178821)) (node (lf 954848893111279762) (lf 106115557187757) (lf 531481937547378726) (lf 2064508)) (node (lf 53330676293657) (lf 15638012103) (lf 1695919) (lf 136354877866086)) (node (lf 3288703019) (lf 132505178546321) (lf 16712106216) (lf 3288703019))) (node (node (lf 112711552966797) (lf 1499191) (lf 6241755165) (lf 102264245534736)) (node (lf 48932092846089) (lf 9298023808194401697964) (lf 136904835915945) (lf 128655075131446)) (node (lf 1008911880453062800) (lf 113263389532298) (lf 4501537041969656250418) (lf 1008911880453062800)) (node (lf 11879702699) (lf 133055135768722) (lf 4722929499901061333052) (lf 11879702699))) (node (node (lf 927837190414786698) (lf 66524816023607) (lf 1135028616360984732) (lf 117657945423896)) (node (lf 102814874558611) (lf 4722659250934043246624) (lf 15772442795) (lf 117660629778496)) (node (lf 100617059360903) (lf 14832738445) (lf 139104933028083) (lf 100617059360903)) (node (lf 97318524526737) (lf 4353854988144777773078) (lf 1007735) (lf 97318524526737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2633381f70d91 0x1d5e0fb81fb0d89 0x1d5c32d81f50cc1 0xe7c24283868cb7) (w 0x1d661a183168eaf 0x1a0a3adc59b0979 0x10c03e475d884a 0x1cfc3ae872c8ebf)) (q (w 0x1d8607d82a48ebb 0x1b023b1c437062d 0xbfa360c2e905ce 0xe9432c4765851a) (w 0x166c30547678d72 0xb9c13f82648ed3 0x1db60b584be8ed7 0xdbc3ac476f84e2))) (q (q (w 0xea41d683168ee3 0x1dce1c18316875b 0x9da3bac16d03a9 0x7523bbc0cd02fe) (w 0x7d417f4779833a 0xe9409e84968ef7 0x1dfe17686c48efb 0x1b4a3c0c0cf0821)) (q (w 0x1c823c1c2e505ce 0x1ca23c2c59b0b3a 0x1e1e3c2873f0b4e 0x1e262ce85ab0dc9) (w 0x1e24394859f0db1 0xe411181d08f13 0x5a4021807900e2 0x166c2cf86dc8f17)))) (q (q (q (w 0x1b942d4873e8f1b 0x1204359478d8f1a 0x1e460d081d68f1f 0x1e5635387938d56) (w 0x1e5e17482e50d85 0x10423ccc2410011 0x13023cdc33b0686 0x1e7e2cd879d89b2)) (q (w 0x10423d0c4d90b71 0xaac3b047a389a6 0x70c0e285ee8ec3 0x1e9e15982fa8f4b) (w 0x15b23d4c4390b89 0xebc25347ab8afe 0x1ebe17282fc8f5b 0x1ec635682d70d7d))) (q (q (w 0x129a3d9c2170619 0x187c35647b58776 0xbac35547b78d66 0x1ba430f86ee8f73) (w 0x1ef630987368f77 0xc2418681c705c1 0xc3c31286428f7f 0xeac18b47c18c5e)) (q (w 0x128c253846d08d2 0x11b41d384a48f87 0x1f0c221843d062e 0x11b423483168f8b) (w 0x1d8e21687628f8f 0x41a3e4c22b0d51 0xc5a083c109000e 0x12243574109874e))))) (q (q (q (q (w 0x1cac2ce87548f97 0x164c1bc85ec8f9b 0x167c36b47cf862e 0xb9435647d18e36) (w 0x1aa42d586b08fa7 0xb540fe830a8fab 0x1f660c082788faf 0x5a23edc4390b81)) (q (w 0x65c2df47dd8326 0x1c0413f87348fbf 0x167439a47e18db6 0x7f40b447e38e3e) (w 0x1f9e2e385e08fcb 0x18b411786230c75 0x188e16a830a845f 0x18b6376859d0df1))) (q (q (w 0x18ee358859d0d79 0x1aa43f4c59f0d79 0x584312862e8fd7 0x18be17386a88c4b) (w 0x1f923f6c57f0b81 0x70415147e58406 0x1f723f7c2bf060e 0x1f762e085c50b06)) (q (w 0xa8a3f8c2c30549 0x223f9c2a5008e 0xbbc36247f58362 0x1c2c2cc87088d8b) (w 0x1b542cf870a8fef 0x1b6c2cf87348ff3 0x1ff610583068ff7 0x1f1a3ffc57f0ad5)))) (q (q (q (w 0x200635f86b90776 0x200e309860d0e15 0x201635686190d79 0x1f1c18b83b50941) (w 0x17042e2858909c2 0x20261e78452900f 0x16f2405c6190e51 0x1874385480d8afe)) (q (w 0x136c35c480f8c2a 0x204635986b50c36 0x204e308860d0e69 0x205635986170d79) (w 0x205e30a861b0e69 0x206638086170e15 0x206430f86190e69 0x5a43f286229033))) (q (q (w 0x9640cb81688c47 0x206e0e385c10b8a 0xc2a40ec3710949 0x208616a881f8422) (w 0xc2418684451035 0x474061481b82aa 0x9c2411c25707ea 0x1764379482584a2)) (q (w 0x28441148278baa 0x20a6083804c9047 0x20ae35382ed0d55 0x20b60c088250fc9) (w 0x1cf2417c4870d61 0x8f43554831879e 0x1afc2e385cd0d76 0xacc15886a49067)))))) (q (q (q (q (q (w 0x20de2e3860a906b 0x20e635682e90d4d 0x20ee35a879d0d71 0x20f635d84ad0d6d) (w 0x30a41fc4ad0e5d 0x166c41d484184a6 0xf5c207483b8d7a 0x16843934843885a)) (q (w 0x185c3a648458b4e 0xa8a40bc8170e62 0x212615e88478462 0x324425c23b04e5) (w 0x1a6c2308736909b 0x214615d82fa909f 0x214e15b81a10529 0x23a42ac22b0525))) (q (q (w 0x177242bc03d0086 0x8ac2ad48598a0e 0x2176112855a90b7 0x9aa42fc2b70bc5) (w 0x1c42430c16d0456 0x194431048638912 0x58400086290c43 0x1af20d1c19f0346)) (q (w 0xbf2432c6bf0aea 0xadc3f348678576 0x21ae28385e290d3 0x9a2436c5730bbd) (w 0x7a417e486f8506 0x9f413f868890e3 0x21ce17083068d13 0x6843674875842e)))) (q (q (q (w 0x120443146cf8df2 0x21de14185b690c7 0x178243cc16d03b5 0x5b40ec487b856e) (w 0x21fe13f82fe90fb 0x17b2440c16d04c9 0x9fc35648838a2a 0x221e0fb81d6910b)) (q (w 0x1032444c3ef0b25 0x1ae2206c7630196 0x9642f6488b8416 0x1544293488d8be6) (w 0x223e11282648aa3 0x17ca448c2ab05f9 0xebc250489387e6 0x225e1a58098912b))) (q (q (w 0x66a44cc2c30be1 0x19b244dc341067e 0x7d4366c6cd03e6 0x196c366489d83a6) (w 0x227e0ce82a88d9b 0x752450c5730b69 0xa0c38548a38342 0x14fc29d8188914b)) (q (w 0xc8c2148316914f 0x1042454c413081e 0x1a52455c42f0646 0x7c20948ad856e) (w 0xfb418b48af8036 0x5c00f83969163 0x22d6053840e9167 0x22de214842f062d))))) (q (q (q (q (w 0xc5a45cc32d0825 0xf9c18b48bb8882 0x88c0b18220917b 0x88e0e181e68443) (w 0x12fa45fc06b03ad 0x1572460c4d702da 0x65c2e248c38456 0x231e25584f0918b)) (q (w 0x102a084c3ab0211 0x232e25388c9871e 0x5940b3821f0619 0x4310863e919b) (w 0x14e42594001861e 0x9642cb46218a7a 0x128a467c5e90c7f 0xc5a468c40f07ce))) (q (q (w 0xd1418b48d38776 0x235e255856a91ab 0x128a46cc23d04f1 0x112c46dc4a706ee) (w 0x207246ec311062a 0xe3629b8361071a 0x207625287710945 0x9c246fc23d0551)) (q (w 0xa9a470c165030e 0x1f040b048e3857e 0xc340e383088f83 0x239e0f4855291cb) (w 0x16f4474c5730bc1 0x12941a184a291d7 0x23be1f785ec91db 0x23c61da8547062e)))) (q (q (q (w 0x14c433181f30d8d 0x11842f146c78d9a 0x184430f870c91e7 0x23de19e833091eb) (w 0x11ee23d831508f9 0x1e0223ec3a5092d 0xfcc2b447818ec6 0x155c117816091f3)) (q (w 0xdfc049422f849a 0x354004424d86ee 0x15c247dc0d30aaf 0xedc25248fd847a) (w 0x166430548ff82ae 0x240e308860a9203 0x176440449058902 0xd4c1ab8000920f))) (q (q (w 0xd4e218840e8003 0x164a1abc61310a1 0xbea428c2550aca 0x5341e249098c32) (w 0xc5418984a10946 0x14a61be85289217 0xfe2486c61d0c15 0x13c2487c409080e)) (q (w 0xc22488c5c90a0e 0x10f418b4913828e 0x10ec45d49158886 0x234e1da88d29177) (w 0xa8a48bc35509ed 0x16e248cc25504b2 0xd248dc4d9084a 0x3604c8095001a))))))) (q (q (q (q (q (q (w 0x15aa48ec32b0825 0x8942b6491f847a 0x248e06284009243 0xe22490c5731241) (w 0x117424949258742 0x24a6029804c924f 0x124a495c1b511bd 0x116c249492d884a)) (q (w 0x24c610a830c925f 0x182a499c4d70979 0x63c0c349359056 0x24e616b8308926f) (w 0x100249dc2ab0bbd 0x119c249493d863a 0x25060bc8276927f 0xc3a4a1c2c11225))) (q (q (w 0x173430546438c86 0x251e01180ee928b 0x16e24a4c1550f89 0x172c305494b8506) (w 0x253e0da8798929b 0xe1a4a8c5a70c15 0x3f41494953863a 0x742074955856e)) (q (w 0x55418449578816 0x256e10b830692b3 0x25764ab83330815 0x17024afc5730bb9) (w 0x10c425049618862 0x259600d818692c7 0x25924b3c27104e6 0x2596138827302ca)))) (q (q (q (w 0x12424b4c9330b89 0xfa42e0496b873e 0x25be18e83fc92db 0x25c61be83790941) (w 0xb0c4154973862e 0x2ac13949759072 0x160c11a856a92ef 0x25ee26d85bc92f3)) (q (w 0x114a4bec3e90b79 0x15fc2f6497f81f6 0x260e01180909303 0x17144c2c19309d5) (w 0x26264c28276930f 0x15a42b882550b2d 0x263618e875a9317 0x13642cd86150b65))) (q (q (w 0x2646218895c931f 0x124a4c9c45b0929 0xc7425e4995882a 0x176407e8454932f) (w 0x266e20d85b29333 0x1b0a4cec1551071 0x13644c646c385d6 0x267e214895c931b)) (q (w 0x16144d0c4690bd9 0x269622c84949347 0x269e25283ed094d 0x102a4d4c7c70bd9) (w 0x55c41c49ab8656 0x26be307860a935b 0x24224d8c5a712dd 0x9f417f4909851a))))) (q (q (q (q (w 0x29605288409367 0x233a366c2f10d99 0x32c421484187e6 0x204640888149087) (w 0x2502363c2f10d8d 0x186c3be48cf819a 0x11f630d847c8efb 0x2412429c5cd10a5)) (q (w 0x11ac48549058b96 0x1e5641587949217 0x1142478c49911e1 0x187c24949418b96) (w 0x26de2428496936b 0x1242497c481125d 0x120422949b98c36 0x20ee41d86b49377))) (q (q (w 0x246a41bc613106d 0x16ac305491b8c2e 0x18a63148160937b 0xc3a0b0c62b02c1) (w 0x1944318430f8c82 0x18c632886368c57 0xc3a0b0c65302c1 0x1924313430f8ca6)) (q (w 0x18de32486448c4f 0x214231ac63d0c69 0xde42a8463d87d2 0x19062cf876a8aa3) (w 0x23c2322c2ed10a5 0x184449746498776 0x194e24389068ca3 0x26c23b5c59b1235)))) (q (q (q (w 0xd544a948518916 0x23c62ea860a90a7 0x61a483c54b0b79 0xd54228491b8022) (w 0x254e28d89a8925f 0x26c61ee80b10ad5 0x4124dfc0470371 0x270e15289c1808e)) (q (w 0x271615281c30371 0x1c05789c78552 0x17843b084529393 0x272e2d4860a8ec3) (w 0x115a4e6c2b30f5d 0x172430549cf86aa 0x23e61f388f893a3 0x274e2b583e90ae1))) (q (q (w 0x102a4eac3551221 0xa3417d49d7899e 0x17c40e6852693b3 0x23ca4d0c9a113b7) (w 0x16044bd49dd856e 0x277e05583dc92f7 0x9da4f0c4ab0ae1 0x53425249e38306)) (q (w 0x15b24f2c46f076e 0x27a611289e78796 0xe224f5c4df02d1 0xf2c4f049ed8746) (w 0x89446b49e1844a 0x27be16185f291af 0x237a4f8c18f04e1 0x104a4e2c23d138a)))))) (q (q (q (q (q (w 0xcbc20949f387b2 0x25ee21d897a93eb 0xe2a4fbc4ad0ab1 0x2034c069063e) (w 0xfb42e0400187a2 0x25021e8c3f3063f 0x3f4229494186aa 0x27ee2e8860a93f3)) (q (w 0x17c24fec2250ab9 0xb342f849ff87d2 0x280e297895c9403 0x263a4b7c3cf12dd) (w 0x173c3054a058aea 0x28262e9860a940f 0xe1a505c5070bbd 0x11844344a0d86aa))) (q (q (w 0x143c28687c090d3 0xc240e3821e8a1f 0xaec4844a0f861a 0x84415f830a9423) (w 0x25f62a5897c9427 0x16244edc9db0bd9 0x285e2b985c0942b 0x17ca50cc0b112ed)) (q (w 0x9642c94a1b84b2 0x287e18c8412943b 0x17ca510c0190825 0x20e250ec5ed143a) (w 0x4e44da4a23829e 0x289e1e5892e944b 0x28a62398475062d 0x193a515c3cb08a1)))) (q (q (q (w 0x5ec13b464f8c4a 0x23be1f688ee945b 0x15d42ee4a2f943a 0xc641e5840a9463) (w 0xf7a519c75708a2 0x28d6208840b0156 0xc2a51bc3cb08a5 0x28ee16b8a398436)) (q (w 0x192a51ec33f1469 0xf4e25783d30c6e 0x18de2c283d50ad1 0x125c17e839911cd) (w 0x239e06884108c97 0x8d451fc5870ad5 0x290e16781689483 0x27d2522c3750121))) (q (q (w 0xc9c2054a4781aa 0x292e2ba88589493 0x263a526c0a501e9 0xe7c24b4a4f8ae6) (w 0xaa416581b894a3 0x295616182a694a7 0x10424b2c9650b2d 0xca418b4a57865e)) (q (w 0x296e141876a94b3 0x6d452ec101054d 0x1292530c00914bf 0x2c44e44a6391a6) (w 0x3dc41180f89393 0x6bc15348238612 0x10a42514a65857e 0xcec51a4a6794c6))))) (q (q (q (q (w 0xc9c51a4a698626 0x8f41384a6b8626 0x3e405080c294db 0xb2c0b44a6f81ee) (w 0x29ce1aa838894e3 0xc3253ac4670929 0xe7c24a4a778436 0x29ee194841094f3)) (q (w 0xc5a53ec51b0bd9 0x295a53fc4350856 0x10fc18b4a5781aa 0xddc3ac4a81888e) (w 0x13842e2475987da 0x2a162ca85c09507 0x2a1e20884cd04ed 0x16fa544c0d10b8a))) (q (q (w 0xb2c2f94a8b8b16 0xb1c2f84a8d8a32 0x2b41234a8f8b16 0x179c548c2a3054e) (w 0x14d425a4a9389fa 0x2a5e1a285c4952b 0x69631486310349 0x1652318c23b04f1)) (q (w 0xb6c2f94a9984b2 0x137c2e24a9b8a32 0x2a7e01580f6953b 0x258a550c45912fd) (w 0x1652551c36f06e2 0x5a2552c4eb02ca 0x17ca553c2d905b6 0xf340004aa98a42)))) (q (q (q (w 0xf362d0896e8003 0xa8a555c5830b81 0x26d2556c23d035e 0x7342f84aaf827e) (w 0x278e06689e29563 0xa924afc50712bd 0x8e42b64ab3847a 0x16c0474ab58b06)) (q (w 0x2ae628e85ee956f 0xc1a4d8c9b10ad1 0x8f44b34abb857e 0x2afe0cb84ea957b) (w 0x1702560c3cf07f9 0x1c40044ac38b12 0x61a563c075158b 0x17ba564c4e309b6))) (q (q (w 0x285418b4acb8a32 0xe9409b8494942b 0x2b3e12c82a4959b 0x2b4618983231469) (w 0x2ca518c5c71461 0x15d43f340b98172 0xb54168816895a7 0x2b5e189847895ab)) (q (w 0xc22130c2610b69 0xdc44584ad98296 0x2b76161830895b7 0x2b7e1ec80d3081d) (w 0x5a2570c5810ad1 0x9441214ae3842e 0x2b9e12082a895cb 0xf7a574c3711179)))))))) (q (q (q (q (q (q (q (w 0x29c48e4aeb87ca 0x146c50e491d815e 0x137c2df4a1d862a 0x2bbe18a852695db) (w 0x182a578c3cf07fd 0xf642054af38f0e 0x1e641524af58646 0x2be6112827095ef)) (q (w 0x5a257dc58b0b81 0x3f43294afd9516 0x2c0622087c695ff 0x17c2581c4a7094a) (w 0x161c2f74b058b0e 0x2b8e1088ae2960f 0x17ba584c3a71175 0xfcc54c4b0b8396))) (q (q (w 0x29d2586c5c10612 0xb044154a75874a 0x2c461f78594961f 0x9642df4b138b7e) (w 0x2c5e23385e0962b 0x2c6630185fd0bbd 0x12fa58dc18f043d 0x65c2764b1d8956)) (q (w 0x15ec2874b1f8692 0xe9424a450f8afa 0x2c862fe84928af7 0x1252591c5630a05) (w 0x22592c3a5027a 0x1042593c01b0156 0xb343484b29865a 0x2cae22d845d0dce)))) (q (q (q (w 0xa9a596c45b1369 0x10cc2084b2f8362 0x2cce14686e49663 0x2259ac45d0929) (w 0x109424b4b37808e 0x2cee15d86e69673 0x125a59ec133092d 0x21aa241c4190906)) (q (w 0x7d417e486b8b92 0x11bc2358316967f 0x28925a1c4a11683 0x16845044b4588ba) (w 0x11b459d86909413 0xf942b44b3b88de 0x7cc4e64b4787de 0xf725a5c1411693))) (q (q (w 0x10545604b4d87ca 0x277e1f289de9583 0x2cae20a8b2b0925 0xc225a7c3b10949) (w 0x9041524b51859e 0xb3407f812496a7 0x2d5e1698a4296ab 0x2d6609380a30255)) (q (w 0x2640cc834d0019 0x8e42c1856a96b7 0xe7c24289b896bb 0x2d7e15e81689373) (w 0x2b41514b61857e 0x168c5784b63854e 0x2d9607e864495e3 0x1a025b3c35508a9))))) (q (q (q (q (w 0x1f8613e87e10872 0x13ca5b4c1370d19 0x5ac0ec4b6b8342 0x171455285c096db) (w 0x2dbe12a8246954b 0x2dc6356828d0ef5 0x2dce2058b270821 0x225bacaeb0821)) (q (w 0x9541214b778152 0xcca5bcc5710ad2 0x104c2078b7b867a 0x2dfe0fd89cc96fb) (w 0x1cba5c0c18104ed 0x6843974b839146 0x2e1e29b872e970b 0x10423f0c7e10db5))) (q (q (w 0x2e2619688b907ca 0x16fa5c2cb850ddd 0x9241394b8b89d6 0x2e3613b818702ca) (w 0x17c42f7837d08f1 0x2e460fb865e971f 0x26ca436c86d0b81 0x5b426049b383ea)) (q (w 0x2e561088aba9727 0x2e5e1a4833f0821 0x2a625ccc06b03b1 0x6841484b9b8bd2) (w 0x7140e7804c973b 0x103c00c8b7a973f 0x18f42f74b7b8826 0x2e8615382a509fa)))) (q (q (q (w 0xa925d1c1f503ad 0x5ac0ea4a5394a6 0x17bc0e58526974b 0x5ac57c4ba7860e) (w 0x1cb257cc1d50522 0x11ac0844ba982da 0x31c4374bab894e 0x2eb65848b0290df)) (q (w 0x27de300860513ed 0x1d925d7c33d0669 0x156a3b2c6090bf6 0x18043028bb1895a) (w 0x2ed62bf891e9767 0x94428182990485 0x145c2f685ef06e2 0x2edc53f89b0976f))) (q (q (w 0x15fc2b585690162 0x2ede2bf85c1168e 0x1c0a5dcc60f1289 0x2e8c37f86fd10a2) (w 0x1b8443c873a90a3 0x2ef603586589777 0x10e40ae4bbf8d5e 0x25c02e89b10862)) (q (w 0x19c5df8b470126 0x23d41cf8b3c9783 0x2cf6380867b0d2a 0x2e8e35784151746) (w 0x2f0e38886510e39 0x116435988f50925 0x1740908383025a 0x10c421c80c11746)))))) (q (q (q (q (q (w 0xf2c42887cb082a 0x59420a856b0162 0x13ac0cc81971782 0x15a45a38349062e) (w 0x2f161cf866290a3 0x2f04428865b03ad 0x6640cb88390d4e 0x2d1c1a4831709d6)) (q (w 0x20e43538bc11776 0x65c0cc8b47062e 0x1b52428c34909d6 0x2142360c6c10d8a) (w 0xc1c280853709fa 0x6740d9829f0532 0x5941218197176e 0x15a4058834909d6))) (q (q (w 0x186c52845018ad6 0x1d3c32887308d8b 0x2eee17786a890a3 0x2f0c42886c50d65) (w 0x48c18682e29783 0x183c2d4894c978f 0x2f025e4c7370e5a 0xdf41c08bc7025a)) (q (w 0x2ea65d486da9797 0x17f41778b2b0db5 0x1b6c30d8b2a979b 0x2cac3628bc89657) (w 0x10545e68bc310a2 0xdd45e3812d0d4e 0x3045e5850306e2 0x26c4218843910c6)))) (q (q (q (w 0x58c20a8bb7054e 0x13ac0b28243032e 0x14dc29c856b0162 0x15a45a38349062e) (w 0x2cae5a389b090a3 0x2cac21885371781 0x114a5e0c415176e 0x1cb43a0845b0b96)) (q (w 0x2625e1c1d902da 0x10403f810500ba 0x2f0c3544bc7825a 0x2f0e5df86c10d9a) (w 0x2f0c3838b3d0df9 0x25c010800914be 0x10e42028403178e 0xf2c5db89b10862))) (q (q (w 0xa6c07d8b47082a 0x15a405881650486 0x2f0409686a70ad6 0xc1c29b8199130a) (w 0x59412188510536 0x13ac0cb856b0162 0xd2418b85010a72 0x26c2280c569168e)) (q (w 0x2d1c280878f0862 0x214644086a68a03 0x16a442882ef0d4d 0x220622d86be90a3) (w 0x2142280c5010b7d 0x1cec343870704fa 0x19c3608ba30dc2 0x26140cb8021060e))))) (q (q (q (q (w 0x30409480250b7e 0xa6414f81af02d2 0x8945db8b5d129e 0x10e429c856b0162) (w 0x218c2b48403080a 0x6741bd83770792 0xf0c1bc836f0a06 0x14dc5a389b10862)) (q (w 0x9629a85010686 0x218e12181651715 0x14e443180250d4d 0x2c429a85010686) (w 0x96296856b0ad2 0x1a9a280c61d0e9d 0x43c23f48639776 0x17024a7c4a1094e))) (q (q (w 0x70c0dd4025804a 0x1ee63dc86a8967b 0x1252361c2ef0d85 0x26ea5c5c6090bfa) (w 0x18bc35649bb879e 0x2e8e1e7855c8c5f 0x29ca5ddc3e707bd 0xfcc2c94bc18746)) (q (w 0x17f44354bc38bde 0x2f262b586ba978f 0x5a25e5c9970d61 0x14f441c4bcd8352) (w 0x5fc0668278979f 0x2f4e3048bc097a3 0x12525eac4ad122d 0x1dfc3744bd78742)))) (q (q (q (w 0x14645e18a8c8eff 0x180c4dd4bc38596 0x2f6e1658a9097b3 0x164a5eec3e707b9) (w 0xa407848939126 0xdf429985268053 0x1e942f885ef0372 0x149c29981b897bf)) (q (w 0xc541f985f3038a 0x224c2c84bdf97be 0xe841d287168b23 0x116c22e86a49127) (w 0x291e5238b7a97c3 0x1c1a5bdc45d17b1 0x2f1424b4bd98ed6 0x2f1630485fd08fa))) (q (q (w 0x15aa5f1c60908f9 0x1e5c3bf4be58c42 0x1e5e1e487728eff 0x1e0c37482eb0da9) (w 0x2f9e212877c8f07 0x12be312864d095d 0x11bc252837b0255 0x2fa61ec8b7c8c9b)) (q (w 0x2fae30485fd124d 0x9e24e7c3cb139d 0xf5c18b4bed82fe 0x2fc65f0849297df) (w 0x2fce296852f0965 0x2fd625188db08fd 0xe2a5fbc57f0bdd 0x182418e83a300d6))))))) (q (q (q (q (q (q (w 0x2c863048b2097f3 0x24b25fdc53b0965 0x2ff630485fd0266 0x149a5ffc2bd0611) (w 0x2ffc0b44c0186fa 0x264e1d289929807 0x279a590c4191641 0xb3415249e78ae6)) (q (w 0xc44189847e980b 0x213e5f0884e980f 0x19625f0cc0711d9 0x141c58c477d8efa) (w 0x302628386b69633 0x30062f78c010be1 0x18bc0fe82031805 0x255c06b4c0b90c6))) (q (q (w 0x11844354c0d881e 0xaac2fe85390d6e 0x1bc0044c0f8d7e 0x1ae2609c0731823) (w 0xb0c3468533181e 0x18bc605830b0582 0xb8c1534c0b90c6 0x64404780530076)) (q (w 0x58c0b2806f03ce 0x1cc0f34c0f840a 0x303a60ac20502ee 0x30541028009061a) (w 0xedc1de8316981f 0x81c1008168982f 0xddc3e384788403 0x2612103c3f31452)))) (q (q (q (w 0x16fc2e08c198692 0xfbc18989869837 0x17824c3cc1b0b2a 0x9cc419860f08b6) (w 0x176c358842701a2 0x109e18786470cea 0xf1e1e383110791 0x9c21e4c9d10d6d)) (q (w 0x172c35f464783ba 0x5a260ec7c713a3 0x12d260fc2130432 0xb40784c218ac6) (w 0x309616183069847 0x220a613c5d10d75 0x154a50dc5151436 0x81c2f94c2989c2))) (q (q (w 0x14b435b42078bde 0x30b62448a729857 0x27e2617c5330d4d 0xb1c2f749f98bb2) (w 0x187c3054c318b16 0x123418f84789867 0x1f1c3594c35821a 0x1384514868d186a)) (q (w 0x2a3c1be858b0b7e 0x1e3c5574c359862 0x11042e24aaf891a 0x171261bc4e30f8e) (w 0x187c24b4c3989c6 0x196435681410742 0x14c460f82170d5e 0x1d642df85e50aa6))))) (q (q (q (q (w 0x1e3c2718c39082a 0x128261bcc370d66 0x138c2df4c3b91a6 0x1a3409c864a987b) (w 0x1e3c2f982ab059a 0x1aba325c61f091a 0x14bc29886b512de 0x25be35886bb082a)) (q (w 0x25ba61fc83d0ab5 0x192c4b7c51b14fe 0x15fc246878f082a 0x192e2718c37187a) (w 0x192c620c5331071 0x14bc35a464b85e2 0x85c6124c438b42 0x310c32586ad188b))) (q (q (w 0x192e61e857f0d76 0x307c16681591605 0x146c2a985f313de 0x1acc45d8445076a) (w 0x171461b84e30c96 0x192e61a816909c6 0x30e461acafb02d1 0x254e4a988ba987b)) (q (w 0x1a345a2cb450d59 0x310e2fa82d905a2 0x1ab2623c3cf0abd 0x169c2f882d11866) (w 0x310c28d8a7f0d62 0x254c359878f082a 0x220c35b85d709c2 0x220e26d86b50b76)))) (q (q (q (w 0x1f4c619c2d10ff9 0xb445a24c439056 0x1a3418b851b0bde 0x310c4418a2907da) (w 0x5a44a9878f0d66 0x1aac27184e10b76 0x220e61e84150c96 0x220c5458c3702d1)) (q (w 0x1f2c4b7855292a7 0x14bc35a85a10a62 0x2efc0eb496f8d76 0x25bc0f48c1f168b) (w 0x14c4353882b0342 0x1aac29686b70a66 0x1ac24b7c5bf0afe 0xc3261bc6bb079a))) (q (q (w 0x187c35687b102b6 0x10e433a813d092e 0xc5c1dc8659186e 0x1f2c35986b51302) (w 0x153c10388ef0d5e 0x14c4324852f0a8e 0x176c4b783990686 0x220c61e84150c96)) (q (w 0x153e4418a8b12a6 0x1ec611887fd10c5 0x23221dfc3bf062d 0x2b042e2488387d2) (w 0x1ad435d831d0b42 0x234c55249538d5e 0x26b441b86ac92df 0x14e425183c502ae)))))) (q (q (q (q (q (w 0x25bc18a83f30a5a 0x176c4a983450b76 0x1aec42986b70b42 0x1ac41cc86af0d6a) (w 0x16ec4b783e91322 0x1adc29b85db068a 0x15cc23085dd0a0e 0x1ae430786bb0b8e)) (q (w 0x25be29b86ae92a7 0x1adc4a989ad8912 0x15cc23085dd0a0e 0x1ae430786bb0b8e) (w 0x156422785dc92a7 0x1adc41e850709e2 0x1aec2d085c70c1e 0x16242c086bf0a6e))) (q (q (w 0x15cc1d781090d72 0x242c346444f8d6a 0x162435f843b12a6 0x1ada4a9c44f0b02) (w 0x254a560c48910a6 0x14e4353454b8a96 0x152c60b8bbf12a7 0x1abc24483990716)) (q (w 0x14199454b889e 0xfa461bc3df146a 0x152c5604c3d9322 0xe6461e86b1063a) (w 0x1abc35a85bb068a 0x1e3c596444f889e 0x29fc5a6454b891a 0x2cb60e381689583)))) (q (q (q (w 0x182a61ec0490215 0x1afa624c53d10c6 0x1af2625c6ab0b9a 0x1054626c4170b8a) (w 0x1cdc30b8754989f 0x1ef438048139026 0xb6c2fa47bd91ea 0x14ec27548f59452)) (q (w 0xa3c3dc4c518a62 0x5a40b5882498a7 0x82c0e3882d1076 0x102c18c8309061a) (w 0x170435e841b0d62 0x19d418b83f307ce 0x105425188db18a6 0xb3c1688c06905b))) (q (q (w 0xc340fe81690612 0x20b620a84a3105a 0xc2418682591659 0x109433a4c558b82) (w 0x315435e86b318af 0xc32416c415105a 0x1f4c4168c558406 0x15940588248905b)) (q (w 0x14cc2754c5984aa 0xc541e24c5b868a 0x9541384c5d8626 0x103c62c827298bf) (w 0x318e069800898c3 0x3196205833f12b9 0x88e181822305c1 0x15fc11187e5060d))))) (q (q (q (q (w 0x319e13682550492 0x31a60fe82d5060d 0x31b612a8c6b82d2 0x1ae4104857b0cb1) (w 0x2162637c7fd060e 0xf7c3ff86bf08b6 0x1ae40698c5907d2 0x18846308c650d6e)) (q (w 0x14fc29c85330a7a 0x1ac42e085c50ae6 0x1acc21284190d7a 0x1ae2630c675082a) (w 0x14e429986b7178e 0x17f4230887a978f 0x21ee2b9868d0c06 0x9dc13880a90491))) (q (q (w 0x31c40ba8c6a98e3 0x21ec35f857f0b16 0x31840a784150b82 0xa3c2fe860318a6) (w 0x5a243dc82d0fa6 0x31ce6388c6b82ea 0xc640b581811075 0x163c12a8a3504e2)) (q (w 0x31a41478c731886 0x102c44d895c8b1f 0x5d4101827118b2 0x161c0b4853f0a7a) (w 0x163e634828f0b1e 0x1abc35b89cf0ad1 0x31cc29f85390c42 0x31a43048603051e)))) (q (q (q (w 0x273e11a8be49137 0xc5423485270be9 0x12842a885f498eb 0x136441e875a8aa3) (w 0x15443e383270d6a 0x1ae463a8a350632 0xb4418389cf0a72 0x31a42c7889b1886)) (q (w 0x2f1a2a8c6bd051e 0x154435f8461056e 0x21ec35e841b0d62 0x1a3407e8675082a) (w 0x180c6298c61029e 0x1f4c416828f0bfa 0xca2c7c28f1056 0x11fc254475b868e))) (q (q (w 0xcc1888313068e 0x95c07980f9019a 0x8240b482cf05a2 0xc24186820303fa) (w 0xd34626482d82aa 0x33406880330d62 0x5a412b80f301f2 0xc3410181fd0412)) (q (w 0x105441686b30612 0x105c20886b084af 0xd341a085c50d7a 0x39420a882d0d66) (w 0xb94356882b04ae 0x21ee2c7828f0f72 0x9dc0ba817f0065 0x95c0a880e510f6))))))))) (q (q (q (q (q (q (q (q (w 0x163c17286ad1056 0x1ac243dc28f0f72 0x1af44e7c417081e 0x2941f583f70b82) (w 0x310e20a827301ea 0x5a46348b170d7d 0x31362b982ab04b2 0x119c0b4858b0d7d)) (q (w 0x31341838c6f03fa 0xc1c2bf82e0989b 0x5940b1820318e6 0x105c35e85c1189a) (w 0x21ec62180d10d62 0x95c09681470d1a 0x17f420a882d0d66 0x1ee42c786090c06))) (q (q (w 0xa3c41582e50d5a 0x196453a868c84af 0xb960968151028e 0x9dc2c7c0d10d61) (w 0x5a40cb818f189e 0xc2418682d3059e 0xc4448a87b4905b 0x29d6108816890f7)) (q (w 0x310e1d783c1177d 0x166c626c5350d69 0x2d2e3088b4a98c3 0x31be205833f0b89) (w 0xa9415381b116ed 0x31d6160830898e7 0x1aca63bc3410065 0x5a263cc6590282)))) (q (q (q (w 0x31f61078c7b842a 0x31fe25284290211 0x87a640c8b7094d 0x3e2641c8d3182e) (w 0x4e417e4c858176 0x10144ef4c878562 0x2e6e1f98b9a93bf 0x1ab25ddc0af1775)) (q (w 0x51c5a84c8998f2 0x32360a889309917 0x2b4a4e6c6131399 0x183c4354ad38c1a) (w 0x323e2438af090d7 0x214a5f6c0d517d9 0x172c4aa48538912 0x29a61a18a6892ab))) (q (q (w 0x1f821e6c4890799 0x121436247e185e2 0x29e630d8a788d8b 0x2daa5e1c1671785) (w 0x10d46374b6b8bae 0x27762e689dc98df 0x2dfa525c5cf1495 0xb9c4d94b7f8c3a)) (q (w 0x291e00a8a469367 0x1772480c60d1201 0x186c3054c918c1e 0x276630b89d89927) (w 0x1252243c48708ad 0xba40eb4c958902 0x326630b8496992f 0xb9264dc2e90ef5))))) (q (q (q (q (w 0x183c43642e58c36 0x2be61768af890db 0x1fe03f80030101 0x29e2040c43515a1) (w 0x18545254a79890a 0x2d263098b489497 0x1ec24d9c61d1365 0x171c48047b184a2)) (q (w 0x12162428c929203 0x2762649c48911e1 0x17244d749d9827e 0x326e30e8c9a935f) (w 0x149a64ec5a3140d 0x1241b04c9f838a 0x274c2cb856a9943 0x288600a8a208b2f))) (q (q (w 0x40e00180050205 0x24fa59ecb3d03cd 0xc1a49fc6090bfa 0xe843384ca385a2) (w 0x22ec2e04ca58e3a 0xa3c299882a994f 0x92400281869953 0x32b619984109957)) (q (w 0x1aca657c01504ed 0x17f458b4cb1892e 0x60460d4b178c06 0x32d605785709967) (w 0x1afa65bc28f1055 0x15cc2bf8a0b9416 0x36265cc6030bfa 0x15a40738cbb880a)))) (q (q (q (w 0x1adc1248cb90b82 0x32bc05482510d72 0x18840f2827704e2 0xaac629828f0a72) (w 0x19b20f2c28f1056 0x17f424b8bc51126 0x32ec2b44bc58c12 0x70c0dd82490006)) (q (w 0x9c40f380a904a2 0xc1c2e08cb301ce 0x14943cb4cb9861a 0x53c0a5811718de) (w 0xf4025857f0b02 0x31c46338c590386 0x964186827103ce 0x27723cbc0d3060e))) (q (q (w 0x1a3463486bf0a0e 0x1e5c0ba8b5702d2 0x17f406980d50012 0x96429f86b70d72) (w 0x20ac29c86211972 0xa3c654830d03ca 0x1ac20f2cc53060e 0x181c06281e5127a)) (q (w 0x14f435a82570c12 0xa3c415853f0d5e 0x15cc6368a0a83cb 0x9dc1398cb302ea) (w 0x1ae429c86b703ca 0x17f418382ab1056 0x314c654828f0c06 0x1e5e1cf89b683cb)))))) (q (q (q (q (q (w 0x15a20f2c1e50fa5 0x181c49e49b7949e 0x95c358893d8c12 0x1aca505c0c50d5e) (w 0x319e0968a4f8d8a 0x127c45b85e70705 0x3f42a8889b0936 0x319c0a7868d0446)) (q (w 0x14fc3578257051e 0x94465486b903ca 0x1f4c1838c5304e2 0x354004803d0096) (w 0x314c0f38a0b01a6 0x88e29e86b50a7e 0x240378bc10cb1 0x1adc629860901a6))) (q (q (w 0x1ae429f86af0a72 0x88c00a80671952 0x1acc0ab86588aa3 0x282e1cf83a31137) (w 0x95c32c8157149d 0x2f143594c67825a 0x2f16042812d04ae 0x1544054801501b1)) (q (w 0x314c13b82710446 0x1abc6338bc502aa 0x1f4c654853f0d72 0x1f4a111c7d3061a) (w 0x13643aa4551861a 0x53c6584bc58e82 0x4b412b86090bfa 0x32a435c85511416)))) (q (q (q (w 0x14e460445518fa6 0x5a463486bf18cf 0x5d4139830704a2 0x1f4c65486b90446) (w 0x23cc35f4c6d98a6 0xaac128816918d2 0x17f46368273060e 0x1a3411181750c06)) (q (w 0x1abc62987d30aa2 0x23ce29c883c8aa3 0x263c25585730ad6 0x5ac12b8607097e) (w 0x1ad40f286bd09b2 0x9b465486b90302 0x12820f2c22318a6 0xc4c18a83e7078a))) (q (q (w 0x14fc0f285508447 0x13442b541e5996e 0x31b60c78c708aa3 0x1c42654c4db0b7d) (w 0x121a658c6670746 0x1e40044487879e 0x14fc357407980f6 0x82432c83a300f7)) (q (w 0x32e665b81e50fa6 0x32da65ec4d90d79 0x9541394cbf8a7e 0x306c41d4cc18b7e) (w 0x9dc139816b04aa 0x7f40b48b810a86 0x32dc3e981e50406 0x2d5c184483b98a6))))) (q (q (q (q (w 0x1174096868d1987 0x18242fe8491092e 0x79465b820304ae 0x14f435a4cc58fa6) (w 0x13642df86bc998f 0x32e46624cc989ae 0x332e29e8cb6998b 0x53c34685fd10d1)) (q (w 0x2a2c35d83090d7e 0x1af42b9858304b2 0x332c35a84d91992 0x32dc10181fd02d2) (w 0x1f4c66286b303ca 0x248c41d486989ae 0x23cc11a82709077 0x181c26084bd02d6))) (q (q (w 0x32dc10181fd02d2 0x12f63e98c5303ca 0x5a411a81e104e1 0x1f4c1018c5303fa) (w 0xdb2491c1e5196e 0x4028845f0a22 0x1a342af8161061e 0x5c40a782250c66)) (q (w 0x5ac0c6830904e2 0x15dc43284bf05a2 0xc6c49186bb11e6 0x1af44c785b9097a) (w 0x95c17686070c06 0x7f40b4824b05d6 0x33143598c530406 0x18242fe886900d2)))) (q (q (q (w 0x7943e982090cb2 0x32e465f86af196e 0x13ac2c68a3c8003 0x10c42e285c11556) (w 0x1ac418e883a80a3 0x181c25c800100a2 0x5a42a182570c12 0x32dc3e9820303fa)) (q (w 0x32fc3578cc50d66 0x323c358400183ca 0x331a034c43100a3 0x15ba000ccb70002) (w 0x222c3e941618ae6 0x60f28cb70002 0x4120b8c3e9081d 0xd3401a41e5814e))) (q (q (w 0x95e087815a8497 0x2a62175c361072d 0xc1c2e285bf07de 0x5a410b8c2509c6) (w 0x218c5ca87b1047a 0x32ea176c5331056 0x2fcc29688fd1392 0x16fc1f780e70b2a)) (q (w 0xaf4612830d0b8a 0x29c152430f860e 0xdb629781868637 0x6c564830f042e) (w 0x20ac176827304e2 0xa92176c53310c6 0xaf40b38849137e 0x9c400d836c88bf))))))) (q (q (q (q (q (q (w 0x20ac3d8816504e6 0x9ba1b6c53310c6 0x9be00280a7030e 0x9ca25ec51513dd) (w 0xdb4571451181a2 0x1ec62308ad28c67 0x14cc4158abb02d1 0x12ca3e9c63306da)) (q (w 0x29b441dc59702f6 0x3ec44f4869847a 0x1aec43287e69117 0x1afc346846110d2) (w 0xc1c61282ab161e 0x20ac2fe852d0fa6 0xdb4176853310c6 0x2d412742ed8c66))) (q (q (w 0x2c5c35940b58512 0x19d44ce86b2849f 0x2ae2144c41b082e 0x22da1b6c51d0b22) (w 0x55c184463388de 0x1f9e20d893c8fa7 0x227e55e818f14d9 0x5a2479c0050209)) (q (w 0x7f455d49238462 0x28f61f48594927b 0xc1a54cc4ad0abd 0x2ae615e884903ba) (w 0x2c3e30386031761 0x19641d2812d1715 0x1a340a786b30296 0xbb435c87b91816)))) (q (q (q (w 0x53c359845b0c5e 0x1ee4605862f0d1a 0x219435d4b8b88c2 0x80c1834c538bb6) (w 0xa9c0248104996f 0xfcc5524cb996c6 0x32fe2b28c0c9977 0x13aa662c5390d6d)) (q (w 0x17042df84411892 0x182430386030bfa 0x18bc4318cb705da 0x1ad441e89969893) (w 0x31224cbc6070d62 0x180c2fe85dd0ae6 0xbb435c8c671716 0x312631788630556))) (q (q (w 0x188435b8a270ad1 0x1abc30486030a72 0x15cc62988630a7e 0x319c2ee8c491716) (w 0x1ae443186030bfa 0x289e5c5862f05da 0x1ee4605812d14f1 0x2e2c31782ed0d72)) (q (w 0x218c03d8a270d66 0x2e2e0ab86b2944f 0x21aa624c53910c5 0xbb435c8c5388c2) (w 0x18bc62486b7144e 0x1acc22d886a98cf 0x302c633868d029e 0x18bc17686b90f72))))) (q (q (q (q (w 0x1ee662486b7144e 0x117a513c46714f1 0x83c624c1691246 0x2b32633c209042a) (w 0x300a566c6090bfa 0x300e1868215041e 0xc3415f82bd18f5 0x18241728c02998f)) (q (w 0x21aa664c0010d56 0x33243568ccb8576 0x109a664cacd0cb2 0xc1c64882ab0a1a) (w 0x63c20b841d0842 0x261c0c386bd10ca 0xc29c85351072 0x1aec11885db0c06))) (q (q (w 0x1ee400086ab047a 0x3da20ec5430d6e 0x5fc008883905ca 0x1824136841d0012) (w 0x1ee433a884d082a 0x2e8a20ec0010d56 0x180c210c5c10ae6 0x1af435886bb0c0e)) (q (w 0x9dc06886b1082e 0x1054112823d083a 0x332400086ab0f72 0x261a20ec6b30cea) (w 0x64c12c8539157a 0xa8c62785c10a6a 0x2420b81b50d7a 0x9c428880cd0d62)))) (q (q (q (w 0x1054426841d04e6 0x1adc2a187b90bb6 0x1aac35986751992 0x300c32c441d8002) (w 0x4e4356812d026e 0x17f420e8493084f 0x1acc00086ab0c12 0x14361768c40883b)) (q (w 0x1dde42687770011 0x1074620c50d0d71 0x332653c86b8883b 0x1ae429f8a790d5d) (w 0x21ac6624ccd8a66 0x1ab417985330d72 0x1ee4666812d105a 0x107434686750d66))) (q (q (w 0x20e40a3882c85e7 0x19d435987b905e6 0x1aaa179c41d0d1a 0x11f2416c0011286) (w 0x1acc30486591912 0xb244914cc58d72 0x303c666c2a9054e 0x303e0d88101000e)) (q (w 0x331641c85331989 0x20e46628145181d 0x1ee42ed82f3105a 0x1a3433a80010d56) (w 0x1ddc3dc42f3883a 0xbcc33a80010d56 0xbcc4a1883885e7 0x1aac33a841d0d1a)))))) (q (q (q (q (q (w 0x2a5428142f38002 0x18242fe8b24883b 0x1dde41c82ed0d72 0x20b610782151245) (w 0x1ddc32c814b060a 0x1aac3dc88390582 0x2c843584a958002 0x2c9613b80d51643)) (q (w 0xc1c15f892302f2 0x435587b9105a 0xbcc359868d0266 0x2b365668658981f) (w 0x1acc54a868d181e 0x20e417686b905e6 0x1ddc0a58658952b 0xa82607c2c10616))) (q (q (w 0x5e41384cc5820a 0x331415e82bf02d2 0x2400086ab0f72 0x333e0a58c02998b) (w 0x2a5466287770cb2 0x1acc00086ab0012 0x196254ac83905e6 0x404150882d0eee)) (q (w 0x435587b90582 0x20b456647779072 0x1ae400086ab0f72 0x435582a305da) (w 0x2a543bb868d1072 0x2b32662c2f30d66 0x1a3466283031806 0x1acc00086ab0eee)))) (q (q (q (w 0x20e417686b905e6 0xd6c53f4777952a 0x9dc25a80d90a06 0x16fc0c984df14da) (w 0x2c5a25ac0030b82 0x2ff435e84b50ae6 0x1ae428285070d6e 0xafc15e816905da)) (q (w 0xaac3dc80010d56 0xaac2f180dd1072 0x1a3454a86030bfa 0xa8a25ac2f30d66) (w 0x12d41834a95847a 0x1ddc60787771072 0xbcc35980010d56 0x3fc15044b59072))) (q (q (w 0x34c59047778582 0x1ddc346813304e6 0x1aac3dc84b50476 0x20e417986b30002) (w 0x1ac420c893e896b 0x1a34099827301a6 0x1ee411d88390582 0x1ee23bbc0010d56)) (q (w 0x8ec15280a704e6 0x1ddc00086ab0f72 0x1a323bbc2f30d66 0x1aac096813318ea) (w 0x21aa49fc8390002 0x5a40c783070556 0x1ee4138845f0fde 0xbb435c80010d56))))) (q (q (q (q (w 0x171258bc6b71072 0x19640cb8be3082a 0x70463386bd1246 0xa6435d83071496) (w 0x435587b9047a 0x2c5c17686b90d6e 0xbcc25a893f1072 0x7413b4b178d66)) (q (w 0x29b400d82729643 0x248c1394bfd847a 0x2c94607c01b02f2 0x2c5c0da81af0012) (w 0x24fc00086ab0f72 0x1acc17984b50eee 0x12d60bf800885e7 0x180c3bbc35509e1))) (q (q (w 0x2c5e4918270927f 0x1ada592c3550d6d 0x1fbc0b44bd397a6 0xbb42658c1a98cf) (w 0x1a43594cc58b7e 0x31435d860908fa 0x15cc2e0812d082a 0x118434640698d72)) (q (w 0x17745e781fd1446 0x1adc283847d0d66 0x17f42a184eb0a6a 0xd2420a86090c06) (w 0x20e2511c12d032e 0x1962100c2ed0402 0x20e441683091446 0x80435c84eb0a7a)))) (q (q (q (w 0x71c0e585ef0d7e 0x1aac1188197162e 0x288e2e083490002 0x288c41680690cb1) (w 0x29b413882770612 0x1aac41c82bf060e 0x1cc00440698002 0x13ac1a485c09447)) (q (w 0x58c034853d162f 0x17bc4ea86be80d3 0x181c301855b0ae6 0x1abc35d84ad044a) (w 0x14fc15186b70d6a 0x1ae40e585390a7a 0x18bc54a81670402 0x1aac0e381a903fa))) (q (q (w 0x1ac2100c8390002 0xe2c004831d148e 0xe1430480670082 0x306c65e84be948f) (w 0xf2c52381e702d6 0x8942ad855f0ae6 0xa8c1538b63107a 0x150c30386030a72)) (q (w 0x1aac54a86bb0972 0x18bc1d182010002 0x435588390352 0x180c41e84f2948f) (w 0x1ae2279c6b70a0e 0x16442f747a18f42 0x18f45dd85f08b23 0x104c19e88b0979f)))))))) (q (q (q (q (q (q (q (w 0x2a545e14cbd881e 0x2a52668c2bf035e 0x1aac30185fd1276 0x14e435b85070002) (w 0x2249dc5330d72 0x1a34669c0ff0202 0x291e523865899ab 0x412631cbed18c5)) (q (w 0x2bbc2c94cd788e2 0x41266ccc010b22 0x77c6124cdb821e 0x435587b90d7e) (w 0x300266ec62f10c6 0x14cc48c8cdf8a72 0x80c63481690586 0x1aac3dc86bf184a))) (q (q (w 0x337431788630002 0xc7e2c4831e99bb 0x1ae4183820f1599 0x2a7426d88391246) (w 0x171400086ab0a7a 0x30fc35a4acd99ba 0x181c3018acd19c3 0x89466e8a950d76)) (q (w 0x2faa566c0010d56 0x15cc20e8acd082a 0x32e41be84270bde 0xa8c51483170d1a) (w 0x43558a9508b2 0x1ac2566ccdd063e 0x1aec30184351376 0xa9c07d8cdd152a)))) (q (q (q (w 0x2b3422c80010d56 0xc2410081d09377 0x248c23c810f0226 0x17142e084e70bca) (w 0x1aac15382a31376 0x123466e831f0002 0x30fa089cacd0622 0x15cc2f286b5083a)) (q (w 0x11042e285c109ba 0x1acc3e384711972 0x1aec30386030226 0xa8c1128cdd152a) (w 0x30fa089c0010d56 0x181c30182018a2e 0x2b3611289bb8d76 0x139c4918519187d))) (q (q (w 0x180c2e28acd062e 0x337454a86bb0c0e 0x16242b982a3044a 0x1aac08985f30be2) (w 0x1ac2566c6b50002 0x2a5435d843516f6 0x1a3415380fb19ba 0xc5a5bdc0010d56)) (q (w 0x181c3018b7b0402 0x15cc15182250d76 0x44c2f985f10b12 0x1aac66e8a950d6a) (w 0xe5a100cacd0002 0xc02086af066a 0xde43588105079a 0x22ec218844106e6))))) (q (q (q (q (w 0x2b3420a82010d66 0x337454a86bb054e 0x1aac08985f316c6 0x32ba100c6b50002) (w 0xd0c2e24335802e 0xc941cb4acd868a 0x2aec0498a46864b 0x1ae449181cb039e)) (q (w 0x171427084e7069a 0x26ec18b8acd066a 0x80415381010012 0x8942f985730d6a) (w 0x16245b18a950546 0x435581130be2 0xf343584a4799ba 0x291c20a8a7f16f7))) (q (q (w 0x15cc35a89bb0d76 0x89408985f30be2 0x43558a950546 0xf3c22b4a4799ba) (w 0x20419286b106a2 0xcd45668a470d5e 0x40400489bb062e 0x182430186b50402)) (q (w 0x89466e8a950d76 0x2d8c15380fb0546 0x17c42c485730be6 0x80600086ab0226) (w 0x4b44168be30cb1 0xbb418483070d72 0x22ec359853d1072 0xc5c26e85c5082a)))) (q (q (q (w 0xc9666e80010d56 0x135400e84070661 0x137c54e817b04ee 0x148428b8923096e) (w 0x80429d83250622 0x44c2f885f30b12 0x1aac66e8a950546 0x14f44ba41138002)) (q (w 0x113c1e342018226 0x11401c806f0706 0x79c29f80150012 0x65c2f385e9062e) (w 0x17142e08ac309ce 0x9dc0548a6d0c96 0x5a44ba817504e2 0x1aac08982c70596))) (q (q (w 0xe61008cdd0002 0x265c23e84310d65 0x240378659026a 0x14fc29c80150d5e) (w 0x182426b819703ce 0xb3434682c30d5a 0x2a4536864b0d72 0x25d40ba827104ee)) (q (w 0x44c16382cb02d2 0x80466e80010d56 0x30fa01cc039082a 0x1aec30386030a72) (w 0x10c422280d8864b 0x89453683248c97 0x5a44ba817504e2 0x435582c70596)))))) (q (q (q (q (q (w 0x16fc2b982010d6a 0xe60898cdd0072 0x44e359845b05e5 0x9cc660823d1621) (w 0x10c4222820181b2 0x435585bf0226 0xc9601c86bf19ba 0x10c422282010b7d)) (q (w 0x8f411885948403 0x1afc49d8b10932f 0x26ee66e80390ae6 0x404346842717d5) (w 0x265c4dd82590542 0x2420a85bf07de 0xe410086b3064a 0xc9600086ab19ba))) (q (q (w 0x265c0b38c0f04e1 0x2ff42df83ef1622 0x337400086ab064a 0xbb441c43258072) (w 0x109e0bf81831836 0x1aec20a860915e1 0x3540628bfd0d62 0x33742dd842704ee)) (q (w 0x109e19280010d56 0x1adc41e8507127d 0x337453686b50a72 0x27ac35c80010d56) (w 0x14fc357853300d2 0xc942dd80390d7e 0x1aac66e82710462 0x192c08940698002)))) (q (q (q (w 0x1afc66e827700d2 0x20e2034c4270072 0xc9403485bb198a 0x16ec2998cb28227) (w 0x1a466e83250226 0xc4c49d859480d3 0x170427585731232 0x4355853d0b8a)) (q (w 0x14cc01c86bf19ba 0x15cc61f411380d2 0x14f429c85c10d6a 0x29b413886bb044a) (w 0x181c301811302ea 0x1a466e80010d56 0xc9622784a08227 0x17142e0846105e6))) (q (q (w 0xc1c1608b9b0d1a 0x2a740c9819714da 0xe435f80010d56 0x44c41c85c50b82) (w 0x2f4a179c06919ba 0x314429a86af177e 0x265c32c831309d6 0x5a455d87ef041e)) (q (w 0x171435c82f31092 0x20e435382ed0b82 0x435580690226 0x5a201cc03919ba) (w 0xafc15e898702f6 0x337400086ab05da 0x44e05382a880d3 0xe4179c23b04e6))))) (q (q (q (q (w 0xe666e80010d56 0x1afc213c2c714e1 0x16560538272889f 0x435582f319b9) (w 0x8ec2ca82a085e7 0x40425a88388543 0x337400086ab0582 0x16563d886be896b)) (q (w 0x1af449dcad30d7d 0x2c742cb493f8072 0x1ad426c893f0d76 0x1ae40b4846102f6) (w 0xbb415f82bd0d7e 0x1af4303883912ea 0x1a340b582ab0072 0xbcc66e8271096a))) (q (q (w 0x24fe00086ab0552 0x2f1a4ddcad30d75 0x12d434682ab08c2 0x435582a905e6) (w 0x113c66e8271127e 0x1aac138893f02ea 0x1962227ccdd0002 0x7a40fd81e700de)) (q (w 0x1bc4f68658896b 0x69249fc60900ce 0x13dc27882870a16 0x81432c81350602) (w 0x180c2fe893f03ce 0x62c0e980390d7a 0x429f86af006e 0x69666e8175096a)))) (q (q (q (w 0x692143c0d10ce9 0x14e435b883d06aa 0x1ab4346853f0d5e 0x1ad400086ab14aa) (w 0x1abc41e898c834b 0x35429f85390d62 0x1af435a81a50012 0x5d413b82f30072)) (q (w 0x14cc35c853d19ba 0xaac16682cb1246 0x113c14d8cdd047a 0x220d2c0010d56) (w 0x2c3c35b4301866a 0x89429e85390d6a 0x8f435d81a510ca 0x43558cdd089e))) (q (q (w 0x1ec435e41a58072 0x1a3435f86bb0072 0x69441c89750582 0x4355844f047a) (w 0x1ae20d2c2ab19ba 0x15d415582ed1632 0x33740d28846889f 0xa8a25ac0010d56)) (q (w 0x142e00086ab034a 0x1ec666c81cb0b21 0x1aec3038603187d 0x1aac66e81a5152a) (w 0x211e28582250002 0x2efc18c8a0b0715 0x14dc205893f8d5e 0xc2414486b10c12))))))) (q (q (q (q (q (q (w 0x1aac41687e50d4e 0xe435e8cdd0002 0xc1c20a86b9034a 0x180c2ae898f0796) (w 0x1aec01c86bd0c0e 0x1aac66e81a5152a 0x142c11284b50002 0x1ab4423850d0d72)) (q (w 0x12d60fb86588513 0x30fc2aec5391071 0x142c112828905e2 0x2a5435d86070c06) (w 0x43558cdd034a 0x337402083008513 0x19d426b899a8603 0x7406686b109aa))) (q (q (w 0x17f40c1827701aa 0x1ad401c86bd0c0e 0xc1a285ccdd0512 0x292a423c839034a) (w 0x211c3d886bf08c2 0x142c00481010d1a 0xa8c15382310a7a 0x1aec17980390d7a)) (q (w 0x12dc35b82890d6a 0x1aac66e81a5152a 0x1ae429a85430002 0xa2614486b50a1a) (w 0x13c1b483390f81 0x21c044838b0712 0x14dc3578bbf1416 0x43c491868d0316)))) (q (q (q (w 0x1a9c32c8bc3025a 0x20b43d883090be2 0x182461281e90fca 0x1af42bb85790ae6) (w 0x21941518231054e 0xe454a86bb0512 0x43558cdd034a 0x2df45e5404f8a86)) (q (w 0x1abc0f3817f04da 0x14fc18087b1179e 0x150c11882f30c0e 0x157441e86bd09b2) (w 0x20e429e86b50546 0xa2443282a7009e 0xe466e8a950d76 0x31040d280010d56))) (q (q (w 0x6c05380088073 0x11c14f827104e6 0xe466e80010d56 0x1a422786bc809f) (w 0x93a043c6bf0d76 0x15ac3ee85730402 0x1adc259808710d2 0x9cc00d8009036a)) (q (w 0x1a344ba86bf0556 0x5a40c9817b0582 0x70c0f18839057a 0x13c00086ab054a) (w 0x21e66e82710072 0x1abc03487e70d79 0x1ac427f853711fa 0x34c05581b90cea))))) (q (q (q (q (w 0x1ad40438007109a 0x25d415e816902f6 0x78c06281c31072 0x1aac1388273054a) (w 0x13c01c8cdd0002 0x7044168b1a80d3 0x78c41c82ed060e 0x2fe435840878532)) (q (w 0x2435a86af01aa 0x9dc0da85350a6e 0x1a9c17686b9010e 0x196411d82310fca) (w 0xe414c8307105a 0x337400086ab00d2 0x14ec49f84d4834b 0x182435f84f30d6a))) (q (q (w 0x1ae41848087033a 0x1f9410f81970d4e 0x20b417681c10462 0x12dc01c8299060e) (w 0x3374034823d034a 0x69466c80010d56 0xbb466e8231047a 0x1a414c83070382)) (q (w 0x69601c80010d56 0x29fc0ad84750251 0xc01e80d90862 0x2fe4357420181ce) (w 0x14d429b86b10d6a 0x80400481b901aa 0xfbc0738b110182 0x65c0d285c50b7e)))) (q (q (q (w 0x20b410f86a70cb2 0xc2435c81c10fca 0x8f402782ed060e 0x9dc11d82990462) (w 0x1aac01c8069010e 0x24ca0d2ccdd0002 0x20f4358819b063a 0x1ad435780d5001e)) (q (w 0x14f429f8c731246 0x20e40d481b303be 0xa640438277034a 0x181c0278069047a) (w 0xe466e80010d56 0x13e06982728073 0x248a034c26f0209 0x21e139827702f6))) (q (q (w 0x300a0d2c299060d 0x8c466c420182a2 0x114c4f385e0849f 0x21a44d6894c8513) (w 0xafc15e81690072 0x166c4dd82c30d7e 0x1ad415585ad0c1a 0xaf40b4846102f6)) (q (w 0x1afc160868d057e 0x183c2f042f38586 0x16fc18785730d72 0x11842e582f30d7a) (w 0xb0434682ab04e6 0x5d40bc82c30d7e 0xaf40b48193031e 0x182a179c271057e)))))) (q (q (q (q (w 0x2c4c2e243018072 0x1af419cc4e3061f 0x1afc307860d0d72 0x1ad42188a9c86d3) (w 0x168c2d086bd0d62 0x113e35d83010b32 0x171454e8b9b0649 0xafc15e81690b82)) (q (w 0x20ba192c2f3047a 0xda422783250862 0x5a41798833047a 0xc9616182bf057a) (w 0x1aea1b4ca050d71 0xaac19286bd0b2a 0x8f416182c10d1a 0x2c4c54e432585e6))) (q (q (w 0x240c2d086b509be 0x1afc01c8ad30d7a 0xaf40b482ab0d76 0x119c11e8833057e) (w 0xb0434682c30d7e 0xbcc192878f0d66 0xc9618e86ae85e7 0x14b435a85a90791)) (q (w 0xbcc35480390a5e 0x1afc35986110f1e 0xe44a643c98586 0x1acc3c78611089f) (w 0x1aa42d482c30d7e 0x1ada179c6b505e6 0x142e2e484f38a6a 0x119c29a886b0d6d)))) (q (q (q (w 0x1acc1e486b905e6 0x1afc160868d0556 0x65441142f38586 0xf260aa830d0946) (w 0x6e22aec1550619 0xb1c152457789fa 0x1f06567891e8b2b 0x2d8a3f3c9c90ad9)) (q (w 0x5b436b48478352 0x414a48658e26 0x24ce00087909207 0x2bf249fc4ad16d5) (w 0x256c18382110a9a 0x26360008b9c92eb 0x153a4cdc2d502d1 0x16fa4bac97505aa))) (q (q (w 0x68427a49bb8afe 0xd5438844f58bae 0x417786d293cf 0x21562e9885493db) (w 0x17ba502c2c30545 0x22f44ab4a478586 0x174c2e786f2917b 0x1b4c0d086de959f)) (w 0x2bf630b849495e3 0x4de09b81330ca9 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,516155),(6,515043509127709532471063355532),(18,9187577560622870315190),(20,65289410570967669760229511),(28,63),(39,118209782366355),(40,117655462412310),(52,569507732995346904683549778058),(60,113811198722191),(61,1433678),(63,113261375783055),(64,1121529362552316105),(67,1040434330542112918),(82,116560246309013),(90,36574285958212751206883353),(92,64383048328715367900954771),(129,102265051635847),(131,12483526811),(132,123709286916303),(137,842270998262898835),(155,684626314707345437),(176,1094498968359288949),(184,1103500670391722134),(209,32340684347767820887670790),(210,869297544433631403),(242,85772310077578),(256,106115422691473),(259,1139540462124204220),(272,1080969475564880016),(273,72543851184605551442641040),(279,37178785752499914044407826),(293,1049431082355728518),(294,8154384215269987958920),(295,42041866003515193292071974043978719404),(299,8265136729060617158800),(304,316949224417054769037235871783),(311,69519986937908557700620435),(323,118209782145048),(324,4929066279031579971574444889440282),(336,846779546565165203),(370,58336611337117062203711582),(373,70729835225347756234227850),(374,16174817343),(377,123158255870139),(384,70376932425822),(391,1135044011537268916),(397,846779546229465235),(399,139104932831445),(402,113256610586695),(410,12282093703),(412,9298280542513910939817),(425,1121520016703504534),(427,4611978786491785805853),(436,8855000171862177931352),(438,76473708765689468830515373),(454,1013423729236246666),(470,116562259992721),(479,1085484072456257681),(483,1080987069898670224),(484,1013428676367556761),(486,517970587902730319),(488,16711917781),(489,34458149440711615975153682),(518,7933045819780329840787),(526,1090000867967975594),(528,75263601813954542095228978),(531,139100906021032),(551,70377133752414),(559,70729281732942006387622062),(573,138553499295900),(574,4169401061505165950993),(577,4722803379867624931353),(578,4501537040870077489214),(579,549502382296875034),(599,4206317070397085155368),(602,79172420902959),(606,9335137998014611202235),(633,1892458),(634,486447588594638895),(640,1135039056150757441),(645,15503171707),(646,1974335),(647,37783396502006285545832488),(648,118209782366361),(660,1135037413930541228),(677,563003285641371680),(679,139104932995244),(680,1099011915244781735),(683,968374535333232778),(686,123708011577497),(699,1067448780742549642),(701,38689795628729639024984081),(711,100615582834774),(712,9335169527061367193780),(714,1139513522210095258),(715,9298276039463032750258),(784,1859759),(785,9334921794992907550880),(786,224853617901608),(787,3318049),(788,213308745809960),(789,3186983),(790,1117010367815278650),(791,12886392895),(792,842273746773524627),(793,1013431426757615773),(794,3350823),(795,1139544311555875029),(797,16644751479),(798,136355885244595),(799,1135043461982617789),(800,544971292731129894),(801,224306009833544),(802,4612167936026263920666),(803,824256600223375531),(804,1139543211977154769),(805,9187491977930661314694),(806,8301958174457740894356),(807,200664362090536),(808,68725987016736),(809,517964540521439258),(813,864786795631353905),(836,1116976274834137143),(864,105565331505215),(865,102266258841655),(866,508960090113040416),(867,783705505234690097),(868,8264925050529462878257),(870,1080959577744744497),(871,9150422825756194070571),(939,508960089509019718),(940,14832836817),(941,941344690761965702),(942,9150621011629736509529),(943,783720353071489158),(944,3793251341227086427845493579808850),(945,119311441690777),(946,4464539943539661078553),(947,131951059804241),(948,4722915988551550877758),(949,4464621029226963206169),(950,752166015937077346),(951,6752310036589534044258),(952,119311240405195),(953,71334740879533037279838348),(954,3800308532600855978026),(955,549498535348551759),(956,770149624362426406),(957,38689795484596856347287584),(958,5313171253318866632729),(959,105565599940671),(960,968386083359498375),(961,105565600006207),(962,126458199482487),(963,136354878636151),(964,136353804632183),(965,4868362675143939162794154221756555),(966,136354878374007),(967,1835103),(968,3947882487389555646478),(969,6862670714668163915790),(970,837765195383570446),(971,4722875442959758254112),(972,1094477525801844870),(973,118211527385238),(974,4464643552723060965414),(975,544997684231585830),(976,72540272088361053138387000),(977,1040450275608158358),(978,139104596893867),(979,38690238206454625577926688),(980,136904768675993),(981,1139547611231568050),(982,1085491219751624864),(983,4722659249834732945440),(984,626472622208523650349258932401),(985,132504104542368),(986,1085491219751575712),(987,15033958529),(988,12214837311),(989,1008911882130563130),(990,138553499058305),(991,9298028310144358809756),(992,73450582312183786861117594),(993,1139534415280070816),(994,1139534414675706009),(995,139103322218696),(996,100063276130355),(997,1687647),(998,1135043459901522039),(999,626472622208433566263493066932),(1000,1117005969500332110),(1001,123708011675793),(1002,14362787959),(1003,1139516820342284448),(1004,1040432131183337622),(1005,136905573982361),(1006,1121529912374952103),(1007,136905573671081),(1008,67707852753721205614714937),(1009,1117015867252465760),(1010,106114953126063),(1011,73753441168057331587858579),(1012,16643973175),(1013,16644489335),(1014,139104933011672),(1015,106115422896301),(1016,1139516821147631770),(1017,103366643826827),(1018,842269349062525062),(1019,1117025761380720704),(1020,1116998272918937664),(1021,1117015865104982112),(1022,132504104698031),(1023,1139547611231699122),(1024,1013431426219999344),(1025,136352327803005),(1026,16644571265),(1027,1139547611097473240),(1028,4501523519625499435034),(1029,1117010363989803073),(1030,1139547611231748312),(1031,136352327802993),(1032,128108138078310),(1033,138555109933185),(1034,16644833409),(1035,136355549806721),(1036,136354475802753),(1037,136904298733721),(1038,1013430876666159264),(1039,1085473625686253728),(1040,1139543209829310624),(1041,8154433764212744593544),(1042,103916131229862),(1043,15704998011),(1044,61057616845031901366419595),(1045,12483674175),(1046,7121285486199533084817),(1047,1753183),(1048,1089997560506671187),(1049,138550747488379),(1050,1134992872366907451),(1051,4612217506411644985406),(1052,12886327359),(1053,5111781311830583937523975525310631),(1054,133056611278947),(1055,8634085096041432768608),(1056,136355885326525),(1057,118211795427475),(1058,133055269232743),(1059,846779546028318867),(1060,869297544702107818),(1061,102816619348115),(1062,102816619372691),(1063,138553498763357),(1064,783682963769843762),(1065,481941790816600143),(1066,4243030393119402549274),(1067,6494024117452704669832),(1068,38690238463189494776291420),(1069,36876591452328370553446455),(1070,6604483882421530288226),(1071,38690238463185095320100893),(1072,292188609688972200265315115030),(1073,12215238719),(1074,8486430115490425069607),(1075,38690238206454624839532573),(1076,623996742166819330510256767145),(1077,563012083009683516),(1078,75263601827467539866550332),(1079,36574359866791184122036249),(1080,6530723898583773839392),(1081,76169447916702588443394204),(1082,623994624701744420907103101084),(1083,38690090871222504912248857),(1084,3800308532600788828174),(1085,1085491218744606873),(1086,3800308532600855977998),(1087,38690090632502035633012768),(1088,16912228445),(1089,9039877491848988205263),(1090,105561236906039),(1091,4169243409676597600270),(1092,1117027414004408500),(1093,102816282927131),(1094,139104060407989),(1095,6604465837232668205094),(1096,6973445756352802979872),(1097,1080977166776803345),(1098,1085491220020134095),(1099,65591900464948588764602508),(1100,1139544860908855483),(1101,106113677393936),(1102,1080943079768596527),(1103,8966153550553756868782),(1104,9039481123398356893752),(1105,3947882487389555646502),(1106,9150449786876590481433),(1107,113811668656262),(1108,8302003222551797006486),(1109,1013428127551529110),(1110,7084252354570109820987),(1111,118211594215559),(1112,121510599164104),(1113,936862535503896711),(1114,972895731106144403),(1115,123709622509772),(1116,968389382498336903),(1117,136904298930380),(1118,8154433776310325674119),(1119,2914864813214439653393),(1120,8596714219736106721327),(1121,36876591452328369479704631),(1122,136903694622889),(1123,1022384192871030858),(1124,972895731106586831),(1125,8302007728900404797600),(1126,8855306449626147848336),(1127,100616656593031),(1128,8302007728900605739158),(1129,132506252378321),(1130,128107333427404),(1131,134156726853683),(1132,1094477526070509718),(1133,123709555318944),(1134,9150598488137598763160),(1135,1094477526070542490),(1136,8486326532155951661190),(1137,869297544030929050),(1138,12953428128),(1139,972895730301067417),(1140,9039481125597648486460),(1141,616564265231226994714391314492),(1142,123709823721632),(1143,139104060383445),(1144,576525630670880830),(1145,85772309971079),(1146,9335151509361906786461),(1147,977398780709625990),(1148,133605831188693),(1149,118209782145162),(1150,1094498968359362743),(1151,1013430876196315281),(1152,563016481593081918),(1153,549472143847800858),(1154,68727396376638),(1155,1121530463808848081),(1156,4464404833902377828377),(1157,8855450584058294812829),(1158,4501537040869876047934),(1159,73752592532275843088703636),(1160,563012083009732682),(1161,106115489833113),(1162,123709622419609),(1163,549497984988602410),(1164,134702725243050),(1165,1035923583082487945),(1166,1040449725315375251),(1167,1099011914909311159),(1168,133604756594739),(1169,842273747646120104),(1170,3579091732100301332494),(1171,4722803383716452499485),(1172,61057026490673648194666635),(1173,8966176068551893532811),(1174,38690090776634818377809945),(1175,4501487490828480430159),(1176,106114214789265),(1177,481917598943272974),(1178,6862972492132048093278),(1179,1035925232752582790),(1180,139101174235293),(1181,1134973634269118524),(1182,106115422871725),(1183,4243237584543737667631),(1184,4612167955270737739855),(1185,106115422724249),(1186,4722929497700561305659),(1187,5903647236803349586055),(1188,1139534414675976345),(1189,38690090871215907842482201),(1190,576529479699775550),(1191,76170628643448889009602715),(1192,4722915978655342190654),(1193,1925166),(1194,562984042241605661),(1195,118761685926023),(1196,123708011675801),(1197,132504104698025),(1198,8486475169637500305608),(1199,74051429380895937810751580),(1200,136905574064343),(1201,1121520017039089872),(1202,623996742240588306150480822446),(1203,1035928531555958952),(1204,9187451391104967786566),(1205,38689795628729639025442895),(1206,136903694917843),(1207,1925198),(1208,130307229155533),(1209,1067476821242183880),(1210,139104932995265),(1211,116010759110803),(1212,1121529913046130869),(1213,9187573055923462873301),(1214,9187564034979104710865),(1215,698125018760708178),(1216,1139547611231781084),(1217,62870046267194771252543623),(1218,1080992019110232231),(1219,76171514204273412018700455),(1220,8855486620551022567574),(1221,9298276039463033012434),(1222,4501487472134567903279),(1223,544999334170386520),(1224,75264118786712700272099528),(1225,38690238422646651493810193),(1226,8006463442074871758880),(1227,9298262511619103187123),(1228,423388947474243613),(1229,1139516821281865896),(1230,1013405584475758655),(1231,69521536631065378811396296),(1232,626471413208890032881827225804),(1233,1139544312227045589),(1234,8154037394664548073504),(1235,123709354016928),(1236,1139544861982859464),(1237,1040450275608510671),(1238,1925215),(1239,4612217505313006010430),(1240,1099011914909532372),(1241,4169256924873861890073),(1242,3579091739248066830368),(1243,73450582415732488866160728),(1244,508960090381549647),(1245,139104933011688),(1246,4722915973707069898807),(1247,1053937981860438171),(1248,94018714427538),(1249,6936818042713121456274),(1250,73450877460088965743984778),(1251,8633918497494601515146),(1252,1053958323832209555),(1253,4722915978655341985847),(1254,562985691509030944),(1255,7969939278235767152729),(1256,2064507),(1257,133605831123122),(1258,563012083009732687),(1259,1040456322989613266),(1260,4464548950739855573017),(1261,9335151511563212128460),(1262,576529479028400157),(1263,14564352151),(1264,133597307232307),(1265,127005875183751),(1266,123708816728209),(1267,1008919573410086987),(1268,134156726722611),(1269,1121524415823511724),(1270,102266795712559),(1271,1139540462862344379),(1272,100617260769449),(1273,1094492920239800467),(1274,1040449725516660871),(1275,4280162597888548659282),(1276,423388948011114525),(1277,576525631207751742),(1278,6604483882421530288210),(1279,1139531666299707580),(1280,1139544860908806301),(1281,8892303539259110441160),(1282,1139516821147631786),(1283,4722897970854774947902),(1284,4722884453457950392379),(1285,869283246352506959),(1286,481936842544504902),(1287,8855306445777454497936),(1288,37783396267791062208323609),(1289,1085473625619144864),(1290,76473745650166570851860680),(1291,16711876725),(1292,14161469587),(1293,1139543212648267957),(1294,9335169527061703000269),(1295,118211594076231),(1296,118211594018951),(1297,788210208870621322),(1298,3579091739248066830365),(1299,4612194978516896579613),(1300,139103053611165),(1301,950326597893455946),(1302,127005875314838),(1303,9335169527061367455961),(1304,4722929499351238410332),(1305,4381532825482060424398508164505674),(1306,1089989871509602502),(1307,950326597893455898),(1308,1085473625686147217),(1309,9335137974920840192145),(1310,1135041812513841332),(1311,1139544311555596466),(1312,1139544311555612853),(1313,869298643475431581),(1314,62871706699349633019265160),(1315,1139544861982597307),(1316,1040450275608510665),(1317,4612231017211802509404),(1318,65289816484907333759189128),(1319,1008868444844187680),(1320,38689795628729638756933664),(1321,76473192009122789901680778),(1322,1139516821147566234),(1323,1040450275608289415),(1324,968390481809039495),(1325,4464621029226963197977),(1326,846779545692643467),(1327,1058449279075721355),(1328,8670816494188309397638),(1329,1085491220020101280),(1330,1058452027854921882),(1331,1085491220020125856),(1332,133055337078985),(1333,1089998117913944265),(1334,133603213631654),(1335,65289816489413132611166344),(1336,1139514622124392616),(1337,481936842544504846),(1338,1085473625149415592),(1339,132504104468625),(1340,508960090381475872),(1341,972895730502123655),(1342,1139544862318362829),(1343,136903762043084),(1344,136903761952921),(1345,136905372664009),(1346,9298280542512233480372),(1347,8597223188624259342486),(1348,9187518998982964994201),(1349,139104932921525),(1350,1139539913106481325),(1351,1139547609687875765),(1352,8929070911221921120426),(1353,626471715514145429128184512692),(1354,1094478076094898346),(1355,136903694885065),(1356,36876591447820373215297586),(1357,1139539913106366621),(1358,136904701575337),(1359,7969754636150751019153),(1360,995380737988083794),(1361,1121520016703463627),(1362,623997044361407791259610415304),(1363,139100905865373),(1364,1139531665762648237),(1365,136905506881717),(1366,8966176069101918019757),(1367,436899747295928345),(1368,1139544862049927341),(1369,1094478076094898330),(1370,1121529911972421813),(1371,53199119357155448965939336),(1372,7121285486199667286183),(1373,106115422879917),(1374,8966153550553756844200),(1375,1080992019110232241),(1376,1121515618388508818),(1377,139104932790485),(1378,932325396946477190),(1379,113809252556943),(1380,9187564044322335940742),(1381,1139544861915447469),(1382,16711819465),(1383,128655343706227),(1384,1089989871509561545),(1385,563016481593065532),(1386,139101174472872),(1387,1008927826257715356),(1388,106115489833105),(1389,121510599155912),(1390,139101174456480),(1391,1094493471136735379),(1392,1121529913046376658),(1393,132504104632497),(1394,851282596369686674),(1395,1094477525197996179),(1396,121510196502728),(1397,133055471313042),(1398,136905574113449),(1399,1080994218402029740),(1400,8633913996085943459883),(1401,74961887282221612415041598),(1402,8966090515553747280019),(1403,8965964399367460831366),(1404,55312857523171686330261546),(1405,139104932790453),(1406,4464548966684787605536),(1407,517964540521439261),(1408,1139547610023698649),(1409,1139547610023592096),(1410,1139544311153000629),(1411,1139544312226742453),(1412,1121520016837714127),(1413,1139544858761240749),(1414,76171514204262965718818976),(1415,4280162597888548397106),(1416,1135041812513890484),(1418,136904768463029),(1419,9187577558973468688552),(1423,1117024664621359281),(1424,109413689245831),(1425,74055672631994578025996458),(1426,15704121419),(1427,116009685147786),(1428,972895730904776839),(1429,1099011914909556950),(1430,103915929870504),(1431,846779546028163211),(1432,1013428126947156118),(1433,9150404751430072582169),(1434,4722803383715915628573),(1435,94018647244934),(1436,38690090776634817572503577),(1437,68010231737541454230691894),(1438,579413066993516285054074077322),(1439,38689795484596856615723040),(1440,123709890822301),(1441,1013428677374443677),(1442,7600707110802758688810),(1443,133605831155925),(1444,4611978784841914384401),(1445,4612122903329330552849),(1446,119311374639250),(1447,1013430876330262673),(1448,106115020095645),(1449,1094478076094660755),(1450,76472675500278829288685715),(1451,106115557032093),(1452,8117414157133615882380),(1453,70427603630808318149271692),(1454,1121529913046163637),(1455,869298644482097320),(1456,106115557187752),(1457,103366643761299),(1458,563008781253206045),(1459,4501487490828480405530),(1460,85768416796689),(1461,486447590205251631),(1462,752135225852944398),(1463,1103514961828012178),(1464,475407665176434700378473496601),(1465,972895730300936330),(1466,8929192521607073153170),(1467,98416425255046),(1468,8966135548799832473746),(1469,963833549088817231),(1470,8486470663288824971398),(1471,4612194960923368357905),(1472,127005875363990),(1473,579423641773510505654519193638),(1474,8634085135073625366571),(1475,123159194714208),(1476,968391031765778567),(1477,106113677795424),(1478,599232499111764944048062873734),(1479,9335151502765642449052),(1480,6862837375892594237487),(1481,4353900032386247614511),(1482,132504104689837),(1483,128107534688406),(1484,2914864813214439620625),(1485,134706416558269),(1487,8744666513181148037259),(1488,76473708734147778764562586),(1489,4501537042520552955954),(1490,752135225852944426),(1491,76473561182725832682512572),(1492,8486511180284925698087),(1493,8302030247448095752349),(1494,9335174021313870815392),(1495,1035947225669755014),(1496,36876591452328371157786674),(1497,4280162597888548659250),(1498,9335174031210079281335),(1499,9335174031210683580598),(1500,4612217505312133333051),(1501,133055739748507),(1502,79170139185167),(1503,113259361722383),(1504,4169446097500835553294),(1506,9298276032309361516649),(1508,134155586650226),(1510,842272098110234792),(1512,824256600088977543),(1514,4501523526773063147562),(1515,38689205319407381053177873),(1516,594269251760900024081905549337),(1517,76473487157030168680571050),(1518,121510397894802),(1519,9335106460720444039306),(1520,1135030814645682332),(1522,134156727500975),(1523,4464621025928226742289),(1524,73450730012249808406995078),(1526,968374537145409671),(1527,968389932053233811),(1528,76168082596386720312918048),(1529,1974499),(1530,9298172441827256565916),(1531,1139547611231781052),(1533,15705333967),(1534,133603213631623),(1535,106115422920864),(1536,9335151511563211866284),(1538,1139513522008596634),(1539,138553297805468),(1540,128651249983597),(1541,102816552321087),(1542,7969961829223346929810),(1543,842273747176317063),(1544,788210208870621318),(1545,96217066512527),(1546,788223404620783751),(1547,123709286916241),(1548,1080992019110371495),(1549,1121530463741853863),(1550,123709890822267),(1551,132503232192657),(1552,134705611301043),(1553,65289410570967669760229521),(1554,139101174456496),(1555,1982587),(1556,9187564045973885362352),(1557,1974378),(1558,58829241442318),(1559,1974318),(1560,1139547610761617589),(1561,1139543209829376175),(1562,1139547609419317416),(1563,599232500218713724553526886600),(1564,136905372663977),(1565,1085491220020134100),(1566,111612913737874),(1569,1085491219280551951),(1570,1139543209829425321),(1571,4501537041969656291378),(1572,70729281732942005917810856),(1573,16912957563),(1574,1925222),(1575,127549859110999),(1576,128106997809320),(1577,563012083009421341),(1578,106114617516192),(1579,83571004678233),(1580,134704335896755),(1581,1049465171041706152),(1582,1080981022584717456),(1583,134702456807590),(1584,15771574391),(1585,7932924208295196156042),(1586,8597218685024632193230),(1587,869297544500756648),(1588,139101174358189),(1589,824257699600760999),(1590,8929061901823508881577),(1591,136903627784393),(1592,1089973376687440038),(1593,6936818041062713122950),(1594,106115422748829),(1595,896308694488260742),(1596,123154966519841),(1597,869293696008683665),(1598,106114953126033),(1599,8302025744398761451680),(1600,1013428127618662560),(1601,68009899714159784504950952),(1602,7969808679346547925128),(1603,38689205188786497842970653),(1604,123158188392481),(1605,106115020071065),(1606,106114214731921),(1607,63227824889878),(1608,4612235521361185701980),(1609,576525630670757950),(1610,576514084792041504),(1611,292760367212609550),(1612,4464548966684519170080),(1613,508942495779250208),(1614,4722884455656973852734),(1615,1080994218401956011),(1616,128656552321179),(1617,139101174407344),(1618,9298086833846011830353),(1619,136905574064332),(1620,136905574195431),(1621,599232499111751435999570624679),(1622,69521204589668203077222534),(1624,8265069165717538734161),(1625,9187577558970112794791),(1626,1094498966211616915),(1627,106115489980585),(1628,914334090999971996),(1629,5111783788315420822729688700616904),(1630,995413729243398294),(1631,606664069463339737252917084306),(1632,1121523862846480534),(1633,106114147680413),(1635,869298644481998993),(1636,1080917243057528864),(1637,4612194984015327404061),(1638,6899906535768945041562),(1639,106115422724241),(1640,76473708734137883092770989),(1641,102814874558598),(1642,102814740168732),(1643,9335065932719629418634),(1644,626472622208523650349258932396),(1645,995384038737985674),(1646,1491007),(1647,9335151511560124752044),(1648,599233709660623286797800988722)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573844,get4 s2573844 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573844 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75a589c0fd0d19 0xb441844b198002 0x2c763ba86b49637 0x1a125cec1a10d6d) (w 0xbb4305492d925a 0x2ee60008bb89787 0x235a149c0010525 0x16d432084bf0ae6)) (q (w 0x28fe11c8a3e91af 0x230a5e3c16d10dd 0x430548c3879e 0x227432d87069797) (w 0x187430c874c979f 0x2440ca821c97a7 0x824185421d812a 0xafc0d68a9497c7))) (q (q (w 0x2fe611e856c97d7 0x6e2601c0a9081d 0xc2a61fc62109fe 0xc741c54c41841e) (w 0x73c0e58094995f 0x331622c8126839f 0x118e23284630c85 0x12ba671c0cd04ed)) (q (w 0x5ca257c5750afa 0x2e0ea81d70016 0x2a0b9c0ff0549 0x2a522bec6290c56) (w 0x25dc2b846299122 0x6745d2462b847e 0x339622285c092ef 0xacc309800105f5)))) (q (q (q (w 0x33a62e68bca99cf 0x305a675c3b1094d 0x245425384a308d6 0x274c1ee4ced93ca) (w 0xb4c0b44cef8ae2 0x264e307899299e3 0x129a679c2b718a5 0xe9c48a4cf5982e)) (q (w 0x33e61f3847899ef 0x128267dc61d05fd 0x146c45d4cfd8212 0x321e30f8c8699ff) (w 0x11142c48c170951 0x215600088549a03 0x128c252843d182d 0x34162bf85f09a07))) (q (q (w 0x273217bc27d05ed 0x98c1484d0783ea 0x13d2131c00103aa 0x342e2838d0986aa) (w 0x98e15985cd04c5 0x129a148c0010521 0x11ac23781091176 0x129c23788ba9a1b)) (q (w 0x12c45db4d0f894a 0x19060b686409a23 0x90a689caed15a9 0x16142f84d158162) (w 0x34660ab8b4e9a2f 0x135268dc4150941 0x215268ec535096e 0xee41df4d1f8556))))) (q (q (q (q (w 0xefe02d80948773 0x261a690c0011411 0x1c9a691cc1b04aa 0x32400447278b32) (w 0x2bce0008af29a4b 0x1fb44dd8349157d 0x34141a48a28957f 0x2c5a693c7ed1376)) (q (w 0x290258bca8b0b16 0x193c2894d298962 0x137422385c48a27 0x193e20a86c4888f) (w 0x31c2695c45914f1 0x5ac6384d2d82ea 0x22ec2514d2f83b2 0x34ce1de87c69a63))) (q (q (w 0x325a681c1531a05 0x305c6874d3580d6 0x136c10589669a6f 0x5a456a8c409a73) (w 0xc3410a8ad49a77 0xb9c3054d3d8612 0x350613f82fa9a7f 0x350e2ce85a30ea1)) (q (w 0x323a52ec1b114b9 0x4046664d45818a 0xaa40e182e29a8f 0x172c1444d49854a) (w 0x21c643880928513 0x17826a5c1f3192d 0x29e43704d4d8b96 0x17242e387449a9f)))) (q (q (q (w 0x354e15d86969aa3 0x3d26aaca790e85 0x17443a940f58056 0xd361a680329aaf) (w 0x224c331839f0cd9 0x355e2e58d569127 0x265a2bdc57b0d71 0x2e6c2e04d5987e6)) (q (w 0x357630787309ab7 0x357e2d585a70db9 0x16fc1f683490891 0x2ccc33b4d618b82) (w 0x229433d4b338d12 0x31c33a46898d12 0x358e2bf89b0914b 0x1d12493c9270d19))) (q (q (w 0x29846b2c5d10baa 0x359e20b847c94c3 0x1cba3bdc27f0ef5 0x294435c4d698baa) (w 0x35b644984969ad7 0x34d26b7c5d50e29 0x324c3974d3583e6 0x35ce2e7874a9ae3)) (q (w 0x281e35b8a070d75 0x35d637e806b0cc1 0x30a6bbcc930d6d 0x292051c0a307ee) (w 0xaec3a740c387ee 0x1040824d798d42 0xa9c5b181049af7 0x1aa46a086bc9afb)))))) (q (q (q (q (q (w 0x1c7c30f86fe9a83 0x36065b682769aff 0x31c25c9c31d1725 0x209c3054d8382f6) (w 0x361e0b582769b0b 0x3626348859f0d45 0x7526c5c4db0b89 0x67464b418d831a)) (q (w 0xefe10983be9b1b 0x182a6c7c92312cd 0xc4794d919aae 0x5a4491859491e7) (w 0x1a8c15d87549b27 0x30e06180f89b2b 0x365e00180050215 0x48a1d9c3b3077d))) (q (q (w 0x2d6461e43bf80ba 0x64413b4b598706 0x1b3e36787469b33 0x1dea6cdc2350a21) (w 0x8ec0b9477b8c32 0x367607f800882e7 0x2426cfc1a115f1 0x265c2e04da180a6)) (q (w 0x36961cc8c2c9b47 0x1cb25accb59024d 0x1c9c3944da78ed2 0x33469247279a86) (w 0x12cc0c180088e53 0x36a62838c909a87 0x1d22626c5a91899 0x16e26d5c5cb0baa)))) (q (q (q (w 0x36b630f827f082e 0x5a26d7c5cb0e9d 0x1c5a6d8c2c9058a 0x1c6a6d9c7150a0e) (w 0x1b626dac6d704fe 0x357e6af87210b52 0x1ada6dbc45d14f1 0x168c39e4db98baa)) (q (w 0x1ad2422c8450e42 0x36f635e8dbb8b36 0x246a6dfc1390d2d 0x35c4388491b8322) (w 0x2a662d18a989ae3 0xc5a6cccd9901ed 0x2bc1524dc189ce 0x37163fc860a9b87))) (q (q (w 0x157a6e3c5830b7d 0x311a2afc5f90bee 0x7040b44c47895a 0x1aec2d286a89b93) (w 0x16942d086dc9b97 0x1bdc2eb87449b9b 0x2efc0ec4dcf959e 0x374e16a836c9ba3)) (q (w 0x182a6eac5cf0e91 0xb446004dd78f1a 0x17543a34dd982ce 0x26964d289ee9bb7) (w 0x76425ac4b50d71 0x377e12c856a9bbb 0x1d1c3aa8b650d45 0x17343794de18df2))))) (q (q (q (q (w 0x23404583829bc7 0x175c2e486fa8117 0x186c308874e811b 0x1bd40d087429bcb) (w 0x199c03587909bcf 0x293428847918e22 0x59c10f4a4d81a2 0x54453b4de982ca)) (q (w 0x2da65b486589bd7 0x1c3a5c8cb910de9 0x1c943958699144e 0x168439c4a2781a2) (w 0x1c5c0fb86629bdb 0x37c6625860a9bdf 0x1a326f9cc4d0d51 0x37de24a8df588ba))) (q (q (w 0x1d4a6fcc5d90d55 0x1bda6fdc5d30b9a 0x37ee6fd86fb0b8e 0x37de40b88931bed) (w 0x1af432c8d670d61 0x167438d4d678d72 0x1a3458986449bfb 0x1afc322c6b70d56)) (q (w 0x380607382769bff 0x1c1a701c211060d 0x1bda702c687027e 0x19d2703c5d10bb2) (w 0x176433c4e09827e 0x1b842cf874c9c17 0x19dc2d486829c1b 0x383e2ec86d28cef)))) (q (q (q (w 0x9ca708cc270c15 0x4cc34641e583ca 0x86c0ad4e138cea 0x1c6a70ac309060e) (w 0x2d9a70bc67d084a 0x35ac3574b678baa 0x386621286f89ad7 0xe8433784250ca9)) (q (w 0x386e24984951c2e 0x195a59ccb390d79 0x4de09b8673027a 0xc32339ce190cf1) (w 0x387610a8e198296 0x63c0cb8a6d061d 0x4f433a4e1f82ca 0x1c3a711c6591c43))) (q (q (w 0x2d943914dfd9bfa 0x18b46f0859d0d32 0x4cc34b47cd8f9a 0x4cc3504b658cfa) (w 0x20946384de18d0e 0x1c746d985e29c4b 0x38a653c87069c4f 0x48409383f50181)) (q (w 0x38b60a58c409c57 0x28e26f1c08d1bc5 0xb5c56c4e2f8296 0x1fb41a48c5095b3) (w 0x139c2244e319376 0x38ce4dd87ed168e 0x2b9c47e84ff1389 0x3640038a19014e))))))) (q (q (q (q (q (q (w 0x8f45fe8273138b 0x374e0b38dd29c6b 0x236271bc52f1579 0x37543a94e39802a) (w 0x20b44b347539aa2 0x248c22f8cd89aa3 0x43c70a4dd58586 0x5a422f8a1b0612)) (q (w 0x25d46e98923054a 0x378c3a44a1b8586 0x175c39c408d811a 0x7c5be4dd38de2) (w 0x104a6f1c2770826 0x8540ad4e1589a6 0x5941708309060e 0x116c53c4e3b82c6))) (q (q (w 0x38fe2cd8c929c7b 0x38b2720c3710099 0x386471d4e2d85a6 0x290c1844e3b842a) (w 0x1be2721ce2d0296 0x9c2722c6f10b36 0x12ca41dc1651076 0x8f41394e4789a2)) (q (w 0x392e4ef88fc9c93 0x39362cc859b0e79 0xc3a727c5a10ea1 0x6843a44cc19982) (w 0x5946c14e518df6 0x394e5ca8d8e9b07 0x1cfa72ac52d0ea5 0x117a727ce4d1c9e)))) (q (q (q (w 0x20b455d445f8462 0x39661388e579246 0x13ac18983491509 0x2a164b38231061e) (w 0xce272dce4f0c15 0x168439d4e5d82ca 0x1c4c2d087189cbf 0x398e2668a349cc3)) (q (w 0x380a732c32b0821 0x311450d4e0385aa 0x31164ef85689437 0x1fb426584c504ee) (w 0x1132733c57f1376 0x104c19e84cf0c6e 0x2c2c6004e69881e 0x15fc62287ec9617))) (q (q (w 0x2b2e16a8aca988b 0x1bd2735c5d90dd5 0xcf42264e6d8bb2 0x306a19ec40f0826) (w 0x63c1834e6f8afe 0x922738c27112ce 0x64c0c38967000a 0x17142e0858b18e2)) (q (w 0x22240b885929ce7 0xdcc16a852682e3 0x22241cb8a2f0be2 0x2ff40044e75880e) (w 0x150427f88fd1432 0x2a5411e82a5008e 0x336c1854e778586 0x43c4f74cdb93de))))) (q (q (q (q (w 0x56c0e081cb199a 0x132c1388e591246 0xc1c1848a9d0b8a 0x20b46b64e598586) (w 0x8546a84d6d84e6 0x2a340878a649aa3 0x259c416892302b6 0xc1c18485c5032e)) (q (w 0x63c4914a658586 0x39e6612827304ee 0x2d5a73dc8810925 0x2d5a73ec3091c3a) (w 0x123473fc3091c76 0x384c710865901ba 0x3a0606e8e7b025a 0x136c4b38c5912b9))) (q (q (w 0x170466484e309c2 0x1ac421286bd0b8a 0x74c74084150832 0x52c73e4e818d5e) (w 0x3a064408e809d07 0x384c7108e830cb1 0x3a0606e8e811d07 0x1962742c47d0cb1)) (q (w 0x14c435c86bf1326 0x3a1e06e8e811d06 0x259c2758c5918dd 0x14c429d8e871c76) (w 0x10642e285c10d62 0x74c7418e7b082a 0x38ee74080dd091a 0x39ea740c7690d69)))) (q (q (q (w 0x1962743c6bd084a 0x4b47098e211cfe 0x123406e8e3b1d0e 0x38ee11a81689c43) (w 0x2efc3ca4e7f92ce 0x1ae2743c1d3096a 0x2b64493477d8efa 0x38844ba8e830efa)) (q (w 0x398c638477d81ba 0x1704358858b0b12 0x1df420a84190b8a 0x31123bece211cce) (w 0x1abc493c5370966 0x39bc20a82770d8a 0x25d435c8e830fda 0x196456c8df49cc7))) (q (q (w 0x105424b8493074a 0x1ae43be8e631ce6 0x3740e989751d06 0xe7c59c877d9c42) (w 0x14bc35c853b0d5e 0x4b449c8e129673 0x388406e8b391beb 0xa5658982949673)) (q (w 0x68418382ab05ae 0x39fc35b8827042e 0xe40e98e030a5a 0x14dc6b54e638d56) (w 0xe46b5c769104e 0x1ad47108e63084a 0x37d43be86bd1672 0x1aea3bece2101ba)))))) (q (q (q (q (q (w 0x1aac3be8a099412 0x1df659c86b50072 0xa8c13980a7166d 0x8f45fe82f3054a) (w 0x171c44085dc9673 0x141c2b986bf0d76 0x17142e084db0d72 0x39ec20a84250d7a)) (q (w 0x2ce435f85350d6e 0x384a6fac48d0efa 0x37d4710c12d18ea 0x394a6fac77d01ba) (w 0xbcc1834e679cba 0x399c54281971ce7 0x105421286bd0b8a 0x38843284e67891a))) (q (q (w 0x74c59c8df51cce 0x1afc3be80dd091a 0x9b40bd8c669beb 0x1ac46b6840709aa) (w 0x39642d184150b76 0x12dc2e787b10c16 0x14ec35b845f1616 0x1aec61280390a6a)) (q (w 0x286c1618309025a 0x3743be8df51672 0x31ea633c1d3091a 0x27bc54786590396) (w 0x124c24b8459074a 0xb0c184812d184a 0x123459c8a1b0d72 0xa940da80689adb)))) (q (q (q (w 0x85472b8dd5140a 0x11f432c8ad9041e 0xc240968c251ada 0x2ce450d86b90586) (w 0x123406e877d1bea 0x31ba034cc6703a6 0x173c2ac8c510796 0x20f42a081970ae6)) (q (w 0x29942e285c10d6e 0x106421286b10d7a 0x1ad42d08069082a 0x2ce435d8a1b18ce) (w 0x37424681d3184a 0x336a034cdf50efa 0xa940e081c5015e 0x8f45f58a9511fa))) (q (q (w 0x322c67844198586 0x7420388f688fb 0x158c29d84d50efb 0x137c13b82710b7e) (w 0x2e9247bc17b153a 0x72c10f4a1b8342 0x51c5ab830494cb 0x11f623e89129673)) (q (w 0x2e966f48259060d 0x103c07983eb0149 0xe2a633c0d10a22 0x7dc30581d90976) (w 0x11f40cb830c99b7 0x65c4394cf1828e 0x261c6384d6d82c6 0x37d619681869bab))))) (q (q (q (q (w 0x3446f1841304ee 0x395e00f81869c43 0x9dc1ea81911499 0xc32526c0d1081e) (w 0x32ac6384c6d98da 0x31642e04cab92ce 0x38864b384391c42 0xc3415581e915f1)) (q (w 0x51c0d085cd1226 0x1adc35f80690cea 0x1ae272cc6ab0a6a 0xadc14a4e6790d6) (w 0x1adc0d08e590d1a 0x1afc2e680390a6a 0x10e454442958d56 0x1ae42d38bb89513))) (q (q (w 0xc343d482170d62 0x33c60a3847d19e2 0x33c472cc7690d79 0x173403486750072) (w 0xa5435a86ab0d7e 0x10e45268e2099e3 0x38844a886b09c43 0x396435586b50b9a)) (q (w 0x19d401c81d319e2 0x1aac35f85cd00d2 0x1ad450482950d6a 0xa5601c86ab052a) (w 0x1a416b89130ce9 0x1a433a4951852a 0x39bc700830c99e3 0x26c2700c7ed157e)))) (q (q (q (w 0x3804262843f0872 0x10fe4dd87ed0afe 0x3bc10a8023030d 0x2946fb8151061a) (w 0x144413b8de307aa 0x29624681d301a2 0x9dc5268df50821 0x25d421f4df581a2)) (q (w 0x11745898808887f 0x2a24358843f0d76 0x254434686ab19e2 0x202614a8535104e) (w 0x105420b8c670d61 0x3a1c1cf81511932 0x14bc29d86b90d5e 0x14d435b88090d7a))) (q (q (w 0x1ac2404c95119e2 0x326420a8417149a 0x196473f86af0742 0x1af46f58e030a62) (w 0x37d405243a1887e 0x74c20a84170d62 0x1af41d08d6b0d7a 0xa5401c81d3087e)) (q (w 0x202435a8cf112a2 0xe860a88d3c814b 0x20240528a090d69 0x33c435583a116d2) (w 0x29601c829512a2 0x8f429a87ef1891 0x165a14aca6d02f6 0x8f4536845f09a2)))))))) (q (q (q (q (q (q (q (w 0x393c180443f8a6a 0xb040a383049013 0xa9413789c092a3 0xb0c5ca8923140a) (w 0x81e566820684df 0x14bc18382171b1d 0x2e5424681d305e6 0x1a34233857b014a)) (q (w 0x19d435f894316d2 0x15ee32c80a500d2 0x3094297821704dd 0x29362d186b09413) (w 0xe945b48a651349 0x39e24d2c6590d72 0xb0c18485c501ce 0x359c0688e789893))) (q (q (w 0x26940b181971892 0x30944a18b691412 0x29433a82010af6 0x21d2034c1d300d2) (w 0x169c39240a582c6 0x169c34c42018e76 0xde40e7457b8d3a 0x182a0e7c5250a46)) (q (w 0xb4c40f4875811a 0x19bc035871a903f 0x28261b88ca0934b 0x28a125c1990495) (w 0x74c5e740a384b6 0xa5e000829684b7 0x32ba4aac00112a9 0x1224506448b8916)))) (q (q (q (w 0x2f3e2ea8916941b 0x1f0218dc0a90635 0x138c69c47c18462 0x120624089929943) (w 0x39724c9c59f1b59 0x173442f4caf92ea 0x217e23489a08b9b 0x88a1b6c16706d9)) (q (w 0x167c437422387ca 0x230e2e888c290df 0x26323f3c2410fcd 0x514676498d8bae) (w 0x29865308e069343 0x1dea676c2ef10f9 0xba417c477b85de 0x34e6173887e99e3))) (q (q (w 0x2a626b3c2ef04d5 0x5944344a998b9e 0x1e46000879090d3 0x35023c9c0390f25) (w 0xe46ee4d418072 0x2c7601c8b1c9ad7 0x217a244c48916cd 0x16ac461485f8b0a)) (q (w 0x2d9e2d38b929187 0x34e25c9c001190d 0xe5c2a04c878c32 0x2aec0e088e29a73) (w 0x288400c8b749b1f 0x36b66f4830696eb 0x16743324df585a2 0x37de6fe89a500d6))))) (q (q (q (q (w 0x197c375806b1249 0x19942ce866e924b 0x37f60fb89328ccb 0x1d1a700c7230e4a) (w 0x38042ce874d1bfa 0x18b63168df70cca 0x1a7a332c1c10371 0x37de4c6829301fa)) (q (w 0x240a700c5070e5d 0x135c2a9490381fa 0xc042e386be9c43 0x1aca2e3c6bb0e4e) (w 0xc9435a4e5980d2 0x18ec22786be864b 0x1aec01c89fa889f 0x11c3f781b893f7))) (q (q (w 0xb0c11e8a95054a 0x113c4fd8d8503a6 0x282c24549fb8072 0x1ae46c2c6af177e) (w 0x14d429685370d6a 0x1ac4359815713f6 0x391c13c49fb80d2 0x6e408280a70832)) (q (w 0x8f454a82a5008e 0x14ec3164e478586 0x55c723852f0c5b 0x1f8c3938535029e) (w 0x74c22789fb0f0e 0x355c180444f80d2 0x281c29b8d848fc7 0x1ad40ab86b90072)))) (q (q (q (w 0x396422789750d62 0x327435b47e38fc6 0x14d401c86b10d76 0x228c35547e38fc6) (w 0x27ee25a88a38d6e 0x89425a80a512cd 0xadc1488af912f2 0x1a3435b86ab0342)) (q (w 0x74c259808d0d7e 0x32765dc86b8814b 0x29429686bf0d56 0x1f8c71a8157029e) (w 0x74c2278e591036 0x2be429784b4814b 0x1adc35581a1056e 0x14d404686bf0d1a))) (q (q (w 0x38d40ab814f014a 0x113c72c881b0fc6 0x12d46cf40a583a6 0x1adc41386ab15f3) (w 0x361428b88ba9b0b 0x126c2f68d050556 0x2944ba87ed0afe 0x55c0e987e31c6a)) (q (w 0x29672c844f1036 0x1ac43f1c5a30d75 0x2be272ec0a51b0b 0x1ad429a86b70a5e) (w 0x1a3435585a7056e 0x38d42ff86b10d7e 0x19aa71ac1d31036 0x39ee0d08de703ee)))))) (q (q (q (q (q (w 0x2940ab814f1c69 0x2962278e591cba 0x22ec28b83731a71 0x8fc06c801d066a) (w 0x206c737827104ee 0x5a269cc7ed12ea 0x17c416a8d3911ee 0x37d424f849b0bda)) (q (w 0x2944ba87ed0afe 0x113c72c81571cba 0x269c22540a583a6 0x14dc1af444b894e) (w 0x1184349444f883a 0x269e48a84a691ef 0x10f6251843d14c5 0x71c15e8e1f02d1))) (q (q (w 0x5940cb830e9a73 0x38d672182e09c3f 0x20944b384cb0b7d 0x283c71a825104b2) (w 0xc2469c81c703a6 0x171c052830d1c3e 0x96465085be9c6b 0x136c6554ca184a2)) (q (w 0x387c71a8ca1061e 0x171c184830d1a72 0x31b22e3c0a503a6 0x171c18482c31636) (w 0x1f3c2524c6d814a 0x31b40b447cf8f8e 0x171c58d830905aa 0x20840b445c7814a)))) (q (q (q (w 0x38d658d8c6d8f66 0x122a721c0a50611 0x25143a74e5d8746 0x10fe21f889e928b) (w 0x3a26397898d0ddd 0x171c21f808d1269 0x26343a14e8b83a6 0x24c43164e8d8dea)) (q (w 0xb3c3e6462d8f0e 0x3a2c31687cd82d2 0x390c21f81c7014a 0x3972316c1d30b8e) (w 0x1bc43758e8b80d6 0x3a3e37686f50cbe 0x3a4629a87871771 0x19c43a08e8b0e39))) (q (q (w 0x24c47478e910e56 0x18b429a8537014a 0x25140e985c7087e 0x2944988e8f0002) (w 0x1e1c29b81d3087e 0x39fc2e3862d0a6a 0x74c0e3862d0a6a 0x32316ce430b8e)) (q (w 0xc32006c4a7112e 0x1aaa316c0a50c5a 0x18b405287b31c6e 0x21d244bc1d30b8e) (w 0xc340e387cd0002 0x1ecc71b852d1c86 0x74c2e3862d014a 0x21044d8462d912e))))) (q (q (q (q (w 0x23745a3831711da 0x12cc2a089490f86 0x29cc37947cd83a6 0xe8c32f86eb00d6) (w 0x3a34498865f0dd6 0xb0c74487cd0a76 0x9c411280690556 0x294184830d031e)) (q (w 0x37da3e6c5c70c5a 0x89416b87cd104e 0xb0c186818f04e2 0x29431683090556) (w 0x21d64cd8e428f9b 0x18b40528b1b0f9a 0x225e2ec8bca8f9b 0x2944988e8f0f0e))) (q (q (w 0x1f3429a85371cee 0x21d40e9862d0b8e 0x31b4052862d1636 0x296052862d1636) (w 0xc022e3c6470545 0x1be2316c7530e4e 0x14e431646479a42 0x1a9a316c0a50d4e)) (q (w 0x2da435947cd8a7a 0x237622c8a4a90eb 0x1d6e253875b01f1 0x25162cb8ab914d9) (w 0x2da611e86a70c42 0x1baa636c5390119 0x1aaa6fbc6c50a7e 0x18b40528b690002)))) (q (q (q (w 0x2da43538c6d0c16 0x14f43168787014a 0x259a316c0a50d4e 0x14b411e85331076) (w 0x31b63a9880896d3 0x12b458782250edd 0x20223b7c4d90aea 0x37c2d948099aae)) (q (w 0x2261d180890b6a 0x8f4259845f0b2d 0x1cdc2cd894c81bf 0x35aa2d9c72d0e6a) (w 0xe42d98157177e 0x118414445b380d2 0x3ec2d9868f0da2 0xc1c49581010556))) (q (q (w 0x13c004816b061a 0x14dc5fe8a6d087e 0x18b4404823d01be 0x22626c80888513) (w 0x12cc636823d1289 0x1a9a144c2890a72 0x63c655443f9cb2 0x1dbc37845b398e2)) (q (w 0x1bec37b86f50de6 0x393c046860b0002 0x191c39f468f8512 0x191e144868f0ea2) (w 0x9b40588a1f0981 0x944638824902d6 0x1bbc3398df68493 0x4b40b182e1029e))))))) (q (q (q (q (q (q (w 0x19ce47b85e28983 0xaac260816905a6 0x2343f2830d060e 0x437d86f30a0e) (w 0x19ca260c2891056 0x78418382ab059e 0x234260823504e2 0x1bec37985070c8e)) (q (w 0x1306144882b0002 0xc1c59c82ab0ce5 0x366c13b87e502ea 0x141c41584c101a2) (w 0x18b400086fb0de6 0x182c3238289011a 0x1cb2260c289011a 0x53c341866917ce))) (q (q (w 0x1a9a323c1470296 0xaac16787e51b3e 0x277434e86470612 0x7a4283859b0de2) (w 0x1cb2323c59b0e72 0x21ac34e814f08b6 0xc1c155850713ba 0x1bc439c8647061a)) (q (w 0x234260859b0e82 0x130635e86b90512 0x3272323cde90b65 0x130414486ab18c2) (w 0x27a44fc42898d7e 0x59469644c18526 0x1a3e0a786b28ce7 0x1ada144c2890d79)))) (q (q (q (w 0x166435d46d1935e 0x14d401c86d18da2 0x1bde35c86bf0512 0x34c0b48beb0011) (w 0x392441d845f01aa 0x1dbe29a823d0a7a 0x20ee35b84b50f25 0x14d429d88f7977e)) (q (w 0x1a43598157128b 0xa2437b876f0d4e 0x1b4435f494d8c5a 0x1b4629a80390d72) (w 0xedc60b88b711a1 0x1a9c29a8dfe876f 0x1afc32286a691a3 0x1bdc3b788d093d3))) (q (q (w 0xa2429e82890c5a 0x18b43b786d08def 0x1e44397462d8512 0x251435346d18dde) (w 0x234652483168f23 0x253473e87910511 0xa2429e86f70c5a 0xbb472d42898d7a)) (q (w 0x1c72316c2891caa 0x7a45b646f78a62 0xa24297862c928b 0x25362988bbe8c5b) (w 0x37fa50fc8f91315 0x2da4524c6a70a5a 0x1a3c316c62d0512 0x18b2347c6a700d2))))) (q (q (q (q (w 0xa2434787b31986 0x1a3e0f489328c5b 0x14cc144852f0c59 0x1ec455d42898512) (w 0x18b6161845f19b2 0x1abc50585d119b5 0x1ae435a86bb0cb2 0x35443538bbf0072)) (q (w 0x3094144862d0a6e 0xa2416183090512 0x106620c81b8961f 0xa9402385370966) (w 0x2c3c11e8a951cee 0x9ba587c2890586 0x165422f84bd021e 0xdb40b489231636))) (q (q (w 0x1062137c2c312b6 0x2a5425982a5008e 0x2c3c137852d047a 0x2122137c2890586) (w 0x309416187b103be 0x1066144826f0a72 0x8f454a81e304e1 0xb0c13785330832)) (q (w 0x1e5435b426f8512 0x12f61c784a08833 0x164c1f484690816 0x2b443e347959112) (w 0x15043ca85f10936 0x373c72789348f63 0x2e2c323484984de 0x9bc18386a700d2)))) (q (q (q (w 0x2efc6ee46478612 0x38940b586b302ae 0x212429b80691056 0x2126323826f0d4e) (w 0xb4442485b30619 0x191e13782890c8e 0x9bc413826f1269 0x24d64f889669093)) (q (w 0x155a424cdbd1091 0x63c0328277009a 0x41c23684fd09f6 0x2b2c2f885ef043e) (w 0x2243574065860e 0x1af435a86750cb2 0x176437840898d72 0x36f45df808889f7))) (q (q (w 0x55c03f80650ae6 0x8fc72c814f02aa 0xa2418381e9126a 0x2944248537025a) (w 0x196323826f0d4e 0x2265df84b50111 0x1a9c3558af90d6d 0x1acc0ab88270aaf)) (q (w 0x336a424c6a700d2 0x196435783a31bf2 0x14dc35a8bbf0d72 0x2124359815713e3) (w 0x1a403282ab1056 0x1292032c26f0d4e 0x1f0c084842f0f8e 0x12cc2a086b30c6e)))))) (q (q (q (q (q (w 0x191c35380a500d2 0x27c2052c28900ca 0xc3441588e518f6 0xa240328b1b014a) (w 0x1962032c26f0d4e 0x29633a868d025e 0x4be37785d30e65 0x19d2323ce850d65)) (q (w 0x5a220dc6bd0836 0x1c4a3ebc7d718aa 0x1c4a424c53f14a2 0x2f2c35549f18a7e) (w 0x1ad435e88270b36 0x196032853904de 0x2d2528c0fd0911 0x144c2bc8229056a))) (q (q (w 0x6845b584f706ce 0x196441e81ed03e2 0x1a3435d86b70cea 0x176c2988bbf0832) (w 0x5540a786a70a86 0x1af42968dcf02ae 0xa2473186ab0d6a 0x10fc13786a700ca)) (q (w 0x14cc03282891c6a 0x22fc333406580ca 0x14d4723862c816b 0x10fc0a7828900ca) (w 0x1adc74386a683db 0x55c3c8806483e3 0x75a0f6c1ed087e 0x9be5df8229896a)))) (q (q (q (w 0x34ea15ac2d51881 0x2b740f843679262 0x19429d853503da 0x7b458d83670512) (w 0x14bc032853d0512 0x8ec027406580ca 0x7c6255876c83db 0xd9e06c80a718e5)) (q (w 0xcf221fc23f009d 0x8fc069856d07de 0x364219ec3d915be 0xa3464d43ef8f0e) (w 0x1db670486ac8af3 0xfba0c8c191030d 0x4fc33c43ef8072 0x78c48c47918dd2))) (q (q (w 0x18845f2859714da 0x1f042cb48bf847a 0x1f0611e892b0966 0xfbc45f89c51c91) (w 0x1dae146876a87df 0x1ba437a86f10cf2 0x37c44e2c0650002 0xfbe3c383ef15f3)) (q (w 0x2fc2587c2b313b1 0x2ce600487c10202 0x20243b6833d18ae 0xfbe1f78065091a) (w 0x2c3c3414af995f2 0x39142cd87410e06 0xfbc4e2806515f2 0x271644882a487df))))) (q (q (q (q (w 0x2434681010f81 0x2ce257cc6ad0272 0x12cc29b8a27082e 0x243e0810119de) (w 0x392442680d115f2 0xfbc0328809047a 0xe46258e8087df 0x1da438143ef87de)) (q (w 0x24ac2598cee9013 0xa9c1658d92944f 0x29740b98008961f 0x5d45364173859a) (w 0x2a5416382cb02d2 0x8f45134b398362 0x2c3c0d68d92944f 0x297c0d68cd8961f))) (q (q (w 0x8ec118823d0012 0x2da616682a7054a 0x289a5b5c0650d59 0xa3433a4a27800e) (w 0x2dac3538be79936 0x2411d89c497d7 0x1943b68bea938b 0x2fc66c682a897d7)) (q (w 0x93a620c0510d75 0xa9c15281b5035a 0x3445138c40849f 0x93a630c0c517d6) (w 0x1a9c0fa824f9122 0xe45b58c611c92 0x39247084c6187de 0x8ec0044c6d9a4a)))) (q (q (q (w 0x31b264ec2a518f7 0x31846928e491c9e 0x3102630cbeb0072 0x7d406280d10c52) (w 0x39247278e108c53 0xe435380470c52 0x18a66308beb16d6 0x8ec150897704e1)) (q (w 0x29824bbc1f5020a 0x1a9c305897701fe 0x22446928e491c9e 0x318431486a703ea) (w 0x18a65f5803916d6 0xfbc2c78e49049d 0xe43538b6b03ea 0x93e314841717d6))) (q (q (w 0x3d66cc80f502bd 0x2dac0fa824f1389 0x9da0afc0390d4e 0xf7c1f580f5030e) (w 0x163c72486b1081e 0x123403280070202 0x240f686b081eb 0x105420b815f01ea)) (q (w 0x1a3207acbeb0c52 0x3d409c83ef16d2 0x3d409c8cd516d6 0x1d0a07ac6b916d6) (w 0x37e43b4415f8b9e 0xfae29b8826849f 0xe42c7c24f0d69 0x14dc73540f581ea))))))))) (q (q (q (q (q (q (q (q (w 0x18a64138497073e 0x224630585b11935 0x25de05b814501dd 0x24a14bc225052d) (w 0x273a0c8c9370322 0x1dac70549c5882a 0x273e29c8d648ed7 0xaa411e8e4f0c16)) (q (w 0x361c3ce4a618362 0x2da66de860a8f3b 0x1e725b5c539104d 0x382c06884110632) (w 0x109435885ff09f6 0x18a63148415082e 0x3d401c8a6116d2 0x27c61cf89f08f3b))) (q (q (w 0x1da434e845d15fa 0x1e6c04a4a618202 0x19a429f81450666 0xbfc08381e903f6) (w 0x344208860b0b62 0x105420b875d0d62 0x20243b489f11932 0xe4246806514c2)) (q (w 0x1e74020803b01ea 0x1e761ea856c8b63 0x18a4404cb39139d 0x16c61f780f50b62) (w 0x1e14314c0d30c61 0xb2c0b481750c16 0x2411d8c9d0b2a 0x27c657986f08f0b)))) (q (q (q (w 0x27c4305843f1c99 0xfbc3c287690012 0x10fe2d880f50072 0x1e160d9823b0551) (w 0x23f40558c6b0c61 0x1c142e787088c63 0xb2c3188d6493e3 0x1e1464e85950966)) (q (w 0x17643744a618476 0x9cc064876a95e7 0x2984703823f15e6 0x173c318873c8ed7) (w 0x165425987390596 0x298611d8785193a 0x1dac53085391ba5 0xfbc032843f0012))) (q (q (w 0x212221fc5b101ea 0x2405780a7138a 0x3d42d88769087e 0x188447e476b8072) (w 0x15c2424c0af139e 0x1364703827903e2 0x2bc42484fb0bfe 0x1dac00480ad014e)) (q (w 0x7c607a85b1087e 0x10fe35681390d19 0xb3464e417382e6 0x1dae6ce843e8b63) (w 0x2daa4e2c0391d01 0x1940f889c502e6 0x39b20b9c0f507de 0x212473641f19012))))) (q (q (q (q (w 0x2420f8c1f10012 0x1da439d4809805a 0x57a3b4c03902e6 0xaa411e874b0a72) (w 0x35ca0afce6d0362 0xb2c25987430c62 0x2464e8785058e 0xfbc3b4815f1cda)) (q (w 0x1da20afc17301ea 0x3d41f7815f03e2 0x4a207ac6bd02e6 0xcec199415f84a6) (w 0x7c61fb812882e7 0x32b21f7c31d0e31 0xfde1ef831307ca 0x14cc03288391cb5))) (q (q (w 0x10041f7873c8c63 0xfdc5be43ef991e 0x1da629680f487ef 0x3592328c6510df5) (w 0x14b438247858a5a 0x3444ec86849093 0x27442968a53144e 0xa9472482ab1092)) (q (w 0x3d4032823d0a66 0x209a301c5d50c06 0x180c07a88498a5a 0x180e4e280f50f0a) (w 0x223c2cb2f1939 0x359431847c18f82 0x154a318c0f50a5a 0xe0c18b84e5113e)))) (q (q (q (w 0x385c71f8684938b 0xe6424b84250eba 0x20e40b480d1138a 0xb2c2f3853104e6) (w 0x246442085971672 0x12401d8047152a 0x274c05783dd0012 0x19411e88fd123e)) (q (w 0x18c430180f5091a 0x209c18044258966 0x32d2212cdbd084a 0x1da42124603815a) (w 0x50409f8654884b 0x1adc24486ae8c63 0x393c41c8a068cab 0x1a1607a852d00ca))) (q (q (w 0x1d7621f81010ed5 0x8f44268c0515f1 0x20e42c7843f0eda 0x163e342842500ca) (w 0x20e435a875d049d 0x93e21280650b1e 0x1c243828bd50df9 0x3d4299824e884b)) (q (w 0x163e5bf8658849f 0xcb43e546858d72 0x20bc06a84310822 0x2f9c35c475d8f1e) (w 0x18142fd87a08ed3 0x304169864c8ed7 0x1e3c0a78b5102d2 0xf5452c464d862a)))))) (q (q (q (q (q (w 0x1e3c45b89570822 0x20bc06a82768f43 0x29044cd85f2909b 0x19341b98ae91bfe) (w 0x1442681791166 0x2cc41d388b90966 0xc443c786a7065a 0x193641780d50f42)) (q (w 0x22cc1c6812d0ed1 0x1a9c32686ad109a 0xe9c3ae86bd0006 0xcb43c78b310f42) (w 0x2ff429f882f01aa 0x2e2400288b907be 0xcb641780d50f96 0x145c483df1171))) (q (q (w 0x19360028b74871b 0x1d7618885171351 0xcb23b4c12d0af1 0x14c43e5432d935a) (w 0x1f2a196c32d0f43 0x9c2196c32d0a76 0xfc73881590322 0x39c40ac4191808a)) (q (w 0x11c40c8839700e2 0x1ffc3e184a11082 0x243e580d10f1e 0x646196882f01a6) (w 0x17141388c071309 0x139c2e2484d829e 0x8840e881691337 0x148c23f8117029a)))) (q (q (q (w 0x2a8c025803f15d2 0x148c4cd878a9353 0x56423781171686 0x21344d4839700e2) (w 0x25944b18aab094e 0x277c20481090322 0x1e3c2b5857113a6 0x34c00487cb01a2)) (q (w 0x646259832d105e 0x128420a89df136d 0x1e2e31b878f0212 0x2e9c15586010aad) (w 0x1f2c29f853702ae 0x1f2c3c787c30f1e 0x21362bc86ac8aaf 0x102c09685650aae))) (q (q (w 0x1f1c45b83230f86 0x1af43c5846d0cea 0x644353823d188a 0x34429b853f0966) (w 0x20bc35c87cb0d6a 0x16143ce45578f1e 0x10a44ef898a8f17 0xf5467e479d8862)) (q (w 0x12f43c7499b8f1e 0x1e3c3ce899b0816 0x12f62ab882f0f96 0x12f44cdc9ad0965) (w 0x19160a78644897b 0x2dc44d4c6a70f1e 0x8f42b285c10d7a 0x129c3538191025a))))) (q (q (q (q (w 0x1ae430485fb0a7e 0x1e7435f80d10cea 0x23e408485370aae 0x20bc3e5878f097a) (w 0x2d0c29f89e88323 0x64447e840b0646 0x1e7447c81090a6e 0x20bc2ab87cb0f1e)) (q (w 0x25820c8c99b097a 0x263c35e44bd8b02 0x155e20a84310ae6 0x8fc1ec8adf0ada) (w 0x20ec353479d8f1e 0x19c0388e491077 0xd6420183970a7e 0x1e3c45583d5062e))) (q (q (w 0x1ad435c879d0012 0x1e76196882f0322 0x26de3c787c70941 0x2d0c29f8e4913d1) (w 0x1e3c455879d136e 0x103a3cec82f0322 0x1e742b4878f0aae 0x64435a86b90a6e)) (q (w 0xf544544557905e 0x155a3cec3a70212 0x20bc0c8879d1336 0xf642b841918f1e) (w 0x6443e54557847e 0x1ad41b486ba8323 0x266e29f8b8c86d3 0x9cc42582490be1)))) (q (q (q (w 0x346429f8df50f2a 0x22ac3e381910c0a 0x1e3c41787cb01a6 0x1ad435c86bd09b2) (w 0x19d43b487ce8493 0x8cc20784330852 0x14fc35382731432 0x1e3c3e580d31156)) (q (w 0x2fbc45447698d7a 0x1da435647cf9156 0x20bc35c81910492 0x1f1c3e783a712c6) (w 0x1f2c00480d31156 0x926417832d0f1e 0x1a9c42589a91099 0x10cc33a853f025a))) (q (q (w 0x1f3c1d384a50942 0x1da63c787cb01a6 0x1afa426c41506d1 0x1da635c882f0ed2) (w 0x14fc353884b1bfd 0x1e3c3e7876908de 0x92441780d30f96 0x2a923b4c32d0012)) (q (w 0xc543b486bd0862 0x2406988ab0f9e 0xcb43c782490f96 0x9264d6882f0322) (w 0x20ea3b4c3cb13ed 0x39d4033815914aa 0x37d4083899b036e 0x1ab468c814f0c5a))))))) (q (q (q (q (q (q (w 0x1484252812d0af2 0x22dc51786750212 0x64419684330852 0x1a9c35c8249000e) (w 0x1e3c41787cb0a7e 0x149c2f642498d7a 0x37d43d8879505aa 0xcb63c7853f0322)) (q (w 0xbf445482ab13fd 0x196c3b2867501a2 0xe9c084832d0d5a 0x1f0c250812d0762) (w 0x1ae430485fb0492 0x1e3c41787cb0a7e 0x10bc56842498d7a 0xcb43e38248865b))) (q (q (w 0x1e3c0c8882f0f96 0x1af40c8884c8493 0x102a316c2490d7e 0x1aec1c785750ed2) (w 0x18b43c784a10f96 0x1ad435e8191105e 0x18b635b82490d7e 0x92431688dd0d7d)) (q (w 0x64435d86b90d7a 0x4244db42498d6e 0x258a316c78f1586 0x2a941f983e91192) (w 0x92421889610c5a 0x1e3c41787cb065a 0x6463e585370322 0x642124cacd0789)))) (q (q (q (w 0x27ca0c8c7cb0a62 0x12de25b800911f6 0x6463e5853b0321 0x1aa23b2c1550d59) (w 0x21dc33a47698322 0x17ec44a84150866 0x1f2c417878f0c0a 0x1aec35e85750ed2)) (q (w 0x14ec68d83688f2b 0x1af43e5878f0f2a 0x12fc1308bb286d3 0x14ec35a84d9095a) (w 0x1adc1b483af0d72 0x1f2c3c786050bf6 0x1aec35e85750ed2 0x19d2130c6bf135a))) (q (q (w 0x1e3c141827f0eca 0x220c2e043698ed2 0x1e3c41784310212 0x1e3c13089630f96) (w 0x14c43b54261905e 0x10541b4853b0d6a 0x1e3c3e584a1094a 0x20bc3c789630d7a)) (q (w 0x17ec45089da897f 0x22dc3e183690c0a 0x1ad426c8261074e 0x1ae435e882f0a76) (w 0x1f2c3c784bf075e 0xeac1d388b70c5a 0x9843e5882f097e 0x9863e585370f1e))))) (q (q (q (q (w 0x1ac2316c8c7168d 0x8940b04765914a 0x18242fd82670b6a 0xda425141618c0a) (w 0x12f435e84d902c2 0x3144d586b50966 0x1e7435c88b707aa 0x12fc1d783a70212)) (q (w 0x20bc3b487cb0f1e 0x5863e5853704c2 0x1adc3d08a4b0d71 0x1afc35d86bd08b2) (w 0x20bc3e5832d0f8e 0x1f2c29b878f02c2 0x1ab41e4875a84c3 0x1e3c141827f0cea))) (q (q (w 0xc8c3e3432d8ed2 0x18142fd85b4897f 0x15cc447856a8b6b 0x181430483690b6a) (w 0x5b435e84d904c2 0x19d21b4c6b90ed2 0x129c20a84331296 0x1e3c30285fb06d2)) (q (w 0x1ae426c8769105e 0x1ad425986a70d7a 0x1f2c3d0853b0a7e 0x894196826686d3) (w 0x3144d584b30ade 0x22f41ea83f507e6 0xec41d581090f3a 0xda41d3849d0932)))) (q (q (q (w 0x5843c786050c12 0x98435e87690f96 0x9863e58537105e 0x1702133ccbb0b81) (w 0x1adc29886b912be 0x1f2c22c86010bf6 0x1afc130882f0862 0x14dc3c781610f8e)) (q (w 0x1fb4603432d8f96 0x14dc1b043698292 0x35c0018015072e 0x2b4457a88ab06d2) (w 0x129c19683110646 0x10c43e581610322 0x646417878f04c2 0x64408483f30b81))) (q (q (w 0x20bc3e582610862 0x37f20b0c78f02c2 0x190439d419180d6 0x332c37d42618dc2) (w 0xcb634986f30dea 0x102a1b4c3f312c1 0x6d400443a78676 0x16d62b2802487eb)) (q (w 0x182a2fdc59f0dbd 0x1a2436a460182c2 0x1854306874e8c0b 0x19060b084528c13) (w 0x1a2600c80150821 0x1adc3468cf30d71 0xbee59982fa8ed3 0x12223b5cbbf0d4d)))))) (q (q (q (q (q (w 0x1e5635b878f9626 0x183c3a6479d8d5e 0x2dfc35647a18c1a 0x1f2e6bb86ae8f63) (w 0x1f2a3e7c59f1925 0x166c389482f9b7a 0x16a4381483b8e36 0x584497484d8daa)) (q (w 0x220e2d48c9290ef 0x1e9a447ce230d65 0x1c6c33e828d0002 0x1bf421884330c26) (w 0x1a5a3d3c7110e3a 0x10bc5a0867d0262 0x228638886fd0866 0x2ee2452c1611331))) (q (q (w 0x4fc42648a982c2 0x5844ca484d8cee 0x231e0b08492917b 0x1adc35682b31ccd) (w 0x1942fd874691bb 0x58467445fb82c2 0x252e6c48c9291f7 0x23ea4cdc9f90d3d)) (q (w 0x1e3c3a3860d0bf6 0x14bc51b895c8bf7 0x301c1478c4b1626 0x27324d4c16108b2) (w 0x1b1e38e86fd0d8e 0x1ab40d08d350cb1 0x1c145a4866a935b 0x7cc58c49ad935a)))) (q (q (q (w 0x26b43868e510ce2 0x53c0a68bbf0d8e 0x14cc25386a7025a 0x14b4235828f11a6) (w 0xc4c23b46c79352 0x278422849a98622 0xd540d0898d09ee 0x5845eb44f782c2)) (q (w 0x1a0409d8666935b 0x16a43e546318c62 0x1ada340c6b50d52 0x14cc35386af09ee) (w 0xacc1478c4b08b2 0x241227bc52d0d5a 0x166c47d49b79be6 0x273e00087ca938b))) (q (q (w 0x273c4ecc52f1b79 0x27a62558a1e93c3 0x14cc35380690d01 0x1b1c00086b30a5e) (w 0x197227bc16109ee 0x30ba4f9cb571c5e 0x184435949f780d2 0x13de29686c709ee)) (q (w 0x19a2363c16113ed 0x1b1c4f985a914ee 0x86c70c46c78f66 0x13de27b86be93e7) (w 0x25024fbc7a111f5 0xf2c468494182c2 0x1adc235846f1282 0x13dc22c86af0ed2))))) (q (q (q (q (w 0x1da46de89f68ed3 0x116446e476989ee 0x28ac46849f789ee 0x281e45486b893ff) (w 0x20ec3e880690f99 0x28660b087a10e22 0x1acc2ee85af1371 0x312c3d086b90a0e)) (q (w 0x16be35e828f1432 0x166c353853d0e71 0x16bc397874700d2 0x11643b48a070fd6) (w 0x5844fb84f70f42 0x1da61de84a68b5f 0x36ec4dcc1611795 0x1af43d0828f1896))) (q (q (w 0x16be2d784f70a6a 0x27de3a18a510d41 0x28665a084dd0b89 0x287e383886b0e09) (w 0x289e38985a90dad 0x1ce639c85a90dbd 0x2642474c8e90b81 0x11646038b13146e)) (q (w 0x28ae0b0828f1896 0xa3c625845911d1 0xacc35648e98b5e 0x184c38348e991d2) (w 0x13dc4748a2f8c1e 0x16f4263856891d3 0x1ae468586b6898f 0x28de29e86a70d5e)))) (q (q (q (w 0x28da525cc090d71 0x129a51bc4f70a6a 0x28ac0a78b41159a 0x16be51b85af11d2) (w 0x1c4438b84810cc5 0x1ae453c86b28cc7 0x4b40a58663025a 0x21ac15583089457)) (q (w 0x1b8251bc6b90d6e 0x28da529c73b0b52 0x1a44db4a2b9456 0x14e435381610d66) (w 0xc324dbc0011456 0x16a432e48c5918a 0x16bc4db847a9457 0x16be47484f708b2))) (q (q (w 0x16bc30784f70d71 0xfcc263840a89ef 0x13dc35f44c787ce 0x16be0b08a3289ef) (w 0x1e9a304c6090ea9 0x11643ca47a79142 0x13dc24685350f4e 0x23ea3cac4f70c66)) (q (w 0x13dc21888031b7a 0x17ec35747958f2a 0x13dc21884590a6a 0x183447d45fb8f2a) (w 0x375a3d3c71b1076 0x22860b0800100ca 0x14b43518a510e8d 0x1e9c45087a10c1a)))))))) (q (q (q (q (q (q (q (w 0x10c43ca86330bf6 0x13dc1478c4b08b2 0x1e563e8860a8bf7 0x14d422c852f11b9) (w 0x228670087308f4f 0x1ad246ec59b0e75 0x17ec35e87bd138a 0x24bc35b47a78f4e)) (q (w 0x26de3b6849291d3 0x116420a89c58d66 0x17ec519c7bd02c2 0x1e9e27b87a70872) (w 0x17ec359861113c1 0x28dc3f58a06946f 0x1e9c359861100ca 0x124a503c1610bf6))) (q (q (w 0x28de22c89f3111e 0x25ac35c4a5182c2 0x1abc52881610c22 0x184423d841508b2) (w 0x17ec50384390d66 0x23ea503c7a709ee 0x58440980650f1a 0x29660358cec94a3)) (q (w 0x28da530c5fb0d65 0x254a51bc161082a 0x1ae2551c16100d2 0x28dc6f98ad1890a) (w 0x421c86110d5e 0x29843088c4b1546 0x17ec23d853514a2 0xa3c3d38a0709ee)))) (q (q (q (w 0x1d5471f874089ef 0x13dc35f45fb8e92 0x1e9e2d486e689ef 0x5840008c931335) (w 0x1e7622c879c9337 0x114a503c4f708e2 0x1fac4e74a379626 0xef40a984a694a3)) (q (w 0x1bf430c871a94c3 0x203c5e987069547 0xca61948780901f 0x324c397892d0e8d) (w 0x279c4cc478182c2 0x584496c72f0d36 0x1a843ab869a9333 0x122420580fd0632))) (q (q (w 0x1d5e1aa899b0796 0x266e7068a790ff5 0x278221fc43f0d65 0x15c24f0ca071032) (w 0x279e2078b790152 0x1abc474c16111d1 0x234457cc3cb15eb 0x11d4239828f104e)) (q (w 0x273c6de845909ee 0x2bf61e588e8939f 0x1e745038819139d 0x237646e874c940f) (w 0x2c6605b80cb01e1 0x203a44bc161112d 0x2cbe50388970a5a 0x281c59785351b79))))) (q (q (q (q (w 0x429a8da6940f 0x2b5e1888ad6965f 0x2cc6357839f0d71 0x1a6a53dc0d514f5) (w 0x1ae25a1c16113f2 0x33ec3984b499b6e 0x187c3834b698e02 0x33243574b6b8c36)) (q (w 0x16a436d4b718d66 0x13dc3f68a0696eb 0x5845988494940f 0xa3c4138a36892b) (w 0x15a451bc3cb02c2 0x2dfe22c852f0966 0x103c2b680cb0485 0x5840328a509713))) (q (q (w 0x281c5bf87c7102e 0x185438b4a5189ee 0x2a406b4b8d8e36 0x103c4ab856d1712) (w 0x2e266ec828f146e 0x15a45d3c8d10965 0x2e3457e83130622 0x2dfc5288b8900ca)) (q (w 0x281c41384f708b2 0x1a02528c161051e 0x2054034852f0002 0x11c429986a70d66) (w 0x58452884f7140e 0x11c440b89ce9713 0x273e27b8b8914a2 0x294638886170e35)))) (q (q (q (w 0x14bc2598a3713cd 0x20525c4c28f08b2 0x13dc50380650f8e 0x31925c4c1611712) (w 0x5a41088553146e 0x256c5c48ad711a6 0x161450384590a5e 0x273c2c388410bca)) (q (w 0x1d5c35b4b8989ee 0x19440b86af0fd6 0x11643e38161102e 0x1d5e5c48a0709ee) (w 0x1ae25d3cba713cd 0x2e9a5d9c6bd0c2a 0x28de188828f146e 0x1d5c51b8bb300c9))) (q (q (w 0x161450384591712 0x1d5e0b084f7139e 0x68436786170e5d 0x2e9a51bc28f0d4e) (w 0xa3c413845915f2 0x13dc3ab84750b0a 0x8442a94b89939e 0x102c632833b02d2)) (q (w 0x29444ad8afd0a5e 0x28a45c48065102e 0x21042c3875708e2 0x116441389cf0bca) (w 0x58427b8a07051e 0x1da60ab87688eaf 0x1cea44bc78d112d 0x225a4e7c73f0c2a)))))) (q (q (q (q (q (w 0x1d5c29685351766 0x18541d1866e912f 0x2bf62968bb294a3 0x281c3ab889700ca) (w 0x1d5e27b87ed02c2 0x1bf244bc42f0f8d 0x10fc2494a079b7e 0x206420a84591332)) (q (w 0x58427b8757112e 0x1bf4557867c9713 0x278629689e0955f 0x121438381390d41) (w 0x1c1e0b08493140e 0xf2c4c789210525 0x2d0c39680fd0562 0x1cd4380869b0e62))) (q (q (w 0x25ac41d42938bb2 0x14d4149870711ba 0x422c85d91712 0x225c4f0880f082a) (w 0xa4e0b0875709ee 0xa4c46ec4710d65 0x25ac706492189ee 0x124a5a1c1610fa2)) (q (w 0x58440784591c12 0x1d5c3b184150d5a 0x13dc149847513c2 0x225c49642939242) (w 0x58427b875708b2 0x2cba46ec4f711ba 0x14b440b87350bb2 0x13dc3ab88dd112e)))) (q (q (q (w 0x28e444748dd82c2 0x1164249812d1243 0x58424682d7082a 0x23742468757102a) (w 0x1d8c14984f70f3a 0x1d5c3ce84f708ea 0x2d0c56886ae8f3b 0x123440b85d90002)) (q (w 0x11643ce881700ca 0x12341498757082a 0x1242149c16111ba 0x58424688171662) (w 0x1d5c20a84590a5a 0x2662149c29311ba 0x15fc5bf479d8862 0x381246ec29309ee))) (q (q (w 0x124c2488a07073e 0x2374496c16116d6 0xa4c3ce8439082a 0x124a46ec4590eae) (w 0x13024f0c16116ca 0xe7c6f044c181fa 0x5844f084930922 0x186c4fb871693c3)) (q (w 0x1e7446e897513c2 0x13dc21c841508b2 0x13dc51487570526 0x1e763ab8293086a) (w 0x15fc21884c10d35 0x23760b085d90556 0x13060b085d90981 0x105446e852d1259))))) (q (q (q (q (w 0x130434d48dd8872 0x16a434849e18afe 0x186c242806913ef 0x1abc260869d0d42) (w 0x254c0b085d90002 0x10c446e897513c2 0x14d45c782ab0afe 0x15fc21883ed08b2)) (q (w 0x1e743ab829309ee 0x1d5c14984351452 0x1b04417429389ee 0x1d5430c870c8983) (w 0x1dfc64944f79006 0x14bc72285330eaf 0x1e7627b86eb0de6 0x200e48f823d12c9))) (q (q (w 0x14bc25985330982 0xa4c3ce84f70983 0x1bf46498704905f 0x20bc1f38a0291bb) (w 0x13043ce482f980e 0x13dc149882f07da 0xcb619686e88983 0x58427b82fb1b89)) (q (w 0x2cec3bd8d948f3b 0x2844343482f9af2 0x287c59f874d0d42 0x1ab24f0c6bf09ee) (w 0x1e76360879d105e 0x23cc02381ed0011 0x27841558a95054a 0x36ac3ce823d1072)))) (q (q (q (w 0xcb429e86a708fe 0x11ec26084590526 0x19d4098868c83db 0x7b60f681318d5a) (w 0x1e763c6862f0f95 0x12cc3ce88bf1005 0xcb427b81ed117f 0x7b622c82930982)) (q (w 0x1afa4f0cd530e39 0x20bc17e4a038576 0x1442508c4f70d5a 0x96c5088a1f847a) (w 0x54c29e86a7133a 0x7b423f84f7117e 0x11ec2608293065a 0x12bc48848bf88b2))) (q (q (w 0x321c1aa885903f2 0x1a94351869f0572 0x2cec6bc89e11406 0x11ec22c86ad1a82) (w 0x12e450f8dab09ee 0x7e4633879c83f3 0x10cc23f84f7117e 0x1304149832d03da)) (q (w 0x1ae20fcc45908f6 0x1afc35b82b99996 0x1a5c4a5869e895f 0x13dc60586ad095e) (w 0x7b40fc8a1f025a 0x13041498459065a 0x1bec4ea86f483db 0x25720fcc6eb0de6))))))) (q (q (q (q (q (w 0x23e4214840b099e 0x11ec60381ed07ce 0xc060b0830083db 0xf9c4cf44af9896) (w 0xa4c72284ae8983 0x12be0f6853509ee 0x13dc356882f05f5 0x159c15442fb9072)) (q (w 0x96c0eb819d0a06 0x3ec17d8153177e 0xf2c096845908a6 0xdf41b885391072) (w 0x25fc46f42fb82c2 0x116417d880309fe 0x11ec23f85390d4e 0x257460e81610796))) (q (q (w 0x1304257852d0936 0x301c23d81ed0a6a 0x1e34605860a85f7 0x2fd23cec16109ee) (w 0x11ec29a84c105f6 0x9ca417c1ed180e 0x25942b6885993be 0x14e4417879d047a)) (q (w 0x7b429a84c1095e 0x12be17d8c0708f6 0x2fd421985790d15 0x172c6d787550e1a) (w 0x14e4353852d095e 0x11ec0f685350982 0x20ba0f6c2fb180e 0x11ec0f681310866)))) (q (q (q (w 0xbee1748b3e83db 0x1af2257c2930d55 0x1afc3e585798c1a 0x15e435f479d85da) (w 0x37c3c6879c8af3 0x7b425785330a5e 0x1e843f587ca8f3b 0x1dbc29e88630d7e)) (q (w 0x18263d086088edf 0x1e3435f87b90f95 0x1e74304876f0512 0x1dbe0b081ed095e) (w 0x375a3cec1611bad 0x218c3d0c1610c12 0x58430482890a72 0x11ec603852d183a))) (q (q (w 0x7b63b7853503da 0x36ac375892f0de5 0x25fc6a4428982c2 0x1afc30986ac8edf) (w 0x14bc57c89908c27 0x7b423d8c0708b2 0x2f0432b47b99b56 0x195e0b0869f0d42)) (q (w 0x1abc32b88670d59 0x1afc517825b177e 0x1a1c13e86e08caf 0x1a3415d82fb06ae) (w 0xd5e35f8a2f0d5a 0x11c12681c71529 0xd408281690082 0x8f456f8a571a92))))) (q (q (q (q (w 0x54c1ab8a9d1556 0x1a9c41c832d0cae 0x301c14984590a7a 0x131c23f812d0f72) (w 0xd5e23d81ed0862 0x36ac0b0876f0659 0x15942c189910796 0xd5c4c884310b82)) (q (w 0x7b4603829308b2 0x2b9a196c7b908f6 0x3ec1378c0d033a 0xe457a84890796) (w 0x1aac14a86af0d6e 0x10c429e86a71b56 0x2bd2137c15502ae 0x9bc4c883cb1b56))) (q (q (w 0x1ee425e8bf5065a 0x10c4603829308b2 0x14b4137c47b03da 0x19a40b6865c852b) (w 0xd5e17d86b8865b 0x4146a444c78576 0x28bc2634657836a 0x195c34986e90df6)) (q (w 0x131e353812d0526 0x19c232bc60f1a99 0xaac35c8657110e 0x1aac0da8105054a) (w 0x131c0ab8039177e 0x140c29c819d0d4e 0x15cc2c185650ac2 0x2fd41be82950b82)))) (w 0x13041ec8ae908fe 0x10c413785351322 0x1164603847b03da 0x1ed8526))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,516155),(5,727939572995843260595935985704),(6,557135888315051691075982991500),(18,9187577560622870315190),(20,65289410570967669760229511),(28,63),(39,118209782366355),(40,117655462412310),(50,1116998822741934174),(52,7121267441558950232111),(60,113811198722191),(61,1433678),(63,113261375783055),(64,1121529362552316105),(67,1040434330542112918),(68,337599989490908789312418883140016975241248),(69,71334740848004539675189385),(70,138554170097787),(81,134700644655253),(82,85772108693537),(90,554640662471487170415975325738),(92,64383048328715367900954771),(97,74054676251068184176828552),(111,5111781311830584149200305441398958),(122,614090803521052000414520320094),(129,102265051635847),(131,12483526811),(132,123709286916303),(137,842270998262898835),(151,1089994267609227360),(152,105563586494497),(155,702645114417979425),(175,66497856869826268782346380),(176,95),(184,9150688575523980214422),(185,1035942827086372998),(198,2287652996710178045993),(200,4169446089253156413457),(209,32340684347767820887670790),(210,869297544433631403),(231,76171182140358783877128334),(242,824256598813925514),(246,9298253509369530007708),(248,74054823978158554413744268),(252,76171182126832593576673338),(256,1080990368768385136),(259,1139547610761797820),(270,4868293345967603203088656224075916),(272,1080969475564880016),(273,8855450582408893153424),(276,8855085707814941048846),(279,37178785752499914044407826),(292,9187559527530716823696),(293,128103306305670),(294,8154384215269987958920),(295,614087779472288341232139903070),(299,8265136729060617158800),(301,1080969473349263407),(304,594280738806770213091327492143),(305,309520977762821076142776508458),(307,623997044361407791259945992392),(323,118209782145048),(324,76170960639791918071038010),(328,549472143847866410),(329,1094496219915993147),(331,806211407468380186),(336,846779546565165203),(346,1139516820207960209),(348,8855000164164052721693),(370,58336611337117062203711582),(373,70729835225347756234227850),(374,16174817343),(377,123158255870139),(379,19647332235249081506856985),(381,4722875425365692899360),(384,8590934134),(391,1135044011537268916),(397,103366643605651),(399,139104932831445),(402,126457662332999),(404,968386083560824967),(406,8486322008206566809616),(410,12282093703),(412,9298280542513910939817),(414,74962366942651357987012755),(422,1049431081818857606),(425,1121520016703504534),(427,8855013651871043018784),(435,64684468167423723425685638),(436,1121520017106198741),(438,9335169527061702738093),(454,1089989321216409735),(464,139101174177937),(467,972895731106586825),(470,116562259992721),(473,72845418363038630533013646),(475,8302003221998886633617),(476,132505379938449),(479,66498483964537087903039633),(483,1080987069898670224),(484,1013428676367556761),(486,517970587902730319),(488,16711917781),(489,34458149440711615975153682),(501,13893058683),(503,599232499849341929036039512086),(506,1058448728246075526),(507,73148498557346151113310342),(518,7933045819780329840787),(524,1053944579063414798),(525,136349643120727),(526,1090000867967975594),(528,75263601813954542095228978),(530,599233708775494825431808868394),(531,139100906021032),(542,1085491220019675289),(543,123158188490785),(547,136904701452441),(549,74961702814824861019668632),(551,8929287110393790283914),(559,8633945524040772264110),(561,1837537373954220104),(573,138553499295900),(574,106114147655833),(576,563012082338103313),(577,4722803379867624931353),(578,4501537040870077489214),(579,549502382296875034),(580,58830046748698),(581,463918595744325646),(586,8855364967279077589024),(599,1094496219915993274),(602,131951059410991),(603,70730536237648054674604166),(606,1121529912979284181),(607,9335065932723656450247),(633,1892458),(634,486447588594638895),(635,138555109671041),(637,126456320450662),(640,1135039056150757441),(645,15503171707),(646,1974335),(647,37783396502006285545832488),(648,118209782366361),(649,37480832969660159670714408),(660,1135037413930541228),(677,563003285641371680),(679,139104932995244),(680,1099011915244781735),(683,1094498968694874259),(686,123708011577497),(687,581027580426731570),(699,1067448780742549642),(700,16913465473),(701,1035945572509343772),(702,2068959300459759012776490364649512),(711,5313225305308541706272),(712,9335169527061367193780),(714,1139513522210095258),(715,9298276039463032750258),(727,534855081235603079150074191946),(728,76471457997153916479946886),(729,73148498426729119549366446),(730,75264598447100660375011507),(739,6936818045462370459823),(742,4722929492202868924445),(765,623996741834759890345422086206),(768,70376932425790),(769,133605830647955),(770,9150449851754151936057),(772,138555110064257),(777,16913006721),(784,1859759),(785,9334921794992907550880),(786,224853617901608),(787,3318049),(788,968376736504135827),(789,133605830877331),(790,73450250387850510396645450),(791,12886392895),(792,1008889889078911009),(793,1013431426757615773),(794,3350823),(795,1139544311555875029),(797,16644751479),(798,136355885244595),(799,1135043461982617789),(800,67076383981594),(801,224306009833544),(802,70730462351585969487978543),(803,8264789925496936398880),(804,1139543211977154769),(805,9187491977930661314694),(806,1089989317391147143),(807,977343248056573984),(808,9297996736012524929056),(809,517964540521439258),(810,128656685629466),(813,864786795631353905),(817,72543814246043468826263584),(818,1053939631262097546),(825,1089973376687399081),(827,1035927980054863896),(832,8634112167672277893182),(834,8855085742450765422624),(836,118761685377159),(839,797195961876471822),(864,105565331505215),(865,102266258841655),(866,508960090113040416),(867,4888630225234698308742704121258000),(868,8264925050529462878257),(870,1080959577744744497),(871,9150639005139001606187),(872,579423645832352694956879904815),(891,138554639351886),(899,326705303759601306392072420910147715137598),(915,136355683942519),(916,100615582834826),(924,1053968768856678506),(937,138554707361915),(939,58035302313994332165464143),(940,14832836817),(941,557138305871506982509401473158),(942,1139544861915750605),(943,783720353071489158),(944,3793251341227086427845493579808850),(945,119311441690777),(946,117657945169943),(947,131951059804241),(948,1013428676904624273),(949,113261375782927),(950,105563317608481),(952,119311240405195),(953,71334740879533037279838348),(954,3800308532600855978026),(955,549498535348551759),(956,770149624362426406),(957,4464621008333423632416),(958,119310837670039),(959,105565599940671),(960,41210814507822728054790899797450014752),(961,105565600006207),(962,6936818045462168944774),(963,136354878636151),(964,136353804632183),(965,1139544310817661106),(966,136354878374007),(967,702620371916546107),(968,7084387477404552478753),(969,837728357784608782),(970,614080525880450140411561361470),(971,4722875442959758254112),(972,1094477525801844870),(973,118211527385238),(974,9150620988538381877310),(975,544997684231585830),(976,76171477301772564565016638),(977,1040450275608158358),(978,139104596893867),(979,1135007169977966695),(980,136904768675993),(981,1139547611231568050),(982,1085491219751624864),(983,4722659249834732945440),(984,7084112736384255787025),(985,132504104542368),(986,1085491219751575712),(987,15033958529),(989,1008911882130563130),(990,138553499058305),(991,9298028310144358809756),(992,5111781311830436381587432015020166),(993,1139534415280070816),(994,1139534414675706009),(995,139103322218696),(996,100063276130355),(997,1053955571093258302),(998,1892398),(999,4722911477253731237943),(1000,1117005969500332110),(1001,123708011675793),(1002,14362787959),(1003,1139516820677845152),(1004,1040432131183337622),(1005,136905573982361),(1006,1121529912374952103),(1007,136905573671081),(1008,67707852753721205614714937),(1009,16241320023),(1010,106114953126063),(1011,9003105611335123452051),(1012,16643973175),(1013,16644489335),(1014,139104933011672),(1015,106115422896301),(1016,1139516821147631770),(1017,103366643826827),(1018,842269349062525062),(1019,1117025761380720704),(1020,1116998272918937664),(1021,1117015865104982112),(1022,132504104698031),(1023,1139547611231699122),(1024,1013431426219999344),(1025,5111781311830436557243762615967918),(1026,16644571265),(1027,1139547611097473240),(1028,62871558931738411075223692),(1029,1117010363989803073),(1030,1139547611231748312),(1031,136355549544577),(1032,128108138078310),(1033,138555109933185),(1034,16644833409),(1035,136355549806721),(1036,136354475802753),(1037,136904298733721),(1038,1013430876666159264),(1039,1085473624679514269),(1040,1139543209829310624),(1041,8154433764212744593544),(1042,103916131229862),(1043,15704998011),(1044,61057616845031901366419595),(1045,12483674175),(1046,7121285486199533084817),(1048,1089997560506671187),(1049,138550747488379),(1050,1134992872366907451),(1051,4612217506411644985406),(1052,12886327359),(1053,1117019165250478158),(1054,133056611278947),(1055,8634085096041432768608),(1056,136355885326525),(1057,118211795427475),(1058,133056343752823),(1059,846779546028318867),(1060,16174760059),(1061,102816619348115),(1062,69520318997304185065316385),(1063,138553498763357),(1064,783682963769843762),(1065,481941790816600143),(1066,517946946456313882),(1067,6494024117452704669832),(1068,119311173083314),(1069,36876591452328370553446455),(1070,6604483882421530288226),(1071,76473524289237686672859340),(1072,292188609688972200265315115030),(1073,12215238719),(1074,8486430115490425069607),(1076,76171477315285562806427817),(1077,563012083009683516),(1078,75263601827467539866550332),(1079,4464503913093844484121),(1080,34562869191417630766535850550782033952),(1081,76169447916702588443394204),(1082,123155772473377),(1083,549497984585973839),(1084,3800308532600788828174),(1085,1085491218744606873),(1086,3800308532600855977998),(1087,38690090632502035633012768),(1088,16912228445),(1089,4722848424659924795447),(1090,105561236906039),(1091,4169243409676597600270),(1092,1117027414004408500),(1093,102816282927131),(1094,139104060407989),(1095,123155504037921),(1096,21270122686145944600107516291436634144),(1097,1080977169931051089),(1098,1085491220020134095),(1099,1139534415615697111),(1100,1139544860908855483),(1101,106113677393936),(1102,1080943079768596527),(1103,8966153550553756868782),(1104,8855491120847081283680),(1105,8633913930114843140134),(1106,50582501416989),(1107,113811668656262),(1108,68727396507707),(1109,1013428127551529110),(1110,7084252354570109820987),(1111,118211594215559),(1112,121510599164104),(1113,936862535503896711),(1114,972895731106144403),(1115,123709622509772),(1116,968389382498336903),(1117,136904298930380),(1118,977351494393888800),(1120,8596714219736106721327),(1121,522480784532529207),(1122,1121515067424448672),(1123,576514084792107040),(1124,972895731106586831),(1125,8302007728900404797600),(1126,8855306449626147848336),(1127,100616656593031),(1128,8523368657785053659340),(1129,132506252378321),(1130,128107333427404),(1131,40377896820013243709394736621514317862),(1132,1094477526070509718),(1133,123709555318944),(1134,70729761370775680174260286),(1135,1094477526070542490),(1136,8486326532155951661190),(1137,869297544030929050),(1138,12953428128),(1139,972895730301067417),(1140,1053909389188677711),(1141,616564265231226994714391314492),(1142,123709823721632),(1143,139104060383445),(1144,576525630670880830),(1145,10470252679),(1146,9335151509361906786461),(1147,8855491110955570561071),(1148,133605831188693),(1149,70377133752379),(1150,1094498968359362743),(1151,1013430876196315281),(1152,563016481593081918),(1153,549472143847800861),(1154,68727396376638),(1155,1121530463808848081),(1156,4464404833902377828377),(1157,8855450584058294812829),(1158,4501537040869876047934),(1159,73752592532275843088703636),(1161,106115489833113),(1162,123709622419609),(1163,549497984988602410),(1164,134702725243050),(1165,126455515504777),(1166,1040449725315375251),(1167,1099011914909311159),(1168,72846045642424522569351201),(1169,842273747646120104),(1170,510087516549287947589281857583),(1171,9335174031210347880599),(1172,61057026490673648194666635),(1173,8966176068551893532811),(1174,594273485620945054769808638040),(1175,4501487490828480430159),(1176,106114214789265),(1177,481917598943272974),(1178,1035928531555983534),(1179,1035925232752582790),(1180,139101174235293),(1181,1134973634269118524),(1182,106115422871725),(1183,4243237584543737667631),(1184,563008783468085327),(1185,106115422724249),(1186,797228947426631694),(1187,5903647236803349586055),(1188,1139534414675976345),(1190,132500815208463),(1191,76170628643448889009602715),(1192,869297544232149145),(1193,1925166),(1194,68723436568605),(1195,118761685926023),(1196,123708011675801),(1197,132504104698025),(1198,8486475169637500305608),(1199,74051429380895937810751580),(1200,136905574064343),(1201,1121520017039089872),(1203,1035928531555958952),(1204,9187451391104967786566),(1205,38689795628729639025442895),(1206,136903694917843),(1207,1925198),(1208,130307229155533),(1209,1067476821242183880),(1210,139104932995265),(1211,5792966772361025167496),(1212,1121529913046130869),(1213,9187573055923462873301),(1214,9187564034979104710865),(1215,698125018760708178),(1216,1139547611231781084),(1217,62870046267194771252543623),(1218,1080992019110232231),(1219,76171514204273412018700455),(1220,8855486620551022567574),(1221,9298276039463033012434),(1222,481918149437308975),(1223,544999334170386520),(1224,75264118786712700272099528),(1225,4464580493531110973495),(1226,8006463442074871758880),(1227,9298262511619103187123),(1228,70730425516628120187928635),(1229,614090803299686559681625055264),(1232,123705595469969),(1233,1139544312227045589),(1234,9150512881256066572303),(1235,1013424279059169433),(1236,138553499295945),(1237,1040450275608510671),(1238,4722803382616336891921),(1239,4612217505313006010430),(1240,1099011914909532372),(1241,4169256924873861890073),(1242,3579091739248066830368),(1243,58034047728214693015945304),(1244,70376932425787),(1245,139104933011688),(1246,4722915973707069898807),(1247,1053937981860438171),(1248,94018714427538),(1249,6936818042713121456274),(1250,67706930132761056664846424),(1251,8633918497494601515146),(1252,1053958323832209555),(1253,4722915978655341985847),(1254,562985691509030944),(1255,1117024664419311718),(1256,2064507),(1257,133605831123122),(1258,563012083009732687),(1259,1040456322989613266),(1260,16644972663),(1261,9335151511563212128460),(1262,576529479028400157),(1263,14564352151),(1265,127005875183751),(1266,123708816728209),(1267,73450582442805770187129014),(1268,9298276039462697451619),(1269,1121524415823511724),(1270,102266795712559),(1271,1139540462862344379),(1272,1089999765570019392),(1273,132504104444049),(1274,1040449725516660871),(1275,819740902075195420),(1276,423388948011114525),(1277,72544183090852946241773606),(1278,6604483882421530288210),(1279,4685771473528092294785542960939082),(1280,1139544860908806301),(1282,1139516821147631786),(1283,7600923335265207566369),(1284,128657693171867),(1285,869283246352506959),(1286,58829241442374),(1287,8855306445777454497936),(1289,1085473625619144864),(1290,76473745650166570851860680),(1291,16711876725),(1292,9187519003931170242717),(1293,6161694439867939160111),(1294,9335169527061703000269),(1296,118211594018951),(1297,788210208870621322),(1298,3579091739248066830365),(1299,1035941176207663182),(1300,139103053611165),(1301,819734305005428752),(1302,127005875314838),(1303,131954281291901),(1304,4722929499351238410332),(1305,9298167940976744071320),(1306,1089989871509602502),(1307,74962034901235487602073643),(1309,9335137974920840192145),(1310,1135041812513841332),(1311,1139544311555645621),(1312,1139544311555612853),(1313,869298643475431581),(1314,62871706699349633019265160),(1315,1139544861982597307),(1316,1135039609732186268),(1317,131957099831405),(1318,14362271859),(1319,1008868444844187680),(1320,9150233649832362909775),(1321,1080990366620901488),(1322,1139516821147566234),(1324,3800385093794521276433),(1325,4464621029226963197977),(1326,846779546028187787),(1327,1058449279075721355),(1328,1013428676904296593),(1329,1085491220020101280),(1330,8855504605810728960144),(1331,1085491220020125856),(1332,133055337078985),(1333,1089998117913944265),(1334,133603213631654),(1335,65289816489413132611166344),(1336,1139514622124392616),(1337,481936842544504846),(1338,1085473625149415592),(1339,132504104468625),(1340,508960090381475872),(1341,972895730502393991),(1342,1139544862318362829),(1343,136903762043084),(1344,136903761952921),(1345,136905372664009),(1346,5111783787408652625982783657197736),(1347,8597223188624259342486),(1348,1121523315238166681),(1349,139104932921525),(1350,1139539913106481325),(1351,1139547609687875765),(1352,8929070911221921120426),(1353,626471715514145429128184512692),(1354,1094478076094898346),(1355,136903694885065),(1356,4243233078744013488178),(1357,1139539913106366621),(1358,136904701575337),(1359,7969754636150751019153),(1360,995380737988083794),(1361,1117005970171502670),(1362,623997044361407791259610415304),(1363,139100905865373),(1364,1139531665762648237),(1365,136905506881717),(1366,8966176069101918019757),(1367,62266763944478182814187598),(1368,1139544862049927341),(1369,1094478076094898330),(1370,1121529911972421813),(1371,53199119357155448965939336),(1372,7121285486199667286183),(1373,106115422879917),(1374,8966153550553756844200),(1375,9335174031211019157681),(1376,1121515618388508818),(1377,139104932790485),(1378,932325396946477190),(1379,113809252556943),(1380,9187564044322335940742),(1381,1139544861915488429),(1382,16711819465),(1383,128655343706227),(1384,8854986659412820222014),(1385,563016481593065532),(1386,139101174472872),(1387,123160135016604),(1388,139101174210705),(1389,121510599155912),(1390,139101174456480),(1391,1094493471136735379),(1392,1121529913046376658),(1393,132504104632497),(1394,851282596369686674),(1397,133055471313042),(1398,136905574113449),(1399,1080994218402029740),(1400,8633913996085943459883),(1401,105565599522880),(1403,8965964399367460831366),(1405,139104932790453),(1406,16644923521),(1407,517964540521439261),(1408,1139547610023698649),(1409,1139547610023592096),(1410,1139544311153000629),(1411,1139544312226742453),(1412,1121520016837714127),(1413,9335151511563211866289),(1414,76171514204262965718818976),(1415,9334894775043940892811),(1416,1135041812513890484),(1417,10469466139),(1418,136904768463029),(1419,9335174029561080225960),(1420,65289927079803932852248712),(1421,139101174407328),(1422,1035858154086588458),(1423,1117024664621359281),(1424,109413689245831),(1425,74055672631994578025996458),(1426,15704121419),(1427,116009685147786),(1428,972895730904776839),(1429,1099011914909556950),(1430,103915929870504),(1432,131955220553809),(1433,1116992773347090489),(1434,4722803383715915628573),(1435,94018647244934),(1436,9335146978823103701131),(1438,579413066993516285054074077322),(1440,123709890822301),(1442,7600707110802758688810),(1443,133605831155925),(1444,1080917242184728605),(1445,4612122903329330552849),(1446,119311374639250),(1447,1013430876330262673),(1448,106115020095645),(1449,1094478076094660755),(1450,76472675500278829288685715),(1451,106115557032093),(1452,4787193422950786419182440184782988),(1453,70427603630808318149271692),(1454,1121529913046163637),(1455,869298644482097320),(1456,106115557187752),(1457,103366643761299),(1459,3837386685927263756335),(1460,594278925786863055142677512224),(1461,131954281291873),(1462,752135225852944398),(1463,1103514961828012178),(1464,1080987069696409632),(1465,972895730300936330),(1466,1008906380075917408),(1467,98416425255046),(1468,8966135548799832473746),(1469,963833549088817231),(1470,8486470663288824971398),(1472,127005875363990),(1473,579423641773510505654519193638),(1474,8634085135073625366571),(1475,123159194714208),(1477,106113677795424),(1478,1117024662808698958),(1479,9335151502765642449052),(1480,8855274904080005603375),(1481,436884901942657053),(1482,132504104689837),(1483,128107534688406),(1484,2914864813214439620625),(1485,134706416558269),(1486,128646820257835),(1487,8744666513181148037259),(1488,76473708734147778764562586),(1489,4501537042520552955954),(1490,9039985566143269421200),(1492,8486511180284925698087),(1493,8302030247448095752349),(1494,9335174021313870815392),(1495,1035947225669755014),(1496,36876591452328371157786674),(1497,16644964481),(1498,9335174031210079281335),(1499,9335174031210683580598),(1501,133055739748507),(1502,79170139185167),(1503,113259361722383),(1505,8892199908633018810462),(1506,9298276032309361516649),(1507,299617156619161784526542594073),(1508,134155586650226),(1510,842272098110234792),(1511,58830449401898),(1512,824256600088977543),(1516,594269251760900024081905549337),(1517,76473487157030168680571050),(1518,121510397894802),(1519,9335106460720444039306),(1520,1135030814645682332),(1521,869298093920878737),(1522,134156727500975),(1524,73450730012249808406995078),(1526,968374537145409671),(1528,56523849801464234482458638),(1529,1974499),(1530,9298172441827256565916),(1531,1139547611231781052),(1532,1099011913835569335),(1533,15705333967),(1534,133603213631623),(1535,106115422920864),(1536,9335151511563211866284),(1537,972895731106341011),(1539,138553297805468),(1541,102816552321087),(1542,7969961829223346929810),(1543,842273747176317063),(1544,788210208870621318),(1545,96217066512527),(1546,788223404620783751),(1547,123709286916241),(1548,1080992019110371495),(1549,1121530463741853863),(1550,123709890822267),(1551,132503232192657),(1552,134705611301043),(1553,65289410570967669760229521),(1554,139101174456496),(1555,1982587),(1556,9187564045973885362352),(1557,1974378),(1558,58829241442318),(1559,1974318),(1560,1139547610761617589),(1561,1139543209829376175),(1562,1139547609419317416),(1563,599232500218713724553526886600),(1564,136905372663977),(1565,1085491220020134100),(1566,111612913737874),(1567,124806113878154),(1568,133055268978710),(1569,1085491219280551951),(1570,1139547611231699095),(1571,36876591447820373215338546),(1572,626472924070831977511016300697),(1573,16912957563),(1574,15771557943),(1575,127549859110999),(1576,128106997809320),(1577,563012083009421341),(1578,106114617516192),(1579,83571004678233),(1580,134704335896755),(1581,1049465171041706152),(1582,1080981022584717456),(1583,134702456807590),(1585,7932924208295196156042),(1586,8597218685024632193230),(1588,139101174358189),(1591,136903627784393),(1592,1089973376687440038),(1593,6936818041062713122950),(1594,106115422748829),(1595,896308694488260742),(1596,123154966519841),(1597,842273747645841542),(1598,106114953126033),(1599,8302025744398761451680),(1600,1013428127618662560),(1601,68009899714159784504950952),(1602,7969808679346547925128),(1603,544971292731113504),(1604,123158188392481),(1605,106115020071065),(1606,106114214731921),(1608,4612235521361185701980),(1609,576525630670757950),(1610,576514084792041504),(1611,292760367212609550),(1612,4464548966684519170080),(1613,508942495779250208),(1615,1080994218401956011),(1616,75264524470952838343073969),(1617,139101174407344),(1618,9298086833846011830353),(1619,136905574064332),(1620,136905574195431),(1621,73148498426729119549341864),(1623,1121529364297031849),(1624,8265069165717538734161),(1625,9187577558970112794791),(1627,106115489980585),(1628,914334090999971996),(1630,995413729243398294),(1631,606664069463339737252917084306),(1632,9298280542513306984598),(1633,106114147680413),(1634,6936696433977169379421),(1635,869298644481998993),(1637,4612194984015327404061),(1638,6899906535768945041562),(1639,106115422724241),(1640,76473708734137883092770989),(1641,102814874558598),(1642,102814740168732),(1643,9335065932719629418634),(1644,626472622208523650349258932396),(1646,1491007),(1647,9335151511560124752044),(1648,599233709660623286797800988722),(1649,100616455266439),(1650,136905574064281),(1651,562985691509096480),(1653,1013428677307007121),(1654,463901001410535438),(1655,1094498968627724434),(1656,4722659249834531618863),(1658,1013428677642551441),(1659,1013429227197423769),(1660,1008927826727501980),(1661,4169256928722756698144),(1662,1013430876934668495),(1663,9335174030111306162393),(1664,626472924550591456755938697361),(1665,123709823328401),(1666,1139547611231649980),(1667,4612194960923368480800),(1668,486447588930183215),(1669,4612194984014454939695),(1670,9187491980133442781341),(1671,1121520016233332893),(1672,9335174031210683621558),(1673,9335174031760170688701),(1674,950361788171845811),(1675,1139544311153205436),(1676,1013430876330533009),(1678,1089998668676251814),(1679,851243555451494426),(1680,576523981135003707),(1681,76171514204273412018692263),(1683,1139547611231387805),(1684,9335147005214604058805),(1685,995357646566055968),(1687,599219200817055146306504613902),(1688,1121520017038999712),(1689,1139534415615631505),(1691,9187491975182486315153),(1692,76171513983568989845381297),(1694,139101174235281),(1695,4722915986901679218743),(1696,9150404786065225777184),(1697,8634098644228005576842),(1698,83020846137431),(1699,6899906535768945041547),(1701,292759817121046542),(1703,72542264228620327451017248),(1706,72544182730539139542409248),(1707,16913416315),(1708,9298262516566905512115),(1709,1121529362955043005),(1710,1080987064529297504),(1711,126458199982199),(1712,9187577550176570228888),(1713,9335174031210079502548),(1714,16242262139),(1715,4353679326865904680982),(1716,128657893843040),(1717,1080943078560546830),(1718,76170923687756981402411164),(1719,128656685883470),(1720,70730425516612728501567550),(1722,7600923328665922953231),(1723,1053912689468366910),(1725,85772310036623),(1726,846779545692635274),(1727,1008923977161121878),(1728,6752183905009883537422),(1729,1089998115900416169),(1730,16242098295),(1733,136905372786904),(1735,106115422855322),(1739,12483518599),(1742,842259452384067718),(1743,55312857734841419310694447),(1744,62870046285209169762017416),(1745,76171514087164425658622131),(1746,114906146398222),(1748,4612235521361185693788),(1749,16913350779),(1750,8855306453474908422288),(1751,138554572234864),(1752,103916399558813),(1753,8855491110951476633678),(1754,9150512902143969075257),(1756,1917051),(1758,16644882551),(1760,1121524414548639913),(1761,950362888019001491),(1763,136905507012789),(1764,98967926169768),(1765,16241836151),(1766,126456051982451),(1768,7600707110802758688806),(1770,623997044361407791257596911796),(1771,74961887138106424339185726),(1772,9335151511563211907253),(1773,136355146326136),(1775,1094498966950027442),(1777,8486470663288825241750),(1778,138554572284001),(1779,8855491099955487432747),(1780,1080963428250927248),(1781,132504104411281),(1782,1053968764628787306),(1783,8855364976073895190575),(1785,15772074103),(1786,9335133471322622247056),(1788,1523835),(1789,138554706968699),(1791,1135035761441341487),(1793,139104395731117),(1795,16241868923),(1799,102266796204086),(1801,85772108308513),(1802,1040449725516800150),(1803,9150512885652569923662),(1805,5030547658946294225975398674169888),(1806,106114214764689),(1807,1135044011536818345),(1808,1085497266528452713),(1810,1089975026156232870),(1811,5111761502068839011908662646652988),(1812,72542633163501801642131488),(1813,465519862336850895076083253388),(1814,106114483200145),(1816,1139547611231543464),(1817,626472924476808986263375126680),(1820,8965959893569615552647),(1821,1094475326778867880),(1822,563012082338488352),(1823,4722911477255341989950),(1824,66800715464475091397607563),(1826,1117019163908300858),(1828,133603213631638),(1829,8966135552648190288023),(1831,136355684073591),(1832,9298212957725321977899),(1833,72846267003352858871840936),(1835,1035937327380496551),(1838,4169428079254035374094),(1839,1080990362393010288),(1840,1089997567486255182),(1842,1040450275608486038),(1844,5132063721434125112150308842307734),(1847,9335174031211019157671),(1848,8486371572000851640494),(1849,123158255853744),(1851,5132051341127000919071551087108270),(1852,9334921798841735151766),(1853,594281947880267333963476230187),(1854,106113610784913),(1857,106113073422369),(1861,4169428079254035619857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573844 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3032137c2391799 0x297457b42959806 0x1c4470b8aae8983 0x1cbc3fd8c92898f) (w 0x26b432c46578e22 0x18bc32b86af0cbb 0xa9c13782a48caf 0x195e3de865684df)) (q (w 0x1dbe37e89ad0cc1 0x6e23dcc799138d 0x23623fdc05300b6 0x3672417c18301aa) (w 0x219e54a8ab3008e 0x22fe0b087eb0c15 0x1cd439680391c7d 0x39143ab49118e5e))) (q (q (w 0x1e723abc6eb0de6 0x200c41c84f71b56 0x13dc29987570966 0x14bc25988f90526) (w 0x2d4c65f82a48eaf 0x16f408b81491566 0x234c27087b5129e 0x252e23784311682)) (q (w 0x1cbc39688830db5 0x11460b08450929f 0x11441e5899512b9 0x25960b0873906aa) (w 0x1ef429988390d01 0x7b43ab84af1296 0x265629784b311f2 0x35443382c902d1)))) (q (q (q (w 0x23f442c8c391c92 0x12bc5ae8995047a 0x14bc25981ed0eae 0x39141768c928eaf) (w 0x1bec37c860d0a5e 0x1d5c14986eb0de6 0x26760a78308932b 0x1e344ce88131785)) (q (w 0x2654160852f01be 0x7b43ab85331b56 0x234c25340df82c2 0x24924cac431029e) (w 0xd544ca86ef13e6 0x58437586f30d4e 0x26565ba872c924b 0x223c357860112ca))) (q (q (w 0x1c44308871c92cb 0x1d246528a72933f 0x25944cf86b30c22 0x116417686a7177e) (w 0x27cc4d489431b56 0x12cc47c89251296 0x37c14985330a5e 0xbb60b0875703da)) (q (w 0xb04176895b1ca5 0x14bc25988f9124a 0x7b4149853301be 0x27a44ea40df8eae) (w 0x1bec37a89410796 0xbb622c86eb0de6 0x219a3abc97f0549 0x2496417891f1082))))) (q (q (q (q (w 0x22fa32bcc890cad 0x14f427bc4f70d82 0x134453648bf9b56 0xa4c06f82ed117e) (w 0x252e4cd8780917f 0x14f445f892509ed 0x36ac0f6829305da 0x10c450c42ed81be)) (q (w 0x1cbc4ea873089ef 0x1f845b448bf8e6e 0x367426047e18e02 0x4fc4d944c194ba) (w 0x1bf438b86d70cfa 0x124c45f49258e22 0x404249ce2b025a 0x105425587bd0012))) (q (q (w 0x3fc5a9496582c2 0x219c353892512ca 0x10e455a84f708b2 0x22fa4b2ca7f06fe) (w 0x43c0488c890cba 0x249424987bd08b2 0x2884209800f0d4e 0x2594002832f105e)) (q (w 0x10e453f875906fe 0x1ef455a89d7082a 0x13dc29e84ab03f2 0xa4c06f81ed05da) (w 0x2a82249c16108b2 0x159c152896582c2 0x7e46d584930796 0x124e14980df0956)))) (q (q (q (w 0x271a4cdc7bd1c4d 0x267e6068295000e 0x1c1412d8bbf192d 0x6740218bcf043a) (w 0x2423b82a906ee 0x267c1ec83e70ace 0x12ac353829303f2 0x2efc5f8876e933f)) (q (w 0x158c015825b1912 0x1a9c4cf85c301f2 0x266c45f84df0f7a 0x12ac6d5829303f2) (w 0x5ec13845c388b2 0x7e42e1876f847a 0x26da2e1c2930956 0x10e449288bf02c2))) (q (q (w 0xaac3de85c3082a 0x45c08e811f022a 0xb140b4876f0d4e 0x12ac0fc84930592) (w 0xa4c06f81ed09ee 0x170e29e82ed08b2 0x1d6410e8c890cb9 0x22fc2b389571442)) (q (w 0x170c001899b138e 0x45408f82c9022e 0x12ac0fc84930556 0x37c6d5829308b2) (w 0x7b417684f70f7a 0x10e42d7411f8a7a 0x1bbc1aa8a790f22 0x7e637586f30dea)))))) (q (q (q (q (q (w 0x5a2249c5650b81 0x1e640d68567953a 0x2d7466982a5054e 0x16be22c84f703f2) (w 0xf2c4b284930549 0x13dc0fc85af12ae 0x2d742b345af88b2 0x13dc0fc85af0592)) (q (w 0x334c3dc41f988b2 0x10e427b8a328acf 0x8f442c88fc8b5f 0x47c2d781f88b87) (w 0x36ac0f6829305da 0x27b43e7411f81be 0x1bcc37c86a70da6 0x31d40fcc6090dd6))) (q (q (w 0x18240a780650a7a 0x1a40fc42ed82c2 0x58430486ef0d4e 0x584304879483f3) (w 0x4b40a3894a8b5f 0x182422c85af18ea 0x7e4160886710c6 0x36ac06f82ed0a7a)) (q (w 0x16be0f6811f0526 0x104c1f680cf0899 0x36ac4bf444d92ae 0xcbc22683cb08b2) (w 0x6e2226c1611352 0x113432ec2a71b1e 0xa4c0fc80030582 0x47c0f682ed0a7a)))) (q (q (q (w 0x7e62d7829301be 0x2d2176c6630e39 0x325205ac7310d92 0xbb405a88931bca) (w 0x8e4715812d0296 0x2d4c152819d007a 0xb046698567054e 0x2d635380391286)) (q (w 0x4b40a588931929 0x199415342ed88b2 0xbb4185865501f6 0x2d400186b31bca) (w 0x14f405ac2c108b2 0x47c0fc84f70d56 0x47e06f81ed0526 0x1b5a0fcc4590511))) (q (q (w 0x18bc30542899a7e 0x18242608bfd0f1a 0x23e44c583cb03f2 0x36ac06f811f0966) (w 0xbb60b0829303da 0x17843a3850f0e85 0x324c19b818b0bc6 0x389c2fd8b4102d2)) (q (w 0x210448f878d1816 0xaac16282c9022e 0x12cc3048dab08b2 0x20e44018dd6866f) (w 0xcdc30482ed089b 0x23e44c583cb03f2 0x36ac06f811f0966 0x26740b081ed0526))))) (q (q (q (q (w 0x262c1e581f9066e 0x37c08f84b311f2 0x260a176c29303da 0xcde32b814500e6) (w 0x18bc488876d0f01 0x2ff419b84c70f1a 0x17ec4828910866f 0x1f04605878d1c4e)) (q (w 0x13041558115022e 0xf643048459066e 0x37c4c583cb03f2 0xddc14981ed1b56) (w 0x23e4176847706fe 0x1824226811f0966 0x23e44c583cb03f2 0x36ac06f811f0966))) (q (q (w 0x182a176c1610526 0x2ff419bc78d19ba 0x58416086090982 0x11344018336889b) (w 0x7b414981f905da 0xf2c06f86091b56 0x47c25988f91316 0x285c2ee41f982c2)) (q (w 0xbb638e8db3145e 0xf2c2e085650ead 0xcde0b084c112ae 0x45c687834511d5) (w 0x2d0422c83370556 0x220c37343378862 0x18bc19b87490e82 0x1aac21882ed0a82)))) (q (q (q (w 0x37c08f81f90526 0xbb622c81ed1b56 0xcde51785010e19 0x150408a87f511bd) (w 0x12cc53d855710ce 0x113419b82ec889b 0x7e435584311682 0x7b406f811f0526)) (q (w 0xc2c3f2854085db 0x2d7417682c1029e 0xa4c0f680df0d56 0xbb608f84b303f2) (w 0x1a02226c49312b9 0x37c08f83370c5e 0x4543fa82a8866f 0x150411e8bed10ce))) (q (q (w 0x1aac19b84b30aae 0x47c14981ed01be 0x9bc087830a866f 0x2d41608cb70fca) (w 0x1aac5ae82ed066e 0x12cc06f81ed0526 0x14e405ac1f9023e 0x47e722860a81bf)) (q (w 0x312c08f85350169 0xa4c37d86f90c1a 0x47e0b080df0efe 0x197c5c88a590de1) (w 0x1da43da85350da6 0x18cc5a0814f00ca 0x183437580b503da 0x1a9c14986fb0df2))))))) (q (q (q (q (q (q (w 0x27b430541f982c2 0x14d43778e4500d2 0x37c353811f03f2 0x1bec62586f90c1a) (w 0x47e0b080b50526 0x1e820fcc52d0169 0x1b0405a81f90a6a 0x9fc46b426f81be)) (q (w 0x1d545e2816d05db 0x36bc38687410dce 0x1824353826f0b96 0x37c0fc85350f1a) (w 0xb044ce41f9816a 0x7e60f6811f03f2 0x2b7c53d8cd30f81 0x7e429a86331682))) (q (q (w 0x7e608f80b503da 0x9be1f383ed12b9 0xaa416284ff0b2d 0x204c3054337854a) (w 0x27440b088630f1a 0x37c05a81f90a6a 0x13fc08a8a9487db 0x7b41378803066e)) (q (w 0x8f405a85351352 0xf9c1f98bf8866f 0x7e419b83ec8927 0x303208fc11f01be) (w 0x2d4c15284ff0b6a 0x45c0878149054e 0x222c22941178862 0xf2c2b2816103ae)))) (q (q (q (w 0x96c5df85bd0816 0x343c60b83450676 0x2d042358459022e 0x14b436086a70862) (w 0x2d408f84af01be 0xa8a08bc9d103da 0x72c0e085031842 0x343c4b08c8306be)) (q (w 0x53c4628a5f0616 0x12bc06f81170582 0x13dc237846b016a 0x37e08f843103da) (w 0x219c08a892b0011 0x37c56f8a7b095e 0x2d40f684311682 0x1e0c4e540df823e))) (q (q (w 0xa4c62586f10da6 0x37c3de80b50a6a 0x5843b0411782c2 0x11341e585730d7e) (w 0x7e63de895d0b82 0xcde39d816d0dc1 0x7e420a84391389 0x7e60b087bd08b2)) (q (w 0xfb64ae85610b81 0x7d41f687790a05 0x11ae09f8a7888a7 0x11ac345843908a5) (w 0x1d0439b86e702da 0x172c6d7871d0e1a 0x47c22c852d03f2 0x1b04353837106fa))))) (q (q (q (q (w 0x9bc23b81170a72 0x2d406f89a90a6a 0x1bd43618484822f 0x1b4c37785a90a5a) (w 0xa4c3758c4b0de2 0x2d429c80df0a6a 0x114e462816883f3 0xa8c15281af021e)) (q (w 0xb042e0844d0b06 0x294c5688730889b 0x11ac4b586b288d7 0x11ae0b088630d5e) (w 0x12166f28d5d0e6d 0x105424289d108d5 0x14e40fc852d089a 0x47c0f68459022e))) (q (q (w 0x37c05a85351352 0x3541fa8502822f 0x7e672483ed15be 0x13fc54a811511bd) (w 0x26a40f681f90b86 0x124c23b837106fa 0x47c06f8535022e 0xbb205ac4af016a)) (q (w 0xa2206fc16d09b2 0x35bc37e8aa30fa2 0x36e43ce411782c2 0x201429785330d82) (w 0x7b62cf87ca823f 0x7e629e86c1101e 0x7e43a38ddb125d 0x116444b88d10796)))) (q (q (q (w 0x47c08b846908da 0x27fa0fcc161016a 0x1b7c2ea8355112e 0x11a4236845903f2) (w 0x7e60b08117016a 0xa263c6880f1aed 0xa221f6c2950ae1 0x18bc0fc8117023e)) (q (w 0x47e24a86b2822f 0x11642978819087e 0x388417641f9822e 0x21945038c8703d2) (w 0x1bf438d86d70e26 0xa263c688190e22 0x4e634f81390e09 0x14cc3538d770511))) (q (q (w 0xdf41bb878d1032 0x7e4259863708f2 0x253a144c117016a 0x324c6aa43f59032) (w 0x11363c6881907ea 0x2064649813907e9 0xa24357844d0f1a 0x18bc22c811703f2)) (q (w 0x136443282ec822f 0x1c6c36b87170e26 0x4e6407878d0dfa 0x1a9c35c877b0d79) (w 0x7e608b852d0a72 0xa26330825b1731 0x7e635481f90d59 0x4d634681350cb1)))))) (q (q (q (q (q (w 0x11a444b84a7182e 0xa22176c12d016a 0x129c60b86d502da 0x4b41768703112e) (w 0x11a4353813903f2 0x45c29c85350a5a 0x45c29c86c1016a 0x36d464d87168273)) (q (w 0x4c344824c83f3 0x16da126c4110666 0x93420a8707045e 0x98413480c5013a) (w 0x7a412d81ef03d6 0x1cc413f816d10fe 0x1e3422c874d0e76 0x29e439a409d9032))) (q (q (w 0xa4c22c809d0ef6 0x1b6a04ec1f915ae 0x14b40fc809d1a9e 0x9bc29c84790d4e) (w 0x2b5c08b853508b2 0x27609c843f0272 0x1bf422c852d1c51 0x27421f81ef8e02)) (q (w 0x2763178139022e 0x1aa435e881903d9 0x45e05a809d08e2 0x14d435a80df0d71) (w 0x45c29685390d4e 0x206435e86a90b3e 0x37e05a809d08e2 0x237405a847103dd)))) (q (q (q (w 0x37c3fc84711032 0x23c208bc0b5013a 0x297c382413982c2 0xb458c80090272) (w 0x32243b684370652 0x1fe45148117025a 0xb3423a80df0e02 0x2742388819095e)) (q (w 0x2204ec62f016a 0x281415281b111e6 0x37e16183d90aca 0x188451f87e51849) (w 0x2d4257809d022f 0x30045858aba8273 0x2b8c18341ed8586 0xb0c2598541147e))) (q (q (w 0x205c08f41ef816a 0x7e60968308823f 0x4e40f7852f023e 0x27416184590f8e) (w 0xa9208fc0b5095e 0x35c2b2813991e6 0x13520f7c2c303da 0x61458583450ac2)) (q (w 0xca41e4830b094e 0x10441ec81ef02aa 0xc9c29e852f11a2 0xb0c18888b70626) (w 0x291c2a48c2483df 0xb0c4e18a04845f 0x9342b2822e849b 0x1ed40aa83ed07b2))))) (q (q (q (q (w 0x7bc2598311116e 0x7b406f83ec845f 0x5541e4862281bf 0x28fc117854101be) (w 0x2b5c45b81ef0966 0x274257811f0622 0x158c52340df816a 0x47e27f84f9140a)) (q (w 0x1aa435a84b510f9 0x14e43538bbf0a5a 0x14d43e388970ed2 0x7be05a809d01be) (w 0x30940f482151689 0x140c0ce81af02d2 0x18dc23c837d06e2 0x1a9c08f8a3f03de))) (q (q (w 0x27425780df0a72 0x22bc26a40df816a 0x39a414a80d70692 0x2d4c15285630aca) (w 0xb0c0f68309021e 0x250c297832708e2 0x386c4a741ef9452 0x4b440a81610d5e)) (q (w 0xc240a582c30612 0x37c23881ef0586 0x116405a809d095e 0x15a42b9808883df) (w 0x4b4087814b1742 0x1e3435388170612 0x14d429c852d023e 0x37c238894303de)))) (q (q (q (w 0x2d4257809d0586 0x10c43f640898072 0x10e449686b2813b 0x116429985c1082a) (w 0x2d4044809d0afe 0x5a427189ba81bf 0x150426f89ba823f 0xb1c165811f084e)) (q (w 0x15fc25783d1171e 0x37c05a8089013a 0x2d404e808881bf 0x1c0431887e0813b) (w 0x4dc4da8e28823f 0x1054492825b023e 0x2afc4dd8b5b02c2 0x170421c815d0a5a))) (q (q (w 0x9bc23c837706fe 0x1b04353809d15ae 0x14d42bf84590a72 0x27605a808901be) (w 0x291c1be8a7f0fd9 0x2242bf84af013a 0xb34693409d816a 0x2d42578089013a)) (q (w 0x2a5453d8b368113 0x21043e388971566 0x24ba04ec557123e 0x1abc35b81610baa) (w 0x12cc44b88d10796 0x2d422c846d013a 0x37e25780890926 0x210455989c11529)))))))) (q (q (q (q (q (q (q (w 0x47e5f98557123e 0x4de55980471529 0x4dc2f4855114d9 0x8f405a882f0012) (w 0x220f7c089095e 0x247c5f68841026e 0x8f40f784b30a82 0x47e04484af023e)) (q (w 0x155c25b84cf16f9 0x1c19e83d90192 0x22406f811f000a 0x47e5fe886681bf) (w 0x12bc06f81ef859a 0x1ab206fc089016a 0x1a9c098822f86ae 0x2a5472482ab01a2))) (q (q (w 0x203c04e853909fe 0x12bc06f80b50a5a 0x3d4359409d8112 0x5844078e4901aa) (w 0x37c296809d0a6a 0x12bc0f78089095e 0x39da04ec0b50112 0x28140d9852d0a6a)) (q (w 0x27425780df047a 0x5a204ec089016a 0x21643f640df8ede 0x12bc2bf823d17f2) (w 0x22605a8089013a 0x2244ae826f186d 0x167c2d28750813b 0x1b8c2cc86e4816b)))) (q (q (q (w 0x318c13c40b5816a 0x9860b083fc83df 0x1152137c161092d 0x584248427982c2) (w 0xbb60b084008513 0x115a194c16107fd 0x5841c4433d82c2 0xe260b0838a86af)) (q (w 0x20da1c3c161070d 0x5844da438b82c2 0xfb60b089008793 0x34821fac1611379) (w 0x5844fc43fd82c2 0x10060b089ae87ff 0x2892226c1611931 0x584172445582c2))) (q (q (w 0x115e0b08b3485cb 0x1a2235c1611219 0x584032406982c2 0x11de0b0864680cb) (w 0xfba127c161049d 0x58407a43ef82c2 0x5860b0889081eb 0x154a23cc2d902d1)) (q (w 0x12464698c3b19fe 0x124e4c0851b062d 0x1aa2194c5f90651 0x17e413044958eca) (w 0x125e5f989b084c3 0x21642b744af8862 0x131e00f8b20896f 0x12da267c16d1acd))))) (q (q (q (q (w 0x18ac06c44b7846a 0xc40cd81891c92 0x2ff424a82ec8063 0x147c17081690062) (w 0x17e45718553060e 0x14cc2c183250966 0x23fc0a786b10a62 0x234c45d8a630c26)) (q (w 0x111421884150a5e 0x12bc2dd84410926 0x160c0b440318a5a 0xc461d41899362) (w 0x12be109876a8063 0x241c018843b0941 0x1aec018843b0b02 0x15fc23484968063))) (q (q (w 0x16f427087c6892f 0x125e2bf84970862 0x1aaa27bc14f103d 0x2e5435786b70f1e) (w 0x23e4044818909ee 0x30e4298852d17e6 0xc424b861308b2 0x23940b441898d76)) (q (w 0x2fcc3d989b10b06 0x10ec35d84970c26 0xc40c4849b0862 0x62618e82ec8063) (w 0x1bb2176cd5b0941 0x125e395869912aa 0x1aac1e7846107fd 0x13de4ba868d0d7e)))) (q (q (q (w 0x13da27fc35108a1 0x1ac427bc031029e 0x30ec298809c8a03 0x17142e084db07d2) (w 0x10c420784311506 0x241c4b144db8a02 0xf841ef83e707d2 0xc42aa89df0156)) (q (w 0x14bc19943e189b6 0x1ac44ab840b1506 0x10c435844db89ee 0x14c41f084f709b6) (w 0x258c4be8c3a87c3 0x2a0c26dc991013a 0x13de298852f0862 0x3640b482bd0635))) (q (q (w 0x248c1398271181e 0x2462280cb95195e 0x15342df852d0372 0x15546578169060e) (w 0x1c1f08b950062 0x143c3f980088a1f 0xf840a7813907c2 0x170420a80508273)) (q (w 0x125409c816904aa 0x2e5427b81550a02 0xc42aa8caf07c2 0xc42aa8caf16c2) (w 0x21e435a413987c2 0x13de2fe81d687c3 0x1ae209cc5330271 0x183c35f450f8c1e)))))) (q (q (q (q (q (w 0x143e28786be8a3f 0x48a2abc0150c99 0x108c321456780a6 0x14fc353441f883e) (w 0x15be17d87cc8847 0x17022cbc53b1089 0xb0c69c45af98be 0x16de1f483de8b6b)) (q (w 0x2ca2027c233009d 0x2e5c275423381aa 0x175662f8ca88b87 0x1776001800701b1) (w 0x9ba2f1c5f9118d 0x17fc30385f902c2 0x6360c6857c82c3 0x10442e2833f1311))) (q (q (w 0x3e22fdc4390afb 0x1802305c1230eb2 0x171403246239aae 0x18c61bc841c8c5f) (w 0x262319c0711b41 0x18de02e812301da 0x302235c2e908d5 0x49c1f8825301d6)) (q (w 0xa9c152803d0252 0xd2129c101000e 0x359430040358696 0x191e15d82fa8c87) (w 0x1072326c45d0791 0x8ec08946559972 0x195e1d183888227 0x2822127c24f0e15)))) (q (q (q (w 0x1274330c3970a6e 0x1a0645e85c08cc7 0x121a2e8c5d10c01 0x153c35e448786aa) (w 0x9861e782608d33 0x1a9a360c37106bd 0x14bc26d46df83b2 0x187438044db8a62)) (q (w 0x17ba372cb6b0e62 0x1bb63098c3114e2 0x187c3998aff0d35 0x1bb627186ec8e9b) (w 0x1d46396861f0e05 0x1a563a688a50d29 0x1d36397861f0e09 0x1b5636d861f0da9))) (q (q (w 0x1d56356861d0d71 0x187c38447578a62 0x186438247618e66 0x202c37f47478e8e) (w 0x266430f84248ecb 0x17dc53f829308ea 0x116440c87570c26 0x1c42149c74d0342)) (q (w 0x10963ab86fd0c3e 0xf343b0857f1655 0x109440c84150c26 0x146c53f876b9afe) (w 0x1de62df88188edf 0x1dac53f829314f9 0x1d445f988190c26 0x14cc353852d0a5e))))) (q (q (q (q (w 0x1d823b5c7bb0dca 0x1eec3b5857f127e 0x14bc3a888190c26 0x14cc353852d0e9a) (w 0x17dc3bb476b8dca 0x14b43a68425095a 0x1d84372852f0ea2 0x1dee40c86130afe)) (q (w 0x1536372854d0ef1 0x1b9440c86ed0aa5 0x1dec2a6876f0ddb 0x2fcc40c86130ed6) (w 0x1dae372852f0ea2 0xd546bf8d630d29 0x116423a87bb0526 0xd242f686ed062e))) (q (q (w 0x109440c85530b76 0x1d34297875117e6 0x1b9429986a70a5a 0x184c3b5850511de) (w 0x17e42fb885a8527 0x1a542d986d48d2b 0x1d443b084ad0f76 0x35d430f86668b67)) (q (w 0x17dc42e469580d6 0x1dd436a46ed8bf2 0x14cc35386ed126a 0x12b42b981e90bfa) (w 0xa4c2a6857f0ec2 0x14bc3a888190c26 0x1bb6372852d0e9a 0x1b453f848b1afd)))) (q (q (q (w 0x144c0d1836506d6 0x15642ad809f044e 0x150c2ed85f90bee 0x1d443b084ad084a) (w 0x62c36a86a7033e 0x1bb40ce8bdb02d2 0x1d342b9857f0b66 0x1b9429785330a5a)) (q (w 0x1dac149854d0b16 0x1a52036c6131032 0x24d204fc4250eae 0x12b4036818b90ba) (w 0x15342b9857f0ec2 0x14cc3a8874d0526 0x17e42fb852f0a5a 0x1b637288190c26))) (q (q (w 0x1d341cc8c2d0849 0x67e03686e50a5a 0x23bc372854700d9 0x1b94309806d0772) (w 0x1b94617819f013e 0x1b445d874680db 0x1d5c45d8aa2813f 0x22ec39f419f80da)) (q (w 0x89e03687030c32 0xa4e30c89a506ad 0xd541498d7506ad 0x10ec0cf852d013e) (w 0xf041da83990eae 0xa4e03685330d4e 0xa4e14988d300d9 0x67c1aa85f70c59))))))) (q (q (q (q (q (q (w 0x14b44d18505013e 0x27e0368613062a 0x67c1e6852f044d 0x1aec20a84290eca) (w 0xc54036843b013e 0x67e5998604813f 0x22dc11383cd0ec9 0x1d5c551806d082a)) (q (w 0xd962368a1c844f 0x184c1b2852f044d 0x22ec113c06d0d76 0x9dc36b436580da) (w 0x5a433e818f018e 0x9dc36e436b818a 0x5a4341818f018e 0xfbc062836b079a))) (q (q (w 0xbda1b5c7570bf2 0x62c36c42f78bfa 0x1bfc39184ad05ee 0x17dc1b5867f0e42) (w 0x71c0f485330bf2 0x16ec09682ab0922 0x2c0c44685f30ae6 0x14bc236851b14fa)) (q (w 0xa4c20a861306ca 0x111421886bb013e 0x27e296806d044e 0x1b42aa80311009) (w 0x12ca036c755013e 0x187438b409f898a 0x5a20c5c7570dfa 0x30dc1ed4227839a)))) (q (q (q (w 0x154c29984ae8527 0x1a643e3851d09c2 0x1d543ab8613093a 0x30ba17bc8050b5a) (w 0x1b417b84a11886 0x200425142f78eaa 0x184c2ed82f7094e 0x1edc3aa854300da)) (q (w 0x20140368a8285ef 0xe641ab43658eaa 0x1edc17b806d0942 0x184c1b287c706aa) (w 0xbde3aa8c2b0f6e 0x1b421288071545 0x1d5c17b86130316 0x18020c5c60100db))) (q (q (w 0x169c30042f785d2 0x1f1c0168a6e86cb 0xed607f8cee86d7 0x23ea1e6c60f0e39) (w 0xb2c55443db8b4e 0x109666b85f287df 0x2d42214c0390315 0x1e243004491829e)) (q (w 0x1cc0118096895f 0x21ec5a0843c8a27 0x150e00a80f0887b 0x23522a6c5330105) (w 0x1566047819b00ba 0x1aca2d6c58304b9 0x16ce34686af1692 0x18021d2c3a51929))))) (q (q (q (q (w 0x186c1d245db8c1e 0x184e54087ec8c0b 0x2982316c0b1048d 0x340c3e3867f8886) (w 0x16241b58d008d07 0x54e0a98afb0b82 0x12842f885890211 0x59c2c58c0086d7)) (q (w 0xb1c48c85ee8d2b 0x10f60a4843c8d33 0x1b566548b111b15 0xc22010c0230041) (w 0xa8a36cc7b316c2 0xf7236ec2a5137e 0x1b9615285710c06 0x14b45f98ddf0db9))) (q (q (w 0x1aea376c23902ce 0x121e35786b7090e 0x1c860008c0b0da5 0x12743e3849b069d) (w 0x11c468786088e7f 0x23940364747894a 0x14645918aca8e9b 0x258c218809c8ea3)) (q (w 0x2c9c25988fc8eab 0x6c40d98a6d0302 0x62420a89688367 0x10a23abc31d095a) (w 0x17ac29447278e4e 0x19c6764761839a 0x1dae2d289b88ecb 0x1dbe1848d390619)))) (q (q (q (w 0x13aa3bcc5a10d75 0xdbc522477b8692 0x1e060a28c228eff 0x12923c1c90b0785) (w 0x35ea3c7c4710292 0xd2c4584791815a 0x4821a5c0ef01e6 0x54404c479581fe)) (q (w 0x92c62d80928f3b 0x10c467280d88497 0x322452786ae8f43 0x105400a87a11822) (w 0x1e84608815a8f6f 0x1edc62a82c101ce 0x5427186b91622 0x1ede187819304ee))) (q (q (w 0x3174250884f0bc1 0x1ae4037853f0c1e 0x258a3dcc2c10556 0x55c06c807f0722) (w 0xe46179801502aa 0x1d4c1c887b90d7d 0x2ddc2958045083a 0x99c5528299062a)) (q (w 0x65c2738c25060e 0x58c6578a9d118a 0x171400a823b047a 0x1aca1c8c5c10ae6) (w 0x1eee35387b980d2 0x26ac06c8959090a 0x10452a8a3d150a 0x704416807d00fe)))))) (q (q (q (q (q (w 0x2aec49e82bf172a 0x8f42e0839102d2 0xe4600a82310476 0x20b403e804111c5) (w 0x5a455d893d0382 0x29523dec0150462 0x20b43af807d0082 0x1e84179407d984a)) (q (w 0x1f470f8b11060e 0x541c887bd0462 0x1eda03ec23d0476 0x80c65b8c250a7e) (w 0x8f41c887bd00fa 0x180203ec2310476 0x1de43004391908a 0xe403686b50ebf))) (q (q (w 0x1f411e85390ea6 0xd246d147b78a7a 0x8f418784eb0626 0x309c30047bd8462) (w 0x1f3e30d86b28f83 0x1d5c35b47d18d72 0x211435d86b10d6a 0x1c645d1870e8eaf)) (q (w 0x1c4c623870e8fc3 0x211461387190e2a 0x1fe6416830c8fe7 0x1fe43b6c76d0d65) (w 0x1cb23fcc12d111e 0x36143004801907e 0x20163ab86ae9007 0xe40368c270721)))) (q (q (q (w 0x19d424186b09017 0x202c297853b1662 0x35406687f900da 0x120e359823d18f6) (w 0x6963f281a503cd 0x1a442285d10e65 0x5a4187848509be 0x8c411e8abb184a)) (q (w 0x1a430d86b8901f 0x140435386b31033 0x69406680d5047a 0x9b463d83350906) (w 0x65c39f44838462 0x197427e8dc90be6 0x1054620465d94aa 0x11845258c908e7f))) (q (q (w 0x207e35c86bf0d1a 0xbb42b98c5d0a6e 0x309c39f85c1154a 0x137c27381570582) (w 0xc1c1868169061e 0x14040628abb184a 0x120c11880cd01aa 0x5a2280c23d18f6)) (q (w 0x41432e8e1f1b1e 0x14042da8309029e 0x8c411d823d034a 0x74007833504da) (w 0x34c2280c48318f6 0x16d65a089e5029a 0xe403680d51005 0x8f43a98c7b0a02))))) (q (q (q (q (w 0x1cfe5d687c28cbb 0x5a43e383ef1429 0x1d4e68e84df09ba 0x202a1f7c46d07dd) (w 0x8c411e865d0ea6 0x120c00e80d504da 0x107232ecc7b0a02 0x5a42f286c1035e)) (q (w 0xc5c56684e70942 0x22ec2e085c51586 0x1ab443881588ea7 0x4c41b7881d06ea) (w 0xaac14c82cd083a 0xc5423685170be6 0x1d4e01c806d0ea6 0x188a318c36f0c61))) (q (q (w 0x1d4c422803900da 0x140432e85350a6e 0xcd406680d5001e 0x8c4241823d18f6) (w 0x14c43ab87f2801f 0x8c411e82250daa 0x14b463d80d5018a 0x8640ac4623801e)) (q (w 0x16ec0b482cd0aa6 0x29f41f78b030be6 0x22ec32487c70a36 0x3c31188070882) (w 0x31ec06684830a02 0x2e540c5400f8462 0x138c35a81690ef2 0x8c418786d51066)))) (q (q (q (w 0x3382241c23d0072 0x15cc20e8c270ef2 0x14bc2f780490d6a 0x147416581ad161e) (w 0x1aec241854f02c6 0x120e007823d044a 0x140653f8a8101b1 0x7c66ac81f1132d)) (q (w 0x1aca311c2e90d59 0x197603686498f2e 0x105432e8e610c01 0x71c0b481970b8a) (w 0x120c11e8c270d72 0x69401c806d0a7a 0x3c0d881e70462 0x1de435a465d84da))) (q (q (w 0x105432486ae8dab 0x192603681970b8a 0x1acc20a86d50e0d 0x11645dd8ad712ba) (w 0x5a43de81cb0be6 0x19746398a5d0c92 0x14f40f3806d0072 0xc1368231034a)) (q (w 0x309c00781b10d72 0x115a324c483047a 0x1abc359868d073e 0x1edc0368785059a) (w 0xc324804100fa 0x1fe424186b9001e 0x8ec007800301b2 0x16dc29e8c6488af))))))))) (q (q (q (q (q (q (q (q (w 0x115c21885c10b8a 0x3c00180d9047a 0x201222bc6a70476 0x344062823d0a7a) (w 0x115e353853908ae 0x54c2e080a30eb5 0xfbc08085010262 0x8c411d8169161e)) (q (w 0x4b4184800f0006 0x17140cc8a6e8147 0x4c467284450b12 0xe0464f4153825a) (w 0x4042f98127054e 0x28c0a98a5f08e2 0xc24241800f0462 0x92425440a3825a))) (q (q (w 0x49c02c80530a02 0x54e00181011682 0x4c467284450185 0x4b4273819902a6) (w 0x1ac43f187c08187 0x13740a9813101a2 0x28c18780c30f7a 0x3c118823b047a)) (q (w 0xc2403684830072 0x38c21040a3825a 0x1aec3f18121184e 0x34408086b100a6) (w 0x28c3fc843f1912 0x8f4112812d0612 0x2a742a040a3801e 0x54e23a82528187)))) (q (q (q (w 0x40458780c30a02 0x1072129c00314be 0x16ec68e8541036a 0xc541b8837d171e) (w 0x145c68e85408703 0xe042f885f30b76 0xe0600185010efa 0x5a2210cce10d75)) (q (w 0x74c11885210186 0x1082061c48308ae 0xc5c26e8c270daa 0x16242b982250186) (w 0x94c1c085c50b82 0x3c241845703a6 0x30e11e823b04da 0x2a3428b8dc102d1))) (q (q (w 0x16242e285f30186 0x8c412983810b82 0x3c241845703a6 0x30e11e823b04da) (w 0x1c3a129c1b50ca9 0x28c5b843818fc6 0x30e24180c308b2 0x108624286810d65)) (q (w 0x10822ddc1ad03a1 0x120c05184591ab2 0xfc406044218186 0x4a409385c101d6) (w 0x306118823b03e2 0x115c0e984df0a81 0x30c118830f0906 0x213c5b840eb847a))))) (q (q (q (q (w 0x40402b80c08253 0x108407581690252 0x28c241800f0462 0x293c35c40c18186) (w 0xc5455286af082a 0x1ef40b184e70a56 0xa9c024841d0a6a 0x30c18780c1036a)) (q (w 0x120c0078231047a 0x2c443d040a38146 0x36412489628183 0x206c183882d0187) (w 0x265c18a8d590906 0xc05180c10b82 0x8f411d8231001e 0x14141298a4a81d7))) (q (q (w 0x20cc35f82bb10da 0x120c35c86ad0d1a 0x3c00180a30182 0x3ac11e823b0462) (w 0x3042e089971216 0xc118823b047a 0x3ae0518483001e 0x34440d806d1005)) (q (w 0x31bc4b941298072 0x16dc09480d90862 0x17c42f98589184e 0x3c001823b047a) (w 0x1502094c0eb0146 0x17142f284dd04a6 0x11c43e384410b82 0x8f405180eb0252)))) (q (q (q (w 0x115c0e98483001e 0x2c3c6a3847a8147 0xdf420e854109be 0x16fc28087a106e2) (w 0x3ae0018b9b0b82 0x4a657585b70b81 0x120c2b98c27103d 0xb8a0f8c5c1047a)) (q (w 0x31940b18197101e 0xe40f885350f7a 0x120c22b80a30252 0x171411e823b0462) (w 0xc5c1ad841c83e3 0x92654e84e70a82 0x7c458785890bce 0x74c241800f047a))) (q (q (w 0x28c14d829908ae 0x2dc20f8c5c50b82 0xbcc241884f087e 0x193434644218146) (w 0xb0c21f86b30d5a 0x28c0f884150842 0x1acc4408b7083e3 0x150431883c28843)) (q (w 0x4b464480530132 0x137c0cc81970842 0xb34666830f09ce 0xa6c11881f10582) (w 0x115c0e980a30532 0x7c611e800f0906 0xa6c075812d0945 0x115c0e980a30532)))))) (q (q (q (q (q (w 0xc0f880c10906 0x8f411d8231001e 0x11ec036822e88f7 0x28c24184570556) (w 0x1dbc0ab80c2845f 0x265c18a822f1036 0xc11880c10b82 0x28c14c829b01d6)) (q (w 0x3c241845703a6 0x3060f8823d0476 0x1702061c43b1585 0x9242e240eb8f42) (w 0x30c07585e70c96 0xa6c0f880c1161e 0x115c0e980a30532 0x3c001823b047a))) (q (q (w 0x220435940a38906 0x322408085668183 0x1cc20f8c12d087e 0x3222117c8931962) (w 0x362124c12d011e 0x206c1768a3d1192 0xc17980eb0c96 0x8f411d800f0146)) (q (w 0x14ec3de429b8462 0xc3c14d8307032e 0x8c40518483047a 0x2b5c62885c48537) (w 0x29940ad85f301ce 0xc246128dc91a8e 0x54c0ad42ed8586 0x65c2e28c490a02)))) (q (q (q (w 0x309400182ed02c6 0x1f1a0a9c2c30612 0x206c1b580d90102 0x309441681530c96) (w 0x1f40d2829b0586 0x9b4118823b047a 0x28c241800f0006 0xcfc3308b0e801f)) (q (w 0x196203ecacd09ce 0xc020a9c6b9074a 0x14ec35a87791aca 0x1b4051823d0a6e) (w 0x21c691400f801e 0x8f40b4833904ee 0x1742043c00f0462 0x28e399871f0fc6))) (q (q (w 0x6960c78abf18e1 0x2a6211dc8010ab5 0x185c377429b879e 0x1afa176c6cf146e) (w 0x53469b43398c22 0x8f402381e4874b 0xaac3498ab3152a 0x1a840fa82fb139a)) (q (w 0x14bc35c40478a5e 0x1ad415d856f03cb 0x115e03686ad0b4e 0x1ae214bc2970ae1) (w 0xb2408f447b9936 0x11c353411f8fc6 0x115c036811f0a7a 0xed2023c7e30d5a))))) (q (q (q (q (w 0xb245568ab30966 0x1f8c11e83fb0af6 0x16ac3548457008e 0x47e2d586a8808f) (w 0x9643508ca90d45 0xbf40b481f5058a 0x33521dac2ab02f6 0x1ad2241c7e317fa)) (q (w 0x9cc0d986a7076a 0x120c55988df14da 0x1b4023811f047a 0x16742d387e30072) (w 0x1712023c6ad08ae 0x11c355411f888a 0x55c104830c808f 0xed62d386b48367))) (q (q (w 0x115e18482c30edd 0x248a241c8bb0b89 0x9dc139893d02ea 0x27bc19a86628a03) (w 0x238c54289371cae 0x2aec0b184570a76 0x156e5c5830c8a57 0x2e0a2bdc5a70e3d)) (q (w 0x1a9c37787310d92 0x39bc41383908b13 0x16240a7843105c2 0x58c0c9862f0ab6) (w 0x39c449b8967061a 0x19429b853b11c2 0x6c0b586a700d2 0x2cb4186455b84da)))) (q (q (q (w 0x71c71d45899262 0x24c4184830d1c4a 0x26345c3459d84e2 0x167230bc6ef0556) (w 0x18c603480851136 0x1afa324c57f1615 0x19243dc86458c8a 0xc1c6f48c710a6e)) (q (w 0x1a9c2ad863100ca 0x12cc62286448c9b 0x185c29b80650a76 0x894034864d1c4a) (w 0x1916353855b04e2 0x9c411280690c2d 0x116458484a48c2f 0x26343a445e18bc2))) (q (q (w 0x23430b85e10df6 0x14dc2df89bb0ae6 0x23141558e25032e 0x1914184830d141e) (w 0x156c13882250c62 0xa422adc6a700ca 0x7522f0cb911cf6 0x17844514617973a)) (q (w 0x63c59645e182ae 0x5ac15585e1061a 0x228a2f0c08d044a 0x1782318c30703d2) (w 0x5ac353863104a2 0x17862ad827304ee 0x24e2318c4b50c2d 0x18c43534645829e))))))) (q (q (q (q (q (q (w 0x156e2ad827702d6 0x34f2318cb1b02d1 0x63c507464d82ae 0x156c3554655861a) (w 0x156e29b85e10c9a 0xc3449882511659 0x156c35945e18612 0x1ec35786a700d2)) (q (w 0x1624184455b8072 0x1c44326871c8b13 0x197638b861b0c1e 0x55c186853b1269) (w 0x28405f46638366 0xb4457d825d07e2 0x206444d40bf8b16 0x5a40ba825d8d4e))) (q (q (w 0x2fc63e830705aa 0x121456c8d3d02a2 0x9c4139865d0cc6 0x182205fc0850ab6) (w 0xc1a1f8c8170c9a 0x226a32ec2d5041e 0x2fc2f086b90c36 0x2fe2ad808507e2)) (q (w 0x9dc0b589fb0d4d 0xe413b817512de 0x13d433545e1817e 0xd4430b81f70a8a) (w 0x1aac03088bb0706 0x58c218849f0bba 0x367c397406181ce 0x14dc03086c90dde)))) (q (q (q (w 0xb5c2f485e70d5e 0xc1c60d85c50556 0x5ec0c986a70caa 0xe40b58175031e) (w 0x156c30d80bf0bee 0x137c49340618bc2 0x18463886af1376 0x18635c81650bc2)) (q (w 0x32dc353896f1bfd 0x5940b1814f05c2 0x1516030855b090a 0x1d1a1e6c3cd0e2d) (w 0x1efc21d83cd0212 0x1842428545118a 0x156c5d981650ab6 0x15165d9855a80c3))) (q (q (w 0x178629d8e311955 0x14d465546179bea 0x29940d08bf70e2a 0xb545df830703ae) (w 0x185c37581691bde 0x2fc01c86a71bea 0x376205fc54500c2 0x19560b486178b16)) (q (w 0x2fc29c866398d2 0x9c2030c54500c2 0x8d45558dc71832 0x183c03086be817f) (w 0xc22030c55b0d72 0x204c0324235904a 0x156e58982788a8b 0x186357853100c1))))) (q (q (q (q (w 0x1a06032860d0e35 0xc241868ca114e9 0x52c6d646cf8f66 0x24d236ac2cf16a2) (w 0x328c118845f0a6a 0x19465b86628e0f 0x14e429f87110c36 0x198e03082c30d72)) (q (w 0x8942b985cf0475 0x1cbc58587790e66 0x14dc44f89350e5a 0x1a418387110a76) (w 0x198c35380610586 0x27bc10386608477 0x61c0e58d8f066a 0x9dc73c818f1cae))) (q (q (w 0x81e29d8935001e 0x18416183070e22 0x186c10387168b9f 0x8ec40b83070b9e) (w 0x81e03082c30cc6 0x39c444f8e1f0f79 0x10142bd423b860e 0x261c31788fd0bb6)) (q (w 0x21c13982710326 0x12cc11d82bf02d2 0x151429d845f0e5a 0x14dc39785c90e62) (w 0x121435380690e6e 0xe435380690e22 0x15ee0308207090a 0x9c40ba8ab902d1)))) (q (q (q (w 0x15142bd893d010e 0x2a92103c061040e 0x192c09480d918de 0x162c2c681dd0542) (w 0x5a415e8307017e 0x5d4659817f0302 0x24f4280800f04e2 0x14fc5c641299036)) (q (w 0x81c030812900ca 0xa865d9806483bb 0x9da266c4cd1309 0x3302280c271001e) (w 0x1aba2a2cd230996 0x30940e581c10a56 0x77400785451cf2 0x1841508501040e))) (q (q (w 0x1b7416189868a57 0x1abc29b853b08be 0x14040ee852b0fde 0x271a295c0610542) (w 0x1abc2ee80a70a6e 0x9cc3ee84310c96 0x14ac11e8bfd0fde 0x774150881b0a02)) (q (w 0x392a0eec061040e 0x25d4043827317e6 0x7745ca85010fba 0x1ff422f420780c2) (w 0x32bc0b482bd0a5a 0x7740308b95040e 0x14ae29681dc840f 0x77410385310d01)))))) (q (q (q (q (q (w 0x1b72103c1dd0dee 0x81c161895b1246 0x7740308b950a56 0x259a030c1dd0a66) (w 0x30ea0eec23d02c6 0x179c29488690c96 0x9cc49a81930aa6 0x1b740b48bfd14da)) (q (w 0x18ac376852d03ba 0x234c2b585330a5e 0x81e11e8bf313a6 0x14742f980890dc9) (w 0x14a611e89d30596 0x776297853303b9 0x1c3c61c840504e5 0x10a438985a71076))) (q (q (w 0x14cc37681dd02d2 0x8f42978bf311fa 0x1c6a295c53100c2 0x172438e8bb51212) (w 0x1c5401c813f0a56 0x18437e82070e22 0x77429686dd0556 0x8f42988bf30a66)) (q (w 0x19f42888cee827f 0x14c45f9862b027e 0x34c209413f847a 0x23620eec32b07b2) (w 0x38e200fc01f003a 0x70c18d4207802e 0x11ec35641c38226 0x14ae18d80088657)))) (q (q (q (w 0x2ac0e18c3f11f9 0x44e72480070226 0x14fc0e1c53b12cd 0x151611e81630d5e) (w 0x20945f28551030d 0x12ca2a8c16504b2 0x44c677857b92de 0x424359458d847a)) (q (w 0x2ce42818541072e 0x2ed420485e701ea 0x1e2c2bd88fd0ad6 0x404024804105c6) (w 0x4fc2a2806100da 0x163414e823d0aa2 0xa7608980091c92 0x96c44782fd0d59))) (q (q (w 0x10241cb83ad0212 0x33ba06cc06d01b2 0x23f44e980d901a2 0x6c425986a70a82) (w 0x24021804b1256 0x18401c829d11be 0x4fc72482ab0226 0x8f42a880df047a)) (q (w 0x14aa06ccbfd0a8a 0x392406c813717fa 0x58c0e186ae81b3 0x1c244f88bb081bf) (w 0x2f6a09fc7050e06 0x327c29381c382ce 0x24c011815c853b 0x4dc295415d812a))))) (q (q (q (q (w 0x1ba42eb87048a07 0x151610a83048a57 0x15a209ac1350d59 0x4e403645518afe) (w 0xfc61f8806c8273 0x217a2a2c1510a89 0x187417d456b862a 0x163617787748af7)) (q (w 0x16722e4c61d0c8d 0x186c137459d88ae 0x17462d185d08b9f 0x133a127c06d049d) (w 0x169c0c444cf8b52 0xbee30f82fa8313 0x16e214ec29d0a45 0xe43e545238c2a))) (q (q (w 0x15be30e856e8b73 0x1e0a2ebc1450c6d 0x187c30045dd8626 0x187e6d586408c3b) (w 0x1b1a129ca5f04a5 0xba46c0462f8bf2 0x186630c860085d3 0xbc6178806d05f9)) (q (w 0x9dc26a877d0b89 0xbf626f817b0a76 0x28c2177c2ef10f1 0xc542ee46378c1a) (w 0x12de2c184b68bbb 0x12ca2fdc0d10bf5 0x5b4437464789be 0x17c41be8bf68cc7)))) (q (q (q (w 0x137c26e8427062e 0x221435444278afe 0x1a060bb80088cfb 0x5a2363c14f0945) (w 0x12cc29446e592b6 0x1841c2836d19a2 0x2e2c58d45298586 0x205403246ed9bea)) (q (w 0x1bf627285528def 0x19b2382ca510d71 0x9ca384c66f0c2a 0x1bdc45b8a7d0c7a) (w 0x2c4139471193be 0x277c1f2871107ba 0x17b21f2c0650af2 0x30ec25083e90a8e))) (q (q (w 0x1bdc032857907ca 0x121e24386b087cb 0x684277883d179d 0x14cc35381a1052e) (w 0x1ad403285f701fa 0x14bc27784b300c2 0x5a461986dc852f 0xb0c294895b1246)) (q (w 0x15e427782970d56 0xf94615852f00ca 0xa5e37b814f0d1a 0xf9628a845f0831) (w 0xf942f782551269 0x7a403285790a5e 0x1a9c0358ae30606 0x123444d80610416)))))))) (q (q (q (q (q (q (w 0x156c35543e58dee 0x154c27281690a52 0x1f1c2fb8459029e 0x1adc1aa852f1946) (w 0xf94030849d0a5a 0x1bdc14b80650af2 0x17ac28e86e48833 0x15e41f28ca30832)) (q (w 0xa5e150829700ca 0xa86338860d0cdd 0xfc21f2c2d11609 0xa821f8c29714ee) (w 0x184617806b0c62 0x106614b87b307e2 0x2084150806b185d 0xfc414b80610832))) (q (q (w 0x2c6c3eb86a68543 0xa84384860900d6 0xa8614b806107e2 0x1ae435a83250f3d) (w 0x192192c6b10d7a 0x84418642a18542 0x1be430686fa87e3 0x117e14b83f08833)) (q (w 0x5a418689450469 0x1ecc15080650bfa 0xa5e14b845f185e 0xcf422880fb1989) (w 0x1a8c30a86a08543 0x1bd430a86f888bf 0x19414b8bb2893b 0x32ac0b5850080cb)))) (q (q (q (w 0x1a9c0f48abf03b2 0x19416a8c69060e 0x147c0b181670bfa 0x282c03042978972) (w 0x63c1b3821e89cb 0x30941618e79181e 0x1921b3c0650a02 0x122a0d2c165034a)) (q (w 0x87a272c06109ca 0x1404612818f03c2 0x6940b4452980ca 0x139422b830d1636) (w 0xa5c28f84b900ca 0x13960ba86a6852f 0x151e26f89bb1b05 0x1941b381690d6a))) (q (q (w 0x151e2a380648aa7 0x151a2adc3fb0aa5 0x156c40d872d0a52 0x156e0b4861b00ca) (w 0x8543968c250a8d 0x186c0b4855b02ae 0x14d457785f48ab7 0x55c0a88d610892)) (q (w 0x14f46fa444980ca 0xb4458b84dd0892 0x5942c58a8b15f6 0x11261fd80650ab6) (w 0x5a40d2c5470349 0x17ae186855b9636 0x19428f844908ae 0x2db42804297852e))))) (q (q (q (q (w 0x2fdc69785fd00ca 0xc1c3538a6503d2 0x17f432e82d518d2 0x19414b816302ce) (w 0x24da14bc60f0d7e 0x171426e844991e6 0x70445d831714aa 0x31a461283ef0186)) (q (w 0x194280872b06ce 0x133619f84cc86cf 0x9b40d68a050d7d 0x13342088b7302d2) (w 0x17042e28ba50326 0x56c1b384310252 0x194280860f010a 0x132c007857c8a3f))) (q (q (w 0x10c429485c50fde 0x14040ab83670ce2 0x1c1c0b4436780ca 0x309432e82150412) (w 0x147c1b384850cce 0x170a1b3c60f0c36 0x1ea421c818f0f46 0x121438f8c2501a2)) (q (w 0xd9c03285011036 0x133451a43678c36 0x171457d87ed18e2 0x1ac403280c30862) (w 0x1f3c086829706ce 0x6ec0f3854086cf 0x329c00183350eba 0x31c4054857f01d6)))) (q (q (q (w 0x1841c2827104ee 0xb5465181690a8e 0x1afa0ddc065060e 0x17021b3c60f06ce) (w 0x1cac3df843104b2 0x19418484570e6e 0x115c186874d0ab6 0x434032829706ce)) (q (w 0x1a9a14bc60f0c36 0x184634865d177a 0x6ec5df84e486cf 0x694030838502ae) (w 0x14a662282768a3f 0x1a9c2adc53d162d 0x55c28f8bbf02d2 0x1acc0328061070a))) (q (q (w 0x1afa28fc6bf06ce 0x186c28f874d0bd6 0x171c383451f8c1e 0xd9c0c7892302d2) (w 0x140435f8c250586 0x19430782970a3e 0x19cc0ba8528852f 0x14e429e81690966)) (q (w 0x35821b3c06518d2 0x311427c89810112 0x9dc638857f0a82 0x151c0328061070a) (w 0xa5e14b86b88a3f 0x14a6352860f0d41 0x17ac0b484850922 0x115c186874d031e)))))) (q (q (q (q (w 0x1a322bec29700ca 0x1acc2be8297029e 0x2fda2bec6b90c36 0x1974638830714ca) (w 0x59c0b182d518d2 0x147a2e1c0650a02 0x31c40b487ed01ce 0x14042e185eb04ee)) (q (w 0x1b1435040e780ca 0x2bec36a84150d36 0x4b414b806101ce 0x140424285c30bd6) (w 0x156a28fc0650afa 0xd9c2adc06502ca 0x1404242851f0b8f 0x1a3228fc0650afa))) (q (q (w 0x17ae28f82970c8a 0x19c43958e8b0e81 0xbf42fac6b90c1e 0x16fc35384310ac6) (w 0x1840cb8c55118a 0x53c2ce830d04e2 0x17ac294849118e2 0x15f4280851f052e)) (q (w 0x1d340b4457d80ca 0x14a40a784910afa 0xa5e14b851f0bd6 0x132425b84311006) (w 0x170458a82351836 0xc340e3816904b2 0x12dc6fd80650612 0x9642e08c1b0992)))) (q (w 0x71c0b48235162a 0x19422b830d0612 0x19422b882a8923 0x8d412c8cb30922) (w 0xc2418681c702d2 0x49180ca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,516155),(5,727939572995843260595935985704),(6,557135888315051691075982991500),(7,1121499123834839191),(15,1094484123408851079),(16,59847953079089831810809991),(18,9187577560622870315190),(20,65289410570967669760229511),(24,1121528813466951794),(26,977373488317800582),(28,63),(35,7084112739684669931552),(39,118209782390931),(40,117655462412310),(48,12953509966),(50,16644579511),(52,869295341987176495),(54,1572993),(60,113811198722191),(61,1433678),(62,42041886263636132842896750369305641099),(63,113261375783055),(64,1121529362552316105),(67,9298280512273448853676),(68,133605495595214),(69,71334740848004539675189385),(70,138554170097787),(78,8486497688185728516296),(79,15705383139),(81,8929233055648288866366),(82,85772108693537),(90,136355683680375),(92,64383048328715367900954771),(95,9187573055373639606453),(96,16913268829),(97,139104932864213),(108,133603213631566),(111,824256600022032462),(115,626470203692589937216795820198),(117,9187577550721627865222),(122,74962256289190918019350625),(129,102265051635847),(131,12483526811),(132,123709286916303),(137,133603213631635),(139,1139544309341053103),(143,136904768757913),(148,75264487721582078291533999),(151,1089994267609227360),(152,105563586494497),(154,105563586428961),(155,1094478076094898315),(156,1121528813467213953),(159,599233709660938538771716505650),(169,8855085744102180618272),(174,4543774792309250191215954465226887),(175,66497856869826268782346380),(176,299617459219596615550576746528),(184,9150688575523980214422),(185,1035942827086372998),(196,463919145969901590),(197,105561304514622),(198,2068959301366527182478705550524458),(200,4169446089253156413457),(207,1116998272919207993),(209,32340684347767820887670790),(210,76473413397077670831202473),(217,123708011569297),(221,626470203729483427013683708070),(225,9335142475223409205418),(231,76171182140358783877128334),(238,8966158069548157690003),(242,1892464),(246,9335151511563211907259),(247,7932924208295196278922),(248,67707963330605608711839777),(252,12953550881),(256,1080990368768385136),(259,1094477526070321287),(270,4868293345967603203088656224075916),(272,1080969475564880016),(273,8855450582408893153424),(275,130304812941480),(276,8855085707814941048846),(279,1080987069696835665),(281,972895730905047175),(282,869295345544511648),(285,5111783786803820614661358690427054),(292,67706930240855147390500897),(293,38718430767252305214373520923239219334),(294,9334921798841399476370),(295,74961887183172657987985472),(297,8929287110392716681355),(299,8265136729060617158800),(301,1080969473349263407),(302,8855306450725659484176),(304,581027579755683910),(305,309520977762821076142776508458),(307,623997044361407791259945992392),(311,576514084523606048),(316,67076383916058),(323,118209782145048),(324,576514084792107088),(328,549472143847866410),(329,73148498561853053369696456),(330,7969961829223347151000),(331,131954348843137),(333,517972787932618802),(334,73148867591322213893497014),(336,56825417187133273766772810),(346,1139516820207960209),(348,8855000164164052721693),(370,7121168376112922632289),(372,6752183906659150979086),(373,70729835225347756234227850),(374,74962034901242087692312619),(375,463901001343385614),(376,292768064666468384),(377,123158255870139),(379,576527830432096303),(381,4169401045560368422944),(382,1121523315976364201),(384,8590934134),(391,1135044011537268916),(397,103366643605651),(399,139104932831445),(402,9150666050928706699302),(404,581012736281559062),(405,1080969467443666976),(406,8486322008206566809616),(410,12282093703),(411,8855473083357954695207),(412,16912490593),(414,67075712827418),(421,8154379702874804502676),(422,1049431081818857606),(425,1121520016703504534),(427,43985767317518),(434,576527829425643582),(435,9334921798291979403439),(436,1121520017106198741),(437,76473745582604879591497916),(438,9335169527061702738093),(448,1089988771393232974),(451,43985767317574),(452,43985767284750),(453,563014832325402686),(454,1089989321216409735),(456,8929260077246053302334),(464,139101174177937),(466,1121520016501743761),(467,972895731106586825),(470,116562259992721),(473,72845418363038630533013646),(474,15436013655),(475,8302003221998886633617),(476,132505379938449),(479,66498483964537087903039633),(483,1080987069898670224),(484,436899747295928352),(486,1135039061318180942),(488,16711917781),(489,34458149440711615975153682),(493,576529478693085243),(496,8485781527323014938638),(498,1139544311153041589),(501,13893058683),(502,68727597850686),(503,1139534414541709485),(504,132504104575136),(506,576527828351696951),(507,73148498557346151113310342),(510,70376462540859),(511,50583038287901),(512,563014832191529022),(518,7933045819780329840787),(524,1135043458022514746),(525,136349643120727),(526,1090000867967975594),(527,1837521980254421017),(528,1135039062526771232),(529,1695790),(530,76473265967241366862971018),(531,76473745663676820716421307),(532,12885901430),(542,132506251927705),(543,123158188490785),(547,136904701452441),(548,8486299506709158396059),(549,74961702814824861019668632),(550,544988887132012576),(551,8929287110393790283914),(552,67076383981642),(553,9187451432341821816992),(554,436899747295928349),(555,1121502422638190752),(559,1117024659453255708),(561,1837537373954220104),(565,549504033309073455),(571,1008885488952213536),(572,1139514621117661341),(573,1080899648455303200),(574,106114147655833),(576,563012082338103313),(577,136904768757964),(578,138554573062273),(579,8929278091649797275674),(580,58830046748698),(581,463918595744325646),(584,76171182086293049904005280),(585,76473745663681218024734920),(586,117659959230487),(587,9298122885734922371122),(590,1117024661466521658),(599,9150548930944343949374),(602,131951059410991),(606,1121529912979284181),(607,9335065932723656450247),(608,8965964399368870273158),(611,13356163207),(614,131957033328807),(615,463901001544753174),(621,9187564039927108395208),(626,100616656707630),(633,1892458),(634,486447588594638895),(635,580990743364321294),(637,126456320450662),(639,111608618254418),(640,136901748514982),(641,8965964399369407094918),(645,15503171707),(646,1974335),(647,16913399937),(648,118209782366361),(649,62870636662092568835793031),(657,4464643552723128221752),(661,1053947878404218944),(673,65287897906425678936473735),(674,869298093518168209),(675,9335092938926311530665),(677,563003285641371680),(678,1085480769491648646),(679,139104932995244),(680,1139547611231699154),(681,42041703674899515118742882615003578470),(683,133055336538247),(684,35228781347713410900441761653416116360),(685,9335133471322756522159),(686,123708011577497),(687,581027580426731570),(691,66496823744058005491163275),(693,9335147007963584798933),(695,1040393640692121632),(699,1067448780742549642),(700,16913465473),(701,508942496047685664),(708,106114952986769),(710,463901001410535466),(711,5313225305308541706272),(712,9335169527061367193780),(714,1139513522210095258),(715,133055269953655),(718,9187347844051894534289),(726,9187573026783048908948),(727,1121515066753458342),(728,76471457997153916479946886),(729,1080987069696933920),(730,1121520015696437393),(731,134706416476306),(732,128656685924470),(733,71333560175304735051579531),(737,9335133471322756456614),(739,9335133471322957865135),(740,4612194960922563051549),(742,4722929492202868924445),(743,508960090113048608),(744,70376462409790),(746,9187564043223428407462),(747,4462667441652123926058495919726737),(749,563017031550378046),(750,8855410050012112601245),(752,626472923148463246428922560680),(753,535981688145772576),(762,623994323835474659699786899503),(765,9187559539076192723097),(768,70376932425790),(769,133605830647955),(770,508960090381090833),(772,138555110064257),(773,517507299247044817684809220232),(777,1139547611231518873),(779,9335174029561348759733),(780,549505682912059454),(782,549504032235331646),(783,1135035755132502042),(784,1859759),(785,12885418031),(786,224853617901608),(787,3318049),(788,968376736504135827),(789,133605830877331),(790,1089987120515678387),(791,596756619291345008390839214096),(792,1139516820140916896),(793,62871780292669494613074056),(794,3350823),(795,563016481593196636),(797,16644751479),(798,136355885244595),(799,1135043461982617789),(800,67076383981594),(801,1089999761275011134),(802,139103321989277),(803,1121524965713928361),(804,76473745663680669208248497),(805,9187491977930661314694),(806,139103321989265),(807,977343248056573984),(808,9297996736012524929056),(809,517964540521439258),(810,76473745650166569039659176),(811,508950193299922958),(813,864786795631353905),(816,8154397743114857177230),(817,36573806464468972835561497),(818,1053939631262097546),(825,1089973376687399081),(827,1035927980054863896),(830,105565331071033),(831,123708548259985),(832,788222854730760330),(833,139103321661585),(834,8855085742450765422624),(836,118761685377159),(839,797195961876471822),(842,9335174029561348718773),(844,1139540460647653546),(864,121509860958346),(865,102266258841655),(866,508960090113040416),(867,1013430876934512797),(868,8264925050529462878257),(870,1080959577744744497),(871,1121528811319910560),(872,579423645832352694956879904815),(876,132504104689824),(878,8633923006042299809964),(879,783660423244464142),(886,9335133471322622247008),(894,8892393607402762928297),(898,9150666003644001427535),(899,9334921798841735225518),(900,1117024658647949328),(912,100066296062006),(915,1117025762857713786),(916,100615582834826),(924,1053968768856678506),(927,1139547610023583904),(934,11611144321),(936,626471110792823555704424341674),(938,75264118786712700137881800),(940,14832836817),(942,1139544861915750605),(943,1089941486755962942),(944,130307833176253),(945,119311441690777),(946,644071375254192175),(947,131951059804241),(948,1013428676904624273),(949,576527830230720567),(950,123158188458017),(952,119311240405195),(953,71334740879533037279838348),(955,549498535348551759),(956,16241320039),(957,1080992019110371496),(958,119310837670039),(959,7564079388915934544008),(960,65289410557456870878118033),(963,136354878636151),(964,136353804632183),(965,1139544310817661106),(966,136354878374007),(967,1139534414742790297),(968,98416760938639),(969,837728357784608782),(970,56826413324833400558870668),(972,1094477525801844870),(973,118211527385238),(974,62871263855890825760309384),(978,139104596893867),(979,1135007169977966695),(980,136904768675993),(981,1139547611231568050),(982,1085491219751624864),(983,4722659249834732945440),(984,7084112736384255787025),(985,132504104542368),(986,1085491219751575712),(989,1008912431685419136),(994,1139534414675706009),(995,139103322218696),(996,100063276130355),(998,1892398),(999,15033442417),(1000,16107962497),(1001,123708011675793),(1002,14362787959),(1004,1040432131183337622),(1005,136905573982361),(1007,136905573671081),(1008,599227664146081498113868677170),(1009,16241320023),(1010,106114953126063),(1011,9003105611335123452051),(1012,16643973175),(1013,16644489335),(1014,139104933011672),(1016,1139516821147631770),(1018,842269349062525062),(1019,1117025761380720704),(1021,8633859946850014077069),(1023,1139547611231699122),(1028,62871558931738411075223692),(1030,1139547611231748312),(1032,128108138078310),(1034,16644833409),(1035,136355549806721),(1037,136904298733721),(1040,1139543209829310624),(1041,8154433764212744593544),(1042,103916131229862),(1043,15704998011),(1044,61057616845031901366419595),(1045,12483674175),(1047,8966158069546815512711),(1048,1089997560506671187),(1050,1134992872366907451),(1054,133056611278947),(1056,136355885326525),(1057,118211795427475),(1058,133056343752823),(1059,846779546028318867),(1060,16174760059),(1061,102816619348115),(1062,69520318997304185065316385),(1063,138553498763357),(1064,783682963769843762),(1065,481941790816600143),(1066,517946946456313882),(1067,6494024117452704669832),(1072,292188609688972200265315115030),(1073,12215238719),(1074,8486430115490425069607),(1075,8965964399369407144070),(1076,76171477315285562806427817),(1077,563012083009683516),(1081,76169447916702588443394204),(1082,123155772473377),(1083,549497984585973839),(1088,16912228445),(1091,4169243409676597600270),(1092,1117027414004408500),(1095,123155504037921),(1097,1080977169931051089),(1098,1085491220020134095),(1100,1139544860908855483),(1101,106113677393936),(1102,1080943079768596527),(1104,8855491120847081283680),(1106,50582501416989),(1107,113811668656262),(1108,68727396507707),(1109,1013428127551529110),(1110,7084252354570109820987),(1113,936862535503896711),(1114,972895731106144403),(1115,123709622509772),(1116,968389382498336903),(1117,136904298930380),(1120,8596714219736106721327),(1121,522480784532529207),(1122,1121515067424448672),(1123,576514084792107040),(1125,8302007728900404797600),(1126,8855306449626147848336),(1127,100616656593031),(1129,132506252378321),(1132,1094477526070509718),(1133,123709555318944),(1135,1094477526070542490),(1137,869297544030929050),(1138,12953428128),(1139,972895730301067417),(1140,1053909389188677711),(1142,123709823721632),(1145,10470252679),(1146,9335151509361906786461),(1147,8855491110955570561071),(1150,1094498968359362743),(1151,1013430876196315281),(1153,549472143847800861),(1154,68727396376638),(1159,73752592532275843088703636),(1161,106115489833113),(1162,123709622419609),(1163,549497984988602410),(1164,134702725243050),(1165,126455515504777),(1166,1040449725315375251),(1167,1099011914909311159),(1168,72846045642424522569351201),(1172,61057026490673648194666635),(1173,8966176068551893532811),(1176,106114214789265),(1177,481917598943272974),(1178,1035928531555983534),(1179,1035925232752582790),(1181,1134973634269118524),(1184,563008783468085327),(1185,106115422724249),(1187,5903647236803349586055),(1188,1139534414675976345),(1190,132500815208463),(1192,869297544232149145),(1193,1925166),(1195,118761685926023),(1196,123708011675801),(1198,8486475169637500305608),(1199,74051429380895937810751580),(1200,136905574064343),(1201,1121520017039089872),(1202,121506437742674),(1203,1035928531555958952),(1206,136903694917843),(1208,130307229155533),(1210,139104932995265),(1211,5792966772361025167496),(1212,1121529913046130869),(1213,9187573055923462873301),(1216,1139547611231781084),(1218,1080992019110232231),(1219,76171514204273412018700455),(1222,481918149437308975),(1223,544999334170386520),(1225,4464580493531110973495),(1226,1035951071812313184),(1232,123705595469969),(1235,1013424279059169433),(1237,1040450275608510671),(1240,1099011914909532372),(1241,4169256924873861890073),(1244,70376932425787),(1245,139104933011688),(1252,1053958323832209555),(1254,562985691509030944),(1255,1117024664419311718),(1256,2064507),(1257,133605831123122),(1260,16644972663),(1261,9335151511563212128460),(1262,576529479028400157),(1263,14564352151),(1265,127005875183751),(1266,123708816728209),(1267,73450582442805770187129014),(1269,1121524415823511724),(1271,1139540462862344379),(1274,1040449725516660871),(1275,819740902075195420),(1278,6604483882421530288210),(1280,1139544860908806301),(1282,1139516821147631786),(1286,58829241442374),(1287,8855306445777454497936),(1289,1085473625619144864),(1291,16711876725),(1293,6161694439867939160111),(1296,118211594018951),(1297,788210208870621322),(1299,1035941176207663182),(1300,139103053611165),(1301,819734305005428752),(1302,127005875314838),(1306,1089989871509602502),(1309,9335137974920840192145),(1311,1139544311555645621),(1312,1139544311555612853),(1313,869298643475431581),(1315,1139544861982597307),(1316,1135039609732186268),(1317,131957099831405),(1318,14362271859),(1321,1080990366620901488),(1322,1139516821147566234),(1325,4464621029226963197977),(1326,846779546028187787),(1330,8855504605810728960144),(1331,1085491220020125856),(1332,133055337078985),(1333,1089998117913944265),(1334,133603213631654),(1335,65289816489413132611166344),(1339,132504104468625),(1340,508960090381475872),(1342,1139544862318362829),(1343,136903762043084),(1344,136903761952921),(1347,8597223188624259342486),(1348,1121523315238166681),(1349,139104932921525),(1350,1139539913106481325),(1351,1139547609687875765),(1352,8929070911221921120426),(1353,626471715514145429128184512692),(1354,1094478076094898346),(1355,136903694885065),(1357,1139539913106366621),(1358,136904701575337),(1359,7969754636150751019153),(1362,623997044361407791259610415304),(1363,139100905865373),(1365,136905506881717),(1368,1139544862049927341),(1369,1094478076094898330),(1371,53199119357155448965939336),(1373,106115422879917),(1374,8966153550553756844200),(1375,9335174031211019157681),(1376,1121515618388508818),(1377,139104932790485),(1378,932325396946477190),(1379,113809252556943),(1380,9187564044322335940742),(1381,1139544861915488429),(1382,16711819465),(1383,128655343706227),(1385,563016481593065532),(1386,139101174472872),(1389,121510599155912),(1390,139101174456480),(1392,1121529913046376658),(1393,132504104632497),(1394,851282596369686674),(1397,133055471313042),(1398,136905574113449),(1400,8633913996085943459883),(1401,105565599522880),(1405,139104932790453),(1406,16644923521),(1408,1139547610023698649),(1409,1139547610023592096),(1411,1139544312226742453),(1413,9335151511563211866289),(1414,76171514204262965718818976),(1417,10469466139),(1418,136904768463029),(1419,9335174029561080225960),(1420,65289927079803932852248712),(1421,139101174407328),(1422,1035858154086588458),(1423,1117024664621359281),(1426,15704121419),(1432,131955220553809),(1436,9335146978823103701131),(1438,579413066993516285054074077322),(1440,123709890822301),(1442,7600707110802758688810),(1443,133605831155925),(1445,4612122903329330552849),(1446,119311374639250),(1447,1013430876330262673),(1450,76472675500278829288685715),(1451,106115557032093),(1452,4787193422950786419182440184782988),(1454,1121529913046163637),(1455,869298644482097320),(1456,106115557187752),(1457,103366643761299),(1459,3837386685927263756335),(1462,752135225852944398),(1463,1103514961828012178),(1468,8966135548799832473746),(1469,963833549088817231),(1472,127005875363990),(1474,8634085135073625366571),(1478,1117024662808698958),(1479,9335151502765642449052),(1481,436884901942657053),(1482,132504104689837),(1487,8744666513181148037259),(1492,8486511180284925698087),(1493,8302030247448095752349),(1495,1035947225669755014),(1497,16644964481),(1498,9335174031210079281335),(1499,9335174031210683580598),(1501,133055739748507),(1502,79170139185167),(1503,113259361722383),(1507,299617156619161784526542594073),(1508,134155586650226),(1512,824256600088977543),(1516,594269251760900024081905549337),(1518,121510397894802),(1519,9335106460720444039306),(1520,1135030814645682332),(1521,869298093920878737),(1524,73450730012249808406995078),(1526,968374537145409671),(1529,1974499),(1530,9298172441827256565916),(1531,1139547611231781052),(1533,15705333967),(1534,133603213631623),(1535,106115422920864),(1536,9335151511563211866284),(1539,138553297805468),(1541,102816552321087),(1542,7969961829223346929810),(1543,842273747176317063),(1545,96217066512527),(1546,788223404620783751),(1547,123709286916241),(1549,1121530463741853863),(1550,123709890822267),(1551,132503232192657),(1554,139101174456496),(1555,1982587),(1556,9187564045973885362352),(1558,58829241442318),(1559,1974318),(1560,1139547610761617589),(1562,1139547609419317416),(1564,136905372663977),(1565,1085491220020134100),(1566,111612913737874),(1569,1085491219280551951),(1573,16912957563),(1574,15771557943),(1575,127549859110999),(1576,128106997809320),(1577,563012083009421341),(1578,106114617516192),(1579,83571004678233),(1580,134704335896755),(1582,1080981022584717456),(1586,8597218685024632193230),(1588,139101174358189),(1594,106115422748829),(1595,896308694488260742),(1596,123154966519841),(1599,8302025744398761451680),(1600,1013428127618662560),(1602,7969808679346547925128),(1603,544971292731113504),(1604,123158188392481),(1605,106115020071065),(1606,106114214731921),(1609,576525630670757950),(1610,576514084792041504),(1613,508942495779250208),(1617,139101174407344),(1619,136905574064332),(1621,73148498426729119549341864),(1627,106115489980585),(1628,914334090999971996),(1630,995413729243398294),(1633,106114147680413),(1635,869298644481998993),(1637,4612194984015327404061),(1639,106115422724241),(1641,102814874558598),(1644,626472622208523650349258932396),(1647,9335151511560124752044),(1649,100616455266439),(1650,136905574064281),(1651,562985691509096480),(1653,1013428677307007121),(1654,463901001410535438),(1655,1094498968627724434),(1656,4722659249834531618863),(1658,1013428677642551441),(1659,1013429227197423769),(1660,1008927826727501980),(1661,4169256928722756698144),(1662,1013430876934668495),(1665,123709823328401),(1666,1139547611231649980),(1667,4612194960923368480800),(1668,486447588930183215),(1669,4612194984014454939695),(1670,9187491980133442781341),(1671,1121520016233332893),(1672,9335174031210683621558),(1673,9335174031760170688701),(1674,950361788171845811),(1675,1139544311153205436),(1676,1013430876330533009),(1678,1089998668676251814),(1679,851243555451494426),(1683,1139547611231387805),(1684,9335147005214604058805),(1685,995357646566055968),(1689,1139534415615631505),(1694,139101174235281),(1696,9150404786065225777184),(1697,8634098644228005576842),(1698,83020846137431),(1701,292759817121046542),(1711,126458199982199),(1712,9187577550176570228888),(1713,9335174031210079502548),(1714,16242262139),(1715,4353679326865904680982),(1716,128657893843040),(1717,1080943078560546830),(1718,76170923687756981402411164),(1720,70730425516612728501567550),(1726,846779545692635274),(1728,6752183905009883537422),(1730,16242098295),(1739,12483518599),(1746,114906146398222),(1748,4612235521361185693788),(1749,16913350779),(1750,8855306453474908422288),(1752,103916399558813),(1756,1917051),(1758,16644882551),(1761,950362888019001491),(1763,136905507012789),(1764,98967926169768),(1765,16241836151),(1766,126456051982451),(1768,7600707110802758688806),(1770,623997044361407791257596911796),(1772,9335151511563211907253),(1777,8486470663288825241750),(1779,8855491099955487432747),(1780,1080963428250927248),(1781,132504104411281),(1782,1053968764628787306),(1785,15772074103),(1788,1523835),(1791,1135035761441341487),(1793,139104395731117),(1795,16241868923),(1799,102266796204086),(1801,85772108308513),(1802,1040449725516800150),(1806,106114214764689),(1807,1135044011536818345),(1814,106114483200145),(1817,626472924476808986263375126680),(1822,563012082338488352),(1824,66800715464475091397607563),(1828,133603213631638),(1831,136355684073591),(1832,9298212957725321977899),(1835,1035937327380496551),(1838,4169428079254035374094),(1839,1080990362393010288),(1842,1040450275608486038),(1847,9335174031211019157671),(1849,123158255853744),(1854,106113610784913),(1857,106113073422369),(1861,4169428079254035619857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573844 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18420a81890d69 0x158c17e84b78d62 0x387c13881970b7e 0xc340c78277018a) (w 0x19424888c50862 0x1ad40c486b08923 0x19421884b68993 0x1ad41ed86be896f)) (q (w 0x3141398225092e 0x19414b8431096e 0x35b21edc491029e 0xd1455284eb017e) (w 0x1714030838518ba 0x312c1b2434580ca 0x1d521b2c2970d6a 0xe143588963180e))) (q (q (w 0x53c1ed834506ca 0x184032849102ae 0x1ada1a2c0390d56 0x1afc15b853518a6) (w 0xd14248814f0d1a 0x20aa15bc6ab0d72 0x2efc5b643458a7a 0xadc28081810d4e)) (q (w 0xe14248815700ca 0x2d7c183436580c2 0xe41b243db9576 0x14040bd83db03d2) (w 0x8ea1b2c065056e 0xd9415b80650252 0x9cc089864a8253 0x21c4c381930b8a)))) (q (q (q (w 0xafc15e83db181e 0x14041b281290606 0x4a60328491056e 0x105435d8b7b0aa5) (w 0x39bc21881571036 0xb540b481930b8a 0xc340dd8ca3060e 0x1840328129184a)) (q (w 0x5a46348caa8327 0x19455f81a5162e 0x31a42248a548377 0x63c2c581691b92) (w 0x64c0dd85011836 0x64e03281290c8a 0x126c11dc4cb0b89 0x6040ab8a650be6))) (q (q (w 0x140422b82c3031e 0xade0c9812900ca 0xe140ab83451ba1 0xadc35381e90326) (w 0x34f450742bf80c2 0xadc0d2816b057e 0x193410f42bf8252 0xadc0d282bf0b86)) (q (w 0x156c0b442bf8252 0xadc0d282bf18d2 0x151c0b441a58252 0xc1c6518c2505aa) (w 0x4a60948193034a 0x1cb409780010ebd 0x39c0348e6f0dde 0x151c09482970d4e))))) (q (q (q (q (w 0x328c18382d502d2 0x30941b38065184a 0x1a4376412f9946 0x64e14b85c70d4e) (w 0x14d40738a1b0e5d 0x1a437780010326 0xa5c0dd85c70d4e 0x609781e90252)) (q (w 0xa5c03480390145 0x1c1c6e482c3152a 0x14040c7812903c2 0x1a9c000812f00ca) (w 0x27bc5dd84d30826 0x2a5452a81690396 0x3724502800f0586 0x14040c781e10e0e))) (q (q (w 0x28e0008065025e 0x150420e82530d81 0x2a540e589ef0146 0x7843838dc902d2) (w 0x428082c3031e 0x1940308385025e 0xa5c09487ba8003 0x16fa073c5390147)) (q (w 0x19cc12a85af0ef6 0x28c29e80011baa 0x4be032850104e2 0x39c3f28b3d060d) (w 0x4bc05f8501066a 0x2403280a30a7a 0x2a613882770152 0x2a40bf862b0011)))) (q (q (q (w 0x2fe051853d0966 0x306c12c81e1060d 0x28c29e80bf130e 0x2a603280010152) (w 0x2a205fc8811929 0x306a051c0a30a72 0x4a435940a998b2 0x414b80be81cf)) (q (w 0x1841c280e71126 0x115c042825c817f 0xf6a073c0bf00ca 0x140407381750412) (w 0x20a2073c0bf00ca 0x171401a80930ee2 0x16040f180550496 0x5d412c8dd502d2))) (q (q (w 0x39c00180011836 0x52c18380a300de 0x194104830d02a2 0x6ac1704035817e) (w 0x52c01a882503ce 0x8240378307061a 0x39c05f80a30002 0x19444d859c806b)) (q (w 0x38744394055810a 0x61c49b816502c6 0xd4353806900aa 0x414b80bf01ce) (w 0x24da000c0a30006 0x1c7a01ac00303c2 0x1ac72e888f0872 0x1a439886670e5a)))))) (q (q (q (q (q (w 0x1f940b486a7118a 0x71c01a859d046a 0x40968309061a 0x4a414b806500c2) (w 0x14d436840018146 0x1a439880550d92 0xa5c03083850d4e 0x19428080010252)) (q (w 0x1eea01ac0010a7a 0x4a400080350302 0xd62998001852e 0x1a9c359833900d1) (w 0x40328975006a 0x4297893480ab 0x24e0ab8a7680d3 0x28e00086cf00c9))) (q (q (w 0x1a6000820b00d1 0x16bc20a84310991 0x184062826d0baa 0x85c108816900ca) (w 0x3604034800100aa 0x7a410586a7177e 0x14340498061070a 0x1ac2030c00100aa)) (q (w 0x21a034c6b50b4e 0x1940008975172a 0x21c01a8a48810f 0x1540518975029e) (w 0xb82043c0650002 0x2c54187864b0226 0x53c00089750b8a 0x18418380550146)))) (q (q (q (w 0x21c13982710036 0x14cc564405580ca 0x9c400d800100aa 0x6e032808704e6) (w 0x6c0b1803512cd 0x600080870a5e 0x1cba00dc36f06b9 0x26343a4866b1696)) (q (w 0x1bbc2a586fa806b 0x122c35a4035806a 0x186036839080ab 0x42c083803b0255) (w 0x21e2cf860080cb 0x17b2049c2cd0981 0x28ac33440a39562 0x39e1a78772817f))) (q (q (w 0x1aca083c0410215 0x12146b841298672 0x5fe3d38740825f 0x60668282271301) (w 0x61e0968127087d 0x19ea0c9c67d0d79 0x1c04381870b17b2 0x19d452d86b8834b)) (q (w 0x1acc35a86a90d7a 0x6ee4fb869c8357 0x78668281cd1301 0x1962108c9cd0e6d) (w 0x89e35686b903f6 0x2c6211ac0cb12ed 0x64c67d424b8ec6 0x18020c9c6ad0072))))) (q (q (q (q (w 0x7d40c9425d9b7a 0x2ce06580b28327 0x20d434982bb0df5 0x1960328124856f) (w 0x102a15fc7910cc1 0x322c43a42e1897e 0xcd62d48600861f 0x3442017c02f14dd)) (q (w 0x59458a84eb1a52 0x170420a84548673 0x309c2bf8acb15e6 0x12ac4604345904e) (w 0x383c35389bb09f6 0x429c8d11176e 0x1a4c377834505ba 0x11642ff83390bb2))) (q (q (w 0x1f1c51488271092 0xc7c5c742dd984e 0x15fc51487c705ba 0xd243f642dd984e) (w 0x309c16e89bb063f 0x25e401242dd9896 0x13e471940258b06 0x17045408a7f1176)) (q (w 0x260441385170afe 0xd1616e8c271896 0x5a458a831f0671 0x34144138515068a) (w 0xb7462581e11302 0x136429142dd984e 0x9bc1ce8462863f 0xa3435e4339918e)))) (q (q (q (w 0xd2628883458cea 0x7fe0ff820502d1 0x81616182cd0261 0x149a1aec5391b71) (w 0x11c42f9853313ca 0x14e45f1876d0262 0x16e21b2c12d040a 0x372c3ac809700ee)) (q (w 0x24c2d88b5501e2 0x1407f80b70636 0x24e166853914ba 0x5dc2898bdf0ab1) (w 0x24c0048073182a 0x10fc1668a5d0a72 0x1a0c01581ff00da 0x3094096816306ca))) (q (q (w 0x100435b409383fe 0x1ae40bbc03901e3 0x10540c486b50a5e 0x31439486b10faa) (w 0x1afc4bb823501f2 0x10fc05b80070056 0x1dc357812d18aa 0x14e4039806f0012)) (q (w 0x156405b868080ef 0xf0c189834301f2 0xdec02985330a7e 0x10fc03b8097011e) (w 0x7fc62a802b0126 0x332c3464077825a 0x1ae435b84590313 0x14cc29c8d031342))))))) (q (q (q (q (q (q (w 0x315435680930d7e 0x384a03bc077025a 0x24e359876d0582 0x36f403484bd0749) (w 0x1ae435a81770ef2 0x4c429c85330a7a 0x81435f80930366 0x343c1de85b48127)) (q (w 0x1db41ae825d02ef 0xe40968be300da 0x36120d9c53d0126 0x4c212ecdcb17da) (w 0x4b404981b317c6 0x31545b0830a8127 0x14cc35c41b38412 0x1adc15d846110d6))) (q (q (w 0x1a0c35f42098a72 0x1a340d986ad0412 0x4b404981b3087e 0x24c0b280768413) (w 0x8e46e5840080ef 0x1ea15dc0390462 0x1adc01c825d1926 0x4b40d9842880f7)) (q (w 0x1faa12ec5391b56 0x1ec12e8bd10b5a 0xaec15280ff0012 0x4b40d9806d0d72) (w 0x297429c86b70d7e 0x82405d80771b62 0x73a03dc5330126 0x74442385331446)))) (q (q (q (w 0x7fc0b481a900b6 0x14e40968a5d00f6 0x1ee10480771b62 0x36a20d9c0b70f29) (w 0x67448b425d8ae6 0x1ad448c8d65107a 0x14f46008a3f0d5e 0x1adc0b386210a7e)) (q (w 0xa966d885330a72 0x240398023156d 0xa940ff8169108e 0x8246d8807b14ba) (w 0x1de096809300ee 0xec460b83c10bb9 0x1ee4f28c81116e 0x146218849500a1))) (q (q (w 0x352a049c0690c01 0x2b1c35386590342 0x15c203cc06700f2 0x8fc1ec81dd0966) (w 0x1f1c5a08dfe83bb 0xa9629d8dbc8413 0xe5c1e58db909fd 0xaee29b84590816)) (q (w 0x36430783350d51 0x1f1c60e82090d7e 0x1ae435a82bb0646 0x14c429d85370d4e) (w 0x4241c280390a7e 0xaee01885788413 0x77435680790d55 0x1adc1c2800101b2))))) (q (q (q (q (w 0x77629d86b480f3 0x1e4354831b8b52 0xda410440798a6e 0x22403c82a50862) (w 0x16f44af86be80f3 0x17e422c84dd101a 0x1afa104c4f30bfe 0x11643e38b410312)) (q (w 0x8220c4c0010d5a 0x18ec27981890882 0x1ae403c80690faa 0x1afc22c82b880f3) (w 0x1ab45a0868d0f8e 0x62600084f30a5e 0x176a104c0d1150d 0x14bc152c6b900f2))) (q (q (w 0x1f1c35f8c1d0072 0xcd660e83008573 0x183c0c482b91b96 0x6263e386bf0d72) (w 0x33aa15ccb130ca5 0xffc355435d888a 0x14bc0c44365879e 0x30743bc83008313)) (q (w 0x15e41b3c1890d6a 0x176c35c43698f8e 0x1f1c35f8c1d0072 0xdbe0c486b50ef2) (w 0xe4621887ad0139 0xf3c1ff86d90d55 0xd9c09c83910d62 0x6245a0868d08b2)))) (q (q (q (w 0xd9e1b783690d76 0x1de41b3838b0d59 0x1f1c35f80390d76 0x24a1b3c1890d6a) (w 0xaec60e803909b6 0x62424d85550f8e 0xaec19a409386ce 0xaee1b385550f8e)) (q (w 0x624049839100d2 0x24c6de82ba8127 0x1afc1b382a50312 0x24e01c87c7183a) (w 0x59448a802f0f8d 0xbe236846908e2 0x11b40448a691901 0x15435741898f8e))) (q (q (w 0x71c0e585f2854b 0xcd626e87c70577 0x157a1b4c0390ba1 0xa5c0e186ab0f92) (w 0xf3c0e0836900da 0xa5c25686b4852f 0xaec19a87c709c2 0xa5e0e381cb17ee)) (q (w 0x3ec07e82a70de5 0xf3c14b869f0c82 0x2fdc61384710382 0xaec22c81c70396) (w 0xa5e5fb86ba81fb 0x3f607e81c70396 0xcfc07e8a350d61 0x72c5fb84690f8e)))))) (q (q (q (q (q (w 0x1b5a07ec2bb038e 0x1b4a19ac6eb1186 0x11421b4c691114a 0xcd41b48b671062) (w 0x2d9c3714335984e 0x1a9c19a873d0e32 0x28d41298cab0d62 0xcfc29c844f0a6e)) (q (w 0xd442b987c709ba 0x135c07e841d0bde 0x11640e0816302ce 0x2fdc236846908e2) (w 0x171415d81c70396 0xaee022838281fb 0xcd639185d10e89 0xc44189859313b5))) (q (q (w 0xdbe61387e086d3 0x121a1c5cbb3010d 0xdba1c8c3851aca 0x22ec1b5436f8702) (w 0xd4c112839106de 0x28c2b983ef0b6e 0xa9c07d8b63151a 0x17cc0e282a3001e)) (q (w 0xa6c39d436b8596 0xa6e392874b0e86 0x2a346b280010e4d 0xa34195436f86d6) (w 0x435686bd050e 0xe3c199853d0d4e 0xdbc0b889570816 0xda425084a3025a)))) (q (q (q (w 0x59c1b5863d1112 0xa8c28e8a8d0146 0x28e16585f3038a 0x14ec613800100c1) (w 0x101c15f40618072 0xfbc0308cbd05c2 0xa9c151846907be 0x11c40e282cb16c6)) (q (w 0x28c23481090146 0xcfc03e82ea80c3 0xba403385c518a2 0xa6c29f86a703ea) (w 0x211406f8225027e 0x58c42585b705c2 0x11a42b98109070a 0x14fc45d80010146))) (q (q (w 0x59c03085910bde 0x1f61f7853b0596 0x14fc03e800f01bd 0xb2c0b380610b22) (w 0x113a030c537070a 0xfbc28c81af04a6 0x3f42dd407d8596 0xb2c1f7803b1176)) (q (w 0x211c0d482a7020a 0xb2c0b385910a82 0x18403e80a308e2 0x378c244833481bf) (w 0x1b42a081e704da 0x10407d82a308b2 0xf7c6be8039054e 0x72c0e2846916c6))))) (q (q (q (q (w 0x11c403e806101be 0x1abc00082cb0146 0x22dc53540df80c2 0x4142e8870e820b) (w 0xfbc01c87190f8e 0x188c43b86ca827f 0x309c22c83cf0ba2 0x18403e813f0a7a)) (q (w 0x28c06f800100da 0x1f1a030c6bb0d62 0xfbc06f8061020a 0x234c61440618146) (w 0x22ec07e84690f8e 0x28c030836d0a3a 0x1092030c2cb07de 0x4dc5598113038a))) (q (q (w 0x1861658061152a 0x17e4190816f0985 0x28e0028be880fb 0x103a06fc4b10c05) (w 0x345a07ec3d5085a 0x98c300410588e6 0x12b4378413f8342 0x33e42b441678de6)) (q (w 0xe64245416f8be2 0x79e55f8c2482e3 0x1c0a0ccc1990699 0x437f85a70a76) (w 0x98e000876c84a7 0x1b401c85370c85 0x1802136c00104a6 0xe406c85370a56)))) (q (q (q (w 0x9b4000806d070a 0x105c226425384a6 0xa36000842884db 0x9da14dc0010d59) (w 0xe5c00e82bf9166 0xe1406c8596803b 0xba60008c8885c3 0xe1406c8c270519)) (q (w 0x5415f42e185c2 0x116c31b4015803a 0x84610886ee803b 0x194435883b51371) (w 0x175c0ae42118422 0x5760f4889d00ea 0x74420a82ab0069 0x8841bd83790b8a))) (q (q (w 0xeb418b8c5105d2 0x14c43538001159a 0xd60018537037a 0x403686cd0421) (w 0x8420dec2e104a6 0x1dfc0a2810302ba 0x94c000806d037a 0xdd41b886a705c2)) (q (w 0x2441744103882a 0x31442e28103025a 0x5c16e831106ea 0x160401a80150022) (w 0x9542f08169130e 0x8940c185311836 0x338c0bc80cd04e6 0xd8429f825305c2)))))))) (q (q (q (q (q (q (q (w 0x261c2c08035002a 0x89412a85e102d2 0x14dc29882731836 0x334671818302f2) (w 0x14fc170800304a6 0x1bc468387408023 0x5635882010b4e 0xd617082dd0519)) (q (w 0xb7401c83b50315 0x40e29d80010d62 0x40c0aec4310465 0xe32081c15d05c2) (w 0x2a4139415d81aa 0x14ec06a88b904ee 0x2ff40ae40a98a62 0x35840c040d585c2))) (q (q (w 0x542bf8e331482 0x2a40088035108a 0x14ec29b84b301aa 0x14fc35385310206) (w 0x10e411940158536 0x40c00a82630022 0x563c986b68023 0x392201ac5371b71)) (q (w 0x8f447e8cef0156 0x35672b84108153 0x4d409683b7094d 0x40e21f81310866) (w 0x576000813101a2 0x178a0bcc12d094d 0x58417b418b882a 0x6f626c899282c3)))) (q (q (q (w 0x7462528cf70945 0x8061618dc30499 0x12ca108c3cf0651 0x358c3ae85f11a26) (w 0x22ec21d857f08da 0x98e3d886b884a7 0xa3657288410ad9 0x8ba14dc0890945)) (q (w 0x129a15fc39912c6 0x14c404442e18862 0x169435d85ab0d62 0xf2c22d887685d3) (w 0x14b45f9873913ce 0x1aec2ff87ed0e82 0x14c4389828f0b4a 0x16ac35889630e5a))) (q (q (w 0x14bc12f878d05d2 0x116c0c542eb8b52 0x1aec21584930e82 0x1cb417584350b4a) (w 0xba42d586b112c6 0x16a4297825f0f1a 0x4cc317869c8317 0x4b4099c13d109a)) (q (w 0xbac21c86770316 0x16ac35889630e5a 0x14bc12f878d05d2 0x4cc33b413d8b52) (w 0x4ce096825f0b52 0xeec0c5c3d512b9 0x62a174c43111a6 0x25720c5c3130856))))) (q (q (q (q (w 0xfc40b442eb874e 0x1c0c5558c3905ef 0x1aec2d4812d0282 0x325412f878d0b4a) (w 0x17e43f6874108b6 0x2fc174872d0732 0x1e34298818b0772 0x16ac35885a50d76)) (q (w 0x14bc2d4825f027a 0x10e4099826e8283 0xe642fc8141082a 0x16a409e82e90e5a) (w 0x1aec297878d0a62 0x97c2d586b10b4a 0x4f62d486b48267 0x5061218ae502bd))) (q (q (w 0xbfc3a781fb0ce1 0x57e30385f919ce 0x62e60586c30e41 0xc3203dc14d00f5) (w 0x23fc45d41fb832a 0x5540e842438946 0xbfe0aa89a684df 0xc0630a859b0601)) (q (w 0x128461d83d505d5 0xa6c35d4321912a 0xca623884a28537 0xa7219ac3df1819) (w 0x1fb454789711526 0xa7600089ef1132 0xd361c3848f04f1 0x82e10582c319bd)))) (q (q (q (w 0x5a410581df1231 0x77e16183070406 0x45c0ef81a90385 0xcdc6b341178002) (w 0x77e35387cf0dc2 0x82e370861b0db5 0xf3c4b289fd0fe1 0x7146b2857313de)) (q (w 0x1f8c0e181af0f4a 0x70e00086b10d76 0x70616181c1060d 0x36e435e838b0d51) (w 0x218c0f6857f038b 0x7b60e181170002 0xb0c4f78a65060d 0x32e43a8436182c6))) (q (q (w 0x55c1b0810f03da 0x70447182a315ba 0x2e540e181170586 0x205c0a986b283db) (w 0x72c4f78bf708b2 0x4b40a88c251c06 0x7b40e182c315ba 0x83c12b836082a7)) (q (w 0x7b408b8c251c06 0x54c0e088e315ba 0x300468881e682a7 0x54c16180010afe) (w 0x77c46341c192ea 0x14d43f886b3044a 0x105424d815b021e 0x1ac43f189750b8a)))))) (q (q (q (q (q (w 0x65c08b849508b2 0x54c0b48c25042a 0x7040008309025a 0x91a0adc58b0586) (w 0x56c36e81b9000e 0xb0c000858b1522 0x56e0e08153022e 0x56c0b487df1849)) (q (w 0x55c6b041b982a6 0x594612830914ca 0x56c52381170372 0x1b720adc9750586) (w 0x2a444f7811709fa 0x2a3c16181c10002 0x15da0dcc15302b6 0x2a440dc8b6f000e))) (q (q (w 0x56c44c89ef151e 0x45c16180010382 0x198c35a415b82a6 0x218c33a86a90d7a) (w 0x56c08b86b10d4e 0x31c37041b98002 0x435441c18d0e 0x77e29781b88387)) (q (w 0xe40ef815b0389 0x56e0dc85350002 0x1ae43598c4f08ed 0x1ac41618309025a) (w 0x54410f819702aa 0x309408b82c30612 0x1a620dcc15302b6 0x15240b486dd053e)))) (q (q (q (w 0x71616182170a5a 0x45c0a98c250372 0x16340ee8bbe82a7 0x1a9c00086a903ae) (w 0x54c52a819d03d2 0x218c612830902a2 0x4161811702b6 0x379c30d8b84822f)) (q (w 0x54e35382ed12ea 0x1a5421887ed1521 0x56e00082c3022e 0x54c37786111ca1) (w 0x1adc0d081d300da 0x1adc0d086aa82a7 0x1b20dcc06d15ba 0x2b8c03641df97fe))) (q (q (w 0x6e4036830d0a1e 0x1b20f3c06d17fe 0x77c0b441ed8f66 0x1b20efc06d1426) (w 0x7b40ef4247961a 0x7b6297809c83bf 0x95e338860f0cd9 0x4373860f0dc1)) (q (w 0x1f40d142ed80da 0x9ac13d8281045a 0x17f42fc80c704d2 0x1ac0b8407d82da) (w 0x91c32f86eb0952 0x19e42228deb0f5a 0xc42aa806d00fa 0x1f60d086f10832))))) (q (q (q (q (w 0x299c3da853103d9 0x59c03e86b10862 0x183c37a80310a5e 0x79c5788e510832) (w 0x68403680010372 0x1924548407d8d6e 0x205c16186950616 0x1f40a981df090a)) (q (w 0x1f60ce806d0002 0x29fc0b7809f1019 0x2fdc682837d021e 0x295434a8a910afe) (w 0x121440b82c3022e 0x1b2087c06d0002 0x36b4036415382b6 0x43c0a9850e82b7))) (q (q (w 0x1aac5d9807d033a 0x3092087c6b70342 0x15e452a8b95038a 0x43c03681390d56) (w 0x67435b81a100fa 0x54e40a807d83a6 0x54c4ba807d0251 0x13da03ec06d021e)) (q (w 0x25340eb410f83d2 0x1b410d81e90bfa 0x15e20b3c07d02a7 0x183c345416f8272) (w 0x68e0b3850e82e3 0x192412287d31bd1 0x74c5d9806d0002 0xa520dcc1a302ce)))) (q (q (q (w 0x256421881c58c5a 0x2c2c12a8bb30c92 0x1b400081b9022e 0x19920dcc1a302ce) (w 0x1a545488b6f000e 0x192403680011616 0x163440885be83bf 0x19240ef82450b16)) (q (w 0x40dc88170416 0x7a403e81d300da 0xf820b3c1a302ce 0x70c03641a38bfa) (w 0xc1c03641b98346 0xcc20b3c1670387 0x15420efc19b0026 0x12720f3c9bb0c8e))) (q (q (w 0x1f42fb81e70522 0x94412282ab044a 0x59c1618ae50162 0xb540b4806d0002) (w 0x59c128806d0a1e 0x9143d98b6083db 0x409c80310aaa 0x7b40b3825100da)) (q (w 0xa4435540318af2 0x1f415582250bee 0xc403681670586 0x7b626786b48063) (w 0x1b4116c9751029 0x91e01881290062 0x9562598aed02d1 0x914058857f0aa2))))))) (q (q (q (q (q (q (w 0x121416182d515ca 0x9440368001102e 0xc60b38031048e 0x4a40b7830d00d9) (w 0x1ac2094c07d02a6 0x15c435d41538916 0x5be29886ae82cf 0x8b6036822d0251)) (q (w 0x2d12087c07d021d 0x5bc1c2807d0bfa 0x1b40e1821b03d2 0x70e036812915aa) (w 0x1d843e388d30df9 0x70c10b822d08d2 0x1292094c06d0252 0x1b40358c431136))) (q (q (w 0x1f40dc421b891a 0x8b4094821b0a5e 0x2efc0ed412982de 0xc2c35a815702da) (w 0x85c09486a90a5e 0x5bc1c2822d0386 0x1f403680010bfa 0x93410088b48253)) (q (w 0x8a20b7c1170fe2 0x4a403e85fd02ae 0x1f420dcc06d0616 0x1bba0dcc1b90252) (w 0x6e20e1c6f50c36 0x192435d41b9821e 0x86e094850e8403 0x17f444381290d71)))) (q (q (q (w 0x8b6094825700fa 0x12140368157198d 0x55c087830c848b 0x4a4242806d045a) (w 0x7040638170821f 0x31e176806d0002 0x27e3ff809f1375 0x70c148822b0d76)) (q (w 0x1f400085f70416 0xb0c15581290062 0x5c603681b9021e 0x5ac0f481df1a39) (w 0x11042fe81db03ae 0x1f454e809f0862 0x5c429d810f0062 0x43c16882d502d2))) (q (q (w 0xcda0e0c06d0372 0x76c0eb832d03ee 0x1f403680010bfa 0x17a468c81c38252) (w 0x74c0e085410b7e 0x1b40dc810f0252 0x55c0e141c182e2 0xb540b48197061a)) (q (w 0x1b40dc810f05a2 0x7044f581c102e2 0x6e408782d105aa 0x240c22f417180da) (w 0xb0c16b8171093a 0x17dc0dc82ab021e 0x43e094807d00da 0x9820b8c1291765))))) (q (q (q (q (w 0x149c1b983970632 0x127c24d86b10be6 0x171435d84150862 0x86c0cb8bbf013e) (w 0xc4184830702ae 0x1b408780670252 0x1cfc287403182e2 0xc0c10a809f977e)) (q (w 0x5c4036810f0252 0x1ad42c686a88373 0x1964036800103ee 0x1ae40ab8bbf0a76) (w 0x1b401881b9061a 0xc6087812900fa 0x4a403686550a1d 0x27a018c03102e2))) (q (q (w 0x2c720dcc06d056a 0x1f400086a9096a 0x6e40ab8bbf0a76 0x5c4018850f00da) (w 0x4a43e88129021e 0x341458087ec8063 0x2c0c699824280fb 0x15fc12a410f82ae)) (q (w 0x161c6ec41298ffe 0x6e656a806c82e3 0x70637a860f0df5 0x84420a8a171185) (w 0x13aa063c0c705da 0x2aac01284410962 0x17d2012c1651b8e 0x5a410a81c38a6a)))) (q (q (q (w 0xf343a6830d004a 0xfec06386bb0a6e 0x272012c03100da 0x128c2538537152e) (w 0x70a063c4310a6a 0xf341848031048a 0x1ac401281c10a6e 0x96018806d018e)) (q (w 0x10c4358809f0549 0x1b408780310a6a 0x9458183990e7e 0x9408788cd08a6) (w 0x1b4472806d03a6 0xc2012c0310a5a 0x14d4018409f8a5a 0x5bc04481c4818f))) (q (q (w 0x10c40ad8537053a 0x74c00081170586 0x4e4036814f02ae 0x113a0adc031004a) (w 0x12842f281a3033a 0xbac18885bd000e 0x44ae8c65181a 0x143c0188537177e)) (q (w 0x1b40ab8139018e 0x68a0b7c431004a 0xd7c2f2841d033a 0xcfc00384a10b7a) (w 0x28d419a831114d2 0x14dc5df80010526 0x1f40b784311586 0x4e4063850f0062)))))) (q (q (q (q (q (w 0x5be036802502ae 0xc1c10f81970905 0x1b42f985190a2e 0xae20d1c03103a6) (w 0x5bc35881a308b2 0x1aac0a7807d0d76 0x55c09c850f02b6 0x170203ec06d004a)) (q (w 0x7b20abc49b0bd2 0x143c4c086bb0456 0x1b400084950d56 0x145c2f38ca682df) (w 0x55c018815b02de 0x9409c80c70a1e 0x1fb414982ea82b7 0x56c4b18431159a))) (q (q (w 0x14dc03e80c302ae 0x4e4063850f0062 0x1b400086a9004a 0x9457e8030804b) (w 0x128c2198152804b 0x1c240358155005e 0x1b44a48b8d0e0a 0x273c01286090d06)) (q (w 0x17cc0c486b0805f 0xc2c0e98a650916 0x5544e7802f0372 0x2e34382870900d6) (w 0x1824341806d1292 0x27c0188535004a 0xc610b855c805f 0x1b4012881b005d)))) (q (q (q (w 0xbe3d586ba804b 0x96012809f0fa1 0x2eca035c0891301 0x1f601286a70a66) (w 0x1b403e89750fa1 0x9463486a6813f 0x105402840c380da 0x5a40b88afb0d76)) (q (w 0x25644ba8cb70002 0x94353807d013e 0x2bea028c0c300da 0x14e4028407d94fe) (w 0x254a028c0250d4e 0x2b54028409f804a 0x347c02840c380da 0x14416b86bb1626))) (q (q (w 0x2c457240c780da 0x30c06381e70252 0xb0c16882d50002 0x2ecc04f806d00a2) (w 0x1aa401286a70a66 0xb0c355806d0002 0x14cc287806d00a2 0x12bc012c0250d4e)) (q (w 0x1b6012860080a3 0x1aea04fc0251925 0x22468140a38146 0x1faa058c43319d6) (w 0x1702061c63b02ba 0x11142548c170b02 0x4d409680790186 0x129a061c43f0262))))) (q (q (q (q (w 0xf04098812d088a 0x18ea063c135087e 0x4d409680c70162 0x2c6061843f0262) (w 0xe434189d10c01 0x10fc09a81310162 0x3c435c40b1804a 0x4ec13140c38d7e)) (q (w 0x1ab435f86590d56 0x4ec33a40c78cea 0x274403640f18cb2 0x1bc49441298072) (w 0x1e1c6b187e28273 0x54e012876a8277 0x30c408b851700f9 0x94043407d8c2e))) (q (q (w 0x55e62b86bc810f 0x1aea0adc2390d75 0x15542c9416f8ada 0x68e3cc86ba8313) (w 0x1aea0dcc5630d75 0x9417c41c18ac2 0x7162aa83de8387 0x1aea0edc025118d)) (q (w 0x161435d41df8afe 0x7b61ea86ba83cf 0x1aea0fbc3d90d75 0x942ef420b8aca) (w 0x85e0128c948423 0x1aea10dc0250511 0x160435d421f847a 0x8b612086ba8457)))) (q (q (q (w 0x1eba11cc23f0d75 0x15543fb423d804a 0x90647e86ba847f 0x1aea122c92b0d75) (w 0x236435d42479302 0x95601283f4849b 0x28d212bc56b0d75 0x25ec35d42618aaa)) (q (w 0x9a601289b884c7 0x277213dc9d30d75 0x15545354281804a 0xa462aa8a688513) (w 0x1aea14ac9b10d75 0x941fe429d957a 0xad65a386ba854b 0x1aea040c5550101))) (q (q (w 0x2d7435d42b9976a 0xb563ff86ba85a3 0x1aea176c02519e1 0x247c35d42f997fa) (w 0xc1e53686ba8607 0x3362198c8690d75 0x2de435d43358aaa 0xd7e3f386ba866f)) (q (w 0x1aea1b0cd050d75 0x349c35d43698fda 0xdb667786ba86d7 0x35021b7cd110d75) (w 0x15544224371804a 0xdd62aa8e4e86e7 0x1aea1c0c0250b99 0x12f435d43879c92))))))))) (q (q (q (q (q (q (q (q (w 0x3d601280f48717 0x155a1c6c78b0d75 0x15541fb43918aaa 0xe962aa8e06873b) (w 0x1aea1d3cb390d75 0x155405a43b58c06 0x22604486ba816b 0x1aea1dbc82f0d75)) (q (w 0x4dc35d43bb93ce 0xf0643386ba826f 0x99a1e1c0250b71 0x942e842678aaa) (w 0xf3e2aa8d1c879b 0xa4a1eac8df0d75 0x154435d42938aaa 0xf6e40686ba87b3))) (q (q (w 0x1aea1efc6130d75 0x2acc35d43e19b8e 0x36606c86ba87df 0x1aea1f8c555184d) (w 0x140c35d43f5884e 0xff62aa8aea87ef 0x1aea1ffc5551ac9 0x81c35d41138226)) (q (w 0x101e2aa85b6840f 0x1aea20bc9790d75 0x2b8435d401f803e 0x1e603c86ba8833) (w 0x1aea0f0c1e10d75 0x60435d43e587ca 0xce601283388303 0x1aea1b3c55506cd)))) (q (q (q (w 0x37c35d4105820a 0xa3614686ba81bf 0x1aea0b0c02502c1 0x3f435d42e985d2) (w 0x96012813e81fb 0x1aea054c0a90d75 0xc8435d413f84a6 0xc8658386ba84a7)) (q (w 0x1aea0b8c1710d75 0x2aac35d406b80d6 0x2c605886ba883b 0x17ea212c65b0dbd) (w 0x166403644279512 0x10d62d3806c8857 0x71221dc5a100d9 0xb9c35642238446))) (q (q (w 0x11062d4806c85cf 0x1b2224c5a500d9 0xe4036444d87e2 0x11460b28b16889f) (w 0x76a229c52111e9 0x3734036445588ba 0x116e076809088af 0x1b1a22fc1c705bd)) (q (w 0x3202230c14f18fe 0x11845a0846f0756 0x2d404443ab829e 0x2eac25140b58f12) (w 0x1e3c1bc85f288c3 0x14bc3c64463859a 0x14c4035446984be 0x1ac42d2851d08d2))))) (q (q (q (q (w 0xb74036406b8b56 0x1ac6dc806c88d3 0x2084035c2e70a5a 0x380c03542e7825a) (w 0x11de589885480d7 0x25dc35884151a89 0x4b41908235190a 0xf0a16cc2d9005a)) (q (w 0xb6428a84b30276 0xb412586b108e6 0x1db40968c891452 0x4ee298852f08ea) (w 0x84e109805b0131 0x5a410c854d012d 0xb4298813b0426 0x32243b68a290772))) (q (q (w 0x11cc0038005025a 0x484053834a8277 0x28ec4478063016e 0x416b86a905ce) (w 0x1c09684750276 0x29e53b887480c7 0x18e0968063087e 0x29e21f812d014d)) (q (w 0x4b405382d71241 0x36e4286806c8277 0x153c21b863b0a5a 0xc5c3b6802d0426) (w 0x322423983b908ea 0x20a16cc12d014e 0x14c5638c130a86 0xb9e04c80970236)))) (q (q (q (w 0xb641738c85183d 0x32243b683b9005a 0x11d418b8063025a 0x2b8a031c0a708e6) (w 0xb5c09d83051916 0x18e053812d00c6 0x1aa4053c0390891 0xb6629b80888277)) (q (w 0x11320fcc2d703f1 0x7e43b642e78b4a 0xd2e098832188e2 0x3204358811706c9) (w 0xd9c052868d077a 0xc8422c812d08da 0x384c359434b8696 0xc86190834b06cb))) (q (q (w 0xc8409683471045 0xbfc43a8499026a 0x21d423681350f8e 0x19fc04942ff8642) (w 0x113a17fc2ff0642 0x169456e8321874a 0xbfc21f80010d52 0xe4097434b825a)) (q (w 0x9e01380ee825f 0xd9e15b88ad0e19 0x1b21d2c2c10615 0x32221dec03900d2) (w 0xd41de43c3958a 0x113601a844e8893 0x1e2224c53b0891 0x1b46de89630a62)))))) (q (q (q (q (q (w 0x42429d80350072 0x14ec35a843b0892 0xd12236c0350072 0x3c41138cfb01d6) (w 0x225435c84a10762 0xe423683e907ce 0x8cc06880010d5a 0x3ae0558449080a)) (q (w 0x18720eec5a103b9 0x1acc35680350072 0x3ac0f681dd0002 0xda435f41dd8892) (w 0x3d429f86a71a0e 0x8cc00086ad0a76 0x3d2113c5310d72 0x89c355446d86d2))) (q (q (w 0x12c02481c507aa 0x4075876d0d66 0x8cc00481dd01a2 0x12e22480ab080a) (w 0x406c846d018d 0x31c2d08428818f 0x1acc01a853b0d6a 0x429880d101d6)) (q (w 0xe1422484050466 0x1c41d68396818f 0x77402580c701d7 0x101411984090012) (w 0x1db2025c0ab0892 0x77609680c7894e 0x48a113c43b0de1 0x159a119c03f0092)))) (q (q (q (w 0x36ac0364397828a 0xd9c15b86e880db 0xd9e0a38122856f 0x12c35484410d69) (w 0x14ec01c85371b72 0x4b4119843e8097 0x10266dc844e8467 0xd6401f8809062d)) (q (w 0xfe1d6807101d6 0x9bc25383e70211 0x25b41ee426f82aa 0x8721eec0ab13be) (w 0x14c1f3c04d035a 0x4040968c751912 0x51466783e68883 0x16ea0a2c10100a6))) (q (q (w 0x4045cf82c900ae 0x294c30280be80af 0x28a405fc0c3132a 0x13414c812708b2) (w 0xdc435643e78202 0xa9c18b82ab0832 0x31d41f3803d00b2 0xf608084b302ce)) (q (w 0x1641c18459017d 0xf6420c8525062e 0x15c0b4819b09d2 0xf407281470442) (w 0x11040ad8c0d028a 0xeec4ab81670346 0x14dc01c853f0966 0xe3c1ca83931356))))) (q (q (q (q (w 0x255c453840b0646 0x36e422b403d8096 0x12c4d58537007a 0x12c205403d8072) (w 0x1aa443086aa80af 0xf205fcdcd0d6a 0x36c29883ab0002 0xa3201ec0010006)) (q (w 0xd9c160853b017e 0x1a9c0a380010242 0xcda072c0590072 0x14ec29b80bf0966) (w 0x10e43b180e50202 0x14fc353803d01c6 0x36c062804b0072 0xf6000800301ae))) (q (q (w 0xb5c572863f02dd 0x396000808900ca 0xddc10a8a4300c9 0x1647168091011e) (w 0x1492020c1010082 0x1941c182d705a6 0x228431b8734828b 0x116451486bf0436)) (q (w 0x2fc3538539028a 0x8bc1e380390002 0x63c29e818482b7 0x4541828b1f079e) (w 0x5120c2c0030002 0x3940ad81850a6a 0x4040248059082a 0x10e40a38041078e)))) (q (q (q (w 0x1d8c21b842d0866 0x1340ce82288083 0xe4353807f177e 0x14e410d812e8093) (w 0x10cc20a822f0092 0x421c80b508b2 0xb5c1b3843715b6 0x1d8c02c81470242)) (q (w 0x12410a879c8093 0x182c16782d302d2 0x1d8c02c80410242 0x1df420280e301d2) (w 0x35c0a380db018a 0x10601e80010006 0x7ea024c1fb01f1 0x400180d7028e))) (q (q (w 0x3960e28088816b 0xc06b80b508f9 0x35c0a380f90002 0x2d602080010006) (w 0x239205fc289017d 0x390409340f9828e 0x2fc18b412f80b2 0x75c0ce82a7025e)) (q (w 0x2fe0a380c50002 0xc9c1c4886503b1 0x8bc18b834f0632 0x49c2518059078e) (w 0x1fc5df80bf0112 0x65c101818b0d4e 0x7a407c81690a8a 0xf40a380db060a))))))) (q (q (q (q (q (q (w 0x2f405d80e10082 0x400180d7016a 0x1ad425a8cec80b3 0xd441ab86ae817f) (w 0x2efc03f81b7009a 0x2fc29a822f0d4e 0x1a9c5df84a30d52 0xb0416981470002)) (q (w 0x10401e814718aa 0x2d5c000800301ae 0x2d402c8119023a 0x35c02c8b57191a) (w 0x12201ec0010006 0x244c0a38b570222 0xc06b8041007a 0x138c3d4403d8002))) (q (q (w 0x11f40a387b28083 0x400180d7007a 0x12618a80e4807b 0x1ac202cc13304d1) (w 0x21a03fc03904aa 0x10541b440878072 0x5a403e86be816b 0x16a473981fd0802)) (q (w 0x14f435c86b70d6a 0x1aa401c85330a72 0x1aac1798cb70002 0x1de03b8c7880fb) (w 0x2b0205fcc0f0a01 0x100c5d740db86b2 0x26ac0258e6481f3 0x29fa08cc4310097)))) (q (q (q (w 0x4760ef836914fa 0x30b2099c4d10499 0x10f41e24145857e 0x1a0c3e28463094a) (w 0x258a0a3c47111da 0x22408e415b982e 0x61617c8cd2823b 0x6d40d78c0f0011)) (q (w 0x104c19180a28317 0x1ec078418f83ee 0x2e20cdc76d0262 0x10ac35e40b987ae) (w 0x2bb40dc8270835f 0x1ab20dbc2fd02f6 0xe421a40f181e2 0x10cc0a480f28373))) (q (q (w 0x3d439841d7816e 0xe640f4809883f7 0x80e01c825483fb 0x2f1a10ac4431681) (w 0x8540e8421b8072 0x16c20a4c14908c2 0x746003800501fe 0xf1210ac03905cd)) (q (w 0x2b341158c170212 0x111467284a711b6 0x7dc059410982aa 0x76601c81d88167) (w 0xbc20eac03903a9 0xe40e142218072 0x8a601c82648387 0x2412117c03904d5))))) (q (q (q (q (w 0xe41f6424d8072 0x27e01c809e84ab 0x2a132c0390801 0xe467d400b8072) (w 0x9c601c861884d7 0x632146c0390799 0xe4012418d8072 0xb3e01c8424804b)) (q (w 0x10ea061c0390185 0xe403642e78072 0x14601c805080db 0x6ba113c039044d) (w 0xe423441af8072 0x6160c283d48073 0x2f7201ec0070079 0x166c10d40e581ca))) (q (q (w 0xba61d782e88437 0x7ee21c843303f5 0x113a178c375089d 0x172434642f39b9a) (w 0x113a17ec6ad0d7e 0x181432c4315811a 0x209c13443378d72 0xfc417342698d56)) (q (w 0x76425d838886af 0xbe41fb827286b3 0x1e1c2274367843e 0xe3e31d844e86e3) (w 0x1aa21c9c373089d 0x1694132415382a6 0xebe01180f6872b 0x113a1ddcc4b089d)))) (q (q (q (w 0x85435443cd827a 0xf5e3f4844e879f 0x8be4ca8ba9045d 0xf9e03d8e830d65) (w 0x10bc45b809311fd 0x128c3b4809287db 0xd9409683ed87da 0xa44640436587ce)) (q (w 0x4b40448b4108de 0xd9444780a50756 0x21c32289d087cf 0xf9c25184310d7a) (w 0x4b41b280a5111e 0x222052c0010d52 0xeac1b2cb410522 0xeae21984a3094e))) (q (q (w 0x128c17f8c070125 0x4b405283ab0866 0x22413788ca85ff 0xbfc137c4330946) (w 0x2217fc12d014a 0xeae067803d807a 0x251a1f3c5cb010d 0xf2c0b34401819e)) (q (w 0xc36107830c82cf 0x32340b44419825a 0x1aa220cc0a50832 0x10ae000842587ae) (w 0x29420c82590fb6 0x312a184c12d0612 0x106409683091636 0xc26096841917fe)))))) (q (q (q (q (q (w 0xc3e05282ff061e 0x9e067802702d1 0x21d405280cb0079 0xe9201ec2ff0612) (w 0xe960138d970392 0xc1607781950609 0x17c1258c770819 0x24057830502d2)) (q (w 0x4ac01d83a5007a 0x21d4052812d024a 0xee18782ff0612 0x3cc02fc43907ad) (w 0xb5c62580010d52 0xb4c013803d0582 0xbfc18488750076 0xee09680a5061e))) (q (q (w 0xa621b80cf0051 0x49621b83410821 0x254421c8c4b07ad 0xcc514819501e6) (w 0x4354812d024a 0xbfc1848875014a 0xf4077803d0076 0x365a019c0a5025a)) (q (w 0xb4c0e481211286 0x21d4096830f004e 0x29401982ff0612 0xcc01382d30616) (w 0x2940968875061e 0x1aa2013c2ff0612 0x4c0cc4033810e 0x17141d580f70822)))) (q (q (q (w 0x9c05b812d0872 0xbfc1848875014a 0x1aa41f386bc8027 0x21d2009c0130002) (w 0xc2400986bf03f2 0xdec047401385fe 0x14d46dc4027812e 0x8c34480908077)) (q (w 0x129c644403d825a 0x31c009812d007a 0x77201ec013025a 0x46c014408f8026) (w 0x3222014c4a91682 0x23c0678029075e 0xa6009812d007a 0x4b401484a7087d))) (q (q (w 0x2ec20040298026 0x264109821902d2 0x1d8c02e812d0046 0xa42198c89087e) (w 0x5c13b403d8026 0x10fc02e812d0122 0x2804355408f9912 0xe0c0e585251266)) (q (w 0x135435b83630382 0x1aa43b286b50a6a 0x12401e8b1f011e 0x140018a210722) (w 0x5c0338439019e 0x1a9c04c81e90032 0x8c048807500e6 0x10fc3b1805d025a))))) (q (q (q (q (w 0xa421980131912 0x4c403d80f08033 0x6401ec76d0053 0x2d0425140198026) (w 0x3c464481350866 0x641a38013025a 0x1ce03d81308093 0x4c02480230eda)) (q (w 0xa600980288047 0xa4067843301ed 0x3da014c023025a 0x4c3b68023019e) (w 0x10a2024c029025a 0x4440a0816f07e2 0x1409684c701de 0x1ad42cd843f0eda))) (q (q (w 0x8c19784030d7a 0xdec21c8759019e 0xa43b680490ec6 0xc0203ac0130032) (w 0x1ae421c86bd1896 0x1db4024842d0772 0x4c00c80291912 0x13542558776811f)) (q (w 0x9c0b1801709da 0x2ec283845f05be 0x42c29a81230d6e 0xd0c21f8023025a) (w 0xeb4357837b0872 0x322421683b90d72 0x1ad401d80030d7e 0x1d641bc85ed011e)))) (q (q (q (w 0x1d8c03a80050032 0x4c014876d0092 0x5f413a80328007 0x10e435e80cf0076) (w 0xa4009876d0092 0x1ad419784130416 0x62416d8169131e 0xc2b982590c7e)) (q (w 0x1af420a80cf087e 0x10b41dc86b90872 0xa4644876d0092 0x992001c0130032) (w 0xedc35b86a90b3e 0x1af418086b50a6a 0x32241dc86b90872 0x1afc00c8049085a))) (q (q (w 0x10fc001876d059a 0x27d200bc0130052 0xc0400b86b507fa 0xc16686bf0b96) (w 0x1af4067843f000a 0x10b41dc86b90872 0xa4644876d0092 0xa82001c0130032)) (q (w 0xf2c29a86b706aa 0xc0435a832f0826 0x33c2f986bf0b96 0x1ae41bc84390d7a) (w 0x10b41d686af0772 0x4b43ac80031912 0x10fc00c876306f6 0x4c014876d0092)))))))) (q (q (q (q (q (q (w 0x161ca86a88007 0xe5c09380bb08bd 0x7f40ec401780a6 0xd9425140198712) (w 0x92011c8b708c2 0x4c039402583ea 0x1aa423b86aa804f 0x1ec05882b702ba)) (q (w 0x9e00980270d06 0xa6a014c8db0789 0x3c4219812d042a 0xa2019c013004e) (w 0xcc35480d10f36 0x3c409a8433087a 0x9e009812d004e 0x1abc1cc8a0d09e5))) (q (q (w 0xcec00183330632 0xce21c83688053 0x1db42cf85a50d7a 0x17c3b6403b8026) (w 0x13d43e640498026 0x14d435b83550a0e 0x1ae418086b50d7e 0x4c3b684390d7a)) (q (w 0x1ad418081fa80bf 0x1db421c86bd0006 0x28b455340738026 0x21c35480730be6) (w 0x10e435e843f00be 0x10b464483b90eb2 0x4c3b6876306f2 0x70c0f4824880bf)))) (q (q (q (w 0x48c13f82ab020e 0x32c07186a900ca 0x4b402f80e901a2 0x1af435786ab087e) (w 0x1d8c1bd87590872 0x17e00980270eda 0x13ca039c1ed0815 0xec35f80c11282)) (q (w 0x1aa4357844f027a 0x102c1e5876d11ce 0xa4009802700be 0x1ab2013c0130d5a) (w 0xf3435440298026 0xeb407e80d10077 0x1db41d487630096 0xd5c00980271912))) (q (q (w 0xea43b1804b0d6a 0x4c013876d1912 0x1d66de844e80bf 0xec407881490269) (w 0x9e009802700be 0x15e455832300ad 0x103a02fc02702f1 0xacc380408f83ee)) (q (w 0x762ba801d0422 0x1a9a04bc3570d69 0x7a40ff806719da 0x2ec07080990122) (w 0x97435c40a580a6 0x28a41d986bf0b82 0x1adc015802d02d2 0x4b403885370c66))))) (q (q (q (q (w 0x1164644843f0eda 0x24065808e80e3 0xc044841d00e2 0x4b4170876d0872) (w 0x14c413340718026 0x10e421f80811452 0x4c09682e10eda 0x3441e7408180e2)) (q (w 0xc44016824b073a 0xc0388081013a 0x1db421c8c89087e 0x1c6009812d05c2) (w 0x103c18b80af077d 0x20606580b71086 0x72c05e808b062d 0x5c0b4812b187a))) (q (q (w 0x254015802d08be 0x241e180530c66 0x322421f876d025a 0x32c0c780808117) (w 0x117c0838094811f 0x2760298065072e 0x4b406880a50d51 0x2440838016814b)) (q (w 0x104419983410132 0x22c029809d014a 0xda420e808f0012 0x10fc0018071012e) (w 0x1db421c86b51912 0x4c096802705c2 0x4b4079407180ea 0x1aa2045c0b70196)))) (q (q (q (w 0x1af2024cb810092 0x22c047c43904aa 0x28a435f853b0112 0x10dc3c0408b80e2) (w 0x13c41f183d2813b 0xe0c2828279067a 0x37c35b836306aa 0x3ec04d80070972)) (q (w 0x146c10e409b8d5e 0x1f6400e80830d7e 0x14140e688550d52 0x4c1558003025a) (w 0xd441a686b28107 0xc6404d80830706 0x1aac35e84130d5e 0x3ec05780ad123a))) (q (q (w 0x48c09584330872 0xc5c045805d0102 0x9c09683fb013a 0x1c442180cb000e) (w 0x75c6444081816e 0x40c06580130102 0x9da040c0130196 0x34447385c5099a)) (q (w 0x169412640838d52 0x2b4c35e852f0106 0x116435582b30d66 0x2241448a290d7e) (w 0x17c21f80710096 0x8fc22740838026 0x8240a9408b8026 0x224041808b0b8a)))))) (q (q (q (q (q (w 0x20e038804b0d56 0x103c0e280bd01e5 0x17c21f812d01a2 0x22e09d80130102) (w 0x1a9a039c90f00e5 0x73c04dc4f5041a 0x1cc18b83830a0a 0x5a41aa825901e6)) (q (w 0xb40e386b7154e 0x24404a85350056 0x48c1198065020e 0x1abc3558027025a) (w 0x2402980710096 0x322421f80030102 0x22c041801300be 0x14d449986b680cb))) (q (q (w 0x7a40ff80670d4e 0x4b407080990122 0x14c03886ab004e 0x322400180810012) (w 0x17c21f80650176 0xaec04a40738026 0x2a9c0b4845f039a 0x10441938317153e)) (q (w 0x1c4013812d00e6 0xc040800900a6 0x2f405d80831912 0x4c02f843f00ca) (w 0xc5c0e58b5880e7 0x254015802d02d2 0x1cc0c381070122 0x20c03280bb017a)))) (q (q (q (w 0x10fc644800900a6 0xc009812d00be 0x116a016c081004e 0x4b40c3812b020e) (w 0x6ba02fcc89087e 0x17c29d80890872 0x240298071004e 0x322421f80030102)) (q (w 0x17e009802d0866 0x10fc22c8a291275 0x145c68486b680cb 0xe0c2eb80170a0a) (w 0x14c355812d00ca 0x1ada00bcc89087e 0x22429a85d70d1e 0x41c35786a7002e))) (q (q (w 0x19c1e1804500de 0xc5c3558071004e 0x10e435e842d086e 0x10fc00180810012) (w 0x4c01684331912 0x1492032c05f0556 0xe0c1aa85050136 0x22429a82330d6e)) (q (w 0x1abc644843f00a6 0x141400e406f8026 0x8cc1c1401d8026 0x1ce644843f00a6) (w 0x45402480170d4d 0x1bc00e807315b6 0x3b40e38aa70d7e 0x254357802b01d2))))) (q (q (w 0xaac032853b0122 0xc5c35e805300be 0x10fc64486ab0012 0x10cc21684370872) (w 0x4c0968081005a 0xf403880270006 0x49a00bcdf90026 0x40429b80530112)) (q (w 0x2ca00ec017025a 0x240d180ff016e 0x10fc3b680170006 0x6d415440278026) (w 0x5c21f80270202 0x2d8026 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581239),(1,14429511713),(2,819723859376611435),(5,88859811120687052400967720),(6,557135888315051691075982991500),(7,1121499123834839191),(8,136903090692231),(9,14429986849),(10,1053944570607689742),(11,14429929505),(12,3245544581513081584834207688212494),(13,128656887890123),(14,581896805163615932100939497505),(15,896319142465953906),(16,59847953079089831810809991),(17,8302003222001839505565),(18,309521886228289396471184678959),(19,1008924523292934177),(20,14428930081),(22,8670978639169466548257),(23,1139547609016713330),(24,1085491218207809689),(25,1139547609352052850),(26,1695867),(28,16711630966),(29,15436529786),(31,64080706283422559432220811),(32,1121528812796190873),(35,7084112739684669931552),(37,127008090284239),(39,118209782390931),(40,136353804632186),(42,1035875748420378638),(43,1013428677844263113),(44,132499338911799),(48,1139534413333717165),(49,1139543211910078497),(52,15436791927),(53,139104395567159),(54,16913350774),(58,16644882554),(59,1008909132612771873),(60,1080987620459077746),(61,123709487816849),(62,1121519465471008826),(63,14362296375),(67,8188272695),(68,121510464962674),(70,138554170097787),(71,977399326908063859),(73,15101305032),(75,1884275),(79,7919722575),(81,8486470661086043594866),(83,8188223543),(84,1017931176080760946),(88,105563586183201),(90,139104931954777),(92,64987621918987124745617555),(95,1121499123834781831),(96,16913268829),(97,138554573144182),(106,69521204589650608743833750),(108,102816619053134),(109,75263639108311990523805835),(114,995412080043081874),(115,39216931939441972540383522010923368584),(117,7822351843439678726283),(120,105563317993505),(122,9150666050926625734753),(124,1035947225468428422),(130,1139527816330846322),(132,9187559536325937012850),(135,1139547610023469201),(137,102816619323506),(139,139102583791803),(140,1121523315909517519),(142,9335174030109829611634),(143,136904768757913),(148,2064502),(151,507612241893141447603477659787),(152,105563586494497),(153,8523418181985845297266),(154,105563586428961),(155,846779546564911218),(156,61057211016662830317445259),(157,12214812787),(158,15436013623),(159,76473745582603230189723762),(162,5050914269026976024671812122697742),(163,9335065914028267380889),(164,123708950945945),(171,136349643186265),(173,9187491979584224264337),(174,118209782186017),(175,623994320662206793621736718368),(176,302093943761077183414962348064),(179,124256760250451),(184,9335133493863415980146),(185,1035942827086372998),(187,1121520013012082833),(191,1135033562149388407),(192,9335174018562608398450),(194,842273747042017394),(195,67707963330606158870315041),(197,8670811988390598467730),(198,252556997199629658077849288746),(200,4169446089253156413457),(201,74960485185548572250464288),(205,968379483202002977),(207,1116998272919207993),(210,614090803521236679886690058296),(213,9150666050929377591448),(215,16643997811),(217,56826413324833400894414988),(219,1121523313090568306),(220,8188125271),(221,1035927980323299356),(222,36574175471427284665638967),(232,1139513522344140947),(234,26391433527334),(237,53332488683552),(239,139104933027954),(240,1139547609687761010),(242,1892464),(243,139104664330354),(246,118211795902578),(247,7932924208295196278922),(248,67707963330605608711839777),(251,118211661160562),(256,76473745650166568704155762),(257,8187994167),(258,1139514622124163105),(259,842273745229897842),(267,53332488618016),(269,4464575984431777832985),(271,102816619585650),(272,35738154827808),(273,72543851162083700652507251),(275,1035930177064820794),(276,531455546046693414),(277,136905641074802),(278,102816350888050),(279,569520124632220564321810636822),(282,7932807100959110078600),(284,100617327632498),(285,136904701575335),(286,292766965087731744),(288,1017928977057505394),(289,9187491979582747443345),(290,8670811988389457387634),(291,1139547610761887858),(292,67706930240855147390500897),(293,64987289796530653948436616),(294,8389574753),(295,74961887183172657987985472),(297,72846267147486191104483442),(299,9335133493865563725938),(301,1080969473349263407),(304,972895731240714355),(305,9187564043226247241842),(306,68727396507755),(308,15704998006),(309,508942495779258400),(310,544988887064903712),(311,8302003213202793635954),(312,67078330433601),(317,124259109585010),(320,68726724976669),(323,118209782145048),(324,1040450275608436851),(326,942167),(328,118211527385203),(329,69521204576160153377243251),(330,1099002568255373426),(331,1139547610761625714),(334,8486344547653704286322),(338,7718363195),(346,124259378307186),(348,9335174021861613166706),(351,75264487699076176057335889),(359,7084333429812051099662),(360,1121520564580032626),(362,1139547610090455154),(364,129207449084018),(366,16711630971),(370,7121168376112922632289),(371,8188223591),(372,75264524637605817912795250),(373,8486475169637500330190),(374,292766964886405167),(375,463901001343385614),(376,136354877882483),(377,126456052007027),(379,1085473625149341856),(380,102816619225202),(381,4169401045560368422944),(382,9298023790047559802912),(384,67078330392679),(385,1099002566443196530),(387,102816619479154),(390,106114483224721),(394,138554170097782),(397,13892509751),(399,4464643552723061112888),(400,12483215475),(402,9150666050928706699302),(404,1139534415279685789),(405,1080969467443666976),(406,8486322008206566809616),(408,76171477274727327368290418),(410,626472622134709627167352127603),(411,1080943081916432416),(412,15053106167432635605024),(414,67075712827418),(418,136349642924089),(420,9150553435097082110009),(421,1139532212229529633),(425,1121520016703504534),(428,35969343523145806235688974),(430,9187491972433707212945),(431,9003065053099081228402),(432,1139547609687883890),(435,103366643867762),(436,139104932790386),(437,1139547607540146290),(438,1017931175476478066),(439,9335174026812368273522),(440,136354878636154),(441,126458199466099),(442,136354877857907),(448,563009333223710749),(451,102816619348082),(453,1121520016703529074),(454,1139528917520367730),(455,16644751482),(457,126458199490675),(464,139101174177937),(467,9334894775044410531954),(470,116562259992721),(474,124255217016946),(475,8523364138790316728434),(476,132505379938449),(477,16912957558),(478,15436791930),(480,6936818045460960821362),(481,67707483715237151939543073),(483,1080987069898670224),(484,436899747295928352),(486,15436038199),(487,1491059),(488,16711917781),(490,842273747041992818),(491,16643997751),(492,1139547610090717298),(493,1139547610493419634),(494,136903560683671),(495,1139547608613855346),(496,136904768397426),(498,1139531664957284466),(501,13893058683),(502,1013428126611669137),(503,846779546565034098),(504,1007731),(506,76473745618639723655815282),(507,6936818045460558168178),(511,15704481907),(515,134704335569011),(516,1917046),(523,1121520564311597170),(525,136349643120727),(527,1837521980254421017),(528,1135039062526771232),(529,1695790),(530,16644489338),(531,1121528263040491673),(533,16644579450),(542,132506251927705),(543,123158188490785),(547,136904701452441),(549,74961702814824861019668632),(550,1695862),(551,999542),(552,1139547611030405301),(553,9335151492319476555933),(554,53332219789341),(565,549504033309073455),(572,1139514621117661341),(573,1080899648455303200),(576,563012082338103313),(581,463918595744325646),(602,131951059410991),(626,100616656707630),(633,1892458),(640,136901748514982),(645,15503171707),(648,118209782366361),(679,139104932995244),(695,1040393640692121632),(701,508942496047685664),(708,106114952986769),(711,5313225305308541706272),(714,1139513522210095258),(729,1080987069696933920),(743,508960090113048608),(773,517507299247044817684809220232),(783,1135035755132502042),(784,1859759),(786,224853617901608),(787,3318049),(788,968376736504135827),(792,1139516820140916896),(794,3350823),(797,16644751479),(799,1135043461982617789),(802,139103321989277),(805,9187491977930661314694),(807,977343248056573984),(811,508950193299922958),(827,1035927980054863896),(831,123708548259985),(833,139103321661585),(834,8855085742450765422624),(842,9335174029561348718773),(866,508960090113040416),(916,100615582834826),(927,1139547610023583904),(938,75264118786712700137881800),(942,1139544861915750605),(945,119311441690777),(947,131951059804241),(950,123158188458017),(960,65289410557456870878118033),(963,136354878636151),(964,136353804632183),(966,136354878374007),(973,118211527385238),(985,132504104542368),(998,1892398),(1002,14362787959),(1012,16643973175),(1013,16644489335),(1018,842269349062525062),(1021,8633859946850014077069),(1043,15704998011),(1063,138553498763357),(1064,783682963769843762),(1065,481941790816600143),(1067,6494024117452704669832),(1074,8486430115490425069607),(1077,563012083009683516),(1082,123155772473377),(1088,16912228445),(1095,123155504037921),(1100,1139544860908855483),(1101,106113677393936),(1108,68727396507707),(1115,123709622509772),(1117,136904298930380),(1127,100616656593031),(1129,132506252378321),(1133,123709555318944),(1139,972895730301067417),(1140,1053909389188677711),(1142,123709823721632),(1145,10470252679),(1147,8855491110955570561071),(1165,126455515504777),(1176,106114214789265),(1177,481917598943272974),(1179,1035925232752582790),(1185,106115422724249),(1193,1925166),(1196,123708011675801),(1200,136905574064343),(1203,1035928531555958952),(1218,1080992019110232231),(1226,1035951071812313184),(1241,4169256924873861890073),(1252,1053958323832209555),(1254,562985691509030944),(1256,2064507),(1260,16644972663),(1265,127005875183751),(1266,123708816728209),(1271,1139540462862344379),(1280,1139544860908806301),(1286,58829241442374),(1299,1035941176207663182),(1300,139103053611165),(1317,131957099831405),(1318,14362271859),(1321,1080990366620901488),(1322,1139516821147566234),(1340,508960090381475872),(1343,136903762043084),(1344,136903761952921),(1349,139104932921525),(1350,1139539913106481325),(1357,1139539913106366621),(1358,136904701575337),(1359,7969754636150751019153),(1377,139104932790485),(1380,9187564044322335940742),(1382,16711819465),(1383,128655343706227),(1398,136905574113449),(1417,10469466139),(1426,15704121419),(1432,131955220553809),(1446,119311374639250),(1447,1013430876330262673),(1481,436884901942657053),(1482,132504104689837),(1502,79170139185167),(1503,113259361722383),(1508,134155586650226),(1520,1135030814645682332),(1526,968374537145409671),(1529,1974499),(1530,9298172441827256565916),(1533,15705333967),(1535,106115422920864),(1542,7969961829223346929810),(1547,123709286916241),(1554,139101174456496),(1558,58829241442318),(1559,1974318),(1562,1139547609419317416),(1564,136905372663977),(1574,15771557943),(1578,106114617516192),(1582,1080981022584717456),(1603,544971292731113504),(1604,123158188392481),(1613,508942495779250208),(1633,106114147680413),(1650,136905574064281),(1651,562985691509096480),(1653,1013428677307007121),(1654,463901001410535438),(1658,1013428677642551441),(1662,1013430876934668495),(1665,123709823328401),(1667,4612194960923368480800),(1668,486447588930183215),(1669,4612194984014454939695),(1670,9187491980133442781341),(1671,1121520016233332893),(1673,9335174031760170688701),(1674,950361788171845811),(1685,995357646566055968),(1697,8634098644228005576842),(1711,126458199982199),(1716,128657893843040),(1717,1080943078560546830),(1746,114906146398222),(1749,16913350779),(1756,1917051),(1758,16644882551),(1782,1053968764628787306),(1785,15772074103),(1788,1523835),(1802,1040449725516800150),(1822,563012082338488352),(1839,1080990362393010288),(1854,106113610784913),(1861,4169428079254035619857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573844 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x8a431382f50285 0xbbc0df81a70c72 0x1ad40b685a919da 0x13429a86a700ce) (w 0x4343b680dd0272 0x10fc0298037010a 0x93201bc4ef1912 0x14d411786b50b52)) (q (w 0x244353879b018a 0xd6c02283170a72 0xac0168225006e 0xb2416286bf02d2) (w 0xa3c096801d059a 0x6d464480530eda 0x9c08082450d52 0x7600b8013087e))) (q (q (w 0x7405e82d903e1 0x10fc01380170eda 0xc9c35a401d8026 0x1d8c18b8ced01ce) (w 0x2641c181e9032e 0x1a9c0c286a9025a 0x7c405e80670272 0xb2416281690056)) (q (w 0x1341e18089030e 0x14c08080070006 0x1db400b843f004e 0x14946d280131912) (w 0x1abc033801d0d6e 0x2240c382cd0592 0x1c001804d0786 0x322401380530202)))) (q (q (q (w 0xb6009843f002e 0xb41dc82190131 0xb1405e81690056 0x2240c381f10592) (w 0xc096804d0786 0x5c08080070eda 0x322421f802700a6 0xb1409040078026)) (q (w 0x21ac35f402d8176 0x61c15582cd0182 0x182c05e83ad0112 0x215c04882190d72) (w 0x6b402181690056 0x14c016801d0d6e 0x10fc01381011912 0x4b400b80130eda))) (q (q (w 0xeb405e860a806f 0x6e01580910036 0x2f401f8323062d 0x49c090812f0112) (w 0x11400d81690592 0x740168037000e 0x4b4013810100a6 0x322421f876d002e)) (q (w 0x6b415340078026 0xb240d980090202 0x5c001812d00b6 0x4c644843f0eda) (w 0x7615380168037 0x1afc3b6808f000d 0x4c21f8017059a 0xde0688a9e804f))))) (q (q (q (q (w 0x741f880270276 0xb40b480071912 0x4c3b6843f0202 0x7600d812d002e) (w 0x7540b682890d69 0x4b41a180370d52 0x1c0098c890eda 0x1afc2888004804f)) (q (w 0xddc0c382cd0532 0x1ae405e8027062e 0x2440f482190c16 0x10c42b86a70d6e) (w 0x740ce81b1036a 0x40401681690056 0x10fc3b68017025a 0x6c00380131912))) (q (q (w 0x5a40158234800b 0x1400480ff005a 0x1db400b8003025a 0x6c0098c89087e) (w 0x5a411b80b8800b 0x2dc3c0802b062e 0x1d8c12580ff0196 0x14029805d0012)) (q (w 0x1db421f8c890036 0x5c0018013025a 0x10cc67581348007 0x4c096819b0292) (w 0x4ea002c0290006 0x128c04483f102ba 0x4c014819b0866 0x8c0028003025a)))) (q (q (q (w 0x66c21984a711b6 0xa40018013025a 0x1628b82468007 0x1a9a003c3ff014d) (w 0x1f5422740138352 0x6e6b4844e802f 0x59a00ec2ab0441 0x6e435a4023844a)) (q (w 0xe6c2328216804f 0x189420f83388053 0x3c2014c029050a 0xae0968149169e) (w 0x53460b88ed0895 0xb6238868300f6 0x28a01bc78d089d 0x29fc1b4403d81a6))) (q (q (w 0x101413b403f800a 0xda40c083d902ea 0x1160dc86b08087 0x104420581f701ad) (w 0x77c68983608093 0x14e001807e809b 0x16e001828d0d61 0xc35885ab04d1)) (q (w 0x1ae424086be80bb 0xc6c227405f8cb2 0x19600086a907d6 0x113a037c5a50641) (w 0x46f980719bf2 0xc2c10083d680e7 0x19441385b305ae 0x29e203fc06f00e6)))))) (q (q (q (q (q (w 0x1abc35c80819102 0x196359807f00ca 0x1ac03fc7b30c61 0x23402c86aa8107) (w 0x16603980650106 0x132032c0b50d89 0x4f43f487d50112 0x1363578001013e)) (q (w 0x1ae40268d0b0d7d 0x13635586b70d5e 0x16600080590d51 0x1ce28384670701) (w 0x20e00085350355 0x409e836f0fd1 0x20a045c06f00e2 0x16435c86bf05ca))) (q (q (w 0x1acc62680390116 0x22e3f482690107 0x23e16a8d1507b1 0x14f4353853b0099) (w 0x40b8808f0966 0x136037808b0106 0x17a039c0730d71 0x1afc039868d0296)) (q (w 0x1adc02c804d0d56 0x14b4026c6b30106 0x17e16e83cc80b3 0x14bc09e805904d1) (w 0x37e4180404d809a 0x16635e86b90d6a 0x1ce25a8bbf19d9 0x15c561809319f9)))) (q (q (q (w 0x4fc1b440578862 0x1a9a041c6b1051a 0x20c02b853900e6 0x20a045c6b5021e) (w 0x2ac111405780ae 0x10c4208840b06d2 0x214c50686b10632 0x196402b86af0746)) (q (w 0x1ae435a86b7021e 0x13402c80578116 0x1ae445486be8107 0x20e041813d0d56) (w 0xdfc0b4820f0019 0x13ac60b847f07c2 0x90c4988be107a2 0x2142006c10902ee))) (q (q (w 0x2c4c299833d0046 0x19d41418007164a 0x1abc03f8155029e 0x1aac35a86bd0a62) (w 0x14b4259882700d6 0xeea003c04d0106 0x17c0038023827a 0x9a403fc535000f)) (q (w 0x6c435340838fd2 0x2460e985408117 0x1a9a04ac1e30d4d 0x74c4e440998c42) (w 0x2760e9829c8137 0x2b2204fcbed0d4d 0x74c4b340a383a6 0x29e0e9835e814b))))) (q (q (q (q (w 0x246a055c1d3126d 0x74c3fd40ad83a6 0x2ce0f786a6815f 0x1a9a05ac1d301a9) (w 0x74c16740b7874e 0x2ee3fa86a68173 0x1a9a03ec07d0d4d 0x10c353407780ee)) (q (w 0x2f662a86a68087 0x21a062c0030d61 0x132043c6bd1bf2 0x1aa404382dd00a6) (w 0x46400b404d8002 0x1fc6dc80010106 0x162003c04d000e 0x13439f85310a6a))) (q (q (w 0x16ac1dd8007025a 0x16ac1348007018a 0x162003c007018a 0x17a00bc5350a5a) (w 0x23dc00bc0170a6a 0x43c02b87cd000e 0x330a02bc04d010e 0x5dc32c8191017a)) (q (w 0x1ae435b82810d1a 0x1a3202cc6bf1496 0x292c02c814f0502 0x1c35586af0d7e) (w 0x21c0268057002e 0x1c297805e800f 0x1e00086a9010e 0x1c2026c2a50d55)))) (q (q (q (w 0x13435a4057827a 0x128c1a580b0809b 0xfa02cc12d0652 0x11d4002403f8112) (w 0x4c2002c3691502 0x111445d80f113ca 0x341c35f405980b2 0x5340bb405f8d72)) (q (w 0x4b4686802a80ff 0x20e567844e8057 0xb5404782510d29 0x23e037801704be) (w 0x15ec1558d2b06c1 0x12e21c804a817b 0x5c04787cd0965 0x2fec04740c7810e))) (q (q (w 0x1aba047c017010e 0x1ab435986b9017a 0x1bc003808f017b 0xb7402980c7010e) (w 0x2341eb408f810e 0x8e04780228197 0x8a067c0070d59 0x30453c40238a76)) (q (w 0x23c01186af01a3 0x14a011c6b30d72 0x8c00b808f011a 0x5c06380ca8047) (w 0x5c0638314811b 0x340c34286be811f 0x46404480c7019e 0x16ac35886ab027a))))))) (q (q (q (q (q (q (w 0x2340378023011e 0x19d413e815e8197 0x1aac063808f0196 0x28460640c7819e) (w 0x8ac0f683f906a6 0x128406580c7182e 0x1ac408c84310112 0x23404785ab027a)) (q (w 0x236011806f04be 0x1afa047c039010d 0x33c35c86b7004a 0x16ac358843106d2) (w 0x1bc04382dd011e 0x5c04680230d56 0x15a00bc01700ba 0x1afa00bc0170a5e))) (q (q (w 0x36f4235402384ca 0x9600386b90d5a 0x1ae202bcdbd0899 0x14ec02b405d8a5a) (w 0x1be00b86a880af 0x21e02b82dd044d 0xb7400382e70e05 0xe402b408d80ae)) (q (w 0x3142d18038811f 0xabc0c68c9a8073 0x7d40d0823d055a 0x23c72f8ded0b42) (w 0x21c2118537002e 0xb9c35a4087811a 0x23e15a8ac2811b 0xda407c80db01d5)))) (q (q (q (w 0x23e00883d9011e 0x23c20a87670b9d 0xb5411c800906d2 0x1ae43598d070d7e) (w 0x12cc04386ab0d5a 0x15c0378011000e 0x4629d84230a6e 0xa52047cb4d06d1)) (q (w 0x77c12b84b312c2 0x11aa063c53b0143 0xb740438119149a 0x1c356801100ae) (w 0x17a043c4230d72 0x1aac3568087018e 0x14dc02b80070022 0x9c06240118846))) (q (q (w 0x2bb42298478810f 0x77c1b583df088e 0xb7429d8086818f 0x46298801100ae) (w 0x1a3202bca291535 0x2a6c61a40cb9726 0x137c2e78a29082a 0x15c0b440d589ba)) (q (w 0x2a2c3278a9d0512 0x1ad4065839f01aa 0x7d422785a1149a 0x1abc1cf81610d7a) (w 0x1aac2e986b90d66 0x17c0088953019e 0x15e4a986ab019e 0x17a012cdf90049))))) (q (q (q (q (w 0x1aac29a8025017a 0x1c4a98057019e 0x1f3435a40258022 0x15e01280830b42) (w 0x18d464d828b0015 0x173c0fa8017083e 0x109c33a8d090a12 0x1af422785a1149a)) (q (w 0xe7c02b81a102c2 0x1abc35c86b30d6e 0x2b3c03786ab019e 0x2832005c011004a) (w 0x10540ab88e70632 0x9b4358839f0d8a 0x1acc35b839f0d7a 0x9403786af0d72))) (q (q (w 0x19406140578022 0x224021405f8d72 0x1f3404c845100d2 0x1acc02b805f01a2) (w 0x4401286af0d72 0x1af202bc00b00de 0x341c0b086bf017a 0x1ae43598827073e)) (q (w 0x15c35586ad0d5e 0x4400380250016 0x9605a82768017 0x15e1c5808902b5) (w 0x340a02fc3010d79 0x1c2032c67f0126 0x163c35540839b7a 0x15c02186bf019e)))) (q (q (q (w 0x12cc20b80110112 0x1bc026800b12a6 0x1ae404182dd008a 0x2efc1ac40438d6a) (w 0x7d40448057057e 0x1abc35c80690b42 0x1c46de80cf0d6a 0x10e02180110016)) (q (w 0x14d402140458f9a 0xbb2037c44f1b72 0x1ec1a2868d0562 0x2efc499407b80ca) (w 0x1ab40fa84f300f6 0x4431d86b90d56 0x1c03780430016 0xac4346406f808a))) (q (q (w 0x1fc06786ab0af6 0x2e005806f008a 0x14d406781f50029 0x1140058bbf0086) (w 0x17a005c6b90022 0x9a200ac6b51bf2 0x2c001863b0a6a 0x92200ac6b9002a)) (q (w 0x62021c0ad0156 0x5ac056804300ce 0x31435a831d025a 0xb74043800a8033) (w 0xfcc67a4043802a 0x4c42228ce51a06 0x236c18b404582ee 0x343c2228c5d159a)))))) (q (q (q (q (q (w 0x1c644813501e2 0x2c00a812d0022 0x19e3e6804280bf 0xe600a80390015) (w 0x1aaa037c5350085 0x19c00886af1a16 0x31c35f806f0d6e 0x1ae4021843f0072)) (q (w 0x2c00380150eda 0x4b4003805f008a 0x14bc005c00b002a 0x2a01cc083002b) (w 0x2241294043985e 0x10e40208024808b 0x2732012c675050e 0x339c145802903d6))) (q (q (w 0x1c42d0811d0d7e 0x1c35686ab0d66 0x9435a80110d5e 0xe400b86a90086) (w 0x13402240078016 0x2c00880070862 0xe416e83bd0072 0x14bc0134007802a)) (q (w 0xe416e8007018a 0xba46af40078016 0xf62005c8d304c6 0xa3c0034011811e) (w 0x5e1188006802b 0x1a012c2bd000d 0xb140034027858e 0xe60da80068053)))) (q (q (q (w 0x1a020c29f000d 0xb3400340438546 0x13610f8006808b 0x1a009c013000d) (w 0xb0c003405f8116 0x1be116800680cf 0x1a038c299000d 0xb2c003407b835a)) (q (w 0x21e16480068107 0x1a045c241000d 0x27400340938136 0x26e54680068133) (w 0x1a04ec2b9000d 0xb4400340ab93de 0x2d652a8006815b 0x1a061cc25000d))) (q (q (w 0x250c00340c78606 0x33e18380068197 0x1a06ac331000d 0x29c00340d78b2a) (w 0x36e5ca8006814f 0x1a06ec387000d 0x4dc00340df876e 0x38e1e0800681c3)) (q (w 0x1a073c629000d 0x226400340e987aa 0x3b61f7800681d7 0x1a023c015008d) (w 0x140400340d981b2 0x3e007800681df 0x1a079c3f5000d 0x81c00340f787ee))))) (q (q (q (q (w 0x7e00f800681f3 0x1a030c061000d 0x280400340fd840a 0x2a6054800681ff) (w 0x1a080c117000d 0x2dc003410397fe 0x41e17c8006816f 0x1f205dc0bb000d)) (q (w 0x1dc0034015802a 0x1f6099800680ef 0x1a05fc0bf000d 0x614003410b828e) (w 0x43e0c58006821b 0x1a088c113000d 0xd9c003411383a2 0x45627280ee800f))) (q (q (w 0x36e208bcdb9006d 0x1ab208cc03712a6 0x102208dc6a9190e 0x254c00d412192a6) (w 0x115436286968037 0x2241b480ff082a 0xf64037808f0d72 0x12cc17982d503be)) (q (w 0x254c6dc842312a6 0x38f40bf41238232 0x254c0368a53144e 0x1ab2091c1230846) (w 0x4640918077002a 0x544ca801a802b 0xdd40904015985e 0x38405b863e8037)))) (q (q (q (w 0x9ec04f803d0012 0x13405480c7070a 0x254c259801b01b2 0x2fc05d4077802a) (w 0x213c30f40bb8026 0x2ec074810d01f6 0x2a4045803d0796 0x1344a984b305aa)) (q (w 0x1dc04b80d9070a 0x1c419a4015802a 0x960128958807b 0x2f2203bc11b0d79) (w 0x1c603880bf8c7e 0xbaa05fc0bf0085 0x2582063c2910526 0x10c417580c707d2))) (q (q (w 0x171419f8260818f 0x10c406387550626 0x254c6dc803a818f 0x4c403f80f081f7) (w 0x5c01e804c8233 0x13940598370802f 0x36e400b80d702d2 0x17c009895301f6)) (q (w 0x3b413d8070802f 0x12cc07d801b009a 0x3a200bc01712a6 0x254c6dc801705e2) (w 0x13c1c9401781f6 0x4c05d81690222 0x3ec08a89531b72 0x3a406383928027)))))))) (q (q (q (q (q (q (q (w 0x36e400a80170026 0x30bc4a9842301f6 0x2a404a80b2802f 0x254c25980fb0036) (w 0xf600b804100be 0x1ac2020c09f0011 0x1041b8404f8692 0x6c02683b5016e)) (q (w 0x3ec00b8db90966 0x9ec05f401792a6 0x3ec00b801b009a 0x5e01e89530966) (w 0x108c06340138026 0x5400dc12106e6 0x5645fa403d802e 0x2a4218851100ae))) (q (q (w 0xb5413d810d0846 0x254c2598001007a 0x4c07d8017002a 0x4c00d804c8027) (w 0x4e07d8017002a 0x56043802902d1 0xfb2009c7cd0025 0x5e04286b31136)) (q (w 0x113a00dc1930d59 0x99435c40298a16 0x1060bd80ee807b 0x171407784e71309) (w 0x17e29a809680af 0x1fc0b58bbf0171 0x1c6000801301de 0x34c0498e1501cd)))) (q (q (q (w 0x101c007841280ff 0x2403d85bf0086 0x5a40c184cb09a6 0x15bc155869501de) (w 0x4356801300fe 0x3441e780410d72 0x58435e844f149a 0x1abc1ff86b31662)) (q (w 0xf3c00086ad00be 0x1a52007c0130d72 0x1840b48027804e 0x10c03882fc8087) (w 0x1ae4000805f0082 0x6bc00783cf0026 0xffc046805f07fe 0x3e04b852f00be))) (q (q (w 0x93c380405f8a76 0x17c04640618002 0x3e02d800f006a 0x4b443a830d02d1) (w 0x4c41ae813480b7 0x16a015c12d0056 0x4b408188751262 0x39f4065888e80b7)) (q (w 0x2f202dc12d00b6 0x14b400780130eda 0x17c3ae88ba80bf 0x17e00781df06d2) (w 0x1ae429a8c9b0349 0x4c3b6805f033e 0x5cc02440718a5a 0x326c35640498942))))) (q (q (q (q (w 0x1fe0cf832a80f7 0x3c407e81050059 0x1fa016c00f0162 0x4c038802d0a5a) (w 0x41c030407180be 0x1fe64d801280c3 0x1db403086b9068a 0xb403f4061801e)) (q (w 0x18435c86ad068a 0x17c038852d0a6a 0x18603d801280bf 0x17e02f8df30251) (w 0x1ae202ec07f00b9 0x1c29682ab0af6 0x4c007876d0d5a 0x444325407180be))) (q (q (w 0x26406e810700ae 0x4c356805d068a 0x17c038852d0a6a 0x106c18f4057801e) (w 0x1ab435a86b9068a 0x3c40bb87870d7a 0x4b400180c50162 0x14d4038852d00ae)) (q (w 0x36e41384057801e 0x17e02b840880bb 0x3c009811d0179 0x14bc23d801280e3) (w 0x1db402f85a90d6a 0x19d435686a904fa 0x1284005847a80f7 0x1fac3ea84310112)))) (q (q (q (w 0x9f4009800f0812 0x80a005c6a90cea 0x3c40bb802d1b56 0x2c09680c50162) (w 0x3c03d86ad0d52 0x10142de400b80ae 0x77c259807d01e6 0x1341c6809d005e)) (q (w 0x326c0f2407b801e 0x4c03883491b7a 0x1db4007800b009a 0x2f2038c6ad00be) (w 0x1c4034863b0a5e 0x17c3b6800f0026 0xbec155800680bf 0x1e00780130d72))) (q (q (w 0x22c1e580c111d1 0x1c6dc80d917e6 0x17c356800f0d66 0x1e00580570eda) (w 0x394129840501b9 0x14bc5f9808b04f6 0x17e007804d0222 0x37c004801d01c1)) (q (w 0x1ae40fa81110122 0x4c001800f00be 0x1c02b800b0d5a 0x1afc023844e8013) (w 0x2440208043003b 0x2a2020cdb90026 0x3c08c804117e6 0x1ac402b800b000e)))))) (q (q (q (q (q (w 0x36e4004838f0012 0x29c047400780ae 0x13400981df005e 0x1a004c07b001e) (w 0x14ec003400b8a6e 0x117407f81ba8083 0x11ac4ca83c908b2 0x36e41b484150d5a)) (q (w 0xe1406c81df0142 0x10435c8013000e 0x182021c00f0016 0x1c1c280d9033e) (w 0x14c435c8043001e 0x86c35e4043800e 0x16401640478d6a 0x4a016c0430eda))) (q (q (w 0x1b433b86a91366 0x3c003838501b2 0xb435686b90016 0x2e00385310082) (w 0x1afc014821b0d69 0x46435e87890cea 0xc062876d0d52 0x364009802d0016)) (q (w 0x1e0078007070a 0x40401f852d0355 0x1c000800f0a6a 0x2d447980488017) (w 0x2ac28b84fd116e 0x14d400086450112 0x2c00780070202 0x3c04483608017)))) (q (q (q (w 0xa46dc842a8053 0x2c003810100ce 0x2c29684208017 0x1ad400b80728053) (w 0x429686a90026 0xa42468535000e 0x196444d800c805b 0x1abc35a86b91d16)) (q (w 0x123429a800b0026 0x14b401686b10052 0x19d2006c007001e 0x1ac429a8013008e) (w 0x4354800d005a 0x2c040400d800e 0x2efc0a240298d5e 0x1abc00980170112))) (q (q (w 0xf200bc00f0a5e 0x1ae401480170faa 0x2c00086b70d7e 0x5e003852f001a) (w 0x36ac00380010075 0x5e006800b002e 0x4014c7eb00d9 0x5c006800b000e)) (q (w 0x2a006c53b0017 0x3409e844f006a 0x2e00380010d52 0x435489d100a5) (w 0x1c00580030202 0x2e0818588800f 0x2f2006c00f06d1 0x108400780130a6e))))) (q (q (q (q (w 0x1ae4009801b0a6e 0x14441ee802e802f 0x3c026800704e6 0x1acc08380f48037) (w 0x3c00b801b0a6a 0x58c08682e28037 0x3dc052810f02ca 0x9cc07780c9019a)) (q (w 0x3c02680070026 0x6c210402d8a6a 0x3c00b80d9070a 0x274403a40178a5a) (w 0x1c222800c8037 0x19640f98077001b 0x5c0038683005f 0x37cc09480130d5a))) (q (q (w 0x122c027826a806b 0x1ae432c83a3001a 0x2ef412d86ad0d6a 0x13400386830a6a) (w 0xd406c80170a5a 0x6a006c013001e 0xd40068535005a 0x1c0078004801b)) (q (w 0x145403185f2800b 0x1acc0de86b4802f 0x5c35c86ad0a6a 0x2c402280050d7a) (w 0x3406286a9001e 0x31435485ab0252 0x1ca40034005801a 0x43401c8273002f)))) (q (q (q (w 0x15200dc00f009a 0x343c3578bbd0732 0x4c015853502ee 0x6c00280c5025a) (w 0xae007800d0162 0x1ad40b681490649 0x1421e802b0a6a 0xc058801b0d52)) (q (w 0x1c0078013001a 0x1bc0198010800b 0x36003800f05aa 0x12c6dc87d508d5) (w 0x140038013017a 0x6e35c86ad001e 0x1f5402580810d5d 0x1ae400d86bf04ca))) (q (q (w 0x1435b86b3000e 0x12cc006401b8a5e 0x1adc35c8023000a 0x8e35a85a9000a) (w 0x8c036806b0a9d 0x1aa400d86b50b52 0x1402e401b800a 0x1af435487e90d5a)) (q (w 0xa600280288047 0x1ac200dc01b0045 0x1c2888009003a 0x3c0028db9009a) (w 0x1ae459881608013 0x744ec844e803b 0x3c06c83850d7a 0x1ab435980090026))))))) (q (q (q (q (q (w 0x26002801b1b72 0x113c00dc0051b71 0x2406286a90b56 0x3e400f8020803b) (w 0x38c1b68d43002e 0x1c022811301c2 0x1346448003000a 0x3c00480b1003a)) (q (w 0x3c0db80d48007 0x5c00c80ce802f 0x2bc06c8007119e 0x14009801d021a) (w 0x24644800f0162 0x5407b40038006 0x169c35a827313c6 0x2405880c5000e))) (q (q (w 0xc007801d009a 0xe0028db9089e 0x4c341802f0d59 0x30b2004c003000e) (w 0x12c15f86af177e 0x14bc22787d500f2 0x4c0038065001e 0x1aa435b8029079a)) (q (w 0xc002801b0012 0x16ac085806c8013 0x4b406280b10d52 0x14003800f0012) (w 0x8ec04840098006 0x3bc08f80cd0146 0x1c009844504e6 0x3c06c8385009a)))) (q (q (q (w 0x1342888006802b 0x546dc838f001e 0xe00280030012 0x13141be8a8107b5) (w 0x7840418011052e 0x2bb405381690066 0x1c00981df004e 0x1092002c535001e)) (q (w 0x14bc00285351b72 0xcb2002c0030002 0xc646b588650cae 0x30c0cb8195069e) (w 0x145c0b48763062e 0x2ac04d83e503ce 0xf1c35c82d901d6 0x40400780010a5a))) (q (q (w 0xc1d08013177e 0x45a004c005000e 0x140048091023a 0x3c08080010026) (w 0x3401b40058006 0x14ec2598db90002 0x1600180050a6e 0x1c00181510015)) (q (w 0x2e00284208013 0x14001805b0841 0x76c359400d8a5a 0x36c0b48c39082a) (w 0x1c06580ad109e 0x2c29784b3000a 0xdc006800f0006 0x140068dab0002))))) (q (q (w 0x16c001800b0a5e 0xcdc359400b8006 0x32c002884f0012 0xc02d8003000e) (w 0x14298800a800b 0x9bc08089d0800b 0x1c007800502aa 0xc417b40098006)) (q (w 0xc002802502aa 0x424028400b800e 0x55413780090016 0x4003800f000a) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h79 h92 h95 h109 h119 h123 h128 h184
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2573844 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1212,(R Z2195 u171 171),(R u63 Z3239 63)⟩,⟨(R Z351 u79 79),Z1402,(R u63 (R u45 Z2385 45) 63),Z3931⟩,⟨Z652,(R Z1632 u160 160),(R u119 Z2742 119),Z4070⟩,⟨Z961,(R u98 Z1950 98),Z2994,Z961⟩⟩,⟨⟨Z139,Z1232,Z2240,Z3317⟩,⟨(R u65 Z434 65),(R Z1494 u95 95),(R (R Z2482 u111 111) u128 128),Z3957⟩,⟨Z718,Z1766,Z2799,Z4118⟩,⟨Z1038,Z2020,(R u63 Z3029 63),Z1038⟩⟩,⟨⟨(R u65 Z231 65),Z1280,Z2266,Z3633⟩,⟨(R Z509 u66 66),Z1529,(R (R Z2619 u55 55) u179 179),Z4017⟩,⟨Z797,(R u98 Z1829 98),(R u119 Z2855 119),Z4157⟩,⟨(R u82 Z1103 82),Z2057,(R (R (R Z3120 u92 92) u123 123) u128 128),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z294 u66 66),Z1343,(R u45 Z2339 45),Z3903⟩,⟨Z593,Z1551,Z2690,Z4046⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1903 u97 97) u109 109),Z2946,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u119 Z1162 119),(R (R Z2116 u97 97) u109 109),(R Z3200 u190 190),(R u119 Z1162 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1216,Z2211,(R u63 Z3246 63)⟩,⟨(R Z378 u136 136),Z1410,(R u63 (R u45 Z2396 45) 63),Z3938⟩,⟨(R (R Z668 u79 79) u109 109),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2756,Z4076⟩,⟨(R Z969 u81 81),(R (R Z1982 u55 55) u167 167),Z3003,(R Z969 u81 81)⟩⟩,⟨⟨Z176,Z1242,Z2250,Z3488⟩,⟨(R u65 Z446 65),(R (R Z1499 u95 95) u125 125),(R Z2487 u128 128),(R (R Z3964 u15 15) u79 79)⟩,⟨Z722,Z1781,(R Z2804 u114 114),Z4122⟩,⟨Z1051,Z2041,(R u63 Z3036 63),Z1051⟩⟩,⟨⟨(R u65 Z238 65),(R Z1286 u81 81),Z2271,Z3756⟩,⟨Z541,Z1534,Z2624,Z4025⟩,⟨Z816,(R u98 Z1839 98),(R u119 Z2889 119),Z4161⟩,⟨(R u82 Z1114 82),Z2062,(R u63 Z3126 63),(R u82 Z1114 82)⟩⟩,⟨⟨Z307,(R Z1366 u155 155),Z2367,Z3912⟩,⟨Z600,(R u63 Z1562 63),(R Z2694 u114 114),Z4050⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1912 34),(R (R Z2959 u123 123) u125 125),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1182,(R u98 Z2151 98),Z3222,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1223,(R (R Z2221 u111 111) u123 123),(R u63 Z3267 63)⟩,⟨Z401,(R Z1469 u157 157),(R Z2456 u176 176),Z3944⟩,⟨Z703,(R u98 Z1735 98),Z2769,Z4105⟩,⟨(R u82 Z999 82),(R u119 Z1994 119),(R Z3013 u114 114),(R u82 Z999 82)⟩⟩,⟨⟨(R Z189 u66 66),Z1262,Z2255,Z3498⟩,⟨(R u65 Z452 65),Z1503,Z2525,(R (R Z3970 u15 15) u79 79)⟩,⟨Z789,(R Z1794 u97 97),(R u127 (R u119 Z2840 119) 127),Z4137⟩,⟨Z1063,Z2046,Z3081,Z1063⟩⟩,⟨⟨Z263,(R u82 Z1319 82),(R (R u45 Z2297 45) u173 173),Z3866⟩,⟨Z548,Z1539,(R u119 Z2633 119),Z4033⟩,⟨Z820,Z1852,Z2901,Z4165⟩,⟨Z1126,(R u45 Z2083 45),(R u63 (R u45 Z3136 45) 63),Z1126⟩⟩,⟨⟨Z330,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2371,Z3917⟩,⟨Z613,Z1606,(R (R Z2721 u55 55) u181 181),Z4059⟩,⟨(R Z938 u17 17),(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125),(R Z938 u17 17)⟩,⟨Z1188,(R u98 Z2158 98),(R (R Z3226 u125 125) u128 128),Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1227,Z2230,(R u63 Z3271 63)⟩,⟨Z405,Z1478,Z2472,Z3950⟩,⟨Z714,Z1746,Z2788,Z4111⟩,⟨(R u82 Z1012 82),Z2011,(R u63 Z3019 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1268,Z2259,Z3524⟩,⟨Z489,Z1515,Z2594,(R (R Z3977 u15 15) u79 79)⟩,⟨Z793,(R u34 Z1803 34),(R u127 (R u119 Z2847 119) 127),Z4153⟩,⟨(R Z1072 u81 81),Z2053,(R Z3096 u188 188),(R Z1072 u81 81)⟩⟩,⟨⟨Z282,(R u82 Z1332 82),Z2329,(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z560 u79 79),Z1545,Z2652,Z4039⟩,⟨(R Z824 u79 79),Z1882,(R Z2933 u185 185),(R Z824 u79 79)⟩,⟨(R (R Z1154 u55 55) u151 151),Z2106,(R u63 (R u45 Z3140 45) 63),(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨Z342,(R (R Z1393 u95 95) u123 123),(R Z2377 u109 109),Z3924⟩,⟨(R Z617 u92 92),(R Z1628 u160 160),(R u119 Z2727 119),Z4063⟩,⟨Z951,(R u98 Z1943 98),Z2969,Z951⟩,⟨Z1200,Z2166,(R u63 Z3233 63),Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1213,Z2198,(R u63 Z3240 63)⟩,⟨(R Z352 u79 79),Z1404,(R u63 Z2388 63),Z3934⟩,⟨(R Z665 u79 79),Z1646,(R Z2751 u125 125),Z4073⟩,⟨Z963,Z1955,Z2995,Z963⟩⟩,⟨⟨Z172,Z1233,Z2241,Z3324⟩,⟨(R u65 Z437 65),(R (R Z1495 u95 95) u125 125),(R (R Z2484 u111 111) u128 128),Z3959⟩,⟨Z719,Z1777,(R Z2800 u114 114),Z4119⟩,⟨Z1039,Z2021,(R u63 Z3030 63),Z1039⟩⟩,⟨⟨(R u65 Z232 65),(R Z1282 u81 81),Z2267,Z3641⟩,⟨(R Z510 u66 66),Z1530,(R (R Z2620 u55 55) u179 179),Z4018⟩,⟨(R Z798 u15 15),(R u98 Z1836 98),Z2859,Z4158⟩,⟨(R u82 Z1107 82),Z2058,(R (R Z3121 u92 92) u123 123),(R u82 Z1107 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1356,Z2341,Z3906⟩,⟨Z595,Z1552,Z2691,Z4047⟩,⟨(R u82 Z906 82),(R (R Z1904 u97 97) u109 109),Z2947,(R u82 Z906 82)⟩,⟨(R u119 Z1168 119),(R u34 Z2122 34),(R Z3201 u190 190),(R u119 Z1168 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1217,(R (R Z2217 u111 111) u123 123),(R (R u63 (R Z3247 u55 55) 63) u191 191)⟩,⟨Z391,Z1411,(R u63 Z2399 63),Z3939⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1656 u95 95) u128 128),Z2757,Z4077⟩,⟨Z970,(R (R Z1983 u55 55) u167 167),Z3004,Z970⟩⟩,⟨⟨Z184,Z1248,Z2252,Z3489⟩,⟨(R u65 Z447 65),Z1500,Z2488,(R (R Z3965 u15 15) u79 79)⟩,⟨Z723,Z1789,(R Z2805 u114 114),Z4123⟩,⟨Z1052,Z2042,(R u63 Z3037 63),Z1052⟩⟩,⟨⟨(R u65 Z239 65),Z1288,Z2273,Z3773⟩,⟨Z542,Z1535,(R u119 Z2627 119),Z4029⟩,⟨Z817,(R u98 Z1840 98),(R u119 Z2891 119),Z4162⟩,⟨(R u82 Z1115 82),Z2064,(R u63 (R u45 Z3127 45) 63),(R u82 Z1115 82)⟩⟩,⟨⟨Z310,(R Z1367 u155 155),Z2368,Z3913⟩,⟨Z604,(R u63 Z1566 63),(R Z2696 u114 114),Z4053⟩,⟨Z917,(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125),Z917⟩,⟨Z1184,(R u98 Z2152 98),Z3223,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1224,(R (R Z2222 u111 111) u123 123),(R u63 Z3268 63)⟩,⟨Z402,(R Z1470 u157 157),(R Z2458 u176 176),Z3945⟩,⟨Z706,(R u98 Z1736 98),(R Z2779 u50 50),Z4108⟩,⟨(R u82 Z1000 82),(R u119 Z1996 119),(R Z3015 u114 114),(R u82 Z1000 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1264,Z2256,Z3500⟩,⟨Z455,Z1504,(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3972 u15 15) u79 79)⟩,⟨Z790,(R Z1795 u97 97),(R u127 (R u119 Z2841 119) 127),Z4138⟩,⟨Z1064,Z2047,(R Z3092 u188 188),Z1064⟩⟩,⟨⟨Z275,(R u82 Z1322 82),(R (R u45 Z2299 45) u173 173),Z3868⟩,⟨Z554,Z1540,(R u119 Z2639 119),Z4034⟩,⟨Z821,(R u45 Z1854 45),(R Z2911 u128 128),Z4166⟩,⟨Z1129,(R Z2088 u33 33),(R u63 Z3137 63),Z1129⟩⟩,⟨⟨Z332,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2374,Z3918⟩,⟨(R Z614 u92 92),Z1609,(R (R Z2722 u55 55) u181 181),Z4060⟩,⟨(R Z941 u17 17),(R u98 Z1937 98),Z2965,(R Z941 u17 17)⟩,⟨Z1190,(R u98 Z2160 98),(R (R Z3227 u125 125) u128 128),Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1228,Z2233,(R u63 Z3272 63)⟩,⟨Z406,Z1479,Z2474,Z3952⟩,⟨Z715,Z1752,Z2793,Z4112⟩,⟨(R Z1021 u92 92),Z2013,(R u63 Z3023 63),(R Z1021 u92 92)⟩⟩,⟨⟨(R u65 Z225 65),Z1273,Z2261,Z3559⟩,⟨Z497,Z1516,Z2614,(R (R Z3978 u15 15) u79 79)⟩,⟨Z794,(R u98 Z1826 98),(R u127 (R u119 Z2849 119) 127),Z4154⟩,⟨(R Z1074 u81 81),Z2054,Z3111,(R Z1074 u81 81)⟩⟩,⟨⟨Z287,(R u82 Z1334 82),(R u45 Z2332 45),Z3900⟩,⟨(R Z564 u79 79),Z1546,Z2678,Z4041⟩,⟨(R Z825 u79 79),Z1888,(R Z2934 u185 185),(R Z825 u79 79)⟩,⟨(R (R Z1155 u55 55) u151 151),(R (R Z2111 u97 97) u109 109),Z3177,(R (R Z1155 u55 55) u151 151)⟩⟩,⟨⟨Z345,Z1397,(R Z2378 u109 109),Z3925⟩,⟨Z618,(R Z1629 u160 160),(R u119 Z2729 119),Z4064⟩,⟨Z952,(R u98 Z1944 98),Z2977,Z952⟩,⟨Z1202,Z2170,(R u63 Z3235 63),Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1214,Z2200,(R u63 Z3242 63)⟩,⟨Z353,Z1406,(R u63 Z2390 63),Z3935⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1653 u92 92) u95 95),Z2753,Z4074⟩,⟨(R Z964 u81 81),Z1958,Z2997,(R Z964 u81 81)⟩⟩,⟨⟨Z173,Z1235,Z2242,Z3328⟩,⟨(R u65 Z440 65),(R (R Z1496 u95 95) u125 125),(R (R Z2485 u111 111) u128 128),Z3960⟩,⟨Z720,Z1779,(R Z2801 u114 114),Z4120⟩,⟨(R Z1044 u17 17),Z2031,(R u63 Z3031 63),(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1283 u81 81),Z2268,Z3704⟩,⟨Z512,Z1532,(R u119 Z2621 119),Z4019⟩,⟨Z814,(R u98 Z1837 98),Z2874,Z4159⟩,⟨(R u82 Z1109 82),Z2060,(R (R (R Z3122 u92 92) u123 123) u128 128),(R u82 Z1109 82)⟩⟩,⟨⟨(R Z299 u66 66),(R Z1363 u155 155),Z2343,Z3907⟩,⟨Z596,(R u63 Z1557 63),Z2692,Z4048⟩,⟨(R u82 Z907 82),Z1905,Z2948,(R u82 Z907 82)⟩,⟨(R u119 Z1174 119),(R u98 Z2145 98),Z3220,(R u119 Z1174 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1218,(R Z2218 u111 111),(R u63 Z3265 63)⟩,⟨Z398,Z1413,Z2435,(R (R Z3940 u15 15) u79 79)⟩,⟨Z671,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2767,Z4078⟩,⟨(R u18 Z972 18),(R u119 Z1987 119),Z3007,(R u18 Z972 18)⟩⟩,⟨⟨Z185,Z1251,Z2253,Z3493⟩,⟨(R u65 Z449 65),Z1501,Z2499,(R (R Z3966 u15 15) u79 79)⟩,⟨Z777,Z1790,(R u127 (R u119 Z2834 119) 127),Z4135⟩,⟨Z1057,Z2044,Z3071,Z1057⟩⟩,⟨⟨Z244,(R u18 Z1297 18),Z2275,Z3774⟩,⟨Z546,Z1536,Z2630,Z4030⟩,⟨Z818,(R u98 Z1841 98),(R u119 Z2892 119),Z4163⟩,⟨(R u82 Z1120 82),(R u45 Z2070 45),(R u63 Z3128 63),(R u82 Z1120 82)⟩⟩,⟨⟨Z319,Z1381,Z2369,Z3914⟩,⟨Z606,(R u63 Z1568 63),(R Z2699 u114 114),Z4054⟩,⟨Z935,(R Z1929 u166 166),(R (R Z2961 u123 123) u125 125),Z935⟩,⟨Z1185,(R u98 Z2154 98),(R (R Z3224 u125 125) u128 128),Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1225,Z2223,(R u63 Z3269 63)⟩,⟨Z403,(R Z1471 u157 157),(R Z2459 u176 176),Z3946⟩,⟨Z707,(R u98 Z1739 98),Z2781,Z4109⟩,⟨(R u82 Z1008 82),(R u119 Z2003 119),(R Z3016 u114 114),(R u82 Z1008 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1265,Z2257,Z3506⟩,⟨Z471,Z1506,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3975 u15 15) u79 79)⟩,⟨Z791,(R Z1796 u97 97),(R u127 (R u119 Z2843 119) 127),Z4139⟩,⟨Z1069,Z2051,(R Z3093 u188 188),Z1069⟩⟩,⟨⟨Z276,(R u82 Z1323 82),(R (R u45 Z2300 45) u173 173),Z3895⟩,⟨Z558,Z1541,(R Z2644 u123 123),Z4035⟩,⟨Z822,(R u45 Z1866 45),Z2912,Z4167⟩,⟨(R (R Z1151 u55 55) u151 151),Z2093,(R u63 (R u45 Z3138 45) 63),(R (R Z1151 u55 55) u151 151)⟩⟩,⟨⟨Z333,(R (R Z1391 u92 92) u123 123),Z2375,(R (R Z3919 u15 15) u79 79)⟩,⟨(R Z615 u92 92),Z1623,(R (R Z2724 u55 55) u181 181),Z4061⟩,⟨Z948,(R u98 Z1938 98),Z2966,Z948⟩,⟨Z1191,(R u98 Z2161 98),(R Z3229 u128 128),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1230,Z2235,(R u63 Z3273 63)⟩,⟨(R u1 Z420 1),Z1481,Z2476,Z3955⟩,⟨Z716,Z1763,Z2794,Z4113⟩,⟨Z1023,Z2016,(R u63 Z3024 63),Z1023⟩⟩,⟨⟨(R u65 Z226 65),Z1274,Z2262,Z3613⟩,⟨Z498,Z1527,(R (R Z2615 u55 55) u179 179),(R (R Z3979 u15 15) u79 79)⟩,⟨Z795,(R u98 Z1827 98),(R u127 (R u119 Z2850 119) 127),Z4155⟩,⟨(R Z1075 u81 81),Z2055,(R (R Z3118 u123 123) u128 128),(R Z1075 u81 81)⟩⟩,⟨⟨Z288,(R Z1337 u92 92),(R u45 Z2333 45),Z3901⟩,⟨Z565,Z1547,Z2681,Z4044⟩,⟨(R Z826 u79 79),(R (R Z1899 u97 97) u109 109),(R Z2935 u185 185),(R Z826 u79 79)⟩,⟨Z1156,(R (R Z2112 u97 97) u109 109),(R Z3198 u190 190),Z1156⟩⟩,⟨⟨(R Z347 u79 79),Z1400,(R Z2379 u109 109),Z3928⟩,⟨(R u45 Z628 45),(R Z1630 u160 160),(R u119 Z2730 119),Z4067⟩,⟨Z953,(R u98 Z1948 98),Z2978,Z953⟩,⟨Z1210,(R Z2191 u171 171),(R u63 Z3236 63),Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1215,Z2205,(R u63 Z3243 63)⟩,⟨(R Z377 u136 136),Z1407,(R u63 (R u45 Z2394 45) 63),Z3936⟩,⟨(R (R Z667 u79 79) u109 109),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2755,Z4075⟩,⟨(R Z966 u81 81),(R (R Z1979 u55 55) u167 167),Z2998,(R Z966 u81 81)⟩⟩,⟨⟨Z175,Z1239,Z2245,Z3473⟩,⟨(R u65 Z443 65),(R (R Z1497 u95 95) u125 125),(R (R Z2486 u111 111) u128 128),(R (R Z3963 u15 15) u79 79)⟩,⟨Z721,Z1780,(R Z2802 u114 114),Z4121⟩,⟨(R Z1048 u17 17),Z2039,(R u63 Z3035 63),(R Z1048 u17 17)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1285 u81 81),Z2269,Z3726⟩,⟨Z522,Z1533,Z2623,Z4022⟩,⟨Z815,(R u98 Z1838 98),(R u119 Z2888 119),Z4160⟩,⟨(R u82 Z1113 82),Z2061,(R u63 Z3125 63),(R u82 Z1113 82)⟩⟩,⟨⟨Z300,(R Z1364 u155 155),Z2345,Z3909⟩,⟨Z598,(R u63 Z1560 63),Z2693,Z4049⟩,⟨(R u82 Z910 82),(R u34 Z1911 34),Z2958,(R u82 Z910 82)⟩,⟨(R Z1176 u95 95),(R u98 Z2148 98),Z3221,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1222,(R (R Z2219 u111 111) u123 123),(R u63 Z3266 63)⟩,⟨Z400,Z1447,Z2450,Z3943⟩,⟨Z701,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2768,Z4103⟩,⟨(R u82 Z997 82),(R u119 Z1990 119),Z3010,(R u82 Z997 82)⟩⟩,⟨⟨Z187,(R Z1260 u17 17),Z2254,Z3496⟩,⟨(R u65 Z450 65),Z1502,(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z3969 u15 15) u79 79)⟩,⟨Z788,Z1792,(R u127 (R u119 Z2837 119) 127),Z4136⟩,⟨Z1058,Z2045,Z3074,Z1058⟩⟩,⟨⟨Z261,(R Z1311 u154 154),(R u45 Z2281 45),Z3817⟩,⟨Z547,Z1538,(R u119 Z2632 119),Z4032⟩,⟨Z819,Z1850,(R u119 Z2895 119),Z4164⟩,⟨(R u82 Z1121 82),(R u45 Z2076 45),(R u63 Z3135 63),(R u82 Z1121 82)⟩⟩,⟨⟨Z329,(R (R Z1388 u92 92) u95 95),Z2370,Z3916⟩,⟨(R Z612 u92 92),(R u63 Z1571 63),Z2700,Z4056⟩,⟨Z937,(R u98 Z1932 98),(R Z2962 u123 123),Z937⟩,⟨Z1187,(R u98 Z2157 98),(R (R Z3225 u125 125) u128 128),Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1226,Z2229,(R u63 Z3270 63)⟩,⟨Z404,(R Z1473 u157 157),(R Z2460 u176 176),Z3949⟩,⟨Z713,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2787,Z4110⟩,⟨(R u82 Z1009 82),(R Z2006 u111 111),(R Z3017 u114 114),(R u82 Z1009 82)⟩⟩,⟨⟨Z194,Z1267,Z2258,Z3517⟩,⟨Z486,Z1510,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3976 u15 15) u79 79)⟩,⟨Z792,Z1799,(R u127 (R u119 Z2846 119) 127),Z4140⟩,⟨(R Z1071 u81 81),Z2052,(R Z3094 u188 188),(R Z1071 u81 81)⟩⟩,⟨⟨Z281,(R u82 Z1331 82),(R (R u45 Z2302 45) u173 173),Z3896⟩,⟨(R Z559 u79 79),Z1542,Z2647,Z4038⟩,⟨Z823,(R u45 Z1867 45),Z2919,Z823⟩,⟨(R (R Z1153 u55 55) u151 151),Z2094,(R u63 Z3139 63),(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨Z336,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2376 u109 109),Z3923⟩,⟨(R Z616 u92 92),(R Z1627 u160 160),(R (R Z2726 u55 55) u181 181),Z4062⟩,⟨Z949,(R u98 Z1942 98),Z2968,Z949⟩,⟨Z1192,(R u98 Z2163 98),(R u63 Z3232 63),Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1231,Z2236,(R u63 Z3274 63)⟩,⟨(R u1 Z426 1),Z1490,Z2479,Z3956⟩,⟨Z717,Z1765,Z2795,Z4115⟩,⟨Z1027,Z2019,(R u63 Z3025 63),Z1027⟩⟩,⟨⟨(R u65 Z227 65),Z1277,Z2265,Z3632⟩,⟨(R Z507 u66 66),Z1528,(R (R Z2616 u55 55) u179 179),(R (R Z3980 u15 15) u79 79)⟩,⟨Z796,(R u98 Z1828 98),(R u127 (R u119 Z2852 119) 127),Z4156⟩,⟨(R u18 Z1077 18),Z2056,(R (R (R Z3119 u92 92) u123 123) u128 128),(R u18 Z1077 18)⟩⟩,⟨⟨Z293,Z1341,(R u45 Z2338 45),Z3902⟩,⟨Z585,Z1548,Z2682,Z4045⟩,⟨(R Z827 u79 79),(R (R Z1900 u97 97) u109 109),(R Z2938 u185 185),(R Z827 u79 79)⟩,⟨(R u119 Z1159 119),(R (R Z2115 u97 97) u109 109),(R Z3199 u190 190),(R u119 Z1159 119)⟩⟩,⟨⟨(R Z350 u79 79),Z1401,(R Z2380 u109 109),Z3929⟩,⟨Z650,(R Z1631 u160 160),(R u119 Z2739 119),Z4068⟩,⟨Z960,(R u98 Z1949 98),Z2992,Z960⟩,⟨Z1211,(R Z2193 u171 171),(R u63 Z3237 63),Z1211⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
