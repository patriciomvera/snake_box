import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2014703 : Store4 := (node (node (node (node (node (lf 90119) (lf 132503030849709) (lf 68725718605853) (lf 3244381)) (node (lf 113811198697607) (lf 12550815914) (lf 136905372803273) (lf 85772107743256)) (node (lf 17044376608779) (lf 15906480331) (lf 139104933028021) (lf 126457662455886)) (node (lf 12081004712) (lf 6241820693) (lf 3522841) (lf 12081004712))) (node (node (lf 10134610055) (lf 63225610002451) (lf 1794263) (lf 3244397)) (node (lf 5570256915) (lf 696397) (lf 139104127393965) (lf 113260167282716)) (node (lf 102814874558603) (lf 12322920480632667160590) (lf 8255332443) (lf 133055537627226)) (node (lf 1035927981128999046) (lf 1540278906820018198) (lf 3359023) (lf 1035927981128999046))) (node (node (lf 5033385995) (lf 7852236853) (lf 23757471843) (lf 3424633)) (node (lf 954862087250813074) (lf 1035941177416278150) (lf 132506990739664) (lf 1294366)) (node (lf 10478164998020038557708) (lf 132505178595529) (lf 1007727) (lf 138554706460786)) (node (lf 96218878664843) (lf 136903762043093) (lf 3522875) (lf 96218878664843))) (node (node (lf 43431850270727) (lf 1499289) (lf 1908841) (lf 3539327)) (node (lf 87421443301523) (lf 15638143177) (lf 134156727894194) (lf 1490998)) (node (lf 10805829787) (lf 12470512451469814947858) (lf 3293443) (lf 10805829787)) (node (lf 61026049810447) (lf 67626072694811) (lf 3440975) (lf 61026049810447)))) (node (node (node (lf 1204363) (lf 11879702673) (lf 6241755165) (lf 3440993)) (node (lf 1187857) (lf 68723570860061) (lf 1117024664621465768) (lf 102264782405656)) (node (lf 50029725442059) (lf 15906480269) (lf 2039929) (lf 136353267253326)) (node (lf 56628540203047) (lf 16443416787) (lf 3522845) (lf 56628540203047))) (node (node (lf 13356032135) (lf 102816485367955) (lf 1761439) (lf 3441009)) (node (lf 10403111059) (lf 1745101) (lf 7584211023) (lf 1277980)) (node (lf 102815008776331) (lf 1712209) (lf 68727732084829) (lf 131956831289446)) (node (lf 1384615) (lf 972895731106496662) (lf 3522863) (lf 1384615))) (node (node (lf 11476885643) (lf 2007221) (lf 57731273252903) (lf 3187075)) (node (lf 30238247673875) (lf 7047028807) (lf 1085497268139327664) (lf 138549069316126)) (node (lf 990879889489084564) (lf 132505178546321) (lf 8658067577) (lf 990879889489084564)) (node (lf 102266125508746) (lf 136903762026649) (lf 3195205) (lf 102266125508746))) (node (node (lf 25840603750411) (lf 2039989) (lf 66527500755017) (lf 95667175669776)) (node (lf 118209782145159) (lf 50033081278475) (lf 68727597867123) (lf 138550679928886)) (node (lf 720663361889681550) (lf 133605092909203) (lf 3482023) (lf 720663361889681550)) (node (lf 97318524510375) (lf 12765696388745191309338) (lf 3162451) (lf 97318524510375)))) (node (node (node (lf 2617319431) (lf 132503030833297) (lf 139103053766861) (lf 3539297)) (node (lf 114909770817679) (lf 4228341807) (lf 1941613) (lf 126454038577176)) (node (lf 50029859659787) (lf 44535523139599) (lf 136905641238745) (lf 1753174)) (node (lf 127005338443943) (lf 16443482325) (lf 3473695) (lf 127005338443943))) (node (node (lf 40133852274697) (lf 133602945163411) (lf 1585337443753328720) (lf 3539313)) (node (lf 14161436819) (lf 56630687948871) (lf 7449731119) (lf 138548935098396)) (node (lf 8043618172539877081226) (lf 5436465169) (lf 114852675792889672121417788) (lf 1966192)) (node (lf 15637815465) (lf 8120901719) (lf 3359031) (lf 15637815465))) (node (node (lf 95118293049483) (lf 1396149973036711958) (lf 128108608643239) (lf 3416479)) (node (lf 47830836387863) (lf 5436416009) (lf 13651140117479000129618) (lf 126455514972206)) (node (lf 1302559) (lf 1080978823360086160) (lf 1056889) (lf 1302559)) (node (lf 11879686315) (lf 1117012018828214424) (lf 3342661) (lf 11879686315))) (node (node (lf 43432789794823) (lf 2039961) (lf 13282160193960348811304) (lf 117657408552976)) (node (lf 1261056275853262868) (lf 119860593516682) (lf 13724918087124272185396) (lf 126456320278586)) (node (lf 88521223381137) (lf 1744981) (lf 3244301) (lf 88521223381137)) (node (lf 96768768688270) (lf 121510733373595) (lf 3408215) (lf 96768768688270)))) (node (node (node (lf 4764852231) (lf 1466419) (lf 1135028616763703500) (lf 3424615)) (node (lf 3422724115) (lf 4228243487) (lf 1639378441399271468) (lf 138548666662936)) (node (lf 87421711769747) (lf 61028197523471) (lf 136905574121688) (lf 138552827412566)) (node (lf 127005338427527) (lf 48934106587159) (lf 3309861) (lf 127005338427527))) (node (node (lf 1006739467) (lf 1089973376486105234) (lf 193522637144144) (lf 3309941)) (node (lf 10182981059645553156114) (lf 118210990497927) (lf 111225898279995991999184944) (lf 113260301500446)) (node (lf 51131384569877) (lf 7583965201) (lf 16980476124) (lf 133057014022256)) (node (lf 32438747504683) (lf 5973385241) (lf 3522871) (lf 32438747504683))) (node (node (lf 1171471) (lf 12282388631) (lf 127558852821158) (lf 3408255)) (node (lf 47832446984211) (lf 14027399367) (lf 134706483716275) (lf 113261912113206)) (node (lf 1288063580369010702) (lf 50033483997203) (lf 3195139) (lf 1288063580369010702)) (node (lf 15906250925) (lf 51133398278171) (lf 3424585) (lf 15906250925))) (node (node (lf 96217938927759) (lf 94905178124558541550665754) (lf 132506789404841) (lf 131951059927056)) (node (lf 14563942553) (lf 5436448781) (lf 136905641320661) (lf 136351925076026)) (node (lf 725166411895472272) (lf 5704933397) (lf 3293461) (lf 725166411895472272)) (node (lf 62125695688721) (lf 6241869909) (lf 3359067) (lf 62125695688721))))) (node (node (node (node (lf 141838208024582) (lf 11879702697) (lf 8389369941) (lf 3318163)) (node (lf 113811198828687) (lf 12550815898) (lf 136905372803241) (lf 86871619387416)) (node (lf 32437673631771) (lf 14832771277) (lf 1135043461982863540) (lf 1687630)) (node (lf 1368103) (lf 7852433429) (lf 3244315) (lf 1368103))) (node (node (lf 11208351879) (lf 11289920813158069854226) (lf 1794255) (lf 3309933)) (node (lf 5570453523) (lf 178126521466952) (lf 131957301805228) (lf 117658213859356)) (node (lf 120407060603019) (lf 14027448463) (lf 8255332411) (lf 136354072559706)) (node (lf 7046832169) (lf 14564384979) (lf 3440943) (lf 7046832169))) (node (node (lf 10403045515) (lf 1482931) (lf 1884387) (lf 3449251)) (node (lf 954862087519248530) (lf 1646665) (lf 132506990739632) (lf 131951999451166)) (node (lf 121506840682651) (lf 114912858284177) (lf 1007679) (lf 138555109113976)) (node (lf 102815948431499) (lf 119311441764505) (lf 3350935) (lf 102815948431499))) (node (node (lf 25840603766799) (lf 2039991) (lf 66528037642343) (lf 83572547584016)) (node (lf 118207768879239) (lf 15638012041) (lf 134156727763122) (lf 131953610063926)) (node (lf 10805829775) (lf 12470512453668838203410) (lf 3326211) (lf 10805829775)) (node (lf 91277957943850287122169870) (lf 67626072629275) (lf 3457359) (lf 91277957943850287122169870)))) (node (node (node (lf 9799024774) (lf 16174686383) (lf 8389369885) (lf 3473761)) (node (lf 26939175837705) (lf 68723570810909) (lf 1080992019110232232) (lf 113259898847256)) (node (lf 50031738724379) (lf 8707854109071898132620) (lf 1693423836756607080) (lf 138552290541646)) (node (lf 10847144912192706764806) (lf 14295916693) (lf 3359007) (lf 10847144912192706764806))) (node (node (lf 7305658333200028598407) (lf 133603213615283) (lf 1695903) (lf 3457393)) (node (lf 12013723795) (lf 14228750536) (lf 7584210991) (lf 131951865233436)) (node (lf 120409073901723) (lf 5436465229) (lf 68727329235005) (lf 133056342933606)) (node (lf 15637749927) (lf 1777753) (lf 3162419) (lf 15637749927))) (node (node (lf 13624369291) (lf 1499191) (lf 13208364209916567142438) (lf 3219847)) (node (lf 47830433718291) (lf 4899528713) (lf 1990771) (lf 100067235512366)) (node (lf 990879889489084556) (lf 1080978823360118984) (lf 8658067569) (lf 990879889489084556)) (node (lf 1417261) (lf 136903761928345) (lf 3227973) (lf 1417261))) (node (node (lf 43432789794827) (lf 16711590041) (lf 66528037642313) (lf 100065222246416)) (node (lf 6715326495144419672198) (lf 1486230763086635018) (lf 66528306159701) (lf 113262180548666)) (node (lf 10805829789) (lf 133605361344659) (lf 3514795) (lf 10805829789)) (node (lf 97318524510351) (lf 14832853203) (lf 3277139) (lf 97318524510351)))) (node (node (node (lf 4764803079) (lf 11879653521) (lf 139103053766813) (lf 3309923)) (node (lf 7674638247921714299016) (lf 4228341791) (lf 68727060930637) (lf 1245208)) (node (lf 50031738740763) (lf 61028331806791) (lf 16712114409) (lf 131955757547606)) (node (lf 127004935774343) (lf 14832803989) (lf 3490079) (lf 127004935774343))) (node (node (lf 756688309946753158) (lf 133603213598867) (lf 193520221225040) (lf 3391859)) (node (lf 15944596496403) (lf 47834057990151) (lf 1974385) (lf 95668115193886)) (node (lf 1286173) (lf 62127843434513) (lf 139104664527069) (lf 1982578)) (node (lf 1384585) (lf 5973401625) (lf 3408183) (lf 1384585))) (node (node (lf 95118293082253) (lf 1396149973036613654) (lf 128108608413863) (lf 3539325)) (node (lf 30238247673863) (lf 7047159881) (lf 13651140117478999998514) (lf 1425454)) (node (lf 17044242358287) (lf 1728595) (lf 1056881) (lf 17044242358287)) (node (lf 11611234445) (lf 1794139) (lf 3162439) (lf 11611234445))) (node (node (lf 43433863667727) (lf 1116992775226982552) (lf 13282196222757367775272) (lf 119856431841296)) (node (lf 1261056275853262856) (lf 5436448843) (lf 13724936101522781667380) (lf 1523770)) (node (lf 10805813401) (lf 5973385299) (lf 3522833) (lf 10805813401)) (node (lf 96768768655502) (lf 14698569883) (lf 3424599) (lf 96768768655502)))) (node (node (node (lf 2617434119) (lf 32439284441139) (lf 995415378645057692) (lf 3457383)) (node (lf 1812127763) (lf 1450145) (lf 139104396091597) (lf 86871887822876)) (node (lf 102815008792731) (lf 12322920481182758551622) (lf 8389615731) (lf 126458467762266)) (node (lf 127005875298439) (lf 1540279456911474758) (lf 3326245) (lf 127005875298439))) (node (node (lf 2885787659) (lf 1482805) (lf 1585337443753328720) (lf 3342709)) (node (lf 86321931657363) (lf 127008023109831) (lf 111225898279995991998988336) (lf 117658348077086)) (node (lf 10478164980977407000588) (lf 101553901283135817486237712) (lf 1056891) (lf 136355548954736)) (node (lf 32438747488267) (lf 8120901705) (lf 3359035) (lf 32438747488267))) (node (node (lf 17043571204107) (lf 100617260679318) (lf 1044962122311188646) (lf 3441023)) (node (lf 30238650327047) (lf 15638012103) (lf 134706483585203) (lf 117659958689846)) (node (lf 1288063580368977934) (lf 63228026216531) (lf 3227907) (lf 1288063580368977934)) (node (lf 15906218125) (lf 67626206978123) (lf 3162443) (lf 15906218125))) (node (node (lf 113811198713999) (lf 94905178124558541550600218) (lf 136904835915977) (lf 133050571571216)) (node (lf 7969714099905612644488) (lf 7315628109) (lf 136905641320629) (lf 138550948364346)) (node (lf 160532187676712) (lf 6241853525) (lf 3375385) (lf 160532187676712)) (node (lf 62125695639569) (lf 6241869901) (lf 3391835) (lf 62125695639569))))) (node (node (node (node (lf 1138823) (lf 97318524493969) (lf 6241820701) (lf 3375457)) (node (lf 7600770206283894702214) (lf 12550750362) (lf 132506789159081) (lf 95667712540696)) (node (lf 50029859676187) (lf 15906513101) (lf 1117027414004367540) (lf 131955220676686)) (node (lf 30239724216359) (lf 14564368595) (lf 3326235) (lf 30239724216359))) (node (node (lf 13355835527) (lf 11289920815357093109778) (lf 1794207) (lf 3285391)) (node (lf 10403094675) (lf 1679561) (lf 138554371571884) (lf 119857237147676)) (node (lf 120409073885339) (lf 13893165199) (lf 8255135803) (lf 138553095848026)) (node (lf 7046766601) (lf 14430134471) (lf 3457327) (lf 7046766601))) (node (node (lf 11476787339) (lf 12148170901) (lf 1982691) (lf 3506553)) (node (lf 1237015) (lf 5436416071) (lf 132506990543024) (lf 133051511095326)) (node (lf 121506572230805) (lf 132505178595473) (lf 909375) (lf 121506572230805)) (node (lf 102816082649227) (lf 136903762043081) (lf 3547567) (lf 102816082649227))) (node (node (lf 43432789811215) (lf 16711606425) (lf 62129454243913) (lf 85771570872336)) (node (lf 100615985488019) (lf 8560262142083443769480) (lf 133605831098546) (lf 133053121708086)) (node (lf 10671579287) (lf 133605092925651) (lf 3350935) (lf 10671579287)) (node (lf 91277957943850287122137102) (lf 12765696388745191374922) (lf 3490127) (lf 91277957943850287122137102)))) (node (node (node (lf 1105927) (lf 11879686289) (lf 105181121517887267174711324) (lf 3490145)) (node (lf 10035389090457605750792) (lf 68723570745373) (lf 1117020816129196200) (lf 117657945423896)) (node (lf 50029859659795) (lf 1695823) (lf 1693423836756607064) (lf 119861129461846)) (node (lf 100617059377319) (lf 14832836821) (lf 3408159) (lf 100617059377319))) (node (node (lf 13745036271623) (lf 102816619585683) (lf 119861130412190) (lf 3482023)) (node (lf 12013756563) (lf 1630279) (lf 7449927759) (lf 133051376877596)) (node (lf 120409073868947) (lf 5436465225) (lf 114852675792889672658419804) (lf 136354877866086)) (node (lf 1450153) (lf 5973401685) (lf 3309875) (lf 1450153))) (node (node (lf 13624500363) (lf 11437260579116744491030) (lf 13208364209366475784230) (lf 3375485)) (node (lf 17044108140551) (lf 5973352521) (lf 67627817787443) (lf 102266258800686)) (node (lf 990878240020267148) (lf 941365585509941392) (lf 1056893) (lf 990878240020267148)) (node (lf 7315365933) (lf 1117012018962530456) (lf 3260741) (lf 7315365933))) (node (node (lf 43433863536651) (lf 1384601) (lf 66528037642281) (lf 102264245534736)) (node (lf 1253401) (lf 113263389532298) (lf 68727597867061) (lf 117660227125306)) (node (lf 10805829785) (lf 981902380739747986) (lf 3547567) (lf 10805829785)) (node (lf 96218744414351) (lf 14832853147) (lf 3342675) (lf 96218744414351)))) (node (node (node (lf 1543626759) (lf 16174686377) (lf 139103053717661) (lf 3342691)) (node (lf 1543675923) (lf 4228309039) (lf 68727060930605) (lf 131951596797976)) (node (lf 50031738707987) (lf 61028331806735) (lf 16712114393) (lf 133055269191766)) (node (lf 100617059360903) (lf 16443416725) (lf 3522847) (lf 100617059360903))) (node (node (lf 900812294652502150) (lf 837769598330101906) (lf 193522637176920) (lf 3424627)) (node (lf 29139004497941) (lf 12027736546106405347334) (lf 62129722695729) (lf 100066161770526)) (node (lf 33537051025429) (lf 5436448785) (lf 16980541676) (lf 2031736)) (node (lf 1908905) (lf 66526426882073) (lf 3424567) (lf 1908905))) (node (node (lf 918820095555379338) (lf 11437260579116744491030) (lf 127008828350631) (lf 3359103)) (node (lf 47832447000599) (lf 7047028745) (lf 13651140116928103333938) (lf 131953073193006)) (node (lf 1288046537603203086) (lf 50033618231379) (lf 3162371) (lf 1288046537603203086)) (node (lf 15906218155) (lf 51133398278219) (lf 3211591) (lf 15906218155))) (node (node (lf 96216999387275) (lf 1531963) (lf 136905372803303) (lf 126453501706256)) (node (lf 1261056275853246472) (lf 6241755211) (lf 13724936103172250435636) (lf 131953878499386)) (node (lf 10805813393) (lf 6241820755) (lf 3178773) (lf 10805813393)) (node (lf 96218677297294) (lf 990912328639266970) (lf 3490135) (lf 96218677297294)))) (node (node (node (lf 4764917767) (lf 32439284424723) (lf 1135028616763703452) (lf 3211625)) (node (lf 5570224147) (lf 1441952) (lf 139104396091565) (lf 100066027552796)) (node (lf 102814874558611) (lf 12322920481182758551566) (lf 8389615707) (lf 1785946)) (node (lf 819750800968704134) (lf 1540279456911474710) (lf 3211559) (lf 819750800968704134))) (node (node (lf 1812062219) (lf 3557187605) (lf 1859683) (lf 3252619)) (node (lf 99516339658901) (lf 127008023044231) (lf 111225898279995991730552880) (lf 119857371365406)) (node (lf 10478164998020038606868) (lf 132505178595533) (lf 1056879) (lf 138554572243056)) (node (lf 1342097980676988938) (lf 5973286937) (lf 3391803) (lf 1342097980676988938))) (node (node (lf 43431850270731) (lf 1499317) (lf 127558852591782) (lf 3473791)) (node (lf 47832447049751) (lf 14564335817) (lf 133605898215603) (lf 119858981978166)) (node (lf 10551816850382935736334) (lf 50033618214931) (lf 3260675) (lf 10551816850382935736334)) (node (lf 1062946280693907596) (lf 51133398212635) (lf 3342667) (lf 1062946280693907596))) (node (node (lf 113811198697611) (lf 94905178124557991190806554) (lf 136904835915945) (lf 136349106503696)) (node (lf 1269787) (lf 7315496973) (lf 139104664576213) (lf 117661569302606)) (node (lf 1417385) (lf 7852466261) (lf 3424537) (lf 1417385)) (node (lf 11879702701) (lf 8389369947) (lf 3490139) (lf 11879702701))))) (node (node (node (node (lf 1204359) (lf 132503030849705) (lf 8389369933) (lf 3408225)) (node (lf 7600842263877932630150) (lf 68723570860077) (lf 136904835670185) (lf 100065759117336)) (node (lf 50029725442067) (lf 15906611405) (lf 1135043461982617780) (lf 133054732320846)) (node (lf 30239724199943) (lf 14832804051) (lf 3490077) (lf 30239724199943))) (node (node (lf 11208417415) (lf 102816619602099) (lf 1761487) (lf 3375473)) (node (lf 12013707411) (lf 1745097) (lf 7584211047) (lf 126454307012636)) (node (lf 102815008776339) (lf 936862535504150670) (lf 2072701) (lf 1884262)) (node (lf 11879653543) (lf 14430134423) (lf 3506479) (lf 11879653543))) (node (node (lf 13624270987) (lf 16443154611) (lf 1892455) (lf 3539321)) (node (lf 17044108140563) (lf 5973286983) (lf 132506722107568) (lf 136350046027806)) (node (lf 720662262378037388) (lf 132505178579089) (lf 1720445434587889726) (lf 720662262378037388)) (node (lf 95669055742090) (lf 136903762043033) (lf 3178821) (lf 95669055742090))) (node (node (lf 43433863553039) (lf 1482905) (lf 62129454243881) (lf 86871082516496)) (node (lf 118209782145171) (lf 50033081294923) (lf 2007157) (lf 136351656640566)) (node (lf 10671579279) (lf 133605361377491) (lf 3449251) (lf 10671579279)) (node (lf 91277957943849737030778894) (lf 12765696388745191374874) (lf 3211601) (lf 91277957943849737030778894)))) (node (node (node (lf 1006706695) (lf 16174686381) (lf 139103053766869) (lf 3514795)) (node (lf 88520417992845) (lf 4228341815) (lf 1117024664621220008) (lf 119856968712216)) (node (lf 32437673615371) (lf 61028331806795) (lf 1693423836756508760) (lf 126458199326806)) (node (lf 96218610196615) (lf 16443449557) (lf 3440927) (lf 96218610196615))) (node (node (lf 22541666230281) (lf 133603213631667) (lf 6241853521) (lf 3506545)) (node (lf 14161240211) (lf 47834058006599) (lf 7449927727) (lf 136349911810076)) (node (lf 8043492070650799079562) (lf 7583965263) (lf 114852675792889672658288700) (lf 138553901154406)) (node (lf 11879653513) (lf 5973401673) (lf 3326259) (lf 11879653513))) (node (node (lf 9887797121270329483274) (lf 1396149973036711974) (lf 128108608643271) (lf 3391869)) (node (lf 30238650343447) (lf 7047094345) (lf 64329148424243) (lf 119858445107246)) (node (lf 990879889489035404) (lf 1080978823360118928) (lf 8658034801) (lf 990879889489035404)) (node (lf 7315234829) (lf 1117012018962432152) (lf 3293509) (lf 7315234829))) (node (node (lf 25840603750407) (lf 2039977) (lf 62129453998121) (lf 113259361976336)) (node (lf 10330573011789929414664) (lf 119860459298954) (lf 68727329169461) (lf 119859250413626)) (node (lf 10805829777) (lf 1089988771796639890) (lf 3383707) (lf 10805829777)) (node (lf 96768768688294) (lf 121510733439131) (lf 3359063) (lf 96768768688294)))) (node (node (node (lf 2617368583) (lf 16174686353) (lf 139103053652125) (lf 3359079)) (node (lf 1812111379) (lf 4228309023) (lf 1639371844329504812) (lf 136349643374616)) (node (lf 85232590957988797898440714) (lf 61028197556239) (lf 16712016089) (lf 136353804124246)) (node (lf 127005875364007) (lf 1761367) (lf 3178789) (lf 127005875364007))) (node (node (lf 1138699) (lf 1089971177462849682) (lf 193522637176912) (lf 3506547)) (node (lf 46731190542357) (lf 127008023060679) (lf 111225898279995991999184976) (lf 102265185058846)) (node (lf 51129237069845) (lf 5436416017) (lf 16980541660) (lf 2064508)) (node (lf 1400875) (lf 8120901717) (lf 3506487) (lf 1400875))) (node (node (lf 918828892453707914) (lf 12282388647) (lf 127558852821190) (lf 3383707)) (node (lf 30238650327059) (lf 99135754527527676485877768) (lf 134706483716307) (lf 102266795671606)) (node (lf 1288063580369010710) (lf 63228026200147) (lf 3187075) (lf 1288063580369010710)) (node (lf 11879686285) (lf 67626206978131) (lf 3342663) (lf 11879686285))) (node (node (lf 96216999387271) (lf 67623924949019) (lf 132506789404873) (lf 1179664)) (node (lf 10805780631) (lf 6241787981) (lf 139104933028083) (lf 133053390143546)) (node (lf 10805780625) (lf 7852433491) (lf 3277077) (lf 10805780625)) (node (lf 1450033) (lf 1810525) (lf 3539287) (lf 1450033)))) (node (node (node (lf 11208302727) (lf 63225878470707) (lf 1135028616763637916) (lf 3309929)) (node (lf 3422773267) (lf 630857) (lf 132507057627309) (lf 102265050841116)) (node (lf 120407060603027) (lf 12322920481182758518798) (lf 8389615675) (lf 131956025983066)) (node (lf 1035927981531660455) (lf 1540279456911376406) (lf 3326251) (lf 1035927981531660455))) (node (node (lf 5033287691) (lf 7852171315) (lf 23757373539) (lf 3375481)) (node (lf 117108525703317) (lf 963883583378350214) (lf 132507057856721) (lf 126454441230366)) (node (lf 10478164998020038606860) (lf 114912858316945) (lf 1056831) (lf 136355683172466)) (node (lf 102816082665643) (lf 8120901657) (lf 3506491) (lf 102816082665643))) (node (node (lf 17043571204103) (lf 1499305) (lf 127008761233574) (lf 3506559)) (node (lf 47832446984199) (lf 15638077641) (lf 134156727894226) (lf 126456051843126)) (node (lf 88521357615247) (lf 63228026183699) (lf 3285391) (lf 88521357615247)) (node (lf 1433647) (lf 67626206978075) (lf 3359055) (lf 1433647))) (node (node (lf 96217938911367) (lf 102816351084699) (lf 128108608430249) (lf 138548129792016)) (node (lf 17044376608787) (lf 14832738507) (lf 139104664576181) (lf 119860592590926)) (node (lf 1482925) (lf 7852499029) (lf 3490073) (lf 1482925)) (node (lf 97318524526737) (lf 6241869853) (lf 3539291) (lf 97318524526737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1625384a90e01 0x1d1e39484ab0da1 0x1d1c25384af0da9 0x185e32b86168e8f) (w 0x168a2c5c6570b15 0xefc34845a38c86 0x1a523a5c4630e93 0x1cb23a6c73b077e)) (q (w 0x3f414147498e92 0x1d4632186408e9f 0x18a632086430c51 0x18fa2d0c6570b41) (w 0x190c30447538b16 0x10e43abc6410eab 0x18123adc50d0eb3 0x1d7e0ad875d8b16))) (q (q (w 0x1d862b786550a8d 0x18123b1c6570c7d 0x195c32a47658cae 0x151c3b4c6050ecf) (w 0x16ea3b6c4390ed7 0x15a430d45bb8cae 0x1d9e3b3863e8c37 0x123a3b1c7630b61)) (q (w 0xd0c155476f8356 0xc2c155433f867e 0x1dc62b685948687 0x12642e5863d0c41) (w 0xffc35544998546 0x197c2a346218e3e 0x151c2b686608ee7 0x18b42c845958b2a)))) (q (q (q (w 0xce421c47758b4a 0x1de608981588eef 0x16aa3bdc2330015 0x92428345ab8c92) (w 0x1dfe10084c28efb 0x1e0614b80cf02b5 0x14d23c1c2430469 0x13dc271478583aa)) (q (w 0x157c2e682a28f0f 0x173613381808abf 0x181a3c4c1c50015 0x18323c5c64f0ca2) (w 0x18b42f1478d8c1e 0x179630785e48f1f 0x159c2da47918b4e 0x1e563ae84368f27))) (q (q (w 0x2a3cbc28f0d6d 0x17e23ccc11d0242 0x1e76302879b8cae 0x1e7e377851d0df5) (w 0x16342dec6510b79 0x15bc30284368f43 0x15942e8456f8bf2 0x151a2fcc59b0546)) (q (w 0x76414e465b8cb6 0x17323d2c5390f47 0x176c17547a784da 0x176e15185c70aae) (w 0x16c23d4c5690b49 0x86413c47ab8cae 0x1ebe2b585b68f5b 0x17ca3d8c59304a6))))) (q (q (q (q (w 0x1ed62c787b38c86 0x195c2f747b7873e 0x163a3dcc63f0bdf 0x18b432e47bb8f26) (w 0x16a22d2c5470b4a 0x1ecc2f045a98ada 0x7c22f0c31f073e 0x7f414e462d8382)) (q (w 0x1efe20882aa8f7b 0x1f0636d83b10dcd 0x193a3e1c5ef0c09 0x15ac2c947c58ca2) (w 0x15ac30684368b27 0x1f1e10181808ad7 0x7c23e4c1fd0301 0x171c15147cb8106))) (q (q (w 0x1f3e13681808f9b 0x1f4625584af08e1 0x15960bd85650b35 0x10ea2cdc04303e9) (w 0x10ee32085670c12 0xa02320c2030f91 0x2a3e9c2830092 0x18123eac129024e)) (q (w 0x13dc27045a18b42 0x177e32b85de8faf 0x1f6618f86578c0a 0x19442fd47db886e) (w 0x17c61f385f10fbb 0x16423efc4f70a31 0x154436347e18f1e 0x64423c845c8fc7)))) (q (q (q (w 0x1f9e2a886e68fcb 0xa722d1c5a30b69 0x1edc0ad45b5841e 0x1bcc292871c8fd3) (w 0x1acc14986cc8fd7 0xa6414886b68d9b 0x178435c46cd8d9a 0x65c22e45e18d76)) (q (w 0x1cac1ad871a8fdb 0x1b1411786b68fdf 0x1fc6364851b0a3e 0x1bf23f9c4630895) (w 0x17cc2f1839f063e 0x163c2c885670ad2 0xa122b3c5e102b6 0x30a2cdc1c50b36))) (q (q (w 0x2960528393028a 0x30e37e84ad0e1d 0x12320a2c5510e59 0xe4e26284c305be) (w 0x7ca2f0c4a70e61 0x197a2f1c18d0406 0x16540ad465f8c1e 0x154c2a8873a8feb)) (q (w 0xb7417084c68fef 0x15a62b4862a8ff3 0x18ae39884ab0da5 0x1fee0be817f04e5) (w 0x1ff614280ad046d 0x190c31a47ff8502 0x130c18284a48c6b 0x62438d4801898e)))))) (q (q (q (q (q (w 0x86414048038dba 0x18fc2874805836e 0x202615284a4900f 0x79a405c2430505) (w 0x19242aa45a38b46 0x5ec0018597101b 0x13ae275850c901f 0x18ca408c3bf0a19)) (q (w 0x155400146338ca2 0x1d8c28745558aae 0x7440e4455784a6 0xaaa3b1c1f503e6) (w 0x15b42e043418682 0xefc21d88108adb 0x17060c4844c8877 0x130c26282df0699))) (q (q (w 0x20563ab850e9027 0x1efa40bc4630a1d 0x71c142440f881e 0x206612385368f7f) (w 0xfdc40dc4e70a6d 0x207e2318730903b 0x1b4a410c21f04f1 0x139c29a482383e2)) (q (w 0x209e1c88538904b 0x17a62e386490bd1 0x143a414c4e90e15 0x190c30c482b88c2) (w 0x13140d8848c8c33 0xed4286482d8982 0x14640da848a905f 0xc40685c68917)))) (q (q (q (w 0xc401685c78546 0x3c407980b70166 0x86c10e880e901b 0xa740d68272843b) (w 0x20c6117825a901f 0x1c3a2fcc5f902f5 0xaa420f48338312 0x183c317441d883a)) (q (w 0x20d61c884de883f 0x20de29d83b30869 0x121e24383c50a31 0x19aa41cc1b50a31) (w 0xe7241dc6cb00c6 0x10d241ec1570f6a 0x21060ab883f8eba 0x9ea421c0d102ad))) (q (q (w 0x8bc27248458512 0x212612e8640908f 0x1432425c6510b19 0x13a43b3c5470ece) (w 0x213e3b58434909b 0xf94428c7dd0cb1 0x214e2a683fd0a8e 0x171a42ac02f01e5)) (q (w 0x117242bc2e705d2 0x56a42cc2df05b2 0x141242dc2510f76 0x129242ec24709b6) (w 0x4ac141485f860e 0x218e10a84c290c3 0xcbc18e86570861 0x11d426348658952))))) (q (q (q (q (w 0xe7c3e1843890cf 0x44c149815690d3 0x17ee42585fa90d7 0x212e1ae83550b8d) (w 0x131c26081d910bd 0x130c24f82aa90bf 0x91c140486d8ff2 0x21c63ae843890df)) (q (w 0x194198887382b2 0xa4c081815690eb 0x1d663ac850e90ef 0x21ee2318879877e) (w 0x21f61f3879d0869 0xbac2b185c30bb9 0x107c30642eb8006 0x177611784e0883f))) (q (q (w 0x183621c86570635 0x9423d7c7af0be9 0x1d5421a487f8f76 0x1ed40ad45f38be6) (w 0x55a3dac39d0eab 0xcbc25b488190e2 0x22161ff884e9107 0xa5c06e87b702ad)) (q (w 0x221e19684388f6f 0x17d2444c3bf0869 0xe7c32fc5470cbe 0x223632c85469117) (w 0x1962447c3fd109d 0x14b42a3864f0ca2 0x17462e882a28c9f 0x223a328c2970d95)))) (q (q (q (w 0x1d942d846598a3a 0x12fe25f85188b63 0x10c2447c78b0a59 0x17d232ac6550eca) (w 0xa5c44545f58c1e 0x15b4330476581ba 0x224e2a3827d1123 0x16e2314c629096d)) (q (w 0x94433085b98b8a 0x1d740ac48958a8e 0x12ea44cc437112f 0x8bc365489b865e) (w 0x55a366c6cd052e 0x180c31c489d81ba 0x227e15184f30b9e 0x11f4450c1a908b1))) (q (q (w 0x172e2e582a29147 0x1dbe22b876f08bd 0xfa2452c4750a31 0x1f0c21848a78226) (w 0x173c15148a9873e 0x22ae28e85468b9f 0x137c27282470a0d 0x22162928884915b)) (q (w 0xa8a32ac6550a8d 0x22be1b185e98bd2 0x17f23ecc7d90871 0x22442a345fd8c1e) (w 0x22c606e82509123 0x9e2366c6cd0d65 0x194435948919122 0x22ac3b484368ca3))))))) (q (q (q (q (q (q (w 0x21441f346b387fa 0x11d426047698a8e 0x22ae032815890a3 0x1dda408c5511021) (w 0xa5c44e48b38aa6 0x21962a98864913b 0x10ea429c51d10a5 0xa5c42d443b8aa2)) (q (w 0x21ee2a8887a90b7 0xa2b0c5610005 0x156400145638ac6 0x156e2ad80028ab3) (w 0x5ea001c55d0005 0x16640bd455d8b2e 0xa8e2e482a282f7 0x151a16bc5d905ad))) (q (q (w 0x19742a345978cc2 0x15f6321857c8a8f 0x15fa16bc64305ad 0x183c2c3457f8c1e) (w 0x15ce2e285728b0f 0x16222c0c5c50b01 0x19242e945898b8a 0x156632585588b33)) (q (w 0x156a151c64b0545 0x18f42e5455b8c7a 0xe31280028b8b 0x15822bcc6030af1) (w 0x180c2e745618c06 0x16162e185848b93 0x16ba2cfc5c30b3d 0x170c2b145af8b86)))) (q (q (q (w 0x170e1c4885c8ac7 0x1aca2e5c54d0cb1 0x123426345cf8a9a 0x20b425281d902fa) (w 0x174e12c8782894b 0x71a2ecc3070989 0x12409746038092 0x2bc141460f8506)) (q (w 0x18f62b085ac8c4b 0x190e28687b90739 0x2272324c5b904a1 0x126c416464b820a) (w 0x19761c388348cb3 0xe26270838909c9 0x2292330c7e102b1 0x1f7444646b389f2))) (q (q (w 0x1f86058836c8f73 0x60241ac50709c5 0xd4c271485d841e 0xccc330831c916b) (w 0x414421466180ca 0x22e623a885e916f 0x55a45dc0d11079 0x190a45ec7730b26)) (q (w 0x9bc0c0464381aa 0xe72460c269117f 0x8c00548c381aa 0xed406887b4918b) (w 0x125c2e48622918f 0x124c2fc41cd839a 0x10041f34497892a 0x86414145f9820a))))) (q (q (q (q (w 0x17a41b0462381fa 0x12a419786548bd3 0x105420b82aa8cab 0x23262908772882b) (w 0x232e15b847708ad 0x1312466c2170539 0xadc22b48cf842e 0xb6c16c84c091a3)) (q (w 0x131416f84c28983 0x234e10b84c685bf 0x235627e836509bd 0x158a46bc4ff09c1) (w 0xc7c18d803f002a 0x2741b185ed11b3 0x60246dc39b073e 0x180420648dd8426))) (q (q (w 0x1e2c21a440d8b8a 0x1162300c52f0b8b 0x71a16dc45f05b6 0x1e540ab404d809a) (w 0x16e410c825091bf 0x486090828491c3 0x1892471c2b10735 0x148c3b046258162)) (q (w 0x239e2b5877291cb 0x10dc3c5c78b0a61 0x672474c40b0512 0x23ae22c84570052) (w 0x8e612d82430471 0xaaa476c4810555 0x2342477c3c50782 0xf2415548d188f6)))) (q (q (q (w 0x140429b43c98796 0x23ce068886891e3 0x1b2a116c22d04b5 0x131a342c68501aa) (w 0xd6c47146cb8652 0x1484256865f11c7 0x23d61b584e48cbf 0xa0a47bc0cf02ad)) (q (w 0x13dc29a48f9845e 0x23f624e853491f7 0x1f8626f87e109c1 0xbac2eb829f0569) (w 0x74020809b0ac6 0xe741cd83e507ce 0x135411f84f4803b 0xecc461429f89a2))) (q (q (w 0x134619c843685d7 0x12ea27ac0ab0505 0xd6c00e45d7883e 0x1d5c21a401d8a42) (w 0x175615185d48eaf 0x942461c2a70835 0x3740ad48ff899e 0x172431c84f09203)) (q (w 0xe741f081569207 0xa7410687a6920b 0x9041be8902920f 0xd9427c84de8483) (w 0x14c4120852c86fb 0x24260ec81808483 0x6021a0c33d0681 0x374435490b842a)))))) (q (q (q (q (q (w 0x243e0b5829c921b 0x72431c47910c5 0x10d430285ef0f36 0x12dc20f8438803b) (w 0x244e1d884389223 0x1dbe22b82e10edd 0x60248ac02d01dd 0xaa42514917893a)) (q (w 0x1d4e3a988109233 0xe7248dc41f0979 0xd6c1cd491d86b6 0x24863bd8282923f) (w 0x1ed6068835b0f69 0x14da491c0cf10b5 0x83c485492589fe 0x249e2b6827a9217))) (q (q (w 0x3aa494c49d1181 0x76429a492b804e 0x102c3c58434925b 0xce42eb88b28f17) (w 0x24be0e881c68baf 0x1942498c10b07cd 0x1b92499c16d04c2 0xab43ed46e589c6)) (q (w 0x24d61df85ca8fb7 0x1b9249bc20903e5 0x229a372c4e709d2 0xcc433548a78a4a) (w 0x24ee09282849273 0x137a49ec3ff10f9 0x7ca1c2c38f070a 0x8040f8438f80ee)))) (q (q (q (w 0x247c1ad85f0927f 0x1fa606887e88be3 0xf924a0c19108b1 0xf3a3cec4350f3a) (w 0x18221e6c3cd054e 0xb5e018843905ae 0x6821e7c20d0539 0x13ec27049438356)) (q (w 0x6440f749458456 0xa140568280928f 0x252e08281589293 0x18e4112851f09e5) (w 0xe4a2d6c23f0b5a 0x8d231cc17d0402 0x253627284df048e 0x130a4a7c1d50301))) (q (q (w 0x6ac0ce495183aa 0x117a4a9c45708be 0xc1c20d49558576 0x134a4abc5370a6a) (w 0x5bc33b4959843e 0x257631984d292b7 0x11724afc21f049d 0x15c402742bb8576)) (q (w 0x16740c549618ab6 0x2cc09e418b8ab2 0x1cc333459d820e 0x18c337496380ce) (w 0x1fd24b1c9630d72 0xcbc3374965819e 0x154c197891092cf 0xa6414a86b49223))))) (q (q (q (q (w 0x25ae03987f492d3 0x1a824b6c0dd0739 0x25be37586b90206 0x10d2488c4a91221) (w 0x37442d49718816 0x25d6197831c92e7 0xfa2441c5531105 0x150c29f83ff0ade)) (q (w 0x1e5e3cb86b48adf 0x18da4bbc2610dc1 0x10c46246378f1a 0x6fc462c1f103de) (w 0x25ee1ad887c92f3 0xa140df894912f1 0x99c0c08979837e 0x25a4499497d84da))) (q (q (w 0x25f414e826102da 0xa5c14986d69267 0x25dc14786f292ff 0x99c3e449339266) (w 0x19423e4c93304da 0xa54370465192d2 0x9843e489338da6 0x25a60df81808f93)) (q (w 0x23123cbc97f0f2d 0x1df24bbc2851292 0x14324bfc4e10712 0xb6c15f47578eae) (w 0x6b40d481ee857f 0x209e41385049303 0xa1231cc49d0c71 0x90c1404983837e)))) (q (q (q (w 0x140e4138502930b 0x209e19883390e09 0x261e1fe83ff0d61 0x14fc45989670871) (w 0x150c29f893c92cf 0x1abc1df86809313 0x1c8c1df868e9317 0x263e14886d2931b)) (q (w 0x151429f83310fb1 0x264e19c887a9323 0x1b824cac3510685 0x34c406428f851e) (w 0x18de31b84d2932f 0xa0a4ccc12b0509 0x1b724cdc80b046e 0x602367c6cf052a))) (q (q (w 0x267e12f899d84ba 0x261c352840b0e49 0x20a641487069343 0x19ea4d1c4e90e65) (w 0x1d5a33dc67f09d2 0xefc34949a58a7e 0x1b8c14a86d4934f 0x26a60e881808dab)) (q (w 0x17cc48e49ab835a 0xa740e882848be7 0x19a414a866a935b 0xba4173884a8cd3) (w 0x26be3e486929097 0x128a4d8c1bf1181 0x26ce29b8535060e 0xa5c36049b58492)))))))) (q (q (q (q (q (q (q (w 0x5a24dcc6e1136f 0x6024ddc12709ea 0x1f1a4dec80b0352 0x24cc14e89831016) (w 0x26fe15889908f8f 0x7ca4e0c11b0f8d 0x261432049c38c82 0x7a414e49c5918a)) (q (w 0x92427141e9938a 0x7d4399827f0c82 0xd4c1ad81e9053a 0xffc07e83b310fa) (w 0x59c35487110e3a 0x22d20f4c12b0852 0x14fc0f449c589ce 0x27044d789330a86))) (q (q (w 0x1f1e4dd81e98f8e 0x49c14281eb0539 0x26e449981e90f8e 0x1b8c14b86c283d3) (w 0x1f1e0c7838e83d7 0x6fc0e2800b0302 0x1dc03a800a9377 0x7ca4ddc9bb03e2)) (q (w 0x106a4e0c021004e 0xe4420a8303081e 0x272625584bc938f 0xd3e1a782a506a1) (w 0x7ba1a8c2a90699 0x10da4e5c1d503b2 0x1140e449cd865e 0x5f44c089cf83e6)))) (q (q (q (w 0x12e24c0c1ad0352 0xc0c20d44b988c6 0x14d44e3853893a3 0x274e23a84c2938f) (w 0x202a498c5251261 0xd140bc49d58c06 0xd261a482aa93af 0x145c0da82e1091d)) (q (w 0x145e1fe86bc85c3 0x190a3c8c79103c9 0x15443a14643876a 0xed434349d98a9a) (w 0xecc34b49db8dce 0x10a438b49dd8762 0xefc34649df8d8e 0x10a41df868293c3))) (q (q (w 0x98c4ee89df13c2 0x1c5a4efc28f0526 0x1bf24eec9dd13c2 0x1c5a4f1c68b0766) (w 0x1b024f2c42904c6 0xecc34949e78526 0x1140f749e98e22 0x6be0d78180808b)) (q (w 0x1aea4efc7c913bd 0x1140f949eb8762 0x27b62418800808b 0x21a24f7c2990da5) (w 0x6440c049f18562 0x10bc1f249f38886 0x237610688dc885f 0x27d62e880690ac5))))) (q (q (q (q (w 0x27824fbc32f10e5 0x12c436949e18762 0x220e254888293f3 0x25d2266c4cd0b59) (w 0x154c4e645ad8952 0x20f62a1883c92eb 0x26d2479c3b311e5 0x5f44f649b582fe)) (q (w 0x21362a4884c939b 0x198232ac5530ca9 0x147c47446618952 0x17c629085f091d3) (w 0xb5a2ebc5530bad 0x14742fc42d7866e 0x1de614987788bf3 0x2132480c2971201))) (q (q (w 0x1534474484d8a36 0xb5e1de82d691d3 0xc7a4fdc1d50945 0x27f6158833100ce) (w 0x12e02583f105dd 0xbbe1c4850709c1 0x215a1f8c35b1311 0xacc18f435586aa)) (q (w 0xfa2159c54500c2 0x42c4bd484b9096 0x25ee4ef85430a7e 0x1e2e2a1853f0f15) (w 0x27fe38583310cfd 0x280633283310d41 0x7bc02281d50391 0x2816158844a9407)))) (q (q (q (w 0x238c22686150881 0x177c2f7861711b2 0x14fc21888a90c0a 0x7044cf48a98a8a) (w 0xe4a46cc28f03e2 0x178c0f881d504c6 0x23640e481f3032e 0x178e147827503e2)) (q (w 0x150c08583ff1095 0x178e2f1898e9097 0xa7246cc7511055 0x178e4f385e302c6) (w 0x6360cb818d0725 0x1232503c9cf03dd 0x98c147448d9012 0x25ee1ff897a9013))) (q (q (w 0x123a462c0491189 0x1b02504c45905b6 0x1114118800b00fe 0xa4c12d825f1412) (w 0x11414788090bc6 0x3943604a0b83e6 0x11450580210016 0x86147829303e6)) (q (w 0x19143c689df12cd 0x277c29f84630a1e 0x181445940e58e4e 0xccc158831f0bbe) (w 0x1c2439687170cfa 0x20244ef854501ca 0x1ca2072c42900b2 0x19e43828713137e)))))) (q (q (q (q (q (w 0x1e4041842901ca 0x842f189df13ce 0x19f2010c1f300b2 0x1e63848717137e) (w 0x1d0a041c53f13e1 0x1c9a072c72f08c6 0x259e1478021032e 0xcbc19c842b0cdd)) (q (w 0x209a4dfc29d02de 0x178c4df86790856 0x22a24dfc29d02de 0xffc21487130562) (w 0x65c394818313be 0x10a438948a9851e 0x42c4c488a906ba 0x277c38284250e3e))) (q (q (w 0x842f186ab0856 0x22a64df829d02d6 0x1fba3f9c5450fe5 0x17bc1cd87f3084a) (w 0x14fc21c86050c2e 0x1fce212871a8fdf 0x1c0a4f3c72b12f6 0x277c3f789e70562)) (q (w 0x27c621287228fdf 0x1cb4384873f11c6 0x10e430285ef0fde 0xa3c0cb88a90856) (w 0x277c40480210306 0x13923f7c9bf0a7e 0xe6c2268353087a 0x151439687090562)))) (q (q (q (w 0x212c4c448e393be 0xacc212871b0216 0x118c23587010cea 0x1fbc11888e30a1e) (w 0x1e6c2f785df02de 0x18243a886050c2e 0x65c454842b0872 0x20240108183051e)) (q (w 0x26fc14e853f13be 0x1c3c43d87168fdf 0x202421487ef0d1a 0x5b41478021032e) (w 0x1fbe45489bf053a 0x1d62471c7510a1d 0x1d6623189df0a7e 0x26fc147896713ca))) (q (q (w 0x27c24f2c8a912cf 0x205a4bdc73f12f6 0x18243a888178a7e 0x277c29f843913ce) (w 0x27944bd828f032e 0x22a44df80211012 0xffc425893092f7 0xabc16b47f38fe6)) (q (w 0x19d415987f308d6 0x1d4440b86910e02 0x181430485df0f36 0x26fc4ef853f0872) (w 0xa740b6816f1152 0xa3c010842b032e 0x184c220844c855f 0x32c30285610c2e))))) (q (q (q (q (w 0xac40418439002a 0x1a5c3848079006e 0xe5c157872d0016 0x20244ef85450a7e) (w 0x840cb81950306 0xa740b7816d051e 0x132c3f7842b137e 0xde454896712f6)) (q (w 0x1abc340887b0d4d 0x5b44df88a9006e 0x840cb880902d6 0x1b1a01bc29d051e) (w 0x65c35f88090eb2 0x1b0c197828f0042 0x1ae414980370bc6 0x1af203cc293006e))) (q (q (w 0x5d434d83ff0846 0x1e3445984350cce 0xa4c29f850f0c8a 0x1afc03c846313be) (w 0xa7401b86c30d8e 0xa3c1498021032e 0xa4436988090bc6 0x3d404581408043)) (q (w 0x1e6030808c806f 0x22e39584630e7d 0xa3a065c2bf08bd 0x864c780211092) (w 0x1c9a0a0c2470301 0x13a438c428f88c6 0x82c39842918e2a 0xabe273875a8527)))) (q (q (q (w 0xd2159c0a9025d 0xcc443c42bf85c6 0xc2402b42d78a7e 0x178e03d809280af) (w 0xa02395c11d0015 0x82c3acc1ef04ae 0x6fc4cf47ef9372 0x1bca3f7c9b90fde)) (q (w 0x1fbe3f787f38042 0x2742301c6030505 0x25fa404c4c509fa 0x127429c4817845e) (w 0x1fbc4f786c09097 0x21e614c86c08fdf 0x22a624e850311f9 0x6024b3c1d50501))) (q (q (w 0x118c285497b844e 0x40407f8562931f 0x27460668562937f 0x26ea268c53f09a1) (w 0x8bc14049bb840a 0x279612f818093bf 0x14d24f3c32f0d85 0xd7c2aa49ef8a06)) (q (w 0x9244fd853493e3 0x6d42478273054a 0x27bc48c85049417 0xaf422e49199366) (w 0x92448c4a0d8886 0x28460ec89ee941f 0x7e43334a139232 0x12362468800942b))))))) (q (q (q (q (q (q (w 0x27161f389c50a5d 0x1dcc3b085fd0c9a 0xac435c4a178a3a 0x236e15888da9433) (w 0x155e1da80d50aad 0x138a50dc21f04a1 0x109c37f46258c4a 0x62436c4a1d8842)) (q (w 0x12bc3934a1f8e02 0x288e08186a49443 0x1c42512c1590ef2 0x289e33b872713fa) (w 0x28a601082950dad 0x10ca511c1131445 0x3541d9891d0f86 0x130c28988fc9457))) (q (q (w 0x24a649488c1041e 0x1b7434383b30f69 0x148c3794a2d92e6 0x374067868c945f) (w 0x28ce2a888e69463 0x28d638e83ff0d51 0x1cd251bc5510ed9 0x257a51cc693077e)) (q (w 0x44c34d495f8042 0x41434f4a3b8216 0x1adc06886ec947b 0x34436d4a3f8d12) (w 0x1a42518ca310d0e 0x257a520c189019e 0x624396495f8312 0xd142634a438dce)))) (q (q (q (w 0x25d4039875e948b 0x29260b7829c948f 0x235a448c0211121 0x17ec2fc48d78456) (w 0x25661ad89588bf7 0x13c42d7c5af0c75 0x1c9a111c23f0446 0x293618f8a4b8562)) (q (w 0xa72527c4b10e05 0x8bc2714a518412 0xac4256831e94a7 0x295e0cb89ca94ab) (w 0x5620c7c18f03e5 0x172252cc11300c6 0x100c2e84a5b8806 0xeec4434a5d880e))) (q (q (w 0x296e2038a5a910f 0x1c3a52fc2290505 0xbec24c4a618892 0x12661fe843685f7) (w 0x562531c40b0d45 0x2043b14a6580e6 0x29a608186a294cf 0x5a2493c9270b2d)) (q (w 0xdb2070c0e10232 0x68208cc4e50712 0x60c12a4169834e 0x1f143ee89c494d7) (w 0x273e4e78946938b 0x126252dca5b02f5 0x155224cc54b0672 0xb342e34a6d81b6))))) (q (q (q (q (w 0xe41c18095002a 0x10d421b852f05f2 0x4fc09e815902ae 0x161c2c9878d0c9a) (w 0x102c13c85bf0b76 0x147c01082890206 0xff446f40398a9a 0x2562a680210226)) (q (w 0x127429c82df0829 0xbe616f840e827b 0x24c22c3c0231285 0x148c41045bb87fe) (w 0x13dc29b464d8042 0x12a42ca88aa9043 0x1fe418382aa9287 0x85c5224a6f898a))) (q (q (w 0x29c60c2824e948b 0x29ce0f3815304a9 0x872536c0d714d9 0x6e40dd8187030a) (w 0x61e1dd8430830b 0x6ee03780690ac1 0x1aea10ec0b10469 0xe345374a759462)) (q (w 0x6ee0dd817a94df 0x29de26f836b0469 0x271222dc44508b5 0x1eb428f83fd0226) (w 0x1eb628f80210226 0x1314263849f11d9 0xd261a3834891db 0xc8c0f94a7991da)))) (q (q (q (w 0x29f6124853494f7 0x29fe26282df138d 0x1de2540c4b10df9 0x8c447a4a8380e6) (w 0xec0e7896091eb 0x14c406380cd05fa 0x1f1443b813f04f6 0x181c3b885890ada)) (q (w 0xa2428f80210c22 0x1784393403b8206 0x73e28e871c827f 0x89217ec51b0e41) (w 0xff4391463d8c7a 0x6fc40049618e86 0x1c8c2118708950b 0x4860e28120950f))) (q (q (w 0xf941f380410bb5 0x1314248824106b6 0x10dc39d8329066a 0xc341fe851d0932) (w 0xebc1cb842d0e46 0x18442ff83b1075a 0xab422e43e58ca6 0xec419887088bb7)) (q (w 0x1b62544c435086e 0x160c08b4a8b8846 0x1cc54345838ab6 0x79a543c9010c96) (w 0xa123bac15b0eea 0x2040f94a8d83aa 0x45c2c285ec951f 0x2a2a08bc0a106c6)))))) (q (q (q (q (q (w 0x161633586dd0662 0x19ca31ec09f0c79 0x2a2e03189630846 0x194548c4230e05) (w 0x2972549c6770e3a 0x297621a8439066e 0x21fe06e887f1139 0x14ba54ac3d71079)) (q (w 0xbf254bc3fd0a3a 0x146c39942fd8a3a 0x170615885c09533 0x102c34d84250d49) (w 0x26844734a9b930e 0x2a7e41f8900953b 0x19421b875d1201 0x1e4c5354aa18662))) (q (q (w 0x25ae258896a94d7 0x55c2cd8a6b0b1d 0x86407e80ad025e 0x2a2c1d88a9e94d7) (w 0x20fc3254a9f8e46 0x1cec3558aa38762 0x8ac1ad873e954b 0xec435781810bf2)) (q (w 0x162c3ee8605086a 0x18c3324aa78b1a 0x2a9a554c64b1202 0x1dc41f2820f042a) (w 0x1d0c2c58605086a 0x12ac1d88aa50cfa 0x164c3028773086a 0x276454f8aa90b16)))) (q (q (q (w 0x1d744a543e59342 0x1a7441d86dd086a 0xe5c36983e50f82 0x24021f2c9a113b2) (w 0x20ee3088a930ee2 0xa12549c3b1086a 0x9b41338aa592d2 0x5cc0b680dd14d6)) (q (w 0x5dc0b983e50dc2 0x19f21f2c27102da 0x29ae54484350762 0x28063578a011225) (w 0x102c3a189ff1225 0x1b82489ca6b1402 0xf4c21189131076 0x5dc0b983e51077))) (q (q (w 0x5b4360827113b2 0x29ae32586a887cb 0x27b2544c8270ced 0xec439a49ed842a) (w 0x1dc43a7889c954f 0x1c8c1d884350c22 0x9040e689c49553 0x126419a835b0e7e)) (q (w 0x1abc33e81050bf2 0x10d41d883af075a 0x1f743e28605086e 0x2aa4535858d0b16) (w 0xd4c372850c839b 0x414304887d0ea2 0x1a7437386dd086a 0x27641cb81cd0f82))))) (q (q (q (q (w 0x2a8c39241cd9342 0x9063a186b10dd2 0x20ec4ec89a1039a 0xf9413886c113b2) (w 0x7360b6817702e6 0x1b720e7c1cf0e6d 0x90428e87231526 0x14ec41d853b1342)) (q (w 0x5cc0e682710d82 0x5b44dc816d02ee 0x1c9429087408483 0x41442042fd85fa) (w 0xce41d8873a87cb 0x90234ec437086a 0x11f422e424184c2 0x20ee21187228dcb))) (q (q (w 0x1bfa4e2c1430505 0x10d421c83fd0662 0x6fc0ff81f094d7 0x28c406a86829527) (w 0x642c14aa3872e 0xe741cf80a1007a 0x1dc42f7884302b6 0x2aa606886110c0a)) (q (w 0xff42e584af0039 0x56a555c6ff0e0e 0x2abe0688aad80e6 0x213c2588aab0e15) (w 0x1db2555c2fd0da6 0xce44734ab18962 0x2ad61ba840c9567 0x2ade32583ff107d)))) (q (q (q (w 0xe662fe839907cd 0x1f3255cc5210e65 0xdcc179806914da 0x1dc41f383e91296) (w 0x165c42787dd059a 0xffc45e888d11ce 0x1bc4fa4abb820a 0x252c1af837305e6)) (q (w 0xb343b883e707d2 0x239c2cb884f0fba 0x148408283ff111a 0x27d61d88ab686bf) (w 0x1ccc35483ff0039 0x1ccc1af86a8957b 0x1dcc1cc88bc957f 0xffc1f24399909e))) (q (q (w 0x17d41ec839c87cb 0xf663b9884f117a 0x14e427383f70ead 0x14842cb4ac18a6a) (w 0x14dc1f682849587 0x7543fe4ac583aa 0x2c41fa47fd82fe 0x2b261978702958f)) (q (w 0xa0a301c6030501 0x1c12565c53907da 0xfd2566c4b10956 0x14e42e18a8d009a) (w 0x104c09285370506 0x2a1c357404d9276 0x213a49dc6e70d8e 0x1b2a543c767103a))))))))) (q (q (q (q (q (q (q (q (w 0x2a344f746cb88c2 0x2b3e1418181045e 0x107e4ba841f1105 0x246e197891b12e9) (w 0x2b4639e83fd0e3d 0x19fe33f83fd0ce5 0xb7c26283030699 0x145e28b86c895a7)) (q (w 0x24c56ac043025d 0x2b6616083a895af 0xd1e26283470835 0x174217cc2f90a71) (w 0xd1a56dc409080a 0x23f424e884b0722 0xfdc21b43478422 0x2b7e07e88f895bb))) (q (q (w 0x158c0db801b03cd 0x3f404d8111050a 0xeec19581590ba2 0x1fd42d48771076e) (w 0x1484561884f1466 0x6e03984b10d5a 0x26e08985250731 0x1ab608985251179)) (q (w 0x1e460c4879114a9 0x2242561c42b0d81 0x147c39248918432 0x69e0d384c295c3) (w 0x602571c9670301 0x14e43fecae30ffa 0xf7c54a4ae59042 0x2b9e1158602952b)))) (q (q (q (w 0x18143b885ef1209 0x2a5421a49058c22 0xbcc1f44905920a 0xfec44688e70fba) (w 0x2ba655c871c952b 0x4ba575c3b10b95 0x2af2576c005000e 0x2af639a871d0762)) (q (w 0x14e2478c8f115c9 0x2bbe20b8ae58942 0x2b82578c0bd0291 0x50429b4ae18a4a) (w 0x1bbc57586f88283 0xff404d4aeb8df6 0x79a579c7230e86 0x1e4c3d4824f100a))) (q (q (w 0x25ea402c58f0b22 0x95257ac4c5151a 0x6d445045a38b46 0x108c21586bc9143) (w 0x1ae421286fe95ef 0x27f43964af995ee 0x27bc123853495f7 0x2bfe0cd800a95fb)) (q (w 0xa0c3e98443024e 0x2c06117883112fe 0x49c08c8aff0885 0x8bc41882830fa6) (w 0xcb40c34aff884a 0x177c2f788da830f 0x2c0e294850c91b7 0x1e42502c1891409))))) (q (q (q (q (w 0x2c1633389630662 0x1352583c0bf029d 0x1c7226ac21f06b6 0x1e0a584c73707fa) (w 0x1e0e26f84e10162 0x87626f821d09c1 0xb7c1c884150835 0x14d2585c5350a72)) (q (w 0xc6a586c28109b2 0x37c06c8857085e 0x197c1d083af075a 0x17f42fa85e506b6) (w 0x1b42b040d98ee6 0x11a41aa86130642 0x28141ae80df0882 0x186c1cd839f0b82))) (q (q (w 0x1dcc2a385e50bea 0x164193406d8cbe 0xf84218815d0652 0xe7c4b682ad07ae) (w 0x3742c985f50f1a 0x11c40518a708643 0x143c2f5861d06c6 0x9521aac55f0546)) (q (w 0xd8e140835d8432 0x3f41cdc1590d81 0x1ae452a86be8743 0xebe5178732875b) (w 0xf5e35c83310ccd 0x1b8435d8b050d7d 0x257c393442f949e 0x1e4c39986f30dc2)))) (q (q (q (w 0x110652783af0cb6 0x1cd2238c7fd13dd 0x11c422085c18aa2 0x1b4c138826d04ce) (w 0x36615880d88883 0x10a4238cabf0d81 0x25aa06cc0d90e22 0x109438886c101ba)) (q (w 0x36430dc71d0842 0x1c9c3708a4f0e06 0x197e28d873681b3 0x5cc2da881f0a15) (w 0x1cdc06c818109d2 0x1d8431f87350e4e 0x99c1368441149e 0x110432f86d304e2))) (q (q (w 0x153439b40d98e66 0x36622080d90cbf 0x9b429a89090539 0x1c444ac84e704ce) (w 0x1b84379842902da 0x1ff610681808883 0x110440fca830d81 0x1dc432d86350de6)) (q (w 0x286a220c3af0b2e 0x109438886c101ba 0x110442bc71d0842 0x1b84381865b0f26) (w 0x1b4c1d78a4f0de6 0x242608181588883 0x184c44a80df0ac1 0xf9c21f82e9022a)))))) (q (q (q (q (q (w 0x18d41ad84d510a6 0x87c44687dd0cb6 0x1c44214881e81bf 0x1c0c39b8b0901be) (w 0x1dc41e986f30dc2 0x111c3698a4f0b2e 0x37e22083af01b2 0x1e4c37988570dc1)) (q (w 0xebc3698a4f0cb6 0x28443d340df81be 0x45614e827104ce 0x23c2220ca4f08e1) (w 0x254c22f87350326 0xc7c21c82ad0762 0x162c1fb878f0c0a 0x1c444808aa10b22))) (q (q (w 0x19dc36084210662 0x135637087030e3a 0x108419889eb146d 0x1ae435e86670d8e) (w 0x258c22084d48c27 0x4540b9817702da 0x36422286d3149e 0x7443d340d981be)) (q (w 0xf9c07e829d050a 0x10a40b6871106b6 0x78c0db87fe822b 0x110614e81f704ce) (w 0x1cc220817308e1 0x1f741fe81150d82 0x146c2cb85a9111a 0x1cdc28d861b0e6e)))) (q (q (q (w 0x36452786e10e06 0x36639986d301be 0x1cdc39889290e69 0x154c2a8854d01bf) (w 0x1b206cc0d9022b 0x1cd438e82b10762 0x293c37087030e4e 0xa74136885c80db)) (q (w 0x11c642e829c8883 0x1d9a26ac26d04ce 0x1fac036461b8762 0x1b4c21484250e22) (w 0x5cc220406d84e2 0x296433b444184ce 0x19ba40fc6f30d82 0x207a429c6b914b2))) (q (q (w 0x165c3b884d502ee 0x207e52783d30fd6 0x1b0435480731211 0x289242bc6f30e06) (w 0x1bbc37f86bd00e6 0x1614480861291e3 0x1c4449d83b1146e 0x165c3b888f10842)) (q (w 0x27f433b461392c6 0x16443c787030e4e 0x1fac210871110ae 0x110426a81770c26) (w 0x184e1388a4f103e 0x1c9c398898f0e69 0x99c10e84e7103f 0x1b4c52787610c7e))))) (q (q (q (q (w 0x1b4309844304e2 0x6024acc6d301b2 0x104c136895f8f4a 0x27ae3f5826702e6) (w 0xcbc1d881031101 0x1cd436086a901ba 0x1c0c37986e10e62 0x1fac210871113d6)) (q (w 0x1b4c036861312b2 0x1b613885c104e2 0x10c2309c16d09a9 0xfdc5448959954e) (w 0x60414e87a5041a 0x1d84302826d04ce 0x5b4388861304e2 0x28163698a4f0852))) (q (q (w 0x165c508c77110ad 0xda41d44a2f949e 0x29c60b98a2e94ab 0x2a8650286d309aa) (w 0x2afe1ff87951295 0xfdc582ca8911cd 0x99c0c087a5041a 0x29c4527829d04da)) (q (w 0x28163698a051542 0xec4538c2710e69 0x2a2443888569543 0x1b4c26a8907161f) (w 0x2a843f5842513d6 0xe7c16283549623 0xbdc20280dd12da 0x10e421a8a010b0a)))) (q (q (q (w 0x1d443c987b30c0a 0x24a42c7858b0e6a 0x5dc58788570966 0x1c4455086c11622) (w 0x27ac1e98421084a 0x132c3698a050fd6 0x1b6036844701b2 0x37a1aac17f1365)) (q (w 0x1b42a985858aa2 0x19c3c8406d8a4e 0x1b8439386770e22 0x201445547918852) (w 0x1c9c36086770312 0x1c0c3c889630dc2 0x3ea3c8ca89149e 0x123c0ce82e3004e))) (q (q (w 0x1e444758a0905c2 0x14d407e80a509b2 0x7440ec82850502 0x7dc2da87a5041a) (w 0x9c413682670f4e 0x242a052c6d3053a 0x212a07dc20f15ce 0x3ec3d3849d15a6)) (q (w 0x25d41ed871c85c7 0x18bc2ef878d0b5a 0xa3c4e445ad8c4e 0x1cc438187350b5a) (w 0x7e40ac8666851f 0x124454684bb01fa 0x1dc41fb86210a72 0x1d842cb88e70c4e))))))) (q (q (q (q (q (q (w 0x1cc40fc86768b5b 0x258c52785ad051e 0xfcc546428f9512 0x2b2a2d6c53509be) (w 0xec4530462f95c6 0x287c285875b063e 0x177c3a881e71486 0x181430481b70b52)) (q (w 0xfb421b82850c22 0x1aea3c8c42107ee 0x1dc42ef8159075a 0x1b0a1d6c6110c0a) (w 0x20cc40249eb942a 0x10ba402c15912e6 0x1f0440286b913d6 0x2a3407e83ad0872))) (q (q (w 0x18bc10c87910a72 0xa3c21085ad09ce 0x2a244b18a4f0886 0xab426b83a8851f) (w 0x177c247831f11d6 0x10dc20d8605054a 0x14e429a83f709fa 0xea41fb87da875b)) (q (w 0x282426c84dd0a6e 0x2b8c5468aed033a 0x2afc35043ad875a 0x10b41d68a1d0d72) (w 0x10be5628534875b 0x6dc21b85a103cd 0x168629c81dd07ee 0x1dc40f2815913d5)))) (q (q (q (w 0x142c39d45ad8b52 0x16b43188647096e 0x16842488a8d01fa 0x674152800500aa) (w 0x2824230848f0306 0x10bc27384d911d6 0x1e9c14783ad0c5e 0x99c14d80f901ee)) (q (w 0xb8c544827104da 0x5cc0bb816d12c6 0x3643698a4f014a 0x5dc14e405580da) (w 0xa3e07d82e3014b 0x15414782710fed 0x215a02ac0d900da 0xa3e489806d8eba))) (q (q (w 0x26843b0860512b1 0x10a421287110fd6 0xeb628f86f285c7 0x1fac210828f0e21) (w 0x10be4a588f0851f 0x5b4138828f145d 0x1354147c17302ee 0x15432f80550da6)) (q (w 0x2404380e0896f 0x153439e4087800e 0xe1c58340e18aa6 0x135611a84e306da) (w 0x1df41ca8391029d 0x8340eb808709aa 0xa7413384250302 0x241c544408784da))))) (q (q (q (q (w 0x1b4c527808705c6 0x12dc070827101b2 0xfb40a7408780aa 0xfac0a54147828e) (w 0x2ec11a883507e6 0x6040eb8147017e 0x10b4133829d04da 0x1cd41d88b0e8177)) (q (w 0x21c05d89070da6 0x38413880d90e22 0x1c9a043c055096e 0x2724230844908ba) (w 0x60c18f82ad0e62 0x16a43c781e50e06 0x1d842cb85470c4e 0x2a244b180bb949e))) (q (q (w 0x7dc1368181041a 0x10a40708267053a 0x1b4c04384210fd6 0x1b22043c055096e) (w 0x21a0a3c6fb0ef2 0x1b4c25b80e1051e 0x3ec14e408780aa 0x3f40ac83d6829f)) (q (w 0x1dc419484c5151a 0x26840e7859711ce 0x27643e787110842 0x5b40bb817304e2) (w 0x258c133890b0482 0x293c0a7817702da 0x21c02a80d90da6 0x10c4553871081b3)))) (q (q (q (w 0x2a24142811b1342 0x18143d3820d03a2 0x73c14e82710ec2 0x3845278429084a) (w 0x165c3b8839a829f 0x4940e7828f81c2 0xb8e07e8963149e 0x1b0438888971225)) (q (w 0xb8c14781cf0842 0x7444b1828501fa 0xa7413887a7041a 0x21c3698a4f029e) (w 0x53e02a80d901c2 0x1c4421081cf1539 0x5cc0bb82411512 0x21c06c80e1029e))) (q (q (w 0x1563698a4f00aa 0x152043cadd0a71 0x28a4369405584c2 0x366328816d03d2) (w 0x1e7a02ac7c900a9 0x10bc34f414f95c2 0x147c3a04241944a 0x146c37b428f8a46)) (q (w 0xa72147c28f0df6 0x147450e42e382e6 0x29a437643958e16 0x1b0c55d871e8737) (w 0x13121ebc6e30d56 0x60424e8b0b067a 0x1aa219ec2670846 0x1b0437080df13ea)))))) (q (q (q (q (q (w 0x10ac22085c10e3a 0x149c25984230e22 0x10be02a84271252 0x12de133817308e1) (w 0x213c56183b115e5 0x108c13889d915d6 0x1fac26ac4270e22 0x148e21184b71342)) (q (w 0x87c2de87ad0e65 0xa2443b80390b1a 0x1bcc39b86a901ba 0x14f438e86c10dc2) (w 0x10ac21184b70a46 0x36421784270e22 0x209430d442f80aa 0x148e0c086c703b2))) (q (q (w 0x186c37c809b0e45 0x1e9429a83f709ce 0x1fdc291818103b2 0x99c0b9829d04e2) (w 0x2a1a2d0c7eb0e22 0x1dcc2c9893b0762 0x2aec33945ad84e2 0x239c19c86650cd6)) (q (w 0x15421585ac8c37 0x16b631580d90da6 0x16842d685530e61 0x109c38880d90856) (w 0x18ac02a84230fd6 0x2c2434e45a1885e 0x1e340c0820d0cee 0x5cc14e82710ee6)))) (q (q (q (w 0x16b607087eb04ce 0x1c442d689a109a9 0x168421187eb084e 0x15406c842f0c56) (w 0x108c54f86dc885f 0xce421844d58856 0x145c36386670762 0x127456045a18d86)) (q (w 0x1cd41d882670302 0x3ec19e45ad9252 0xd6c39f842f00aa 0x192c2c687dd07ce) (w 0x1abc391810507fe 0x14ec2a887e30fce 0x15421584230b5a 0x109c38884411252))) (q (q (w 0xe6426a40fb80aa 0x19c219ec42b0a46 0x109c19e87131566 0x19ac1908672867b) (w 0x1e3421883390cce 0x1c441d8850d0c8a 0x139c19e87310e6a 0x14d41fb80fd0096)) (q (w 0x8343d28aef050a 0x1fdc3d381d103b2 0x99c0b9827105c6 0xc862158423084e) (w 0x1aec36d8abb0e19 0x13fc4d9433d8d46 0x1aa226ac17f0863 0xec438e86e1156e))))) (q (q (q (q (w 0x2b0c21185238e6a 0xc8413887f70e22 0x1b4c02a84270c56 0x3ee07d842f01b2) (w 0x276438885230d81 0x108c21384b704e2 0xc8607d80550856 0x1ba43e085cb0db9)) (q (w 0x12de07085a11162 0x1c3438984990ce1 0xa0410c84b70e32 0x1e4c3c681d1041a) (w 0xb8c32d87730f4e 0x36421781cf04e2 0x15421384230856 0xc8431580fb01c2))) (q (q (w 0x60410685a08933 0x83430d44b781c2 0xf5c14e84b70f4e 0x1e3413389a1039a) (w 0x10bc24c82710ee6 0x73c070842b0da6 0x36407d80550846 0x126419e83210c56)) (q (w 0x73c19080e10c56 0x1542158423084e 0x9b407d80d90da6 0x12bc55e871080ab) (w 0x26c51e839881b3 0x15613080548137 0x3ee34786ad0d11 0x1a0a0e6c84b0281)))) (q (q (q (w 0x1a2c34786891506 0x1a3c29286888643 0xf641d98904867b 0x26721ebc3b301a2) (w 0x5d414e820d0426 0x127427f89e48427 0xfdc38985390a6e 0x1bb21ecc4351166)) (q (w 0x1dc43bc815915be 0x19c403183d90c22 0xcdc17b8ab487b3 0x162c3028439086a) (w 0x2a2c33988c702b6 0x1c8c10980d110f2 0x10be099887907ae 0xf66386821307b1))) (q (q (w 0xf6438a8521150d 0x149c217870d0e2e 0x77c02a89dd10f2 0x10be02a869287b3) (w 0x108c13183d903be 0x1aba1eccac3084e 0x4ea24cc72307ca 0xd841508379009e)) (q (w 0x156c00185710bd6 0x1fac45e400380d2 0xf5c35286ef0206 0xffc04d404f81f6) (w 0x344340868f067a 0x2214376404f809e 0x277402786a30e1a 0x2ba41178ae2809f)))))))) (q (q (q (q (q (q (q (w 0x3f424c88bd1582 0x34438840fb959e 0x97c07d813b8d26 0x98c4ee804f04ba) (w 0x109c43c81df00aa 0x13e561842307b2 0x1c7207dc1df0c55 0x1544ee842307ca)) (q (w 0x1aa409d842703be 0x154360842710f2 0x4f2150c26303be 0x3ec0c0833d841e) (w 0xa84027825d04be 0xa861978870809f 0x21e438183d9955e 0x40c43944998e62))) (q (q (w 0x1a2c3448073065e 0x126425bc6810d2a 0xe6e1cd8a648933 0x1262291c2b10e51) (w 0x126643c81df00aa 0xbe6107849d05f1 0x1a4224cc4990302 0xf64488869708c6)) (q (w 0x12443988a090e06 0x8bc29c81cd088a 0x2b3c31783ed04ae 0x1544ee842d0932) (w 0x974131825f03be 0x1cc224cc71110f2 0x21e4381807313ee 0x16d41a381788ab7)))) (q (q (q (w 0x1a2c1df8708868f 0xcbc55f898c8ae3 0x262c3a6857100e6 0x60407e83470ab6) (w 0x21e40ef8055159e 0x97c12e84990842 0x252c52c8002868f 0x21f430887710b12)) (q (w 0xd7c06380cd086a 0x14940e583e507fe 0x1a844b78181143a 0xe1cb88790dd6) (w 0x1882120c8790481 0x181421a8439065e 0xc03982410b16 0x21e40ef8055096e))) (q (q (w 0xc345435f8842 0x602001c1df00aa 0x181421a83f71096 0xc03982410b16) (w 0xd1c51c842106be 0x97424c81df00aa 0x293c360826304be 0x906544875a8007)) (q (w 0x139c120817512bd 0xf6439d42418a6e 0x9044ee86970e2e 0x1c0c0ef805513ba) (w 0x10b42098539122e 0x5d4544424190f2 0x25ec0e683478f4a 0x10e41fb853915c6))))) (q (q (q (q (w 0x5642c58605086a 0x2b3c07e870300e6 0x9642e183a8839b 0xab429c853715c6) (w 0xcbc4ba831f07ee 0x212c0a185b484b3 0x181412c874d0302 0x5642c8858b0f1e)) (q (w 0x7341d5857100e6 0x77c02a8acf01fa 0x73612f826304ba 0x10d421c83f7068d) (w 0xd1e0ba83ce84b3 0x162c302833d04b1 0x44c1a3896302b2 0x21e40c086eb143a))) (q (q (w 0x19b4541867286bf 0x794236818a879f 0x1c7a0c5c1f9097a 0x62a0f2c6f51506) (w 0x44c37c418b90f6 0x7940c583d98e46 0x31c0668041079e 0xc840ad8159063a)) (q (w 0x16a43b885df0ad2 0x2a2430886050c16 0x77c02a834704b2 0x10840c0807310f2) (w 0x204a066c24106be 0x2bbc1a3849d041e 0x33606681810317 0x3320f2c3bf0df1)))) (q (q (q (w 0x97c12081cd1472 0x154125825d04c6 0xe001887903be 0x62c0ec8a89010d) (w 0x19f41df8662810f 0x10d421b85710662 0x1b045278002819b 0x1fac05d4003809e)) (q (w 0x2a2429a850313be 0x6dc1a3818b03b2 0x18442d481f703c6 0xabc29a404f8302) (w 0x62c0ec867d1512 0x13c0338181068e 0x5ac14e826313ba 0x10a421281df00aa))) (q (q (w 0x1fac3b0404f8856 0x284c14e40bb884a 0x2b3c0b2816115fe 0x181421480bb039b) (w 0x22a440485388177 0x78e24e88fd041e 0x109402782630176 0x2ee1068a48809f)) (q (w 0xa72027c04f0301 0x2ec215816b010e 0x78c5448438810f 0x2ec043826313ba) (w 0x6042158429084a 0x1c0c0ef8055009e 0x1be2027c25d0856 0x139c281875b13be)))))) (q (q (q (q (q (w 0x2a240ec81d10a6a 0x10ac0b5818b053a 0x1fca043c0bb0042 0x277404381e3039a) (w 0x10940ef805504c6 0x21e12e81810852 0x10ac527825f009d 0x13c12f8086809f)) (q (w 0xd1c33340038006 0xd1c0c0404f8302 0x10d4198867f010f 0x19c20c5c3d30872) (w 0x214c2138ac314b2 0x78e21386ea839b 0xff438584270e31 0x7342c58605086a))) (q (q (w 0x12c43b5818a839b 0x78e0f186ec8483 0x9040c08347039a 0x198a0e6c3d3029e) (w 0x210c12cc181068e 0x10d2157c11314b2 0xf4c2c586051612 0x56c031866c8643)) (q (w 0xabc0c08a3f068e 0xe5c2168ac30642 0xf4c0ef8055039a 0x1a641df8742839b) (w 0x84c3b580cc855f 0x15c425882af07fa 0x1540e689dd084e 0x53c131825d03be)))) (q (q (q (w 0x1b421a41cd87a6 0x1a8c52c803a8643 0x2b0c0f1868d0e32 0x77c02a830d084e) (w 0x18443b883d31342 0xf4c4d084350642 0x14c450886528077 0x1a220f1c98b0512)) (q (w 0x233c3a641e583ca 0x10dc4ba84910652 0x15c403681e3019a 0x1540f289dd084e) (w 0x77c02a82af03be 0x1b61e989a1029e 0x78434088450d31 0x78651d87791086))) (q (q (w 0x78434488b70d3d 0x15b42168ac30136 0xec30883970ee2 0x7344d0806d086a) (w 0x77c02a83d3029e 0x287437e403b84c6 0x6041a3867280db 0x6041a386708137)) (q (w 0x1bb20e6c09b0842 0x53c21087190a3e 0x73419884b10eda 0x2abc36441cd80da) (w 0x2aa434441e18d32 0x1d840f0851f0d6e 0x18443b886050962 0xd1c4b1815a83c7))))) (q (q (q (q (w 0x2be4345818101a2 0x4cc308877103c6 0xc86109867c83c7 0x1d441a38b0313fd) (w 0x2abc4b5858f0302 0x13c190825901a2 0x78c21a84390662 0x974131803b039a)) (q (w 0x1fd2027c1df00aa 0xd1c28f8963149e 0x1a2c0c086eb01a2 0x7340278af90e16) (w 0xec12e81df00aa 0x29742768564809f 0x15f4302850d10aa 0x56c2c7858b0ea2))) (q (q (w 0x1c3406881cb00c6 0x1a3c0c087230136 0x108c2138ac30e4a 0x9740ef8055009e) (w 0x2632027c03b04c6 0x1aea0e6c9dd0842 0x1b447884210736 0x1084531871883c7)) (q (w 0x109c38642599342 0x18443b881e30846 0x1a220f1c259086a 0x1d8428f86b7155e) (w 0x1dc430284b103c2 0x25bc42143218c22 0x34443b435f8d16 0x1a3c37786a50737)))) (q (q (q (w 0xc8457c835f0846 0x7340f186110ee2 0x1a02190c1df00aa 0x7842058a9b155e) (w 0x1aba0f0c1df00aa 0x147c34f435f8816 0x164c3b987370816 0x1c2a1e7c4b103c2)) (q (w 0xf3c236c6a10816 0xc8421a89a10846 0xec0e6804f03c6 0xee13181df00aa) (w 0x10e421a83fd13fd 0x19cc2108670809f 0x2b420f1c06d0662 0x2a24211867f1166))) (q (q (w 0xea190c439086a 0xff4157403b84be 0xecc38c43cf819a 0x217457a44998d32) (w 0x244c21681250506 0x97419081e3072e 0x78e21c832904c6 0x1cf21afc35f0e85)) (q (w 0x1434230852911a6 0x1d443b9835f0a1e 0xcbc0f0858f0b26 0x21c12c846d0962) (w 0x10e421a832903c6 0xec0ef8055039a 0x13a0f0c26304ba 0x62c385404f879e))))))) (q (q (q (q (q (q (w 0x62e21a898707fa 0x2bb44a482bf15ad 0x60454681d503b6 0x1ff419488d3098a) (w 0x261c4ba84370e9a 0x13c0c582130ae2 0x77c02a81e107a6 0x62e131825d0076)) (q (w 0x163c10788d9098d 0xd1c031815b0642 0x26c391870d01a2 0x10e4194868f0302) (w 0x1544ee84351342 0xff439b41e183be 0x277421a81e103c7 0x62c21184271586))) (q (q (w 0x77c02a825d04c6 0x4940ac86bc8317 0x2abc34941e181fa 0x1dcc38887f10e06) (w 0x21343904213949e 0x84c21087230e4a 0x84e141822f149e 0x77c02a81cd03c2)) (q (w 0x184413187710f1a 0x1c1a0f0c03b0316 0x2ae43b043219192 0xe84141822f149e) (w 0x18143b881e106bf 0x258c01d818b0c22 0x1b1c42686c483c3 0xa1407e81590d92)))) (q (q (q (w 0x16d40e88acd13be 0x77c02a81cd0302 0x7840bc835f053a 0x1dc40ef805512c6) (w 0x1844131825d0c0a 0x21a0f0c03b0316 0x1b2043c1e104ba 0x55c039868b01a2)) (q (w 0x84c07e86c102b2 0x1e340ef8055039a 0x62c30882630ee2 0x8bc00d41e18076) (w 0x3f435786a10506 0x1df200dc1591296 0x2324529836106e2 0x17b452783530642))) (q (q (w 0xf942fc80c70ac6 0x1a84385868b0ae2 0x6c039806900de 0xe5c4c381df00aa) (w 0x7841e9842d0d82 0x1e6c3b8878d010e 0x62c30882630c0a 0x6940dd401b8076)) (q (w 0x56c07980ff09da 0x210c417850f1552 0x60438681cb01a2 0x1dc439187250d1e) (w 0x18243a886110b02 0x21e068869280d3 0x1dca09dc13b02b5 0xa0c1178ab901b2))))) (q (q (q (q (w 0x18ac1cc871081b3 0x73c2218451148a 0x268413188171062 0x13140ed80928377) (w 0x3ec5228345057e 0x3140dd82fd0ee6 0x36407e8aed02ae 0x18c33b8347041a)) (q (w 0x1a40c0813b00b2 0x108c2138ac313ba 0x974131801b061a 0x62c308878d0ee2) (w 0xec13a81df00aa 0xcbc3a6401b84be 0x10d421b803b8ae2 0x1bfc198809a80d3))) (q (q (w 0x1bfc558842b084a 0x1544ee842b084a 0x1c2a04dc42903be 0x77c02a89dd0482) (w 0x9740b5847081b3 0x36207dc25f0036 0x10940a7809b0b96 0x1544ee842b159a)) (q (w 0xa1204dc42903be 0x26c08d829d1352 0x3ec0b5826304ba 0x2a0204dc25f0036) (w 0xbf40ef884f1556 0x2774527884e81b3 0x26c4d081df00aa 0x10940a784290856)))) (q (q (q (w 0xa0a07dc2630036 0x3ec2da822f02c2 0x277406c825d0302 0x10a40ef805504c6) (w 0x109404d89a10856 0x53c42740fb8036 0x98c21489dd159a 0x10ac212809b1342)) (q (w 0x77c02a80fb0036 0xa0c0b28b0081f7 0x277406c80fb045e 0x10a40ef805504c6) (w 0x109404d89a10856 0x1cc200dc25f0036 0x1fcc00d409b865e 0x5ac08d89ac81b3))) (q (q (w 0x1c5c48f873e81f7 0x1184156850f0e46 0x130c1c9844508be 0xa0c5468257045e) (w 0x10942da820f02c2 0xfc4383413b8852 0x289c37e86a10dfe 0x95c07e84451412)) (q (w 0x7444ef8281050a 0x177c12e81810a8a 0x264c380418b8c0a 0x1a2c384866f0e0a) (w 0x19f457d87168377 0xa440338a4c83c3 0x6ec0f089a50cf6 0x95c11784451412)))))) (q (q (q (q (q (w 0x62c14e81610506 0x17bc3a8813b1512 0x10d430286090bbe 0x60405d80fb1342) (w 0x10ac212854504ba 0x77c02a826313ba 0x36400d88790852 0xad2001c00304be)) (q (w 0x118c471401b8baa 0x18c3da40d98cb6 0x4ee0bf88a881f7 0x1cda0c5ca990e6d) (w 0xcbc3b641e1875a 0x1c944c68a6a841b 0x84e066804f0cfe 0x25fa0a3c1470e49))) (q (q (w 0x18c33b42418886 0x1bec08987248523 0xbf61818418857f 0x1ce2028c0510299) (w 0xc8639d873d109a 0x201a1a2c0410b8d 0x24b44d9435f8ec2 0xdc623c880086c3)) (q (w 0x1bba1ccc17d042a 0x27221d0c69f020a 0xeb6231833903f2 0xf3e43b886b0d49) (w 0xfc634a83b30e25 0x11c634083b30d45 0x12a25bc1c30301 0x76c02b404b85fe)))) (q (q (q (w 0xbfe43c86cc80af 0xe5225ec24b1545 0x8413c4395884e 0x9ee010827a84f3) (w 0x2a6a13ec02104f9 0x24a409d45318a4e 0x156e01088e48277 0x23da2d0c4b113f9)) (q (w 0x153c25c45ad852e 0x61e2a881868973 0x28921d6c54f0759 0x8cc31245c38042) (w 0x17ae254891a8bab 0x224a2f6c29710fd 0x15443ad461b8042 0x18be01089268c4b))) (q (q (w 0x27b22d1c2950b45 0xa64539464b9252 0x19960108a1a8ca7 0x12e233dc551110d) (w 0xa5c45844a7894e 0x1a362a68a968973 0x291a2f5c5530bd5 0x84453c469d8532)) (q (w 0x1b3614c896a8d47 0xc7236dc54d0f59 0xa9c1a846f78662 0x277c0e8829c86a3) (w 0x42c49e4707933e 0x1c8613089dc8e2b 0x1afa13cc56d04f1 0x213407247399432))))) (q (q (q (q (w 0xec437640e586be 0x1ca425687048e7f 0x39404547418e8a 0xe6c355408b86be) (w 0xe4a072c6950d86 0x212414e448d891a 0x22e04583208d57 0x1a44353839b0d7d)) (q (w 0x1bd2190c70f0de2 0x19d2072c71301ca 0x142a353c72903f2 0x118c48847139346) (w 0x1cfe39f86f88e8b 0x1a32120c2570481 0x17ca2e2c3fd0b8a 0xd94271468d87fe))) (q (q (w 0x110c47a83ae8eb7 0x196632c82aa8f23 0x1c0a3cfc1030819 0x13923d6c727095a) (w 0x25a23e0c0ad015e 0x1f260f981f5035a 0x6023adc4fd0eb5 0x532316c6410c5a)) (q (w 0xda427247db8182 0x1a4a3fec2310fe3 0x12f453a4805819e 0x60008996897b) (w 0x201e2a785490e79 0x1312404c4a90e61 0x152c39d48139406 0x24dc369454b8a92)))) (w 0xf9a412c05900e6 0x8338226 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,693273021171997288913306787847),(1,12281970735),(13,30830707804499984368852998),(14,316947410437921443199100575822),(16,516155),(27,47193273152861101766175329465078546449),(28,562982392370028573),(29,9150666037730405458001),(34,96768768655499),(37,14832722075),(38,9335169514413695025309),(39,871585959134056320822714302555),(40,8117346601489736564875),(42,1425561),(43,130302598029450),(52,106394622792125097779920988),(54,113255738163278),(60,82209907568657337390530567),(65,31133086873890827478229014),(67,83568722436119),(69,343045836833112708383660391267007004868670),(74,4612095889977903407126),(77,16106790991),(82,11812413585),(93,11611136145),(97,1035945575864721494),(101,8523413693231168536710),(102,106394622638973023098503260),(108,316949526759176629639661158462),(111,8322482288),(112,16913399937),(114,708174245916458614943049252976),(125,2332702436106670082203650344820753),(138,129),(139,282277532887434866873424109578),(140,8966135553199758000274),(144,102816082534539),(157,139104463233197),(158,1139543208688459933),(159,16108011631),(160,1139531664017686696),(162,136354877939814),(163,86447494243346119557873678),(167,138553096355963),(180,1035927981732978822),(189,222104838832168),(194,2176963526717933445159),(195,1585333595462557769),(197,16913416315),(198,74962293209700666021634215),(199,792729753027199111),(211,1085497268139008167),(215,98967926177929),(221,74962256289203563611160654),(230,136349643128921),(231,16913219707),(240,16912957563),(241,16912195675),(242,1116994972370542650),(244,102816552321087),(245,1080963976731164735),(262,38690127742189355659812926),(265,871585959134110393705593700480),(270,9003105606937009897652),(273,36272091640008663909163026),(278,842273746773524627),(284,8929061901822569136274),(288,9298276039463301210279),(300,138548934844502),(316,15975429839976319565850),(317,11585104750433446215706),(318,11585104749883086422042),(327,138554706968699),(328,79167991570447),(329,11879702640),(335,7545972485668694533214476157222994),(336,1292603469383532623),(337,216059672625224),(343,1135043455740772441),(345,8043492070650799120522),(349,1044962121573064870),(351,9298140900131283918875),(363,4464580483633895383057),(365,127008761258150),(367,132506990485680),(368,16108036313),(369,11812446361),(373,1540278906819895321),(375,9298276039463032750258),(380,139104395944109),(381,4575283473772280610860),(382,1135028616763703505),(383,1094473127419953215),(400,708171223601909578370112487526),(414,139104395567261),(415,116562259992721),(416,132505379938511),(417,71334740879533037279838348),(418,25390246454815972804149254),(419,11611119761),(420,132505379938449),(423,131955422773392),(424,117112015798416),(426,139104597442741),(430,11437787504121773080598),(431,38690127778218153752592446),(432,139104597442737),(433,93698650868063353616777238),(440,9298244507665215881385),(446,1121529913046393045),(450,133605831155925),(452,133605831123122),(455,792729752825897095),(457,9150670557827942449320),(458,138552894513230),(460,138554640228521),(461,10551929455767118389273),(464,8043618171433854951451),(470,13577348635934461386769),(471,16241868923),(484,136903761952921),(486,136354006220952),(487,10552519480646496935958),(491,38689684921239748699480089),(492,9150566947541339070491),(498,38688983931440402878668822),(504,1080981568514555993),(518,37480131907821365445066780),(519,139103053766856),(522,139103053611165),(526,138553297944732),(527,508966138500841551),(535,1425432),(536,1139544312495120556),(541,544999332760911897),(544,16174522521),(557,1089998668676251814),(566,1135020366264770638),(568,963856092365529116),(579,1121530462063894697),(581,9187577558973267247304),(582,76171477306276163790143656),(587,37783101318056363772248104),(588,1135024764043100249),(594,76171477306276165937889480),(595,13577348635934797389872),(603,842272097841774731),(604,1396163716932059167),(606,7896026205551489114135),(607,9187577559523492823249),(608,132506990485703),(614,14905523218638552064018),(616,1585329197415915537),(618,139104530333877),(629,13872528070710057959509),(634,102814673199251),(641,1117027414004564148),(651,1135026963468754974),(657,8855473044873370263623),(664,85770296336414),(675,1909596618937450558),(677,136355549028477),(682,213856219643910),(683,316949223900415307494430392345),(684,216055242899462),(685,1860057022566613051),(686,213308745809960),(687,220457719136328),(688,222652312666118),(689,224851335921670),(690,224853617901608),(691,35561027454847152965491024596830437390),(692,3481969),(693,235853834846288),(694,3547451),(695,3357667750071486357530),(696,1117005967486820430),(697,3547409),(700,3318037),(702,3449113),(703,3514649),(704,3547417),(705,27202970889757340920266758),(706,8658059376),(707,1049465169229701263),(708,3547421),(709,3383583),(713,3514655),(714,1292603469987692606),(715,1945625415956414526),(716,3187015),(717,102816082608267),(718,85837127803408787347546131),(719,3350827),(720,12322888959833657434129),(721,272363433217689461274695614478),(722,1364661064025620542),(724,3547439),(725,3186995),(726,1288059732078313497),(727,3055923),(728,2892087),(730,16174653600),(732,3547447),(733,1558295504352665629),(734,3416379),(736,2031745),(737,10552519480646496935950),(738,4722929496600848564284),(739,3099395317538511470598),(740,222656742391880),(741,563010432668467262),(742,11544101017),(743,563010432668401726),(744,224306009833544),(745,102266595106962),(746,134156727574675),(747,4169459615996903292945),(748,1085489020191482032),(749,127558852329543),(750,1099011914909311159),(751,3383631),(752,16107036775),(753,62871780364736984255660168),(754,3514703),(756,34457559077345613054541842),(757,508963938672173104),(758,391843407506694170),(759,3383639),(760,34760011924706101771681818),(761,38689869393186286190911510),(762,3514711),(764,12765709898993713274909),(765,10588994098295986184221),(766,3514715),(768,38690238463189493366849596),(769,102816284000428),(774,38689684907725102667874374),(775,65893357053015609914392722),(777,16174538905),(779,3383655),(780,3449191),(781,38690127728650516680753178),(784,1080983767806247005),(785,12549775387),(786,66528238829648),(788,113945981374128907642273872),(789,16107552879),(790,810744151469572235),(791,38690127728651067040546842),(793,3416435),(794,3449203),(795,13023950818972875243570),(796,9335169526511208620205),(798,34456525915544701768908806),(800,12081045679),(801,38690090862199362336251929),(804,1950092727203282966),(805,136905372303529),(806,11585073225236054728730),(807,316950433490448339558178979902),(808,100067236364351),(809,51513710396729226097180016930447417371),(810,4501514511326464565310),(811,2892111),(812,76473708761179823500034248),(813,1891582220427968574),(814,133605831188693),(815,2064513),(816,34155069322977379661070353),(818,1396179110363324438),(820,819750799357239312),(829,193522167308361),(831,1135026962529230864),(834,6715398552734161813527),(838,38689869388681037228515350),(846,4169378535257940418582),(849,1121528812594897041),(851,8855473062466562695215),(853,12282355872),(854,38689684921226004602806294),(857,9187573055923462799573),(869,132502963167313),(870,4722915965458048081942),(871,981884786002575423),(874,1080963977804906559),(877,1032536902406527517464153514015),(882,1121523314097201318),(891,12322920480632666726414),(899,133603213631648),(905,13873041484916540252264),(906,38690127643098068826939421),(912,136353804640345),(917,842259452384067718),(924,8486430102296889712670),(927,1117010367815032890),(928,131956832059503),(930,4464621031976145190991),(931,131956831797359),(932,1117019161626460249),(933,8486186887577791701081),(934,1117024659184681049),(935,12550815771),(936,3449209),(937,157788039708697),(938,1544768759129096206),(939,576527280542285912),(940,842273747444818090),(941,1139544310817661106),(942,2892063),(943,1589804755402801166),(944,1860057023036375102),(945,837765749099577482),(946,316949526353235657380768178207),(947,38690127778221452690128958),(948,316949526353253673979106279450),(949,1589841045394145342),(950,4722915982503230177342),(951,9150666051479267909830),(952,3547423),(953,1927611017446932542),(954,272365548727170802235864170510),(955,1585337445162614801),(956,1288079525166702606),(957,1094477525801844870),(958,138555110105300),(959,1085497268139057325),(960,1288059732078305294),(961,1099011914909302966),(962,139104596893867),(963,1139547611231568050),(964,842269349062525062),(965,4612172455569883889693),(966,3514721),(967,3481935),(968,8486488664491651391611),(969,3449143),(970,157788509274192),(971,102266796490815),(972,102814874558598),(973,3383643),(974,38690127647603318124593226),(975,2515249074904044549947288090566683),(976,2580767),(977,15906218144),(978,139102986281120),(979,1409177),(980,3481903),(981,3383607),(982,15436726383),(983,2810167),(984,1292567181607092246),(985,3449175),(986,284753715345052500267926495246),(987,3247018808627060531226),(988,1562819447629922366),(989,2547999),(990,11745468576),(991,842268799373885578),(992,133605830647955),(993,2892119),(994,3416445),(995,792729753027223687),(996,842272098110193806),(997,932341891634380959),(998,213310893555784),(999,12081004697),(1000,13282155690358707970088),(1001,12550815883),(1002,102815008776326),(1003,1139547611231699122),(1004,38689684907725102667841550),(1005,544757696995541912651406917772),(1006,3416411),(1007,1139547611231748312),(1008,9003105606939157643476),(1009,136350046101534),(1010,1085494517078286505),(1011,136351656714294),(1012,26599578080276728162492430),(1013,14631256187),(1014,1044962120432017583),(1015,16174530623),(1016,1094498968694833299),(1017,1523775),(1018,38690127728652164672962574),(1019,16644964481),(1020,132505715417264),(1021,136351657074840),(1022,1094498968694874259),(1023,1089973926376145066),(1024,1135039612819210412),(1025,8486484158686758821927),(1026,83566574952471),(1027,138554572284025),(1028,16107036751),(1029,12550840474),(1030,693273021171880193123770572810),(1031,1116992775226917016),(1032,206716307144729),(1033,8892267494516890919078),(1034,1589841045326987352),(1035,9298276039463032807607),(1036,139102986346675),(1037,16980344949),(1038,16979501149),(1039,13873068568094002118772),(1040,139104933011676),(1041,96768432914478),(1042,747677258038370319),(1043,131955220422673),(1044,9298248997517256466510),(1045,1693481561586868312),(1046,9150670557827942711496),(1047,13872528070710125060121),(1048,1094477526070509718),(1049,104576584816600607743238175),(1050,76171477315273469722001586),(1051,1585334694974251033),(1052,136905573990569),(1053,136353334362202),(1054,37177715971965069641859094),(1055,157788509274200),(1056,38689020824928550297747478),(1057,10551929457416385806361),(1059,1094498968359362743),(1061,139104395952301),(1063,4722915982503498678334),(1064,1121528814205984976),(1068,127007620407462),(1069,247725469376626702),(1071,1135039612819579088),(1072,120409074057375),(1073,132506990731433),(1074,4169378540207890579470),(1075,1121528813870252208),(1076,4722762847470978908182),(1077,1288079525166702614),(1078,8892375597952793968813),(1079,134702725243050),(1082,38688873210443563975000081),(1083,1288061931101593622),(1084,10603716655),(1085,544997684231667737),(1086,38690127647603318124593178),(1088,38688873214947163602370582),(1089,1657386792527921231),(1092,1585337445699518489),(1093,316949526353235657380768235542),(1094,1873567821918486590),(1095,106692426510490925729153116),(1096,54104153343737156919058458),(1098,38690127728652166283804694),(1100,38689020788899753278783502),(1101,111225898279995991998980144),(1102,1288077325875011610),(1103,37481017459623294560436276),(1104,15503999145),(1105,136904701657257),(1106,1121530463808970968),(1107,12765561280205473407007),(1109,10551893428619366842385),(1110,9298276039463033012434),(1111,34457706651298202730954770),(1113,193521630511121),(1114,134156727500883),(1116,9298280541963484373200),(1117,26599578134319923690946585),(1118,38690127728652164672995350),(1119,16711581868),(1120,2039980),(1121,995415378108162204),(1122,792729752087707787),(1123,36573216146140614382264334),(1125,1085494518957662409),(1126,16174547089),(1128,1121523315976626377),(1129,132506722107537),(1130,1139544311555875029),(1131,1139544311555645621),(1133,68623707749469040032536404521996910671),(1134,12081045649),(1135,38689020788899753278783510),(1136,1950157049103310870),(1139,4722915982503498612798),(1140,563009332418404381),(1141,8560329705972183711912),(1142,9187564032779745624237),(1143,136903762043084),(1144,5801308950768048777652101408342063),(1145,4722758340022389432345),(1148,133603213631642),(1149,139104933011692),(1150,139104597450925),(1151,93696068076206600116166678),(1152,1288077325875011598),(1153,36272091640008665385730100),(1155,10738671761),(1156,10551816865776434126862),(1157,16174710961),(1158,10551947485560669921311),(1159,11812462749),(1160,508966138500808783),(1162,84628054112583101765001223),(1163,1139543212782157992),(1164,9335169527061635563692),(1166,12618090910408166268950),(1168,1094477524124123270),(1169,247725469376651278),(1170,139104530170037),(1172,16980582641),(1173,6715367030839668039826),(1175,97318457401482),(1176,12765561280206010277917),(1177,12215238719),(1178,4612231014461546676249),(1179,96218408689806),(1180,819734302455095350),(1183,1085463729074946190),(1184,1044962122311000233),(1185,316949526463875575679866322961),(1186,1121529913046163637),(1187,1040428282691272873),(1188,12550750355),(1190,8966135548799832473746),(1191,130304208887976),(1192,1085495065357689003),(1193,8523413684433464967302),(1194,1040455773166624934),(1195,1139544860774793372),(1197,10805829648),(1198,15385134060407697850418),(1200,1135043460169924701),(1201,927828394320977935),(1202,316949526353118546195653009422),(1203,130304678707373),(1204,842272098110234792),(1206,12617969311018801094687),(1208,1585337445967921181),(1209,391843407506694158),(1210,193521630543951),(1211,102816149790890),(1212,102816149790893),(1214,102816149790873),(1216,12483682473),(1217,102816082665626),(1218,12550840490),(1220,3357703783266551832602),(1222,1117012564556595289),(1223,13872528070710125273191),(1224,3246982779830578323470),(1225,544997684231217169),(1226,4868362679073686027381537489682572),(1228,120409073991839),(1229,1089973926375932050),(1231,1499308),(1232,138553096110173),(1235,10201538649),(1236,98967926169768),(1237,12081045675),(1239,516120),(1240,136901748449451),(1241,139104597442732),(1242,16980508853),(1243,10603716663),(1244,12215107647),(1245,6899893027718909018257),(1246,102815881289882),(1247,1841989291971141638),(1248,96768768532615),(1249,98967791911054),(1250,995398333932773533),(1251,139104060317896),(1253,130303873360038),(1254,1135044011469701289),(1255,69822329064270008021229734),(1256,15089576277628300705802),(1257,1121528814205984944),(1258,842272647798948011),(1259,72845492303137862524829848),(1260,16913465473),(1261,9150404799260976144438),(1262,136353804386393),(1263,133603213631658),(1264,117657945710681),(1265,963883580156223566),(1266,12282396844),(1267,1080950777423978526),(1268,14362542169),(1271,1139547061408858292),(1272,14352084853336527945734),(1273,1022416083205062823),(1276,11677851727),(1277,131957301805227),(1281,1067455378080784550),(1283,837766299459616934),(1285,76473708756677871126536344),(1286,1044959922549473415),(1287,9335169528711037714604),(1291,40378910957826702684406987016389492762),(1295,8486430115490425069607),(1296,15435948079),(1297,981870484633411611),(1301,34760011924705551545983001),(1302,4422015949713788319180681694666766),(1304,963870386016215063),(1305,4501550550019356622910),(1306,14631010397),(1307,4501550550019088187454),(1308,16644243545),(1309,711654509138894875),(1310,6862891406993494630427),(1311,7896044219949998620695),(1312,69518842685763405895426071),(1314,132506722099345),(1317,126449676312647),(1319,13825335343),(1320,11745362065),(1321,1099011913835569335),(1322,8966090515553142882451),(1323,1067480117562171565),(1325,4612104892778641981480),(1327,102816485163155),(1331,7637789812264853913735),(1334,1751930493697449994),(1335,1085489020795486384),(1336,1253496),(1339,604188189753721874775044161715),(1341,941366133386502310),(1342,16980476085),(1343,139104396083376),(1346,76171219011303095710113963),(1348,131955220938833),(1351,932341891634348167),(1352,1794126),(1353,842269349196734606),(1354,38690127728668110678900762),(1356,16241369211),(1358,623987672012961334666455547966),(1360,10268385367),(1362,842272098110210202),(1363,16643727447),(1366,10551893428620440625174),(1371,38688983931454148384645149),(1377,1695774),(1379,8117553791813285003411),(1380,13825351761),(1381,1139540462795186354),(1386,8043492070650799079567),(1388,569517707998579937309006938246),(1389,224306613780509),(1394,139102986543277),(1395,1094477525936357548),(1396,16242131067),(1398,981871590655615111),(1400,8117382631936224346265),(1403,13892272158),(1404,6040436766),(1406,1139547061408858291),(1410,594273483849931506412323307582),(1412,16913219677),(1414,9335147005764091469994)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2014703,get4 s2014703 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2014703 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22aa422c35105f9 0x1dc436086770226 0x1c7401080cd0c22 0x1cd45448a329093) (w 0x214e1a388be909b 0x285a42ac0650f01 0x106242bc0211122 0x204a42ec2a5054e)) (q (w 0x16940f34871832e 0x1e5445545a58312 0xc4445348738662 0x173c3b887dd0ef2) (w 0x21fe0108597111a 0xbf22ecc3030bb1 0x1b0217ec8b90d66 0x17a441946b38852))) (q (q (w 0x1f7406b82cd076e 0x1ab42e785cb152a 0x22160898021111a 0x267c1a880910b69) (w 0x176440981f30832 0xc369820b032e 0xe5c38488850db2 0xfdc13a814f0996)) (q (w 0x9d40a783f710fe 0xd4c3dc883286a3 0xd44221865d115a 0x9d40a7802107ee) (w 0x176410b867686a3 0x841fb870310e6 0x110c32e84190226 0x1534359835105fa)))) (q (q (q (w 0x211443887fa86a3 0x6042da834702e6 0xe1c1c884e30486 0x82c2ec82fd0832) (w 0x293c3d686d30732 0x2ac56c4871883a 0xd4438e487f800e 0xd4639b827510e2)) (q (w 0x215a438c8090e05 0x1b0242bc2890216 0x1cc0de48859066 0x2742cf861b02ba) (w 0xa1c2f485d10146 0x1b6c1db82e905ce 0x61c08988a71066 0x1cc439a86c10caa))) (q (q (w 0x1f743c687030852 0x22343b987710ada 0x8426583970b2e 0x21c42a58275029e) (w 0x61e38e835107ee 0x174a0dec3690469 0x1ef446042878156 0x167e4ba87308adb)) (q (w 0x137a2e9c5bd0db5 0x25230dc519089e 0x1a4c370832f019e 0x9c438186c10e62) (w 0x1b6e067869c8cab 0x61c1a882630ca9 0x9a40de41878852 0x6f613184df09c2))))) (q (q (q (q (w 0x61e39b81870e39 0x214a1a8c8070e85 0x1b6c360465584d2 0x201e39886930dc2) (w 0x99c429c7bd0f9d 0x154448c173110f 0x217420e83d11127 0x19da44bc187071a)) (q (w 0x1b0408988750caa 0x1c0c20e871d0042 0x61c21488970756 0x1a4a0c3c7370a9a) (w 0x1dcc3c687351112 0x9d43f588848cab 0x17a404e88769113 0x1b022f4c6a10d72))) (q (q (w 0xdcc2f483110b86 0x10dc21a8a95059a 0x164c3c6888907d2 0x8444687730fba) (w 0xc4651d82750fd6 0x230a2f4c7b102ad 0x279c35c4897854a 0x9e613c86109153)) (q (w 0x1e1a419c5251065 0xea2143c3a7050e 0x15442ca461b8c36 0x9d4010872311e2) (w 0x22de2a887089163 0x1b0a461c90b0bb1 0x22122a7c6c70a9e 0x280c26147b98f72)))) (q (q (q (w 0x2ac1d4844f08aa 0x19743ad8243046a 0x221610585d90836 0x293c2c283111161) (w 0xfdc1cb88850da6 0x12cc21485270996 0x1392442c2750fd6 0x2214221894d10fe)) (q (w 0x2122442c89704ea 0x1c0c10580550b0a 0xe1c20d85d9042e 0x10a429383f7110a) (w 0x28ca424c4b3030e 0x1bfc391871f065e 0x843f588710622 0xe5c42487f704ea))) (q (q (w 0xc4621484cb07ee 0x18141a9879b1111 0x13fc12180cd09c6 0x26040c0817502e6) (w 0xfdc105813d053a 0x9d40c383110852 0x218c29984e29093 0x9c075819d0156)) (q (w 0x11dc15b83a908ba 0xea2013c0550852 0x139429980ab0982 0x9c22184df129a) (w 0xd4c3dc44c1882a 0x21243698a4f0982 0x10a40c3802107ee 0x161413a87eb0622)))))) (q (q (q (q (q (w 0x1c7425981870a4e 0x1ee63fb80688983 0x1ee4424c17310a5 0x1fac01087610c0a) (w 0x1ee643887f704ea 0x203c426c1751099 0x1fac01087b900aa 0x130426a887104ea)) (q (w 0xc460c3831107ee 0x6044e589c71025 0x1974221825f032e 0x82c12e85d90836) (w 0x161400144c1912e 0x149c13a84c10da6 0x170a260c4b3030e 0x204e3b88197104a))) (q (q (w 0x7cc01481970581 0x31402c83a90c82 0xd4c36083cf0b86 0x18143b8879b07ce) (w 0x1fac26a80690c22 0x10a43fb8a3b04ea 0x19ca412c3f7112e 0x21d4308871b1026)) (q (w 0x7340348a2301b2 0x1bfc391871f0d7a 0x841fb8261104a 0x9d43f587f70852) (w 0xc36940d990e2 0x13043fb80d90e37 0x60206cc311030e 0x97c105825d027a)))) (q (q (q (w 0x61c06c83110e36 0x61c25985270b0a 0x13541fb87b88983 0x1c6c0c384c101b2) (w 0x36626087f70622 0xea2188c17514a1 0x113c1558387050e 0x23ec221830708f6)) (q (w 0x36427b8519037a 0x29ba06cc18704ea 0x225c1e880550416 0x3641c6841b0606) (w 0x1494010884e837b 0x6f4143c7f710e2 0x6f606c83ab07ee 0x1c0c4fc8585109d))) (q (q (w 0xfdc25987f90416 0x14941d585270042 0x3640de8187082a 0x3641d583f7050e) (w 0xe344ab41bd8e3a 0x61c0de84f701b2 0x6f41e28187082a 0x1df42ee40d981b2)) (q (w 0x6f62a58350830f 0x21741c688b907a1 0xd461158968850f 0x1bcc0a189c5050a) (w 0xf16422885f08f2 0x24821b8c17d06e1 0xd44141444f8242 0x6641c74351850a))))) (q (q (q (q (w 0x66c0748830871f 0x23e4024872a81d3 0xc0c143419b93be 0xbf41c683c70832) (w 0xd1c1e287bc850f 0x110c12183990302 0xe1c1c8865d09c6 0x36410585d90832)) (q (w 0xf1606c86f285fb 0xf1e301822b0301 0x16d40a188f90ff5 0x13061cc8055078e) (w 0x106418183071059 0x1304221865d10ba 0xbf620e82fd078a 0x1ae436c89650d15))) (q (q (w 0x251446184188983 0xa1c221865d0de6 0x1b92143c0d905fa 0x66422f42fd8322) (w 0x1cac2274419857a 0x26c18f444f8242 0x1616074819a8a97 0x1a542eec0cf1559)) (q (w 0x12da372c6e30d86 0x1e6449082851016 0x123a25bc29d035a 0xaf40cc845d036a) (w 0x2132247c6f3089e 0x66c21484b70ca2 0x217424786f310e2 0xfdc06c81cf050e)))) (q (q (q (w 0x1fec1e3419b883a 0x71a1e3c29d035a 0xf1c0a182850ff6 0x66c00280e900aa) (w 0x36442e848f0de6 0x15b2074c287083a 0x66e13783510286 0x9c41fb88070e05)) (q (w 0x16141e3c4290da6 0x36407486f30336 0x1952074c287083a 0xf9c07e835104da) (w 0x205c4dc888d0fba 0x66e0de844310e2 0x123e50f86530db1 0x1cc39385a50dc1))) (q (q (w 0xa0c0db8219091e 0x1ea41f380fd050a 0x196c2a387dd0f26 0x26e436086d3111a) (w 0x1bcc214819b030e 0x21c40e780d907ee 0x22b41a98287037a 0x1c7407484430cba)) (q (w 0x66e0a1829c830f 0x6f6137864106a2 0x25140de8263078d 0xa1c20e80d90de6) (w 0x3a60c380e90886 0x294a0c3c7810d11 0x1b8a0dec3870722 0x1d3a143c7290312))))))) (q (q (q (q (q (q (w 0x1ec455643c78456 0x123e022877a883b 0x6040df89cb1619 0x283423b847f09aa) (w 0x11fe22781990832 0xc7402083e30b05 0x18143b885df02b2 0x35c47384370c22)) (q (w 0x1384360821910b6 0xb7c02c83290a66 0x1214103818f098e 0x3641fb86390302) (w 0x110c46b87ad0852 0x1fec4d94041801a 0x1cd421d869281b3 0xa021f1ca8905bf))) (q (q (w 0x2904127443b8c1e 0x136c21d448590b6 0x24e418f44b786d2 0x18142dc85df090a) (w 0x1c0c36080cd0c22 0x112436f448592c6 0x1d44287878103ce 0x1cd434985a90ee2)) (q (w 0x121406686110c12 0x1a5a066c9630d82 0x1f9c224c9230aa2 0x1cc36044858fc6) (w 0x1cc2244547863e 0x181421b87e30fce 0x293c38185470bbe 0x24415681f30da6)))) (q (q (q (w 0x6a4469845d0652 0x864115818108f2 0xa6c2ec841b0eb6 0x11263fd83f702f2) (w 0xa74407820b15cd 0x112621487fb0892 0x3f418f81591151 0x1f24156828300b2)) (q (w 0x7140d4845d0ef6 0x25dc1c782731416 0xb7a2a3c8710412 0x151c36986e5065e) (w 0x184430287710bbe 0x203c273817900d2 0x13543fb80d90e06 0x3a41e283f70892))) (q (q (w 0x26c16f44498852 0x255c18184e70cb2 0x110c38188d50836 0x225c07483f70892) (w 0x1126105897c85bf 0x112426a864112f9 0x3a41e282df00aa 0x121402086e085bf)) (q (w 0x27140c7821900b2 0x18e414e88d70302 0x11fc10584430e06 0x10540998429089e) (w 0x10607483c505be 0x9c4a782150ff1 0x8ac26c84dd0a6a 0x232c0a189c5050a))))) (q (q (q (q (w 0x203c2da8ae6804f 0x293c51c80cc831f 0x258c10c81b7090a 0x5d44e28027050a) (w 0x104369818f0286 0xb7c20a842907ee 0xf8a013c0e9078a 0x203c0ba80d909ce)) (q (w 0xb7c1fb802709aa 0x9e16f889301d2 0x9e01384291371 0x186c2148aed01d5) (w 0x225c4ab848b070e 0x9c44a782851292 0xc1c477883904d2 0x13dc1e289290a6a))) (q (q (w 0xa12020c0e9004e 0x9a44a783610336 0x23bc24385190902 0x10420b88fb082a) (w 0x3a41e2802709ee 0x11541e883a8804f 0x1ff411682610886 0x225c21d84b701ce)) (q (w 0x1060de822f12ae 0x10a402089c50e0d 0x9c1e2822f01d2 0x1c22013c02704c6) (w 0xc3c44c40419052 0xc5421b40cd862e 0x1e6c3b8860502b2 0x33606683e90bfe)))) (q (q (q (w 0x36651884bd0d69 0x168a073c20b0da5 0x83c47640e98312 0x66e038863c831f) (w 0x1bf436c89730d71 0x1afc4b986de837b 0x25cc343422d8e1e 0x8c0d042df8d06)) (q (w 0x11404281f2861f 0x161c0f843178342 0x21ac51e43c583de 0x9a43ff43e382ae) (w 0xfa4134896887d3 0x1940ad43e984de 0x1216031815a88ff 0xef61dc83bd0ba1))) (q (q (w 0x32a17dc3f905f5 0x32e0ff838f088a 0x10da243c073063d 0x21fa245c32b07f6) (w 0xa8455644b7884e 0xdd405085c68543 0xe0404b85c6897b 0x21440ec886689ab)) (q (w 0x3c404b81568a8f 0x16540ae4097818e 0x15b600488c482bb 0x1f622c2c0190979) (w 0x16bc1124587865e 0x21e41eb44f389e6 0xe7a255c5530956 0x195c37b45a58f86)))))) (q (q (q (q (q (w 0x151429f8331086e 0x12e02583268b53 0xc9e290835b0ed1 0x4b6093812d0859) (w 0x87c290c1030bd9 0x8044a8893e8b5f 0x17fe4c287fe8bb3 0x1bba13dc7a104f5)) (q (w 0xe721e7c3cf07c6 0x215a1f1c3b501a2 0x257444644018802 0x41608285ac8c1f) (w 0x131a31cc3fd0869 0x7f44bb465388f2 0xfcc1b64655837e 0x7c418781ee87e7))) (q (q (w 0x76447d85fe861f 0xcbc21c465783a2 0x1bde24885348cb3 0x1bf60bf85011365) (w 0x2612383ca7d13dd 0x2bc1b6470f93aa 0x25c2057c38707de 0x2a144bb436d902a)) (q (w 0xdcc01f85c6870f 0x2a5449888a7013a 0x164c0ac80150bfa 0xb3408188bd0ee6) (w 0xa7200ac8e7109e 0x1f0c48e409d9356 0x239a1b9c3b30872 0x222a1f7c54d0816)))) (q (q (q (w 0x832394c4ad0562 0x13a4327420d8952 0xcdc3e6451b8a36 0xa342ae4335866a) (w 0x19540c043378516 0x276409d87f68c9f 0x1434267839c8ed3 0x16b42c787510f66)) (q (w 0x16b61da80cf0bda 0x1d622fdc5fb0209 0x19923acc1fd037e 0xe7a3d0c39f0f5e) (w 0x2a427a43198632 0x8406786ac89eb 0x5ac405809c8d5b 0x1ffa08dc11b050a))) (q (q (w 0x2b523d4c53710de 0x263442047af815a 0x1b0a3d8c5430a76 0x2a4457447b38aa6) (w 0x1a0c1b986ba8f73 0x74c0e343738d8a 0xd6c38e46c58126 0x213a269cae909a6)) (q (w 0x1da438d47c38766 0x1c6e117875904c6 0x89e38d822713c9 0x97c12e87590301) (w 0x1fdc53f89d88e37 0xa040e881d50006 0x1b4c1318227133e 0x109c01342278e36))))) (q (q (q (q (w 0x15443ab471b8842 0x27743b4c4e70eb3 0x97428182610e36 0x140e29a853907ee) (w 0x197426f83eb0fc1 0x1d34010876c8cbb 0x1de434147d98dea 0xefc0f281cd0ee2)) (q (w 0x1f862a88a370b2e 0x1bc433689930d11 0xebc3ec87e10042 0x1423ecc13f0aa2) (w 0x13841c485330182 0x15b403e8a890fb2 0x110c24e817f0012 0x7c40b1817900b2))) (q (q (w 0x1f63de81fd03aa 0x1bd4336878d1165 0x1d9c28680210c8a 0xb9420a853709ce) (w 0xc943f583cd13ba 0x21421184270646 0x1544019817900fa 0x58c24e813f0912)) (q (w 0x1ef40fe81d503e2 0x7943a286ea8067 0x1faa03ec6f10dea 0xdfc3cf41e58f22) (w 0x14343bc8159059e 0xd7c42782f71152 0x1f843a887710076 0x15440f2865b0b2e)))) (q (q (q (w 0x2c03e8021027e 0x58c019807b00ea 0x95c0ca81f100b2 0x127452b81d504c2) (w 0x267c3de81fd1396 0x89c281849104be 0x21aa019c7350a4e 0x108c363872301a2)) (q (w 0x1d744b8403b8856 0x1c5c34b81cd0736 0x1c8c21286c70842 0x1d7c21c407584c2) (w 0x734198806501a2 0x5d40b9867d0d2e 0x1c5c03a86af0d56 0x108c21086c70e12))) (q (q (w 0x1d60108723084a 0x1c5c4ee883f0075 0x44c4398709084e 0x5ac33e86970d8e) (w 0x84355817502e6 0x89c37c807507fa 0xee019874313b2 0x28c1bb84cf0445)) (q (w 0xff428f87150c02 0x33400a407d8512 0x9844ee84270e12 0x147c01089d90d8e) (w 0x1abc085874307fa 0x1c8200ac2270df2 0x9e200ac0150852 0x92c00a897100fa)))))))) (q (q (q (q (q (q (q (w 0x1d0c144851f13b2 0x89c37c86af0216 0x1be43a180750076 0x5601989d9044e) (w 0x1bca01dc13f109d 0x65c1204075844e 0xea03ec17f1386 0x7c40cb81d5031a)) (q (w 0x5ac0b189a11386 0x10a413089e10f7a 0x89c0a7801513b2 0xee0fe817f0066) (w 0x63409f89a70115 0x65c0ea826100fa 0x544ec89c303e2 0xcc11383d3029e))) (q (q (w 0x22a2085c1fd02fe 0x164c3bc86bb084e 0x213c3b98a330762 0x278441f41e58042) (w 0x21c41308779084e 0x79602c81e50d82 0x295c38884270f59 0x10d419483b1098a)) (q (w 0x1de42c58605086e 0x1a0a111c0590d82 0xefc2c9877904c2 0x794111884f0ee6) (w 0x89c0a7801513b2 0xf4c01d81fd0066 0x796010810b00b2 0x1cf4194882b098d)))) (q (q (q (w 0x1d4430288b30872 0x163c2c5867f055e 0x26840a3834702e6 0x276411381e507fa) (w 0xec0fe80150066 0x84085805907a6 0x1b4c4cf80750f7a 0xac42d284348077)) (q (w 0x1bc437686eb147e 0x1ccc21e82ee80eb 0x12b4158855b089a 0x42e21a86050c2e) (w 0x3441a3847f0ce9 0x42c34886bf0642 0x5fc21a86110ee2 0x784427410b8042))) (q (q (w 0x51e4e583930e82 0x1a2c02088b507c5 0x1d5c08584e715f2 0x51c0c1825704c2) (w 0xec421a86050bde 0x108c21281fd04be 0x276400a871d0842 0x10601082270066)) (q (w 0x147c42782610399 0x8402087190186 0x276438e84210846 0x98403a40418066) (w 0x108c21280410e7e 0xcc4ec871d0842 0xd1c0724041844e 0x1c0c4388587010a))))) (q (q (q (q (w 0x117426182ad004a 0x1dc43a8850f08c2 0x73421a86110c12 0x270c022805904c2) (w 0x10840208a57032e 0x276438e84250846 0xcc0fe817f002a 0xaa41764041844e)) (q (w 0x138c054877d07ea 0x1d61b5823104b6 0x10e419484c51511 0x118428787510c12) (w 0x1de03b80250fda 0x268421080750195 0x1dc0058085068e 0x58c0228a5707ee))) (q (q (w 0x65c4e181fd053a 0x108c584407582fe 0x1d613081cd00ea 0x276400a80410886) (w 0xe2c1b740778066 0x95c0bc82ef00a2 0x15b402383f5053a 0x7f40bf8009008a)) (q (w 0x1094130842107ee 0x236c37640478066 0x1814010837f0de2 0x6ec21c876d0c4a) (w 0x8e41c984cb1512 0x1c0ca89c11396 0x7843d68047010a 0x73421081fd04be)))) (q (q (q (w 0x1d4212807704c2 0xcc4ec80150082 0x1eb43b94047844e 0x2764020807503c2) (w 0x77c01d82270066 0x108c38e4051802a 0x1460ef803b00a2 0x1de1f8832f13c5)) (q (w 0x2a62c9826300a1 0x1bec35889090d91 0x1a3c068815a8187 0x108c2138af70e1a) (w 0x26841a382128197 0x7540c640d193b2 0x11c54489c303e2 0x73421c81fd02fe))) (q (q (w 0x1e344ec826101a2 0x77c01d804100a2 0x1a02023c2630066 0xac420585310fd2) (w 0x96419080c308da 0x10942108047068e 0x1443c680cb01a2 0x5403a8261039a)) (q (w 0x2a4019804113b2 0x98c0ef803b044e 0x63409f808a808f 0x7c403e81d5051e) (w 0x73402380591386 0x2764020807504c2 0x98c01980150076 0x7f40bf81df044e)))))) (q (q (q (q (q (w 0x2a2443d8688808f 0x1fbc1a386f504c2 0x1094211869f0de2 0x104377840b00ea) (w 0xcc00a803b0df6 0x14fc01081df044e 0x1de200ac263008e 0x544f240338b2a)) (q (w 0x1704001401584ba 0x5613180150da6 0xee0a889b702b9 0xecc020c0d5073d) (w 0x1464d881f0808f 0x1b4c499853f0005 0x1d656187028007 0x54403ec0151371))) (q (q (w 0x91c4d9407580ea 0x2a627b83608117 0x128c061c17f0ffd 0xfdc2cf40cb93f6) (w 0x19da068c53711fa 0xcc424084c90422 0x25d421b87310652 0x3961fb840f0a66)) (q (w 0x124424e889b0e61 0x14ec06880e50a72 0x18440c58ae90a82 0xec421a40d18c62) (w 0x14ec29b83f701cb 0x98c1f4410b8316 0x51e1d780730da6 0x24043b880d1117d)))) (q (q (q (w 0x1bf40a382630dc2 0xfa41d740d18316 0x27a40528676828f 0x51c36982a103f2) (w 0x150c29d86e101ba 0xe5c06881f70e62 0x2bf449480a584c6 0x1ee41d7818b1596)) (q (w 0x109436084210e22 0x9fc56340d195d2 0x22020a3c819046e 0xa0c07e80a5154e) (w 0x104418087a9028e 0x14ec39880cb065e 0x1ee41d7818b0a86 0x109436086e101ba))) (q (q (w 0x29657484210e22 0x112407e85ad0d25 0xebc29d86030506 0x109436084210e22) (w 0x37c0c5813b15d2 0x32e3998a990966 0x8dc0a3800905d9 0x51e21187a91032)) (q (w 0x14cc08586490c21 0x37c0658219028e 0x34405284b30936 0xebc54c818b0a86) (w 0x109436086e101ba 0x89c57484210e22 0x82c4da40a5875e 0x3463f781ea8197))))) (q (q (q (q (w 0x25c2085c71b0cb9 0xa6455641478a9a 0x62e258848682bb 0x19620c6c54d0c71) (w 0x264403a41958aa6 0x77e16b8074832f 0x1d20f2c54d0b89 0x20c03a41eb8b52)) (q (w 0x7de14c87748107 0x152a0fcc2970bd1 0x2c425b42119012 0x88e0bf870e8163) (w 0x1072068c0d10dc9 0x154c1504227852e 0x5460a884aa8463 0x33211cc55106d9))) (q (q (w 0x147420040cd8a7a 0x91e07687b08483 0x192a125c0750981 0x12bc074425982fa) (w 0x96e2a4851a81d3 0x83212ec7f7103d 0xa64118420d8aa6 0x3362a280cc8463)) (q (w 0x227412fc4210e21 0x9c44f4814684c3 0x9842c58605072e 0x49439b86a901fa) (w 0x51a131c1cf03c2 0x1cdc3548263154e 0x3f4130858b0c0a 0x9860f081cf024a)))) (q (q (q (w 0x1b84130828303c1 0x10840e74261802a 0x1432130c2610e22 0x218436042638a76) (w 0x9860f081cf04c2 0x138c01584ff035d 0xbac0238353055a 0x18140ca8292835f)) (q (w 0x7cc0df81af0bde 0x2c1d9819903ea 0x59408c87030886 0x5421581670dc2) (w 0x4ac349812904c2 0x2941cb8283024e 0xe0c04c84f2824f 0x98c0788251047e))) (q (q (w 0x16041da854301aa 0x17bc31f85f70b72 0x75447d87fa82cb 0x29414081c702cf) (w 0x4a400a812704c2 0x2bc29b41278506 0x98405280af89c6 0x6be03f87c88253)) (q (w 0x9840d784ff0251 0x1c08c84430332 0x21841cb8283014a 0x4643ea82828233) (w 0x49c0b6829c8233 0x4640e88602824f 0x133208cc281024e 0x208405241278b92))))))) (q (q (q (q (q (q (w 0x49a0d7c2610253 0x9441bf82cf0132 0x1cd4321850f01e2 0x10e41fb82f7035e) (w 0x16e4302863f086a 0xbac2fb85ef0b02 0x1b8406a85430a76 0x22ba093c3b3002a)) (q (w 0x94402382cb0132 0x16e42f780f301e2 0xdd4323863f0b02 0x18943ac850d05ee) (w 0x14ec39a84e309ce 0xf4c05284cb0a86 0x5437080d50fd6 0x1e1c13cc3530766))) (q (q (w 0x984052812706a6 0x14d208cc119024f 0x1d640c084e70f46 0x9841fb826d04ce) (w 0x9c439a83b102da 0x1e9a147c1190d26 0x5b4130828f0f4a 0x155a08cc1190d26)) (q (w 0xa4e0c4828f88c6 0x59413b85b90971 0x9e44b688bb0bee 0x149c05284cb0a86) (w 0x1b0400a86e104c2 0xd820b2c5090232 0x16d414e83f70ed2 0x59434987a70f4a)))) (q (q (q (w 0x2a414e416584c2 0x592054c0a51252 0x98405487350762 0x59611887028153) (w 0x180c27f820b06a9 0xa0414e81d1013a 0x2a613080a50152 0x1d62057c0af0505)) (q (w 0x139c39a81d18762 0xe5c05783f709ee 0x2a13bc261014a 0x11740128325025a) (w 0x180c0d481b51386 0x9dc29c81d5129e 0xa0414180490886 0x2941cb80af09fe))) (q (q (w 0x1f041f9412d84c2 0x13f4141812d09ca 0x2941308397015e 0x9de1f584e2825b) (w 0x29439a81d109ce 0x9e609687eb07ee 0x29413c84f704ed 0x9de09682610fd6)) (q (w 0x1fac2a1847f1521 0x1d44286427981ba 0x5dc33b82790b1e 0x49a13cc3b10a76) (w 0x155419a4127825a 0x10d421c805f080a 0x17bc3b886051202 0xe7408080ff0bee))))) (q (q (q (q (w 0x17e06e853b107a 0xd4c27184e704f1 0x5cc33b86a900be 0xec4093869302ee) (w 0x5437080a9014a 0x6bc39a81190d82 0x23ea02fc12d04ee 0x11ec1558537060e)) (q (w 0x17c12f40a989ee 0x4061ed887281ff 0x9c29c81d50f4d 0x29402f8711084e) (w 0x46613087eb0502 0x138c0ab84e70ea5 0x2c3608369019e 0x17c38885430faa))) (q (q (w 0x12400a86e1014a 0x1a4c3f582810506 0xefc43a40498232 0x1b0457681750cee) (w 0x1c0c21485430a76 0x4643498283084e 0x1fac140809d0092 0x14dc27f805f0e22)) (q (w 0x9840528427004e 0x1c44210805f0e22 0x1e1c39a402780be 0x17c388826106ce) (w 0x105c4ab4049814a 0x2a43ef88ef1042 0x1cd43eb84f70886 0x9843ad80270092)))) (q (q (q (w 0x1d3c052805f0e22 0x1a6a013c0ff0fd6 0xfbc23840498482 0x134a02fc76d0932) (w 0x240c29740a98c66 0xee401c82890436 0x1a9436e832b077e 0xb342a686ff0d1e)) (q (w 0x174c14486a88073 0x153421b84350072 0x162c3e286050e6e 0x132c2e180150b1a) (w 0x3fe37980399342 0x1b8208cc6c10fd6 0x142093c3e5100a 0xf3c33986d30412))) (q (q (w 0x33c42a805900e6 0x49c34786dd0f02 0x5421a86110ee2 0x1c0c35486b30842) (w 0x49e214807d084e 0x33408989790de5 0x1b4c100871d0a82 0x1aa2096c8710962)) (q (w 0x4b458483ff027a 0x21c425886d30402 0x1d6c155412d8e3a 0x280c022849b0ef6) (w 0x130c1b882b7057a 0x11e410387e50322 0x44c1a886f2808b 0x1b4c2a080cd01fa)))))) (q (q (q (q (q (w 0x2494584871d0962 0x1eb409680450302 0x108425886d310e2 0x10a421386c10e36) (w 0x80640a818c835f 0x6be21381af0e05 0x1af436489350d8d 0x33c36e421b8d06)) (q (w 0x204434c42418d1e 0x2044391425f8e86 0x1f22130c3fd0d1e 0x38c1d480250052) (w 0x166c0b4897684ef 0x15413b800b038a 0x98412f41698162 0x26e44ec87610c7e))) (q (q (w 0x1a419484a484bf 0x18140b4825f086e 0x109c4dc894d0ec2 0x276415481af0852) (w 0xd9426f84e706fa 0x2c446a8421039e 0x541c282a70712 0x5a63b580688163)) (q (w 0x73c21380ff0d65 0x228413940ff8842 0x54058837d04bf 0x9e60bb8a5084c3) (w 0x114c4a784c31609 0x9e404289c303e2 0x544dc81cf13b2 0xa260be80550c82)))) (q (q (q (w 0xa2214bc1730f79 0xa2602a82971342 0xa240c081c9128d 0xea413080550c82) (w 0x253400380090156 0x10a42108427002a 0xdf446a8385035e 0x72605883650712)) (q (w 0x1dec0e2864112ed 0xe240e480b10832 0x98402a825e84c3 0xdf405881c9045e) (w 0x64432740b18712 0x22b41d2845f12a6 0x123a0e4c22f0162 0x6c60c889410362))) (q (q (w 0x116212fc7f702d1 0x126c0c08479034e 0x206c31241a79096 0x1cc438183bf065e) (w 0xea2130c6930e6a 0xaac26d82b70ede 0x1d9a144c71b0a6e 0x1a4c39a8299877e)) (q (w 0x1c6c21382608543 0x232c0d382aa84c3 0x724058871b04c2 0x137c28883a8834f) (w 0x60432a89528393 0x23aa130c22f1146 0x137c153c5130caa 0x228c0c08261074a))))) (q (q (q (q (w 0x1520d3c22f034e 0x6c40d381810caa 0x9320d3c1a700aa 0x8640ae858f0f26) (w 0x14c0a641b1819e 0x55c4b186a101fa 0x16dc2c98781020a 0x33c0d886ff06ba)) (q (w 0x1c6c2148421084e 0x8bc370845f0306 0x8cc05880c10d26 0xaf422f81930302) (w 0x106417f80550da6 0x14e3598429034e 0x14e2082ca930da5 0x144c270419392ce))) (q (q (w 0x69e27283a508ae 0x6ac0c081930a0e 0x13841d2845708be 0x2c438d805309ca) (w 0x1bfc08986ea80a7 0x44c37941b18d72 0x20cc17d8882849b 0x1c22130c71d0e62)) (q (w 0x22343ee82610a16 0x1d84313865b0ea2 0x11dc3fb86c10de6 0x9863cb84610586) (w 0x72c1308ae50555 0x115c0d581810a4e 0x10a41a983a508be 0x5401384270842)))) (q (q (q (w 0x138427381a705de 0x2c40d7871b09ca 0x5411a41a780a6 0x6ae02981a706d2) (w 0xa820e4c1c908ad 0x72e3fb87970fd6 0xaac0da8ae50301 0x2c438d82db08b2)) (q (w 0xaac24d853884c3 0x1540e542a19196 0x2b9414441918322 0x98415081910302) (w 0x6bc38d842109ee 0x10a426f84e70162 0x6ac00a894d0156 0x3fa0c8c1a700a6))) (q (q (w 0x23c0ee41cb80b2 0x16fa047c08503da 0x1bcc511827d0ad6 0x53419489a10d66) (w 0x7c40db81d30616 0x53c38d8429011e 0x108421382f101c2 0x7c40a681ca811f)) (q (w 0xa74047894f03b6 0x9c40ce871b03fa 0x23c24f877e811f 0x1162047c19d08a6) (w 0xaac0e4808f0a26 0x22b445188d10302 0x1f0405380ab0322 0x544a680070012))))))))) (q (q (q (q (q (q (q (q (w 0x69c10c81ab09be 0x92a029c0b100a6 0x23e2148427072a 0x1c7c37a86ad0d29) (w 0x646454832f0dc6 0x69e2e183a102b1 0x6ae1b4823309c9 0x4c20e4c2e50685)) (q (w 0x7040fa40438086 0xd3c0e441318ec6 0x7060eb81d903fe 0xca41a783471539) (w 0xc3c0ea81d30392 0x109c2ec80e10382 0x10840e781af0e36 0x144c0be84291372))) (q (q (w 0x8744a685070746 0x8c01482f10caa 0x6840028007003e 0x14c0588427033e) (w 0x7e0be80150842 0x1644b181310da5 0xa63e080428047 0x1a8c01182710231)) (q (w 0x466356868a8087 0x1b4c03986e10dfe 0x3fc37980591386 0x10c07082710d66) (w 0x10a40d78421084e 0x5410e8507003e 0x64447340438162 0x73c21380e1011e)))) (q (q (q (w 0x23e21489b90842 0x73c21b888f0e6d 0x108400a821d09ce 0x144c26184910cbe) (w 0x23c0c7820f0652 0xd1c2138023035e 0x87428382710086 0x10a400f80b1002a)) (q (w 0x62406781f8811f 0x1cbc3748699057e 0x9043fa418f8a9a 0x145c0c7873707fa) (w 0x73c02981af011e 0x109c4dc80230842 0x141c1388043068e 0x7c0588015043a))) (q (q (w 0x1c3ed40238852 0x7bc18b802903a6 0x8c369813103fa 0x10842138271068e) (w 0x5f421480530e36 0x5410e8507003e 0x212011c0430162 0x1fc2014c0070012)) (q (w 0x239a021c0c1014e 0x1a8c07087311592 0x9cc0a689a102f2 0x1c6c213828503a6) (w 0x26e421081cf035e 0x8c0be8429002a 0xa12021c0b10086 0x10e0118043013a))))) (q (q (q (q (w 0x7d2042c59502b1 0x1644b186d3037e 0x30606788bc811f 0x16404780730209) (w 0x6bc2148427010a 0x1b64060868a810b 0x1b040d78427010a 0x73c02180fd0cbe)) (q (w 0x10a400a89b90842 0xc3a00fc023003e 0x10e02a81bf03fa 0x14c0be8023003e) (w 0xcc4473401f802a 0x1cdc58486770a9a 0x8e4dc81cf0e06 0x1b02042c01f0f9d))) (q (q (w 0x1dcc2c986930f02 0x73c21489b90a9a 0x94a047c1af0842 0x1acc039868b019e) (w 0x15342cb85b9011e 0x10840e781af084e 0x23e0c484291372 0x306070825913b1)) (q (w 0x1b2434c80cf0d9a 0x164c2ee41058e16 0x1dcc35f87010d22 0x109c082854d011e) (w 0x26e421081cf035e 0x26ec36986e10852 0x7c04281810356 0x109c0118053002a)))) (q (q (q (w 0x10a400a8421035e 0x87445f85068047 0x2c400a801f0046 0x8e00c8554803f) (w 0x2044349898100a9 0x1cd42a8865b0ea2 0x10840d787ef0fd6 0x87427b81810852)) (q (w 0x7c38d884b003e 0x5410e4085802a 0x972042c08509ce 0x1fdc3cb865b0ea2) (w 0x87427384f70fd6 0x10a42108085002a 0x21600f8053035e 0x2082019c5250065))) (q (q (w 0x14da047c01f0e36 0x10ea082c01f0e36 0x2140d584210852 0x1b0c4c986668263) (w 0x63e35f86c70d06 0x1d243a58629131d 0x40433041918c4a 0x1c8c33e89b71286)) (q (w 0x63c3fb81910dce 0x1cec3a686248203 0x40654481bb0202 0x17043b9418f8922) (w 0x1b040c8c1590b26 0x1640c787ef004e 0x5d40d481b30056 0x1f4c07e800b101e)))))) (q (q (q (q (q (w 0x9b409885390506 0x14c0d7871b0852 0x6ac2138421003e 0xe941d3808f010a) (w 0xae08284db09ce 0xe9c01581a91061 0xb641a6402b810a 0x130c263849b0692)) (q (w 0xaac1828538820b 0x9dc247413185b2 0x63e272808500aa 0x1416082a50945) (w 0xa1407e8100833f 0x1c6c098818f0126 0x23c02980b1035e 0x7c26f84e7108e))) (q (q (w 0x10a404284270842 0xaac3e48309038e 0x67c3bd82b9004a 0x109c02980b1020a) (w 0x7c248808509ca 0xacc0ba81008263 0x6bc21487bf01fa 0x14c04284270842)) (q (w 0x406047880f0922 0x258c360885b0dc1 0x1b4c08084c70692 0x2c421480e31382) (w 0x139c2728219084e 0x31426f8085108e 0x6ac00581310752 0x15407540e3810a)))) (q (q (q (w 0xea407180050b36 0x6d40d985390262 0x1c6c21481ad0352 0x211c0be81ab003e) (w 0x1e9a002c0850056 0x81c3fc402b82fa 0xac1e882a50946 0x140be808f0162)) (q (w 0xae38d801f0a72 0x14e40be87f90945 0xf44152871b003e 0x23c058802b00aa) (w 0x5f425140e3800a 0xf4415280e3042a 0x1429c802b00aa 0x23c00f80b10e36))) (q (q (w 0xae1178272800b 0x15401581930301 0x14e40ec830e8057 0x6040c981bf045e) (w 0x21404780050056 0x1638d8053003e 0x1954117805504e5 0x2c2421b401f8302)) (q (w 0x26c0ac858b0c0a 0x38438186b300e6 0x109c210842900fa 0xf04107886c8057) (w 0x110c01588a508ea 0x3f400f864f0da6 0x136429b8181050a 0x73200fc71b000a))))) (q (q (q (q (w 0x9ca015c76d0b9e 0x78c4ba405393a6 0x1e340ae80d10482 0x2c2434e40858b26) (w 0x1084170861b018a 0x79c0c1845d0e62 0x1f403980850b4e 0x1c0c2108429035e)) (q (w 0x9cc21486c1084e 0x15436982bd00a6 0x26a40e1800b0886 0x7c0db81bf03aa) (w 0x8bc11984dd0302 0x1c6c00284d90a6e 0x14541d184e2803f 0x11ec1a3899480a7))) (q (q (w 0x138c28c812f06ca 0xa0c38d84290baa 0x109c3e982f10886 0xa040e981d50842) (w 0x13d4495408580a6 0x23e21483a908ba 0x18142ef818b0e05 0x26843598329086e)) (q (w 0xaf415587990616 0x144c04782ad056e 0x14c04284d709f2 0x74c4d489d301c2) (w 0x1f4c14082f103aa 0x109c32a86d300aa 0x7c0c984210506 0x14221871b0302)))) (q (q (q (w 0x23e0df8280810b 0x1cc36c80cf0d15 0x22f43b9859302b2 0x23c02a86d30436) (w 0x10a4213808513b2 0x73c14180fd035e 0x60400f81930842 0x10a403e80150e36)) (q (w 0x21600a8796803f 0x162c302859f0e05 0xda41d480c5079e 0x114422a800b0bb2) (w 0x5e44e1862d071e 0xa7402c827300a6 0x21421386b301fe 0x7f400f80150852))) (q (q (w 0x268400284430302 0x16540d340538842 0x2c07b8a54811f 0x26e0c087bd0c5a) (w 0x26c047c059011d 0x2140d784550332 0x108400f814f0852 0x14221827113b2)) (q (w 0x53c04781f28137 0xf0c41a408f93b2 0x26c04740b18746 0x7c2148085035e) (w 0x604138842103fa 0x1b2402486b6811f 0x2764058808f0d7a 0x10a4210805304e2))))))) (q (q (q (q (q (q (w 0x21ca024c01f035e 0x2c24029c677049a 0xca42a38826811f 0x19bc1fe80cf11be) (w 0x1b6438581b10d16 0x197c38e8085011e 0xc4414b82730d82 0x108421384430092)) (q (w 0x60400a8429003e 0xd1c01c4049800a 0x2c24039854d00a6 0x1bcc36087030e6e) (w 0xe638e814f010a 0xcc2c981870dad 0xe436940538ee6 0x124047c0550073))) (q (q (w 0x6042148421084e 0x9e407f4049803e 0x10a421380590052 0x3e409382728137) (w 0x17641d480e10756 0x1ef44e1845108aa 0x13740c084430136 0x7c11a80ab000a)) (q (w 0x10844d08049002a 0x10a42108427011e 0xe2047c01f0302 0x5cc14d81d303e2) (w 0xd1c0a4814d0052 0x8d405680a7011e 0x10a421084270092 0x5400f81810e36)))) (q (q (q (w 0xadc07b83a8803f 0x110c155827301f2 0x208425084d709fa 0x7c3d285390a6e) (w 0x140c0871b002a 0x1b6408c86ea803f 0x1b3201cc6b90dfe 0x12636987eb019e)) (q (w 0x1fac02480530d1d 0x1b84024c6d300e6 0x1db401582ae80a7 0x23e06782268057) (w 0x1bfc38585710b95 0x2ae1fe870a8137 0x2b629b84d90c05 0x14c2a883d90321))) (q (q (w 0x1c0c36980730fd6 0x2b436080150fde 0x110c1b8804500aa 0x6bc38d8421084e) (w 0x96410a842902fa 0x273a022c005003e 0x14e0be844313e6 0xc7a058c26d003d)) (q (w 0x1884384878f065e 0x97c34982990b22 0x1acc4dc87f702b2 0x283422e844f055a) (w 0x7cc50580fd00b2 0x27cc4a380270506 0x139c26c84f70406 0x10842138537015a))))) (q (q (q (q (w 0x5f40d7871b0852 0x2c40228015003e 0x14a056c0050886 0x12401c40538406) (w 0x1b8413780850fee 0x109c05680530d66 0x140d784290842 0x2c40228015003e)) (q (w 0xe6137801e800b 0x73c4dc89a102d1 0x5d4544802a8093 0x109c01c8049101e) (w 0x26e40588045035e 0x7c0608429002a 0x7e0028421039e 0x22543fa81110335))) (q (q (w 0xae06786ad117a 0xe613485370e85 0xe427d84ff0e85 0x7c38d854d0aa2) (w 0x132c0e7802a8073 0xae39286c90476 0x1c2c01582670d31 0x109c03e85370dd2)) (q (w 0x6bc38d84290842 0x7c1248039003e 0x18443b888548057 0x7a022c2130cfa) (w 0x11438440498492 0x1b6c39d40458d2e 0x1b1c10482170da6 0x138c1a985fa80a7)))) (q (q (q (w 0xa740ba82430d5e 0x258434b804500a6 0x1b1c39186e70e12 0xf1c0a740458a4e) (w 0x1c7a029c84f048e 0xc4446686d30462 0x172c02989a102ea 0x26e429380cf077e)) (q (w 0x138c1a985f880a7 0x23340ba82430d02 0x18142fe83fd00d2 0x1a3c28e87610ee6) (w 0x14e02289b900a6 0x14c36e89350d0d 0x1d82022c0451372 0x215433940538a3a))) (q (q (w 0x1dc402986dd0d1e 0x11410986110c0a 0x149c04d89b90a4e 0x26e4293821b1372) (w 0xe4015804904d2 0x109c2108429035e 0x7e00f8267003e 0x7a015c0ab0dfd)) (q (w 0x8ac002401f802a 0x9c3f581cf15d2 0xe62918704800b 0x29da022c0150dc1) (w 0x12605280270886 0x184451f86490dad 0x11744ba83cb04ae 0x11ec38186f50fbe)))))) (q (q (q (q (q (w 0x108c21282191252 0x150c3f58027081e 0x2940f0801f07ee 0x13dc08582ad0886) (w 0x122029c0a503c2 0x1f7c135826508f6 0xcbc47986890796 0x24a437586b70dea)) (q (w 0x1fac2078423084a 0x7c388853b00a6 0x12605281e109ee 0x1f7c46f83c9010d) (w 0x1aa423d832f0206 0x110c38186c10e62 0x103c21184251252 0x42c3f584130822))) (q (q (w 0xfdc2a1853b09ee 0x124052801f0e22 0x1260f0812903c2 0xcbc38084a70e11) (w 0x14e2a0853b0976 0x1a60ff82050301 0xa02042c35b0c85 0x208a043c2850f5e)) (q (w 0x194a04dc05900e6 0x1e4c33240ab842a 0x5440740ad8b1e 0xc9c311860e8163) (w 0x16642ba40c186b6 0x8f401880b9056a 0x15f407880f306f2 0x56c463858f0146)))) (q (q (q (w 0x15f40794031876a 0x56c018858f0026 0x4e1da80cf1246 0x219a018c2490a6d) (w 0x8ac04e40a381ce 0xe72062c283050a 0x3462f787ab11fe 0x386052822b004d)) (q (w 0x38e4e9830510cd 0x12073c2d109a9 0xcc43b640eb8842 0x3e649786c481ef) (w 0x2a657480a91119 0x3fe33c80630d85 0x19cc33383d70cc5 0x33c43541018ce2))) (q (q (w 0x49e47486a88233 0x119c2e884ef02f5 0x2dc2e3412988ca 0x3cc07a805d0192) (w 0x4017846f011a 0x5b421489e8805f 0x1f400a87f303d2 0x1554069891480bb)) (q (w 0x2840848022811b 0x15bc30688650f3a 0x8e03a85450a7e 0x844278806113e1) (w 0xddc2e882c908d6 0x232030c63b0966 0x1844c48107026a 0x159401182e705d2))))) (q (q (q (q (w 0xa3414581a30aba 0x14743c585d70a5a 0x12cc54485450a7e 0x26bc02e8075061a) (w 0x177c30885810dc2 0x134430387c50c0a 0x26840b786770d52 0x543f981e902d6)) (q (w 0x8e1e9852700fa 0x11ca016c02d00f1 0x3d409484ed05aa 0x157419b80b503ca) (w 0x15542b085630c3a 0xb5424b40618ab2 0xf9c14580ef06b2 0x41c2ce80b30192))) (q (q (w 0x1b844d7805d0a3a 0x1e6c30885890b02 0x19dc35484d10c0a 0x7a40b589a102de) (w 0x149c03e80150fe6 0x15ba03cc02307a6 0x23603a82e90212 0x160402e807900c1)) (q (w 0x12d40168493092a 0x134430885730046 0x26bc33b83d31342 0x2a240b586a9011a) (w 0x1d4186816f0966 0x1fcc0f4852700fa 0x124c25a802f002a 0x18442b985810046)))) (q (q (q (w 0x1b84354867709a2 0x2a241e9816b1342 0x1d4186816f0966 0x1f400a87f303d2) (w 0x8e4d7805d0a4e 0x157419b80b5006d 0x440680c90aaa 0x124c0fd85810b12)) (q (w 0x2342f58611092a 0x1aa433b84d11222 0x26bc02e80230dc2 0x1d418684b31512) (w 0x7a40b589a102de 0x149c03e80150fe6 0x10a4388400187a6 0x19dc40680d50047))) (q (q (w 0x1f400a81e902de 0x1fcc4ad81e8805b 0x8a017c07d002a 0x16402840238766) (w 0x77c173873503d6 0x1b84398802d0416 0x18442c086a9011a 0x268403a8331086e)) (q (w 0x14fc1e9807d02d6 0xbc011801503d2 0x149c03e87f30006 0x7a40b686930002) (w 0x8e03e80150fe6 0x9cc27382dd097d 0x5fc0be852d069a 0x131c4008491060a)))))))) (q (q (q (q (q (w 0xb600a85270986 0xb2000c0010e61 0x181c3e280010416 0x14740178331086e) (w 0xc03a830d0a7e 0x5ac4d0816d02de 0x1f400a87f303d2 0x8c23083d30a4e)) (q (w 0x6fc043893e8003 0xf4c14e817302da 0xc0da85cc8007 0x1e62001c527070e) (w 0x56402c81f30332 0x664005402381fa 0x1cac040804e805b 0x162c302802d03e6))) (q (q (w 0x1b0408e89d90046 0x4840da87fb091a 0x9cc12180010506 0xe1c0da80150006) (w 0xefc10040238a4e 0x2552017c693005b 0x1c4c39a40378306 0x149c02786090ea2)) (q (w 0xc011817880a3 0x1440b083508047 0x1d82028c5270732 0x13c30280510f5a) (w 0x10ac000851d0a4e 0xe1c23089d90046 0xc3a001c0030a4e 0xc4e684751362)))) (q (q (q (w 0xe2938387002a 0x23044ec802f0e69 0xa74001817708c2 0xf12011c527070e) (w 0x8c0df87fb08ea 0xa740018177002a 0x17a001c527070e 0x428e85270a9a)) (q (w 0x5ac21584290f5a 0x15341fe88e68047 0x11d4000851d0f5a 0x254379402f8652) (w 0x3643c1854d06e6 0xc011802f084e 0x274221851304e2 0x754262832904d2))) (q (q (w 0x230400a8475078a 0xbe1d881468047 0x572027c1250505 0xcb42e84051819e) (w 0xef4427876d07f2 0x1763b9878d0916 0x102001c20b0005 0x1fec4004041876a)) (q (w 0x1f3202fc0150416 0x1a52030c3f907f6 0x15442a986971252 0x2062a6869900f3) (w 0x178a043ca0f1365 0x1fc490408d806a 0x64439c407f82be 0x4143f287ad0ace))))) (q (q (q (q (w 0x131c194834113ba 0x92427e8273036a 0x1fbc38880d9015e 0x19544608015003e) (w 0x9fc01380fd00b2 0x1ddc39d409592ee 0x1fdc4ee882f0cfa 0x162c302858f0ea2)) (q (w 0x1c4404a89b309ce 0x3f40aa86551182 0x28600a80d900b2 0x21c4417803b0dcd) (w 0x1d44050807b0fee 0x3f402c81550b1e 0x139c4bb827f004e 0x230438880951366))) (q (q (w 0x1b0400a80d90caa 0x189201dc01f0d26 0x26cc37184e70666 0xac4116407b802a) (w 0x1ec3f787e50fd2 0x248c4ed86e70cd6 0x1c4410c82df1182 0x6f43608015003e)) (q (w 0x1dec3e38a8f004a 0xec14183510432 0x25dc0e2805903da 0x9600f80150caa) (w 0x9fc0c084ff015d 0x9201dc9bd0352 0x71401d81f300fe 0xa7432a8977003e)))) (q (q (w 0x602012c6550f4e 0x82c10181fd0862 0x32c0c04025804a 0x29ec263403b8406) (w 0x23203dc1b50352 0x15c0bc8aed13ae 0x202c0188143112e 0x10ac211807b0302)) (w 0x71438387a7053a 0x541f485ff010e 0x2bc0250076 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8389353535),(1,1085470326278561883),(2,14631493755),(9,1349333934173743100872274918466528577914544142),(10,183),(13,30830707804499984368852998),(14,316947410437921443199100575822),(15,1990871),(16,516155),(17,75264524651089676074983515),(18,139104529899695),(19,1458299),(20,927828394523099279),(21,1135026966689980494),(22,4722929499350500073497),(23,1585335796432035869),(24,16980345013),(25,38689684921226004602806286),(27,1040455773166624807),(28,8855473096552094556231),(29,139100100616364),(32,12618117929805699014681),(33,8486344547103881363609),(34,54),(35,1540278906014588953),(36,16711630971),(37,8154397743114857177230),(38,9335169514413695025309),(39,120409074057373),(40,10551893424772149927961),(41,911198830801286072391768571952),(42,1425561),(43,1139524517729001644),(46,1010197762184598972428498485273),(47,9298276038363923734680),(48,213311497658440),(52,98967926202513),(54,113255738163278),(58,639039),(59,8855401038960740999249),(60,139098422517784),(62,1294399),(64,10201604120),(65,3800425643785501270038),(66,316949224343263281998092230681),(67,1139547061408891052),(69,1139542659268239532),(71,2914833287466688176153),(75,86448526675478117490040851),(77,792726998207422479),(78,12080996512),(81,1121528813870252078),(82,1982587),(84,4908882904630739058662761162063922),(85,132506654998697),(86,1292596318933803030),(87,9335151513211137122482),(88,136351522750616),(93,11611136145),(96,31073300851994108620588950099520577598),(97,1089973926376087722),(98,133603213443226),(102,36876333089811752148000794),(104,1022573837773095336523359248406),(108,963870386419859479),(111,8322482288),(112,12550840443),(113,1121528813870227632),(114,1585337445699518551),(115,230281330858954635311359008774),(116,31131869222130632009891854),(117,1761403),(123,38690127728666461545676817),(124,62870562857093628412641416),(125,2332702436106670082203650344820753),(127,8855148803294063091727),(128,4422095179691056628743140178116624),(133,134156727894237),(138,129),(139,282277532887434866873424109578),(140,10551947470167238500377),(141,12550660253),(147,702630268594946107),(150,8043708252775808360479),(157,139104463233197),(158,1139543208688459933),(159,16108011631),(160,1139531664017686696),(162,136354877939814),(163,193522435817501),(168,4169374036056359559193),(174,1288072927291629590),(178,7600567513507894124566),(179,9335146976073653510296),(194,2176963526717933445159),(197,12322785372643577421855),(198,193522435842136),(202,193521630511183),(203,396355254343573518),(211,86446239720617420114878478),(216,8043708259925788049435),(231,16913219707),(232,66528238862423),(240,16912957563),(251,33247194222517308153315342),(252,247718872306892822),(262,549501282852397118),(273,12550840494),(278,69521130654046725679235086),(280,4169360520859430936598),(284,563016480854835229),(288,8043600154838469697559),(301,37783396492997436956704830),(305,1693421087977537624),(316,11745304721),(317,10588980570453130428442),(318,11585104749883086422042),(323,8855473083357954695207),(327,2596448044912875701531488238747673),(328,79167991570447),(329,2596448044912875701531488238821401),(335,7545972485668694533214476157222994),(337,216059672625224),(339,616568194793984451322865623208),(349,1044962121573064870),(365,127008761258150),(369,11812446361),(373,1540278906819895321),(380,139104395944109),(382,1121523314097250473),(383,1094473127419953215),(392,11745337489),(396,103367253150599759224029199),(414,139104395567261),(415,116562259992721),(418,25390246454815972804149254),(424,1094477525533655194),(431,38690127778218153752592446),(433,93698650868063353616777238),(451,9298244508215709925551),(460,138554640228521),(470,13577348635934461386769),(491,38689684921239748699480089),(498,38688983931440402878668822),(500,1121529360673063087),(504,1080981568514555993),(518,37480131907821365445066780),(519,139103053766856),(524,1040455773166362759),(527,508966138500841551),(535,1425432),(544,16174522521),(557,1089998668676251814),(575,10551893428619366809617),(578,10551816859179364302865),(604,1396163716932059167),(606,28110587807869520008265734),(614,14905523218638552064018),(618,28110329535413350150782982),(629,13872528070710057959509),(656,3209999211443402301469),(679,1117024659587473438),(682,213856219643910),(683,316949223900415307494430392345),(687,220457719136328),(689,224851335921670),(692,3481969),(696,1117005967486820430),(700,3318037),(702,3449113),(703,3514649),(704,3547417),(705,27202970889757340920266758),(706,230281935322067132098109628426),(709,3383583),(713,3514655),(715,1945625415956414526),(720,12322888959833657434129),(721,272363433217689461274695614478),(725,3186995),(727,4243142982560062365725),(728,2892087),(732,3547447),(733,1558295504352665629),(734,3416379),(739,3099395317538511470598),(740,222656742391880),(741,563010432668467262),(743,563010432668401726),(744,224306009833544),(749,127558852329543),(751,3383631),(752,16107036775),(754,3514703),(758,391843407506694170),(759,3383639),(760,34760011924706101771681818),(761,38689869393186286190911510),(762,3514711),(766,3514715),(769,102816284000428),(777,16174538905),(780,3449191),(784,1080983767806247005),(786,66528238829648),(789,16107552879),(791,38690127728651067040546842),(794,3449203),(795,13023950818972875243570),(798,34456525915544701768908806),(806,11585073225236054728730),(807,102816418226344),(808,100067236364351),(810,12550791341),(811,9335174000420800831661),(813,1891582220427968574),(818,1396179110363324438),(820,819750799357239312),(829,193522167308361),(834,6715398552734161813527),(838,38689869388681037228515350),(851,8855473062466562695215),(857,1761310),(869,132502963167313),(870,4722915965458048081942),(871,981884786002575423),(874,1080963977804906559),(891,16980541549),(916,316949526094981240349438492694),(931,131956831797359),(936,3449209),(938,1544768759129096206),(940,66528238862424),(944,1860057023036375102),(946,316949526353235657380768178207),(947,38690127778221452690128958),(950,4722915982503230177342),(952,3547423),(953,1927611017446932542),(960,1288059732078305294),(962,139104596893867),(964,842269349062525062),(966,3514721),(969,3449143),(970,157788509274192),(972,102814874558598),(976,34759864332729216101965846),(979,1409177),(981,3383607),(982,15436726383),(983,8043586647342552670351),(985,131951999590430),(986,284753715345052500267926495246),(987,3247018808627060531226),(989,2547999),(993,38690127728668661105803289),(994,3416445),(997,932341891634380959),(998,213310893555784),(999,12081004697),(1000,13282155690358707970088),(1012,26599578080276728162492430),(1013,14631256187),(1015,16174530623),(1017,1523775),(1018,38690127728652164672962574),(1019,16644964481),(1023,1089973926376145066),(1025,8486484158686758821927),(1029,12550840474),(1031,1116992775226917016),(1032,206716307144729),(1038,16979501149),(1040,139104933011676),(1051,1585334694974251033),(1052,136905573990569),(1053,136353334362202),(1057,10551929457416385806361),(1060,98967791837337),(1063,4722915982503498678334),(1068,127007620407462),(1069,247725469376626702),(1073,132506990731433),(1075,1121528813870252208),(1076,4722762847470978908182),(1080,16107815023),(1083,1288061931101593622),(1086,38690127647603318124593178),(1088,38688873214947163602370582),(1091,11745362073),(1096,11745337497),(1098,38690127728652166283804694),(1099,121510666248348),(1102,1288077325875011610),(1103,37481017459623294560436276),(1104,15503999145),(1105,136904701657257),(1106,1121530463808970968),(1107,12765561280205473407007),(1108,1080977170870444062),(1109,10551893428619366842385),(1115,136353267327054),(1118,38690127728652164672995350),(1120,2039980),(1134,12081045649),(1135,38689020788899753278783510),(1136,1950157049103310870),(1139,4722915982503498612798),(1141,8560329705972183711912),(1143,136903762043084),(1149,139104933011692),(1152,1288077325875011598),(1155,10738671761),(1158,10551947485560669921311),(1159,11812462749),(1163,1139543212782157992),(1164,9335169527061635563692),(1166,12618090910408166268950),(1169,247725469376651278),(1170,139104530170037),(1172,16980582641),(1179,96218408689806),(1184,1044962122311000233),(1191,130304208887976),(1195,1139544860774793372),(1206,12617969311018801094687),(1209,391843407506694158),(1211,102816149790890),(1217,102816082665626),(1228,120409073991839),(1229,1089973926375932050),(1241,139104597442732),(1247,1841989291971141638),(1251,139104060317896),(1254,1135044011469701289),(1256,15089576277628300705802),(1257,1121528814205984944),(1262,136353804386393),(1268,14362542169),(1271,1139547061408858292),(1283,837766299459616934),(1295,8486430115490425069607),(1296,15435948079),(1301,34760011924705551545983001),(1302,4422015949713788319180681694666766),(1306,14631010397),(1314,132506722099345),(1317,126449676312647),(1319,13825335343),(1325,4612104892778641981480),(1327,102816485163155),(1331,7637789812264853913735),(1334,1751930493697449994),(1336,1253496),(1348,131955220938833),(1352,1794126),(1360,10268385367),(1362,842272098110210202),(1371,38688983931454148384645149),(1377,1695774),(1381,1139540462795186354),(1389,224306613780509),(1396,16242131067),(1398,981871590655615111),(1400,8117382631936224346265),(1412,16913219677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2014703 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xc40b083ed0859 0x4944cd40319016 0x24421681790052 0x6a426381f302c6) (w 0x15c0188181036a 0xa741f487a7010e 0xa601280150076 0x9401481bf0185)) (q (w 0x177c0c54025802a 0x181401c86c30e0a 0xa642784330aa6 0xa41f8855311cd) (w 0xa1c04787048053 0x213c03c85530dc6 0xb6c01488a900ee 0xfdc3158711081e))) (q (q (w 0x9400a86510da6 0xa60528445085a 0x3fc37182870b45 0x1ad2018c6d30aa6) (w 0x164516822d01d2 0xcfc44b803501f2 0x1ccc054803102ea 0x36431581b70e22)) (q (w 0xc600a86510da6 0x10ca01dc5530dc5 0x16dc3c680790766 0x15e00a803b04a2) (w 0xa447584230061 0x139c22281c30276 0x144c29c8391013a 0x7544f782710f0a)))) (q (q (q (w 0x674141821902fe 0x54061899b000e 0x202003c17d004a 0x14fc01d805701aa) (w 0xd6c31b4029802a 0xa405486cf086e 0x2ec2158a89084a 0x1ccc1418219000e)) (q (w 0x29409d862b0e22 0x27bc13883f709ce 0x1e140ea853902fe 0x1e01280150186) (w 0xa656581610859 0xc601d85ed0f65 0x5fc0ea80290139 0x54061800704fe))) (q (q (w 0x22f43e186828053 0x60c22d828680af 0x1b0c3db81f9055a 0x5403c85530766) (w 0x1c4406c80570076 0xee1868075002a 0x154c1d985f10e3d 0x17d4023405780f2)) (q (w 0x3043b9868f0dba 0xc0c02582ad00ae 0xec0af812b0836 0xa418680750da6) (w 0x1ccc00380fd0286 0x9409d862b0e22 0xfdc04e84e7014a 0x1e1428985390722))))) (q (q (q (q (w 0x5fc0ea89ef04e2 0x59a003c0150186 0x195c4074029802a 0xee0bf8015053a) (w 0x1462025c02500a9 0x26642308957071a 0x1d417f86d5083e 0x124441083f709ee)) (q (w 0x584142405791f6 0xd2c46f8ac280ef 0x1ebc01a80930652 0xfdc14d889715da) (w 0x15c47d84a103b6 0x50c0bc80d9004a 0x24a441080770062 0x3f40be817f04e6))) (q (q (w 0xa0410c803b050a 0x1c44003804b0052 0x9cc41083ed002a 0xa4142817d02fe) (w 0x1e00a80070096 0x24a400384f71365 0x71c00482368053 0x5428087ff0c06)) (q (w 0x26cc0148007004a 0x1afa004c929000e 0x1b0c363854f0526 0x1bda018c6830d6a) (w 0x1e4c1b1403589ce 0x56c0fb858f036e 0x203a01dc189095e 0x9400a804b8446)))) (q (q (q (w 0x287c14740578012 0x1b6438087090d16 0x8ac05740778e0a 0x95436e407b89fe) (w 0x1dc1f084231006 0x17bc0ab815d073a 0x184430287710b72 0xc43fb884f086a)) (q (w 0x1dc286883a80ff 0x1eac03983df0c7e 0x12e442d88950bda 0x1b72040c0150062) (w 0x8c40a880770846 0x139c04086e30d0e 0x86403f83f70a6e 0x3643a387f713ba))) (q (q (w 0x2401286d30062 0x1c30180150e22 0x1fe2158031804a 0x20634a80d50dc5) (w 0x1a5c33183ad0d21 0x1b7c1d6866a810f 0x20404380d50dce 0x98c01a80528103)) (q (w 0xe4158872d0d4e 0x15a43a8808110d2 0x1db421c860b0c12 0x5bc03f80771512) (w 0x5438886d30062 0x243fb805713ba 0x1b7a018c0250e8e 0x1a1201ac6d1052a)))))) (q (q (q (q (q (w 0x177c01a80830b42 0xcbc0b786050cd2 0x1d436a8651032a 0x9400a87110062) (w 0xc602b800913ba 0xcc403386850105 0x5bc1588669032e 0x5403a87ef006a)) (q (w 0x1a4c06a86e0806b 0x40201cc0150e22 0x155c2308a450846 0x1b4c0c484af0aa2) (w 0x277402b8031006a 0x14e01287110012 0x6d4033c2230301 0x14c33a4077948a))) (q (q (w 0x1c01280770cfa 0x10d2029c0310012 0x16dc4df878d15b6 0x1a84234825303f2) (w 0xec0ba855700de 0x19bc45b87010e12 0x1b4c02986b9143e 0x277402b8031006a)) (q (w 0x9400a87110012 0xec36040538072 0x1fc03186c080ff 0x18c00987e880ff) (w 0x1fc35f872d0027 0x14c04481790266 0x15c01880350da6 0x94388800913ba)))) (q (q (q (w 0x86430140538072 0x1b4c35f807310b6 0x1dc402886c080ff 0x1fc158839f0bee) (w 0x2774369800700a6 0xe401287110012 0x17dc2dc825280a7 0x1fe0c482b1073e)) (q (w 0x1c2421a881d0a19 0x1e3431f842b116e 0x1fc12985b70f56 0xc401a86d30312) (w 0x94388800913ba 0x20602b80530072 0x10e430188e10c21 0x19d421587010662))) (q (q (w 0x14c0b78081028a 0x15c0188035000e 0x94388800913ba 0x10ac34540538072) (w 0x14c348803900fe 0x15c01880350da6 0x94388800913ba 0x1a2c03b866280ff)) (q (w 0x1a0c01d807300c6 0x1c029869100fe 0x15c01880350da6 0x94388800913ba) (w 0xc600a86e10072 0xd6301808b1231 0xe7a01cc5510871 0x9442db85f50bb6))))) (q (q (q (q (w 0x6d401dc6030432 0x19c00a86510352 0x1c440b789dd01b2 0x540048007004a) (w 0x17ca029c0450062 0x1ed202bc085103a 0x4c33940678522 0x3ec391401380ce)) (q (w 0x4e00980678cfa 0x198c48e80630ea9 0x1b3400940638d1e 0x4c2a880668027) (w 0x13457486c100c6 0x19440bc86d30266 0x111c00a80250e22 0x277402980450062))) (q (q (w 0x15a009c7330012 0x13635786a50aa2 0x22da02bc68d0e39 0xffc51583310856) (w 0x1342a8867d0e46 0x46c02680570236 0x1a04346868e809b 0x1c4408d804d00f2)) (q (w 0x244ee8053008a 0x109403d80130e66 0xd32009c07b0026 0xec03a830d10b2) (w 0x11e443183050352 0x1c4400981810156 0x14c0228007004a 0x4e00489dd0062)))) (q (q (q (w 0x1c4400980d50d25 0x9401a4013808a 0xd60098009000e 0x180c4d984d91141) (w 0x9401a807b0302 0x12c0098031000e 0x1e9c01280150012 0x2b40ab4007800e)) (q (w 0x17bc18c89008013 0x37430886050ee2 0x13dc08588208027 0x3843274025839e) (w 0x16dc2fa82eb085e 0x137c1a988a30972 0x1c4421286c10432 0x8bc01286e1003e))) (q (q (w 0x602018c0270092 0x38401888a3054e 0xc60248027045e 0xb44385840709a9) (w 0x14441b8439007a 0x248c07880f31086 0x1540ce8693001a 0x6a40c086550da6)) (q (w 0x1e341cf82ad08ba 0x16dc2bf85930bea 0x1b0437080dd0972 0x9c10c80e10a86) (w 0x45421184250e22 0x124117801f0052 0x1b4a01ac3ab004e 0x1cc406e865502ca))))))) (q (q (q (q (q (q (w 0x11d40c086c10dc2 0x3841d5803508fa 0x7c024822f0e22 0xd62118425004e) (w 0xf41c08137022d 0x3c40ab896d086a 0x17d43c683b31246 0x16dc349857f0b26)) (q (w 0x37432a84b900aa 0x20e40c086c10dc2 0x132c1e98425006a 0x9d410c80e10a86) (w 0x7c024822f0e22 0x454013803109b2 0x73c00f80288063 0x1c0a014c0490062))) (q (q (w 0x10c0c040319496 0x1c4413783b30d26 0x124070801f045e 0x1b4a01ac029004e) (w 0x3f43b8815d154a 0xd41cf87b70bee 0x109436086e101ba 0x108c07080310e06)) (q (w 0x1c440148443004a 0x7c0138049045e 0x1e5423f402584de 0x1cca014c1150662) (w 0x132c28240318456 0xee2658444806b 0x10e2021c4cb046d 0x45421a4049822a)))) (q (q (q (w 0x13608a850c8097 0x14b2029c1150a1d 0x45421b4057822a 0x19e08a87f480c7) (w 0x213a039c11509d5 0x45444a4075822a 0x1e608a888080ef 0x1d9203dc11510f9)) (q (w 0x4543b0407f822a 0x20e08a85968103 0x1dca042c1150cb5 0x45445e4087822a) (w 0x7608a801c8113 0x239a045c1150ed9 0x2084399408d822a 0x24608a8ab6811f))) (q (q (w 0x1b32049c11507c9 0x4543174095822a 0x28608a85f2813b 0xd7a054c11507ad) (w 0xd4439940ad822a 0x2ce26587fe815f 0x39205dc1150e51 0x132c05240c1822a)) (q (w 0x30e4928732814b 0x1d9a062c0c50e65 0x45401940c9822a 0x7e00f87328067) (w 0xb202ec11500b9 0x45407b402d822a 0x9601287328197 0x638e80010e6d))))) (q (q (q (q (w 0x1312069c4e70099 0x127429c8897138e 0x39619e82f9041e 0x10a074c429000d) (w 0xa0c0a48245014e 0x9b4133864e8087 0x1cd40518870814f 0x121433b40a3949e)) (q (w 0x1c3f540ef8d82 0x2c2400e40f5839e 0x3840f0401d8e3a 0x3de06a825281c3) (w 0xbdc07880e701e5 0x1ac088815881cf 0x31e06389d081f3 0x2200fc01f0859))) (q (q (w 0x9ec0ab40098042 0x4fc17e862a8043 0xfec1fc889e81f7 0x1e2452f818081ff) (w 0x2080c2851306 0x1fcc03e80e9084a 0x1f61d980488003 0xcb407c8a6d00c1)) (q (w 0x21c04580750b26 0xc343d640e98002 0x9443dd8156820b 0xfdc06041078002) (w 0x63411f80fe8213 0x1d44302804d0096 0x17b42c7858b058a 0x37444e87b700f2)))) (q (q (q (w 0xb3c07f410b8002 0x14c025818d047e 0x162c3a88605009a 0x55c03c81070b1e) (w 0x40ab404d8002 0x45e0008158822b 0x94a08ec00104a1 0x412741218002)) (q (w 0x19e00080668253 0x172a03ac00100e9 0x403b412b8002 0x1e6000807880ef) (w 0x20a040c0010101 0x404240838002 0x21e0008086810b 0x22aa044c0010111))) (q (q (w 0x4045412f8002 0x4c600087e88117 0x24a046c0010119 0x405440938002) (w 0x2b600080ac8153 0x11fa099c0010419 0x404b41358002 0x4ee000825a812f)) (q (w 0x34205dc0010175 0x406440d18002 0xce00080328193 0x1720a1c001034d) (w 0x4065405d8002 0xa600080288197 0x3ba0a2c0010b9d 0x407b40ef8002)))))) (q (q (q (q (q (w 0x3e600080f881ef 0x2ba000c0010041 0xc34096402181fa 0x960528024815f) (w 0x47403982210b8d 0xb1417b84bc80e7 0x1f403a803d0032 0x2043028781113a)) (q (w 0x17d406a839d0b26 0xfec26a412d810e 0x12c02482d1001e 0x15fc3c680f301e2) (w 0x474083803d0b6e 0x39a0a6c0cf1246 0x12c024800f0222 0x1e3407981150f02))) (q (q (w 0x3e067857f0b26 0x4441fd84cf00f5 0x15542af84cd044a 0x15d42bb85790b56) (w 0x4404c83830172 0x8fc07980f105aa 0xb3c039863c80f7 0x124088801707f6)) (q (w 0x184408a87810096 0x1ec2bd85810b16 0x20440298121047e 0x53400786450b6e) (w 0xcea00bc3bf019e 0x15542f3805b00d6 0xfe41fd80610546 0x38c47788a480b7)))) (q (q (q (w 0x1cdc450891680e7 0x181c3e280570076 0x1244273824900c6 0x219c4e980730652) (w 0x10a400f80eb0f5a 0x41a02bc4270842 0x15c438407b819e 0x109c4384057884e)) (q (w 0xec4a087ac8133 0x1ca088c48301c7 0x4440c087ad0492 0x1084213801f0132) (w 0x4f401540738852 0x1cc4388a35015e 0x109c02b8a4f0da6 0x26202bc6b30842))) (q (q (w 0x15e02b80738416 0x15c088ca4f0da5 0x87c03d4057884e 0x6c400a86d9029f) (w 0x1b4c02a84b10d16 0x1084213801f00e6 0x1ce13a86b30852 0x18820aac1130e39)) (q (w 0x1a4a0abc69505c6 0x53c0ab86a90882 0x1c7406683ff0952 0x1acc03980eb02aa) (w 0x109c2108429003e 0x171a0abc0150dc2 0xbcc01f83570776 0x229c2dd804b00c6))))) (q (q (q (q (w 0x164c2fe878d022e 0x60c094403f87fe 0x16fc13e81b703de 0x1a82031c21f0b6e) (w 0x35c031803f1122 0x53c345800901b6 0x55c03687090db2 0x1cc088801502aa)) (q (w 0x1084213801f072e 0x15c35980eb0852 0x1a843cc82828013 0x18e2138702807f) (w 0x1eb4438847901c5 0x1e6451a80cc80db 0x1e24114828301fa 0x2bc20c818112ee))) (q (q (w 0x1acc075803b0e3a 0x18c25886d300da 0x109c2108429003e 0x2437984270f5a) (w 0xec20c810080db 0x1b4c214801f040e 0x3ac06680fd0962 0x108435980090de6)) (q (w 0x414438806d084e 0x82c0364073884e 0x5a04cc099015f 0x1a2c2b880cf0126) (w 0x5436c809900aa 0x1acc21380730e12 0x108438e800900ae 0x12c405786d280af)))) (q (q (q (w 0xfa039c42710e2 0x50401d87ad0832 0x293c3698871040e 0x1cc015853903b2) (w 0x15c1fb871d07fe 0x7c004806d0de6 0x262148421084e 0x224038810d0ac5)) (q (w 0x3e402e80c700ce 0x24da015c0870b26 0x1b4c02c86730306 0x25403381350242) (w 0x3b401582410dba 0x20c2dc80870b26 0xc7417a808c8057 0xfe04385e50656))) (q (q (w 0x3ac21080150055 0xae03180090d66 0x64163855500c1 0x4341ee831b063a) (w 0x1a4171401981f2 0x1024352817115e2 0x15e1bd83f70f9a 0x15c2aa82210239)) (q (w 0x1ac03881530ce6 0xac349805500ca 0x10a400f86b300c6 0x2404185b9084e) (w 0x15e21080fd01d6 0xc7406d80d70689 0xdec02b8067007e 0x21c2c985e50032)))))))) (q (q (q (q (q (q (q (w 0x18c075808d0116 0x1c8a01fc6b30012 0x6401f867b04e2 0x1acc031802b0d26) (w 0x1814045808d0842 0x21c2f285930102 0x241a00cc00901d6 0x19cc015869302ee)) (q (w 0x164c031812f0842 0x1acc00480eb010e 0x7cc1048676807f 0xa7c21f844b0306) (w 0xb1c169831b07aa 0xfc0a280610cf6 0x158c2aa86150c76 0x36c06b805900d6))) (q (q (w 0x640448117025e 0x18c015869300aa 0x1084214801f0d66 0x164c0408605084e) (w 0x18d430c80870bca 0x22c046837b010a 0x5437080eb0012 0x1cdc1fe813a8033)) (q (w 0x50c37c86f5027a 0x764059809b0066 0x21c2c9817f03aa 0xce19787cf0922) (w 0x1f3201fc3b700e9 0x15e53680e9076e 0x5434982670065 0x1acc03180190056)))) (q (q (q (w 0x10a42108427003e 0x15a00fc00901d6 0xce043859301f2 0x158c02d803f0ba1) (w 0x19c0448071021a 0xcb4197873b0066 0x21c2c980f90656 0xcc10584c48067)) (q (w 0xac3498055003e 0xca407586b30012 0x9c402280630032 0x108438e802b0d26) (w 0x6646087348013 0x241a00fc4ed14b5 0x5b4443402b82da 0xfe21287ea8067))) (q (q (w 0x22c19c86130e61 0x18aa015c02b0cee 0x9d401f802b0066 0x2a84388402b8c26) (w 0xfe52784270067 0xae01580090065 0x152019c0090e21 0xae01586f3014e)) (q (w 0x11607280c30301 0x1dc444e80fd0189 0x1c39b818d0c22 0x1c7404986a902e6) (w 0x1b84004871101ba 0x15e01586c1002a 0x23c29b80d30e69 0x181402583f71612))))) (q (q (q (q (w 0x24342c7858b0ea2 0x2438880570de6 0xac36080150dc2 0x243888aa10e3a) (w 0x2c2455080a080af 0x5437080dd000e 0x1c7402b802b0d82 0x17b202cc0090e22)) (q (w 0x164379821f0226 0x24388871d00ae 0xac36080150dc2 0x242f6871080af) (w 0x1bcc10f802b0d82 0x128a02cc0150dc2 0x76c18480351252 0x52c29c8537017e))) (q (q (w 0x1aa40b98af10292 0x1b0402c80fd0206 0x1aa201ac6f30056 0x1c4401a84130b5e) (w 0x15c01586c10012 0xd600a86e10de6 0x16dc3c680c114e1 0x1b84379821f0972)) (q (w 0x1c4401586c1002a 0xb142c240598012 0x3743d0896d0092 0x17d42f68973007a) (w 0x87c25c85b70f1a 0x5437086f31542 0x24388802b0d82 0xd439b8059080e)))) (q (q (q (w 0x1cd40848042806b 0x540b98271024a 0x15c01a80090e22 0x1aa40178a708093) (w 0x22742c586050092 0x1b0400a86e10e22 0xd400387370056 0x13a40e8402f8012)) (q (w 0x1cdc38882710e6a 0x1260048035000e 0x102c35481730085 0xbc07e804907ee) (w 0x5401a80070e6e 0x74c3e7402f8012 0x49401882850296 0x152018c173009e))) (q (q (w 0x52405e80359092 0xfdc20586a902e6 0x4fc0cc8a668087 0x6a024c44110e2) (w 0xfc03c87b7058a 0x1243698095095e 0x47c044800b001a 0x78402180fd0246)) (q (w 0x101c20186a90062 0x1c4406e85270816 0x1b0400a86e10012 0xfdc01780570056) (w 0xca405580448017 0xd2006c62b1442 0x2c39b802f0186 0xec4069401b87ee)))))) (q (q (q (q (q (w 0xbc04787350a6e 0x21dc2c7875107ee 0x1c379801b0d52 0x1c4406e800b0e6e) (w 0x1b0400a86e10012 0x9e433b400b8056 0x37421187030052 0x5437080090e22)) (q (w 0x2c02b802b0d82 0x1b2c056400b80aa 0x14a4131401b8116 0x1eac3c6863f0182) (w 0x35439b811d0b6e 0x2c3498711000e 0x9c10c80150dc2 0x8e402786a88053))) (q (q (w 0xe1c0c084610486 0x1c9c398820b0732 0x1c4401480bb0266 0x2c21280d913d2) (w 0x19542118703002a 0x6421080070e6e 0xc5409840198caa 0x4e009807d0626)) (q (w 0x19da014c12d00fd 0x1aa4032802b8622 0x9c10c89230a42 0x6437980130052) (w 0x1c444f486c10e06 0x1b8421084250846 0x660058693002a 0x37a002c00501e9)))) (q (q (q (w 0x1438e812b0036 0x16c407b401b8e62 0x281c51a81830096 0x82c00380e5121e) (w 0x17c230802c805f 0x1c74284802f0e6e 0x82c00d80130d82 0x6400281330e62)) (q (w 0x1b8400586930e22 0x243c093402d802a 0xc19484910de6 0x1cd406f80a313a6) (w 0x6c00986c1005a 0x4cc39387310416 0x1438e830d0176 0x1a4c38880d50032))) (q (q (w 0x4e00a86e10016 0x4644a787cb0d81 0x1bcc13484c30ee2 0x63400180230c22) (w 0x82c49489cd01be 0x1a4c00c871d0966 0x1cd400a86e10016 0x227401086f28007)) (q (w 0x3ec21586c10232 0x1dc42f78047055a 0x63400e86110c0a 0x1a4c00a86e10a4e) (w 0x1cd400c871d0016 0x1c4438180030bc2 0x1e419c802a8037 0x1c7404881130d52))))) (q (q (q (q (w 0x2c34980d50032 0x1bcc56180150dc2 0x1cc400d8737000e 0xe38187110006) (w 0x16dc33281130215 0x1b04048800f002e 0x6438e80030856 0x2c349871101aa)) (q (w 0x4c38180150dc2 0xc0548ac28007 0x1a4c38880130e06 0x2400c871d0016) (w 0xc00489e88007 0x1dc407740038016 0x11d40c68a450c22 0x5443158a2101be))) (q (q (w 0x94360871d0052 0x27a406a842b0846 0x5437080090e22 0xc369800b0d26) (w 0x2374433400f8a12 0x19dc398832904d2 0x32c099808b0e4e 0x1c444f480d50176)) (q (w 0x2c34980150dc2 0x1b4c0078a4f0e06 0x2601280090006 0x24007c16b0161) (w 0x87c02640138016 0x33c00b814d0226 0x5437080130d82 0x1a4c0048735077e)))) (q (q (q (w 0x1032009c6a90016 0xdfc16782f70a56 0x181440880530096 0x162c01380010ea2) (w 0x45410c81850b1e 0xefc03c810703f2 0x440734001819e 0x3cc09080390096)) (q (w 0x162c2be87930c0a 0x2a42008c3bf0b1e 0x4087801100a2 0x2439a80030da6) (w 0x1b0406780130e3a 0x2c34980150dc2 0x164c04b85828003 0x16dc01e806f0afe))) (q (q (w 0x86403d811d1246 0x33c00086f3009e 0x1b8400186d30d82 0x2439a83bf002a) (w 0x1c74354800b0d26 0x2c004800f0026 0x27c04e40018d52 0x6e43e880b900ee)) (q (w 0x7c30f852b0aee 0x6942e4840d0abe 0x14c16882f706fe 0x3cc01c804b1022) (w 0x15ec302863f01e2 0x108c527400f877e 0xf4c00780810023 0x2439a80030da6))))))) (q (q (q (q (w 0x54370800b0d26 0x293a007c0010476 0x162c04081191586 0x2c34980030da6) (w 0x3c38e80150dc2 0x187c3e880768027 0x3fc0d285c9043e 0x14c16a82f707f2)) (q (w 0xe40c6804b1022 0x15ec302863f01e6 0x1b4c007871d0026 0xefc00a86e10006) (w 0x2c34980090e6a 0x1b02007c0010476 0x1b8438e80170236 0x1a4c0048735002a))) (q (q (w 0x4e37986a90016 0x13c10c801100ed 0x1b4c00786f30026 0x1aa400a86e10006) (w 0x38420980c2801f 0xca002c0a5000a 0x14007801181aa 0x5437086a90002)) (q (w 0x1b82000c00b0d26 0x2c34980150022 0xb5417b889e800b 0x98c02980b7016a) (w 0x3cc01c804b028e 0x15fc3c6863f01e2 0x86408e85b70f56 0x3e1df8027014a)))) (q (q (q (w 0x4205881d0e6d 0x32400686248023 0xfdc20587370022 0x3c1df80030da6) (w 0x2439a8001000a 0x54370800b0d26 0x1c441568040801b 0x60c23082bb08ba)) (q (w 0x17bc3a8812100a6 0x184430286090b72 0x1d40258a21149e 0xefc00186d3001a) (w 0x1cd40008005001e 0x1b8400586930012 0xdc388400d802a 0x18142dc80d10242))) (q (q (w 0x1d645108a4f0c22 0xc36980750096 0x4002800f077e 0x2c34980090e6a) (w 0x3401d80150dc2 0x4dc09c864c8007 0x16cc2bf85bd01e2 0x1a007c6650b6e)) (q (w 0x1cdc00786f30842 0xc1ff840b0e3a 0xefc0008005001a 0x2c34980090e6a) (w 0x150dc2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h16 h53 h59 h92 h94 h95 h96 h111 h112 h117 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u48 := (R (R (R Z4136 u53 53) u112 112) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2014703 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1212,Z2339,Z3745⟩,⟨Z345,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2690,Z3918⟩,⟨Z620,(R u98 Z1937 98),Z3004,Z4108⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2135 34),Z3439,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z125 65),Z1251,(R u127 (R u111 Z2420 111) 127),Z3813⟩,⟨(R u1 Z424 1),(R u34 Z1723 34),Z2799,Z3949⟩,⟨Z652,(R Z1984 u47 47),(R u63 Z3136 63),Z4130⟩,⟨(R Z967 u81 81),(R (R Z2196 u47 47) u59 59),Z3536,(R Z967 u81 81)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1306 18),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3860⟩,⟨(R Z509 u66 66),(R Z1795 u97 97),(R (R Z2906 u119 119) u128 128),(R (R Z3976 u53 53) u117 117)⟩,⟨(R Z697 u16 16),Z2043,(R u63 Z3238 63),Z4166⟩,⟨Z1052,Z2252,Z3596,Z1052⟩⟩,⟨⟨Z307,(R u96 (R u92 Z1426 92) 96),Z2647,Z3886⟩,⟨Z539,(R u98 Z1839 98),(R (R Z2960 u123 123) u125 125),(R (R Z4045 u53 53) u117 117)⟩,⟨(R u111 Z754 111),(R Z2088 u33 33),Z3325,(R u111 Z754 111)⟩,⟨Z1145,Z2295,Z3683,Z1145⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1216 96),(R u48 Z2344 48),Z3760⟩,⟨Z353,Z1510,(R Z2695 u114 114),Z3924⟩,⟨Z627,(R u98 Z1950 98),Z3071,Z4112⟩,⟨Z935,(R u98 Z2151 98),Z3458,Z935⟩⟩,⟨⟨(R u65 Z130 65),Z1267,(R u127 (R u111 Z2427 111) 127),Z3828⟩,⟨(R u65 Z443 65),(R u98 Z1739 98),(R u63 Z2814 63),(R (R Z3956 u53 53) u117 117)⟩,⟨Z658,Z2011,Z3183,Z4154⟩,⟨(R u92 (R u82 Z998 82) 92),(R Z2220 u123 123),Z3543,(R u92 (R u82 Z998 82) 92)⟩⟩,⟨⟨(R u65 Z237 65),(R u92 (R u82 Z1329 82) 92),Z2604,Z3866⟩,⟨Z515,(R u34 Z1802 34),(R Z2911 u128 128),Z3980⟩,⟨(R Z720 u94 94),Z2056,(R u63 Z3265 63),(R Z720 u94 94)⟩,⟨(R (R Z1074 u81 81) u117 117),Z2265,Z3633,(R (R Z1074 u81 81) u117 117)⟩⟩,⟨⟨Z314,(R u96 (R u92 Z1433 92) 96),Z2655,Z3900⟩,⟨Z558,Z1867,Z2966,Z4049⟩,⟨(R Z771 u95 95),Z2106,Z3335,(R Z771 u95 95)⟩,⟨Z1156,(R Z2300 u47 47),Z3697,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1224,Z2363,Z3764⟩,⟨Z388,(R u63 Z1568 63),Z2753,Z3934⟩,⟨Z633,Z1962,Z3111,(R (R Z4119 u53 53) u117 117)⟩,⟨Z950,(R u98 Z2160 98),Z3464,Z950⟩⟩,⟨⟨Z159,Z1277,(R u48 (R Z2456 u47 47) 48),Z3832⟩,⟨(R u65 Z452 65),Z1763,(R u63 Z2826 63),Z3960⟩,⟨Z670,(R u48 Z2020 48),Z3201,(R (R Z4158 u53 53) u117 117)⟩,⟨(R u82 Z1009 82),(R u48 Z2229 48),Z3572,(R u82 Z1009 82)⟩⟩,⟨⟨Z281,(R (R Z1364 u28 28) u59 59),Z2624,Z3875⟩,⟨Z519,(R u34 Z1812 34),(R Z2933 u59 59),Z4028⟩,⟨Z724,(R Z2062 u112 112),(R u63 (R u48 Z3270 48) 63),Z724⟩,⟨(R u82 Z1103 82),(R Z2275 u112 112),Z3641,(R u82 Z1103 82)⟩⟩,⟨⟨Z318,(R u96 (R u92 Z1439 92) 96),(R Z2670 u50 50),Z3907⟩,⟨(R (R Z588 u16 16) u28 28),(R (R Z1904 u97 97) u117 117),(R Z2989 u50 50),Z4059⟩,⟨Z814,Z2117,Z3375,Z814⟩,⟨(R (R Z1179 u95 95) u119 119),Z2311,Z3718,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1235,(R Z2376 u112 112),Z3787⟩,⟨(R u1 Z414 1),(R u63 Z1573 63),(R (R Z2778 u50 50) u53 53),Z3939⟩,⟨Z645,Z1977,(R (R Z3118 u123 123) u128 128),Z4123⟩,⟨Z962,Z2174,Z3495,Z962⟩⟩,⟨⟨(R u1 Z195 1),(R Z1286 u81 81),(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3848⟩,⟨(R Z484 u2 2),Z1781,Z2881,Z3969⟩,⟨Z690,(R u48 Z2031 48),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4162⟩,⟨Z1025,(R u48 Z2236 48),Z3579,Z1025⟩⟩,⟨⟨Z300,(R u92 Z1370 92),(R (R Z2642 u119 119) u123 123),Z3882⟩,⟨Z528,(R u98 Z1826 98),Z2947,Z4038⟩,⟨(R (R Z748 u16 16) u47 47),Z2071,Z3319,(R (R Z748 u16 16) u47 47)⟩,⟨(R u82 Z1115 82),Z2283,Z3654,(R u82 Z1115 82)⟩⟩,⟨⟨Z334,Z1470,Z2680,Z3914⟩,⟨(R u92 Z610 92),(R u34 Z1918 34),Z2994,Z4063⟩,⟨(R Z825 u112 112),(R u34 Z2126 34),Z3418,(R Z825 u112 112)⟩,⟨Z1192,(R u48 Z2330 48),Z3733,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u96 Z1213 96),(R u48 Z2341 48),Z3756⟩,⟨Z346,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2691,Z3919⟩,⟨Z621,(R u98 Z1942 98),(R Z3013 u114 114),(R (R Z4109 u53 53) u117 117)⟩,⟨Z917,(R u34 Z2137 34),Z3445,Z917⟩⟩,⟨⟨(R u65 Z126 65),(R Z1259 u17 17),(R u127 (R u111 Z2422 111) 127),Z3816⟩,⟨(R u1 Z426 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2802 u114 114) u117 117),Z3950⟩,⟨Z653,(R u111 Z1993 111),(R u63 Z3137 63),Z4131⟩,⟨(R u18 Z983 18),(R u111 Z2197 111),Z3539,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u92 (R u82 Z1316 82) 92),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3861⟩,⟨(R Z510 u66 66),Z1799,(R (R Z2907 u119 119) u128 128),Z3977⟩,⟨Z701,Z2044,(R u63 Z3240 63),Z4167⟩,⟨Z1057,Z2253,Z3613,Z1057⟩⟩,⟨⟨Z308,(R u96 (R u92 Z1427 92) 96),Z2652,Z3895⟩,⟨Z547,(R u98 Z1841 98),(R (R Z2961 u123 123) u125 125),Z4046⟩,⟨(R u111 Z759 111),(R Z2089 u33 33),Z3327,(R u111 Z759 111)⟩,⟨Z1153,Z2296,Z3684,Z1153⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u96 Z1217 96),(R u48 Z2345 48),Z3761⟩,⟨Z365,Z1519,(R Z2696 u114 114),Z3928⟩,⟨Z628,Z1955,(R (R Z3093 u28 28) u59 59),Z4113⟩,⟨(R Z941 u17 17),(R u98 Z2152 98),Z3460,(R Z941 u17 17)⟩⟩,⟨⟨Z139,Z1268,(R u127 (R u111 Z2428 111) 127),Z3829⟩,⟨(R u65 Z446 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2815 63),Z3957⟩,⟨Z660,(R u48 Z2013 48),Z3196,Z4155⟩,⟨(R u82 Z1000 82),Z2223,Z3553,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1341,(R Z2619 u59 59),Z3868⟩,⟨Z516,(R u34 Z1803 34),Z2912,Z4017⟩,⟨(R Z721 u94 94),(R Z2058 u112 112),(R u63 Z3266 63),(R Z721 u94 94)⟩,⟨Z1076,Z2269,Z3635,Z1076⟩⟩,⟨⟨Z315,(R u92 Z1436 92),Z2664,Z3901⟩,⟨Z559,(R (R Z1875 u33 33) u53 53),Z2968,Z4053⟩,⟨(R u96 Z806 96),Z2109,Z3337,(R u96 Z806 96)⟩,⟨Z1158,(R u111 Z2303 111),Z3703,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u96 Z1225 96),Z2365,Z3773⟩,⟨Z402,(R u63 Z1569 63),Z2767,(R (R Z3935 u53 53) u117 117)⟩,⟨Z634,Z1964,(R u92 Z3112 92),Z4120⟩,⟨Z953,(R u98 Z2161 98),Z3465,Z953⟩⟩,⟨⟨(R Z188 u66 66),Z1280,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3835⟩,⟨Z460,Z1764,Z2859,Z3963⟩,⟨Z671,Z2021,Z3220,(R (R Z4159 u53 53) u117 117)⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u48 Z2230 48),Z3574,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨Z287,(R (R Z1366 u28 28) u59 59),Z2630,Z3879⟩,⟨Z520,(R u34 Z1813 34),(R Z2935 u59 59),(R (R Z4029 u53 53) u117 117)⟩,⟨Z735,Z2064,(R u63 (R u48 Z3272 48) 63),Z735⟩,⟨(R u82 Z1108 82),Z2276,Z3642,(R u82 Z1108 82)⟩⟩,⟨⟨Z320,(R u92 Z1444 92),(R Z2671 u50 50),Z3908⟩,⟨(R (R Z590 u16 16) u28 28),(R u34 Z1906 34),(R Z2990 u50 50),(R (R Z4060 u53 53) u117 117)⟩,⟨(R u96 Z815 96),(R u34 Z2119 34),Z3399,(R u96 Z815 96)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u111 Z2315 111),Z3719,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1236,(R Z2377 u112 112),Z3789⟩,⟨(R u1 Z417 1),(R u96 (R u92 Z1649 92) 96),Z2793,Z3940⟩,⟨Z647,(R Z1979 u47 47),(R u63 Z3125 63),Z4127⟩,⟨Z963,(R (R Z2191 u47 47) u59 59),Z3496,Z963⟩⟩,⟨⟨(R u1 Z200 1),Z1288,(R u48 (R Z2461 u16 16) 48),Z3849⟩,⟨Z486,Z1789,Z2883,Z3970⟩,⟨(R Z693 u16 16),Z2034,(R u63 Z3232 63),Z4163⟩,⟨Z1037,(R u48 Z2240 48),Z3589,Z1037⟩⟩,⟨⟨Z302,(R (R Z1393 u95 95) u123 123),(R Z2644 u123 123),Z3883⟩,⟨Z529,(R u98 Z1828 98),Z2948,Z4039⟩,⟨(R (R Z749 u16 16) u47 47),Z2076,Z3321,(R (R Z749 u16 16) u47 47)⟩,⟨(R u82 Z1121 82),Z2284,Z3661,(R u82 Z1121 82)⟩⟩,⟨⟨Z336,Z1471,Z2681,Z3915⟩,⟨Z613,(R u34 Z1922 34),Z2995,Z4064⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2128 34),Z3432,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1201,(R u48 Z2331 48),Z3735,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1214,(R u48 Z2342 48),Z3758⟩,⟨Z348,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2692,Z3922⟩,⟨Z622,(R u98 Z1943 98),(R Z3015 u114 114),Z4110⟩,⟨Z922,(R u98 Z2145 98),Z3449,Z922⟩⟩,⟨⟨(R u65 Z127 65),(R Z1260 u17 17),(R u127 (R u111 Z2424 111) 127),Z3823⟩,⟨(R u65 Z437 65),(R u98 Z1735 98),(R (R Z2804 u114 114) u117 117),Z3951⟩,⟨Z654,(R u111 Z2002 111),(R u63 Z3140 63),Z4132⟩,⟨(R u18 Z986 18),(R u111 Z2207 111),Z3540,(R u18 Z986 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1322 82),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3863⟩,⟨Z512,(R u34 Z1800 34),(R (R Z2909 u119 119) u128 128),Z3978⟩,⟨Z704,Z2047,(R u63 Z3245 63),Z704⟩,⟨Z1063,Z2257,Z3620,Z1063⟩⟩,⟨⟨Z309,(R u92 Z1430 92),Z2653,Z3896⟩,⟨Z550,Z1850,(R (R Z2964 u123 123) u125 125),Z4047⟩,⟨(R u111 Z763 111),Z2093,Z3328,(R u111 Z763 111)⟩,⟨Z1154,(R Z2297 u47 47),Z3686,Z1154⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1222 96),Z2354,Z3762⟩,⟨(R Z378 u16 16),Z1520,(R Z2697 u114 114),Z3929⟩,⟨Z631,Z1958,(R (R Z3094 u28 28) u59 59),Z4114⟩,⟨Z948,(R u98 Z2154 98),Z3462,Z948⟩⟩,⟨⟨Z146,Z1273,(R (R u111 Z2430 111) u112 112),Z3830⟩,⟨(R u65 Z449 65),Z1746,(R u63 Z2823 63),Z3958⟩,⟨Z663,(R u48 Z2016 48),Z3198,Z4156⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u48 Z2224 48),Z3560,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1362 u28 28),(R Z2620 u59 59),Z3873⟩,⟨Z517,(R u34 Z1810 34),Z2919,Z4018⟩,⟨(R Z722 u94 94),(R Z2059 u112 112),(R u63 (R u48 Z3267 48) 63),(R Z722 u94 94)⟩,⟨(R u18 Z1094 18),(R Z2272 u112 112),Z3637,(R u18 Z1094 18)⟩⟩,⟨⟨Z316,(R u96 (R u92 Z1437 92) 96),Z2665,Z3902⟩,⟨Z565,(R (R Z1901 u97 97) u117 117),Z2978,Z4054⟩,⟨(R u96 Z809 96),(R Z2112 u97 97),Z3339,(R u96 Z809 96)⟩,⟨Z1167,(R u111 Z2306 111),Z3706,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1226 96),Z2374,Z3774⟩,⟨(R u1 Z408 1),(R u63 Z1571 63),Z2768,Z3936⟩,⟨Z637,Z1968,(R u92 Z3113 92),Z4121⟩,⟨Z960,(R u98 Z2163 98),Z3467,Z960⟩⟩,⟨⟨(R Z191 u66 66),(R Z1282 u81 81),(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3837⟩,⟨Z471,(R Z1769 u33 33),Z2872,Z3964⟩,⟨Z677,(R u48 Z2026 48),(R (R (R Z3225 u94 94) u125 125) u128 128),(R (R Z4160 u53 53) u117 117)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2233,Z3575,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R Z295 u66 66),(R Z1367 u59 59),Z2636,Z3880⟩,⟨Z522,(R u34 Z1815 34),(R Z2938 u59 59),Z4030⟩,⟨(R (R Z746 u16 16) u47 47),Z2065,Z3317,(R (R Z746 u16 16) u47 47)⟩,⟨(R u82 Z1109 82),Z2281,Z3644,(R u82 Z1109 82)⟩⟩,⟨⟨Z329,Z1447,Z2678,Z3912⟩,⟨(R (R Z591 u16 16) u28 28),(R u34 Z1910 34),(R Z2991 u50 50),Z4061⟩,⟨(R u96 Z817 96),(R u34 Z2122 34),Z3412,(R u96 Z817 96)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2327 u125 125),Z3722,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1247,(R Z2378 u112 112),Z3794⟩,⟨(R u1 Z421 1),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),Z2794,Z3944⟩,⟨Z650,(R Z1982 u47 47),(R u63 Z3127 63),(R (R Z4128 u53 53) u117 117)⟩,⟨(R Z964 u81 81),(R (R Z2193 u47 47) u59 59),Z3500,(R Z964 u81 81)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1296 18),Z2488,Z3854⟩,⟨Z497,Z1792,Z2884,Z3971⟩,⟨(R Z694 u16 16),Z2040,(R u63 Z3234 63),Z4164⟩,⟨(R (R Z1046 u17 17) u53 53),(R u48 Z2241 48),Z3591,(R (R Z1046 u17 17) u53 53)⟩⟩,⟨⟨Z304,(R u96 (R u92 Z1421 92) 96),(R (R Z2645 u119 119) u123 123),Z3884⟩,⟨Z531,(R u98 Z1836 98),Z2958,Z4040⟩,⟨(R Z750 u47 47),Z2077,Z3323,(R Z750 u47 47)⟩,⟨(R Z1126 u94 94),Z2285,Z3670,(R Z1126 u94 94)⟩⟩,⟨⟨Z342,Z1473,Z2682,Z3916⟩,⟨Z618,(R u34 Z1924 34),Z2997,Z4103⟩,⟨(R u82 Z906 82),(R u34 Z2131 34),Z3434,(R u82 Z906 82)⟩,⟨(R u96 Z1210 96),(R u48 Z2332 48),Z3739,(R u96 Z1210 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1215,(R u48 Z2343 48),Z3759⟩,⟨Z349,Z1509,Z2693,Z3923⟩,⟨Z625,(R u98 Z1948 98),(R Z3017 u114 114),Z4111⟩,⟨Z934,(R u98 Z2148 98),Z3456,Z934⟩⟩,⟨⟨(R u65 Z128 65),Z1262,(R u127 (R u111 Z2425 111) 127),Z3826⟩,⟨(R u65 Z440 65),(R u98 Z1736 98),(R u63 Z2811 63),Z3955⟩,⟨Z656,(R Z2007 u119 119),Z3177,(R (R Z4153 u53 53) u117 117)⟩,⟨(R u82 Z997 82),(R u111 Z2209 111),Z3542,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1323 82),Z2594,Z3864⟩,⟨Z513,(R u34 Z1801 34),(R (R Z2910 u119 119) u128 128),Z3979⟩,⟨(R Z718 u94 94),Z2053,(R u63 (R (R Z3247 u47 47) u59 59) 63),(R Z718 u94 94)⟩,⟨(R (R Z1072 u81 81) u117 117),Z2259,Z3632,(R (R Z1072 u81 81) u117 117)⟩⟩,⟨⟨Z310,(R u96 (R u92 Z1432 92) 96),Z2654,Z3897⟩,⟨Z554,Z1854,Z2965,Z4048⟩,⟨(R u111 Z765 111),Z2102,Z3333,(R u111 Z765 111)⟩,⟨Z1155,(R Z2299 u47 47),Z3690,Z1155⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u96 Z1223 96),Z2361,Z3763⟩,⟨Z381,(R u63 Z1566 63),(R Z2699 u114 114),Z3930⟩,⟨Z632,Z1961,(R (R Z3096 u28 28) u59 59),Z4118⟩,⟨Z949,(R u98 Z2157 98),Z3463,Z949⟩⟩,⟨⟨Z158,Z1274,(R u48 Z2446 48),Z3831⟩,⟨(R u65 Z450 65),Z1751,(R u63 Z2824 63),Z3959⟩,⟨Z666,(R u48 Z2019 48),Z3200,Z4157⟩,⟨(R u82 Z1008 82),(R u48 Z2228 48),Z3561,(R u82 Z1008 82)⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1363 u28 28) u59 59),Z2623,Z3874⟩,⟨Z518,(R u34 Z1811 34),Z2922,Z4024⟩,⟨(R Z723 u94 94),(R Z2061 u112 112),(R u63 Z3269 63),(R Z723 u94 94)⟩,⟨(R u18 Z1095 18),(R Z2274 u112 112),Z3639,(R u18 Z1095 18)⟩⟩,⟨⟨Z317,(R u96 (R u92 Z1438 92) 96),Z2666,Z3906⟩,⟨(R Z587 u16 16),(R (R Z1903 u97 97) u117 117),Z2984,Z4055⟩,⟨(R u96 Z811 96),(R Z2114 u97 97),Z3341,(R u96 Z811 96)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2309,Z3716,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 Z1228 96),Z2375,Z3784⟩,⟨(R u1 Z411 1),(R u63 Z1572 63),(R (R Z2776 u50 50) u53 53),Z3938⟩,⟨Z643,Z1974,(R u92 Z3117 92),Z4122⟩,⟨Z961,Z2170,Z3488,Z961⟩⟩,⟨⟨Z194,(R Z1285 u81 81),(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3840⟩,⟨Z472,Z1780,Z2880,Z3965⟩,⟨Z678,(R u48 Z2029 48),(R (R (R Z3226 u94 94) u125 125) u128 128),(R (R Z4161 u53 53) u117 117)⟩,⟨Z1023,(R u48 Z2235 48),Z3578,Z1023⟩⟩,⟨⟨(R Z298 u66 66),(R u92 Z1369 92),(R (R Z2641 u119 119) u123 123),Z3881⟩,⟨Z524,Z1824,Z2946,Z4034⟩,⟨(R (R Z747 u16 16) u47 47),Z2070,Z3318,(R (R Z747 u16 16) u47 47)⟩,⟨(R u82 Z1114 82),Z2282,Z3651,(R u82 Z1114 82)⟩⟩,⟨⟨Z332,Z1466,Z2679,(R (R Z3913 u53 53) u117 117)⟩,⟨(R u92 Z597 92),(R u34 Z1916 34),Z2992,Z4062⟩,⟨(R u96 Z820 96),(R u34 Z2125 34),Z3417,(R u96 Z820 96)⟩,⟨Z1182,Z2329,Z3724,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1248,(R Z2379 u112 112),Z3799⟩,⟨(R u1 Z423 1),(R u34 Z1719 34),Z2795,Z3945⟩,⟨Z651,(R Z1983 u47 47),(R u63 Z3128 63),Z4129⟩,⟨(R Z965 u81 81),(R (R Z2195 u47 47) u59 59),Z3525,(R Z965 u81 81)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1297 18),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3858⟩,⟨Z498,(R Z1794 u97 97),Z2897,Z3975⟩,⟨(R Z695 u16 16),Z2041,(R u63 Z3236 63),Z4165⟩,⟨Z1051,(R u48 Z2242 48),Z3595,Z1051⟩⟩,⟨⟨Z305,(R u96 (R u92 Z1425 92) 96),(R (R Z2646 u119 119) u123 123),Z3885⟩,⟨Z532,(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125),Z4044⟩,⟨Z752,Z2083,Z3324,Z752⟩,⟨Z1129,Z2286,Z3680,Z1129⟩⟩,⟨⟨Z343,Z1490,Z2683,Z3917⟩,⟨Z619,(R u98 Z1936 98),Z2998,Z4104⟩,⟨(R u82 Z910 82),(R u34 Z2134 34),Z3437,(R u82 Z910 82)⟩,⟨Z1211,(R u48 Z2333 48),Z3741,Z1211⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
