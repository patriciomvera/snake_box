import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1951303 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 133603213631667) (lf 6510338139) (lf 3440955)) (node (lf 118209782161559) (lf 9150418326558640242840) (lf 136905372803241) (lf 3539313)) (node (lf 2080579601) (lf 5436416071) (lf 1666395641519685682) (lf 105563585773596)) (node (lf 7315267629) (lf 122060287959190) (lf 139104664395965) (lf 126456722931776))) (node (node (lf 43431850270731) (lf 16443187381) (lf 14967070879) (lf 3408207)) (node (lf 32437539397651) (lf 35738222026797) (lf 68727060930637) (lf 3375485)) (node (lf 368681) (lf 12322848423588720623686) (lf 13724936103172250435636) (lf 113260301500446)) (node (lf 1360113478899384334) (lf 66526426767385) (lf 8658034801) (lf 117661569302606))) (node (node (lf 95668115996815) (lf 101167352135830) (lf 1013431976714764496) (lf 3318163)) (node (lf 119859250954395) (lf 139101174472891) (lf 16040943791) (lf 105562780467216)) (node (lf 100617059377319) (lf 62127843385361) (lf 13872528070710125068344) (lf 133052584837166)) (node (lf 62126769446959) (lf 12765570287405265141786) (lf 3514795) (lf 138552827412566))) (node (node (lf 3422773267) (lf 136901614297269) (lf 15973810407) (lf 3342697)) (node (lf 2080595991) (lf 4362575929) (lf 132507192074417) (lf 102264782405656)) (node (lf 12416589993) (lf 12470512453668838203410) (lf 16846315707) (lf 105565599039546)) (node (lf 132504104607913) (lf 68725718605853) (lf 3359023) (lf 133056342933606)))) (node (node (node (lf 2617434119) (lf 1482805) (lf 6376087639) (lf 3277117)) (node (lf 117659959230615) (lf 172627352576026) (lf 1925227) (lf 3506547)) (node (lf 6509813777) (lf 58829979639883) (lf 137455330025650) (lf 119857237147676)) (node (lf 1417357) (lf 53332287348821) (lf 1139548160517701820) (lf 136352327729216))) (node (node (lf 43432789811215) (lf 1499191) (lf 8265145767599913156766) (lf 3293523)) (node (lf 50029859659795) (lf 68723570860085) (lf 132507057873069) (lf 3359103)) (node (lf 1482925) (lf 131405666967695) (lf 139104933028021) (lf 126454441230366)) (node (lf 16040468655) (lf 136904298930329) (lf 8657969217) (lf 128656685744206))) (node (node (lf 97316511015053) (lf 35737953558581) (lf 123709823844560) (lf 3514795)) (node (lf 103914386186389) (lf 139100906021037) (lf 8855513644349823500462) (lf 119856431841296)) (node (lf 100067236446375) (lf 132505178595473) (lf 136905641107641) (lf 105565330604086)) (node (lf 97318524526737) (lf 122060556427418) (lf 3244315) (lf 131956025983066))) (node (node (lf 12080873621) (lf 101717107875993) (lf 130857454854310) (lf 3457387)) (node (lf 10551960965571011592206) (lf 106115557171377) (lf 132507057660081) (lf 117657945423896)) (node (lf 15637749897) (lf 52232775721043) (lf 2072701) (lf 119859250413626)) (node (lf 8855301943827363070096) (lf 68725718556701) (lf 3506479) (lf 133056611369066)))) (node (node (node (lf 11275534473) (lf 4094107701) (lf 6376054815) (lf 3547567)) (node (lf 119309428007063) (lf 138001394393267) (lf 199018786078794) (lf 3375481)) (node (lf 6509797401) (lf 12175328519691929477130) (lf 16779206834) (lf 131951865233436)) (node (lf 15906250925) (lf 66526963769431) (lf 2056431) (lf 1785946))) (node (node (lf 25840603750407) (lf 1396146674501730326) (lf 6510321745) (lf 3473751)) (node (lf 50031738707979) (lf 68723839311925) (lf 138554371817644) (lf 3473791)) (node (lf 56628003282983) (lf 130856783569038) (lf 138555110105268) (lf 136350046027806)) (node (lf 1071953480082833550) (lf 136354476007576) (lf 3195139) (lf 138552290541646))) (node (node (lf 114910844559501) (lf 66524279136297) (lf 194621209395299) (lf 3342691)) (node (lf 121508719730837) (lf 106115557073053) (lf 62129722695729) (lf 131951059927056)) (node (lf 3825541159) (lf 131955422773392) (lf 136905573990584) (lf 119858981978166)) (node (lf 132503030849705) (lf 137453853434010) (lf 3473695) (lf 126458870415456))) (node (node (lf 47832447000599) (lf 136902151184565) (lf 62129454243881) (lf 3244397)) (node (lf 122056462254230) (lf 12953551024) (lf 1085498367919390896) (lf 128653061865496)) (node (lf 15772115117) (lf 48934106488855) (lf 14020102025498824769596) (lf 131953878499386)) (node (lf 32439284424723) (lf 139103053766813) (lf 3408183) (lf 136355548954736)))) (node (node (node (lf 11543904397) (lf 12148170901) (lf 15101321423) (lf 3342661)) (node (lf 972878684850651272) (lf 12550824091) (lf 1941613) (lf 3473785)) (node (lf 4362280977) (lf 44535523139599) (lf 66528306159669) (lf 100066161770526)) (node (lf 1433647) (lf 66526963769429) (lf 8658067577) (lf 1966192))) (node (node (lf 96217938927759) (lf 101717107859607) (lf 123710025212121) (lf 3440987)) (node (lf 120409073885339) (lf 95509714830349899516968988) (lf 16175194319) (lf 85771570872336)) (node (lf 56628003266567) (lf 62128917192783) (lf 66528305946681) (lf 123156980039726)) (node (lf 35737416622121) (lf 50033349713947) (lf 3350935) (lf 128657222615126))) (node (node (lf 936845489248256136) (lf 66524279021593) (lf 1612345848116297798) (lf 3457383)) (node (lf 990895282651873420) (lf 139100905906333) (lf 13577380161132188794928) (lf 85772107743256)) (node (lf 11879653543) (lf 63228026216531) (lf 16980599003) (lf 131953610063926)) (node (lf 106114751766673) (lf 68725987057755) (lf 3260709) (lf 136354475212896))) (node (node (lf 47832446984199) (lf 136902151184537) (lf 13282196226605859799080) (lf 3408241)) (node (lf 2080612377) (lf 56630687948871) (lf 64329148424243) (lf 138548666662936)) (node (lf 15704899756) (lf 12617996332616565440534) (lf 139105067180253) (lf 113262583201856)) (node (lf 11289920813158069854226) (lf 138553297944732) (lf 3522871) (lf 138555109113976))))) (node (node (node (node (lf 1543626759) (lf 102266796671155) (lf 6510338135) (lf 3473723)) (node (lf 118209782210711) (lf 1531963) (lf 131957033582760) (lf 3359091)) (node (lf 4362330137) (lf 7047028807) (lf 1666395090623021106) (lf 1277980)) (node (lf 7315365933) (lf 14497276054) (lf 1139548161054703836) (lf 128655746220096))) (node (node (lf 25839664226311) (lf 12685058197) (lf 14967038159) (lf 3440975)) (node (lf 32437539397643) (lf 35738222026781) (lf 68727060930605) (lf 3391869)) (node (lf 160532187676712) (lf 12322848423588720623630) (lf 139104933028083) (lf 117658348077086)) (node (lf 166029410222094) (lf 136904298930391) (lf 8658034785) (lf 119860592590926))) (node (node (lf 113260302041231) (lf 101167352037526) (lf 123709958095064) (lf 3375457)) (node (lf 119859250970779) (lf 103916399665309) (lf 16040911055) (lf 1179664)) (node (lf 127005338443943) (lf 62128917192721) (lf 13872528070709319761976) (lf 136351119769646)) (node (lf 62125695688721) (lf 122610379350171) (lf 3547567) (lf 123159932829786))) (node (node (lf 5570256915) (lf 106115288719529) (lf 130857454854310) (lf 3359083)) (node (lf 2080595983) (lf 4362575921) (lf 132507191877809) (lf 105563317338136)) (node (lf 11879653513) (lf 7852433491) (lf 16846250203) (lf 1523770)) (node (lf 132503030800529) (lf 68725987057749) (lf 3408175) (lf 136354877866086)))) (node (node (node (lf 4764917767) (lf 3825639475) (lf 6376087631) (lf 3350935)) (node (lf 117659959279767) (lf 172627285393434) (lf 1630362445917470794) (lf 3178869)) (node (lf 6510092319) (lf 50033081278475) (lf 137455330025650) (lf 123155772080156)) (node (lf 1941677) (lf 66526426882133) (lf 1139544861982818492) (lf 138551351017536))) (node (node (lf 43433863553039) (lf 31339772698647) (lf 1843297) (lf 3359063)) (node (lf 32437673615371) (lf 33539064438813) (lf 139104127639725) (lf 3383707)) (node (lf 12081004712) (lf 130856783577295) (lf 138555110105330) (lf 128653464518686)) (node (lf 131403519221927) (lf 136354476007638) (lf 8657838145) (lf 131955220676686))) (node (node (lf 114908697059469) (lf 35737953558569) (lf 63229100089443) (lf 3539297)) (node (lf 121506572230805) (lf 139100906021021) (lf 1974385) (lf 123154966773776)) (node (lf 126455515512999) (lf 132506252353681) (lf 136904835801273) (lf 1490998)) (node (lf 132503030849709) (lf 1126021967399051418) (lf 3326235) (lf 133055537627226))) (node (node (lf 1237015) (lf 136901614297257) (lf 15973802150) (lf 3506539)) (node (lf 87421577519247) (lf 106115490054320) (lf 132506789224625) (lf 119856968712216)) (node (lf 8560118009301034123400) (lf 48934106587207) (lf 68727329366077) (lf 123157785346106)) (node (lf 1466419) (lf 68725718491165) (lf 3522863) (lf 136355146301546)))) (node (node (node (lf 1812062219) (lf 7852204085) (lf 6375989279) (lf 3178821)) (node (lf 828746454143238280) (lf 12685107355) (lf 16040960235) (lf 3408249)) (node (lf 4362313745) (lf 5436448843) (lf 2007157) (lf 133051376877596)) (node (lf 12684992653) (lf 53332287348761) (lf 2056415) (lf 1835104))) (node (node (lf 43432789794823) (lf 1396146124410372118) (lf 70925010280529) (lf 3490135)) (node (lf 85231410240267290920763402) (lf 68723839311917) (lf 138554573168812) (lf 3506559)) (node (lf 56628540153895) (lf 1712209) (lf 2039929) (lf 138549069316126)) (node (lf 1450033) (lf 1794139) (lf 3227907) (lf 119861129461846))) (node (node (lf 114910844559497) (lf 66524279136281) (lf 1892455) (lf 3359079)) (node (lf 846763051944411276) (lf 139101174472877) (lf 70926084153393) (lf 133050571571216)) (node (lf 7046766631) (lf 50033618231379) (lf 136904768684216) (lf 123157516910646)) (node (lf 106114751783057) (lf 1810525) (lf 3490079) (lf 128657893703776))) (node (node (lf 47830836371475) (lf 136901614280857) (lf 66528037642313) (lf 3342701)) (node (lf 122056462254222) (lf 12953518256) (lf 1085498367650955440) (lf 131951596797976)) (node (lf 15772115119) (lf 12617996333166656897094) (lf 14020102025498287898684) (lf 136351925076026)) (node (lf 63225878470707) (lf 139103322218653) (lf 3424567) (lf 138554572243056)))) (node (node (node (lf 11544002701) (lf 16443154611) (lf 15101321375) (lf 3211591)) (node (lf 1269787) (lf 16845856947) (lf 68727060930667) (lf 3539321)) (node (lf 6509764625) (lf 44535523106831) (lf 68727597867093) (lf 102265185058846)) (node (lf 26941189316623) (lf 66526426865689) (lf 8658067569) (lf 1982578))) (node (node (lf 113810124972175) (lf 100617327796375) (lf 123710025212113) (lf 3473755)) (node (lf 120409073901723) (lf 106115557187765) (lf 16175194287) (lf 86871082516496)) (node (lf 56628540137479) (lf 53331750412305) (lf 70926621024313) (lf 126455514972206)) (node (lf 26941189333009) (lf 12765570287955625001034) (lf 3416479) (lf 131955757547606))) (node (node (lf 936845489248239752) (lf 94298575369917379513745432) (lf 1612345848116297766) (lf 3506535)) (node (lf 8117414155484147122316) (lf 9298023808194401697964) (lf 13577380161131920359472) (lf 86871619387416)) (node (lf 12416524455) (lf 50033618214931) (lf 16980598971) (lf 133053121708086)) (node (lf 132504104607917) (lf 53332555816989) (lf 3309861) (lf 138553498501216))) (node (node (lf 84022336846697872777953286) (lf 136901614182553) (lf 136905372803303) (lf 3441009)) (node (lf 2080612369) (lf 47834057990151) (lf 63228563054643) (lf 86871887822876)) (node (lf 15704998060) (lf 122610110881943) (lf 139105067180221) (lf 117660629778496)) (node (lf 102816619602099) (lf 138553499295900) (lf 3178809) (lf 102816619602099))))) (node (node (node (node (lf 2617368583) (lf 133053122248883) (lf 6510338127) (lf 3506491)) (node (lf 100066162573463) (lf 172627352576050) (lf 136355080093864) (lf 3391859)) (node (lf 6509813785) (lf 50033081294923) (lf 138005152948403) (lf 113260167282716)) (node (lf 1450157) (lf 14899929238) (lf 1139548161054703804) (lf 131954281152576))) (node (node (lf 43431850270727) (lf 16443220149) (lf 14967038111) (lf 3457359)) (node (lf 50031738724379) (lf 68723839311931) (lf 13429788193594314162220) (lf 3416479)) (node (lf 1417385) (lf 12322848423588720590862) (lf 136905641320629) (lf 119857371365406)) (node (lf 11879702695) (lf 123709622509721) (lf 8658034753) (lf 123159127523406))) (node (node (lf 113261375783055) (lf 100617260679318) (lf 123709958095056) (lf 3440993)) (node (lf 1286173) (lf 139100906021045) (lf 16040911023) (lf 113259361976336)) (node (lf 127005875314855) (lf 132506252353743) (lf 136905641238745) (lf 138550143057966)) (node (lf 62126769446929) (lf 138003542139035) (lf 3383707) (lf 126458467762266))) (node (node (lf 99516339658901) (lf 106115288719513) (lf 130857454854310) (lf 3391851)) (node (lf 2080563215) (lf 4362543153) (lf 132507057856721) (lf 1245208)) (node (lf 15637815465) (lf 7852499029) (lf 16846250171) (lf 113262180548666)) (node (lf 132504104607889) (lf 68725987057741) (lf 3440943) (lf 138553901154406)))) (node (node (node (lf 92919001391241) (lf 4094074931) (lf 6376087583) (lf 3375425)) (node (lf 1253401) (lf 12685107379) (lf 199018853261410) (lf 3309941)) (node (lf 1946361873) (lf 58829174300683) (lf 16376553650) (lf 126454307012636)) (node (lf 12685025453) (lf 48934106603545) (lf 1056863) (lf 1687630))) (node (node (lf 25840603750411) (lf 1396146674501828646) (lf 53332555800657) (lf 3408215)) (node (lf 50029859659787) (lf 68723570860077) (lf 139104396091565) (lf 3408255)) (node (lf 1368103) (lf 122059751022734) (lf 136355885498548) (lf 131951999451166)) (node (lf 131403519221903) (lf 123159866687640) (lf 3162371) (lf 133054732320846))) (node (node (lf 97316511015049) (lf 35737953558553) (lf 194620672491619) (lf 3162467)) (node (lf 121508719730843) (lf 106115557138589) (lf 70926084186217) (lf 126453501706256)) (node (lf 126456052383911) (lf 131956429430990) (lf 136905574121688) (lf 113261912113206)) (node (lf 106114751783081) (lf 1126021967399051418) (lf 3408159) (lf 136354072559706))) (node (node (lf 30238650343447) (lf 136901614297241) (lf 1908841) (lf 3539307)) (node (lf 122606218043535) (lf 106115490054320) (lf 1085498367919587536) (lf 123155503644696)) (node (lf 12550791341) (lf 48934106587159) (lf 14020102025498824900700) (lf 126456320278586)) (node (lf 32439284441139) (lf 139103322218715) (lf 3162419) (lf 138554169589866)))) (node (node (node (lf 5033287691) (lf 12416622771) (lf 15101321435) (lf 3227973)) (node (lf 972878684850667668) (lf 16845873339) (lf 16846266603) (lf 3424633)) (node (lf 6509797393) (lf 7315497035) (lf 68727597867123) (lf 136349911810076)) (node (lf 15906349229) (lf 48934106505241) (lf 1958111) (lf 1884262))) (node (node (lf 43433863536647) (lf 101717107957927) (lf 6510288977) (lf 3359067)) (node (lf 102815008792731) (lf 68723839311901) (lf 16175194347) (lf 3539327)) (node (lf 30239724199943) (lf 53331750412365) (lf 66528306077785) (lf 105564793733166)) (node (lf 35737416622125) (lf 51133398278219) (lf 3293443) (lf 123159664394326))) (node (node (lf 792713258540826760) (lf 66524279119897) (lf 57731273482279) (lf 3408231)) (node (lf 990878240020267148) (lf 139101174472861) (lf 13577380161132188991568) (lf 136349106503696)) (node (lf 7046832169) (lf 63227757764691) (lf 16980599027) (lf 126456051843126)) (node (lf 132504104607919) (lf 53332555817045) (lf 3522847) (lf 131956428636256))) (node (node (lf 47832446984211) (lf 106115288604825) (lf 66528037642281) (lf 3285391)) (node (lf 122056462221454) (lf 178126521466952) (lf 1085497268139327664) (lf 133051108442136)) (node (lf 12483674284) (lf 12617996333166656897046) (lf 139105067245789) (lf 138550948364346)) (node (lf 63225610002451) (lf 138553499295962) (lf 3473719) (lf 136355683172466)))) (node (node (node (lf 1171471) (lf 12685090997) (lf 14967070935) (lf 3293511)) (node (lf 32437673631771) (lf 1126003273486450842) (lf 68726792478797) (lf 3187075)) (node (lf 6510092313) (lf 52232104534087) (lf 68727597867061) (lf 105563719991326)) (node (lf 166029477404710) (lf 66526963769417) (lf 8658067553) (lf 2031736))) (node (node (lf 113811198713999) (lf 828762948696850582) (lf 123710025179345) (lf 3490139)) (node (lf 102265185861787) (lf 106115557187757) (lf 16040943847) (lf 100065222246416)) (node (lf 10846928735012546469894) (lf 62127843434513) (lf 13872528070710125199448) (lf 128654538260526)) (node (lf 62125695688745) (lf 12765570287955625000986) (lf 3449251) (lf 133055269191766))) (node (node (lf 1812127763) (lf 106115288719541) (lf 1612345848116068390) (lf 3539303)) (node (lf 990895282651824268) (lf 9298010295745849426076) (lf 132507192107217) (lf 95667712540696)) (node (lf 11342766217) (lf 63227757748243) (lf 16846315755) (lf 136351656640566)) (node (lf 132503030833297) (lf 68725718605909) (lf 3326245) (lf 128658296356966))) (node (node (lf 100615985504407) (lf 7084382990303170461848) (lf 132506789404841) (lf 3457393)) (node (lf 4362330141) (lf 56630151012359) (lf 1666395641519816786) (lf 100066027552796)) (node (lf 15704998062) (lf 14899937495) (lf 139104664527069) (lf 119859653066816)) (node (lf 133602945179827) (lf 1826911) (lf 3359035) (lf 133602945179827))))) (node (node (node (node (lf 4764852231) (lf 133053390684339) (lf 6510338079) (lf 3522875)) (node (lf 117658348617879) (lf 1414163272303001626) (lf 136355549880488) (lf 3424627)) (node (lf 4362330129) (lf 58829174317131) (lf 16779215091) (lf 117658213859356)) (node (lf 1548461) (lf 1777753) (lf 1139548161054572732) (lf 133053792796736))) (node (node (lf 25840603766799) (lf 9002857885867424759956) (lf 14966972575) (lf 3490127)) (node (lf 32437673615379) (lf 33539064504349) (lf 139104396091627) (lf 3441021)) (node (lf 1482921) (lf 12322848423038629232654) (lf 139104664576181) (lf 123155906297886)) (node (lf 11879702671) (lf 136903762043033) (lf 8657969249) (lf 126457662455886))) (node (node (lf 113261375897743) (lf 1515577) (lf 123709958062288) (lf 3490145)) (node (lf 6241624093) (lf 103916399599773) (lf 16040714415) (lf 117657408552976)) (node (lf 127005875364007) (lf 123709085573265) (lf 136905641238713) (lf 102266795671606)) (node (lf 106114751783085) (lf 137453853442267) (lf 3162391) (lf 128657491050586))) (node (node (lf 12080840853) (lf 136902151184567) (lf 15571148966) (lf 3441003)) (node (lf 17044242358287) (lf 11806492703664571351088) (lf 132507057856689) (lf 113259898847256)) (node (lf 15637881001) (lf 1761367) (lf 16846119099) (lf 117660227125306)) (node (lf 8855234388183685070992) (lf 68725987057693) (lf 3457327) (lf 131957099724906)))) (node (node (node (lf 11275468937) (lf 7852171315) (lf 6376054863) (lf 3522881)) (node (lf 5973155865) (lf 103916399648923) (lf 199018853261386) (lf 3252619)) (node (lf 4362313753) (lf 58829979607051) (lf 137455330025650) (lf 128653330300956)) (node (lf 11879686285) (lf 53332287348809) (lf 25636634718) (lf 1753174))) (node (node (lf 43432789794827) (lf 1396146674501828630) (lf 6510321753) (lf 3424599)) (node (lf 50031738740763) (lf 68723570860061) (lf 131957302050988) (lf 3441023)) (node (lf 30239724216359) (lf 130855844044942) (lf 138554908754100) (lf 133051511095326)) (node (lf 11745419407) (lf 136354006220952) (lf 3187075) (lf 136353267253326))) (node (node (lf 114910844559503) (lf 66524816023607) (lf 194621209362531) (lf 3309923)) (node (lf 121506572181645) (lf 139101174472885) (lf 62129722695761) (lf 128652524994576)) (node (lf 1384489) (lf 123159329751184) (lf 136905574121656) (lf 117659958689846)) (node (lf 97318524493969) (lf 137453719216282) (lf 3440927) (lf 138553095848026))) (node (node (lf 47830836387863) (lf 106115288703129) (lf 66528037642343) (lf 3178861)) (node (lf 87421510402190) (lf 12953551032) (lf 1085498367919587504) (lf 126454038577176)) (node (lf 15772016813) (lf 52232775721031) (lf 14020102025498824900668) (lf 128655343566906)) (node (lf 63225475784723) (lf 123709890977949) (lf 3359031) (lf 133057014022256)))) (node (node (node (lf 95118293082253) (lf 12685058227) (lf 15101321431) (lf 3293509)) (node (lf 972878684850667656) (lf 138001394393243) (lf 137454927315179) (lf 3449251)) (node (lf 6510092317) (lf 1695823) (lf 66528306159701) (lf 138548935098396)) (node (lf 15906218125) (lf 66526426882073) (lf 16779165918) (lf 1917034))) (node (node (lf 43433863667727) (lf 101717107957911) (lf 106390194929471084095537232) (lf 3391835)) (node (lf 120407194837147) (lf 95509714816837451367415836) (lf 16175194343) (lf 83572547584016)) (node (lf 56628540203047) (lf 53331750412361) (lf 66528306077753) (lf 1425454)) (node (lf 62125695688749) (lf 51133398278171) (lf 3326211) (lf 126458199326806))) (node (node (lf 936845489248256140) (lf 66524816023577) (lf 57731273252903) (lf 3424615)) (node (lf 990895282651873428) (lf 139100905971869) (lf 13577380161132188991536) (lf 138548129792016)) (node (lf 7046897705) (lf 63227623530515) (lf 16980599019) (lf 128655075131446)) (node (lf 132503030849681) (lf 53332555817037) (lf 3178789) (lf 133055940280416))) (node (node (lf 47832447049751) (lf 136902151184553) (lf 13282196222757367775272) (lf 3375473)) (node (lf 999886538786652302) (lf 47834058006599) (lf 1990771) (lf 136349643374616)) (node (lf 128655344124076) (lf 12617996333166656798742) (lf 139105067245757) (lf 1572928)) (node (lf 63225878437907) (lf 123160135155868) (lf 3506487) (lf 138554706460786)))) (node (node (node (lf 25839664226315) (lf 12416622741) (lf 14967070927) (lf 3342667)) (node (lf 50029859676187) (lf 1548349) (lf 68726792478765) (lf 3219847)) (node (lf 6510092305) (lf 43435743043599) (lf 13724936101522781667380) (lf 1294366)) (node (lf 166029477404686) (lf 66526963769369) (lf 8658067521) (lf 2064508))) (node (node (lf 113811198828687) (lf 101167352135846) (lf 123709890961617) (lf 3539291)) (node (lf 119857371906203) (lf 106115557187741) (lf 16040943823) (lf 102264245534736)) (node (lf 10847144912192706764806) (lf 62127843418129) (lf 13872528070710125199416) (lf 131953073193006)) (node (lf 35737416622097) (lf 12765570287955624935450) (lf 3482023) (lf 136353804124246))) (node (node (lf 5570224147) (lf 101717107974297) (lf 1612345298024710182) (lf 3309929)) (node (lf 1302559) (lf 1581121) (lf 132507192074449) (lf 100065759117336)) (node (lf 15637749927) (lf 12470512451469814947858) (lf 16846315739) (lf 138550679928886)) (node (lf 106114751733905) (lf 68725718605901) (lf 3326247) (lf 131956831289446))) (node (node (lf 118208171548823) (lf 9150449853405433594024) (lf 136904835915945) (lf 3482023)) (node (lf 6509813789) (lf 12027736546106405347334) (lf 1666395641519816754) (lf 102265050841116)) (node (lf 1417261) (lf 122060287959190) (lf 139104664527037) (lf 123158187999296)) (node (lf 133603213615283) (lf 53332690034767) (lf 3391803) (lf 133603213615283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fee36581c30e71 0x1ebc1ff83390641 0xffe3f887d90f9a 0x194a3fec027033d) (w 0x1a5c2f247ff8d56 0x183a401c6571003 0x1a5c34a460f8b86 0x1a5434b867a900b)) (q (w 0x1a56057876a8cf7 0x14f22f0c6ab0bc1 0x1aa42c7480788de 0x1aac34848098b8a) (w 0x203635586429017 0x1a42407c6ab0d51 0x11bc40384590ffe 0x204635585fc8fff))) (q (q (w 0x117c32cc5bf0cb1 0x203e40786909027 0x202c2f748158b1e 0x202e0af84868bdf) (w 0x1aa440bc6ab0ced 0x17562e185d49033 0x19da40dc1370339 0x207e0ce881d8bc2)) (q (w 0x1742410c6b30b1d 0x1b2a2e8c5e70cfe 0x17b2411c10b020e 0x48c0fc85d70d3a) (w 0x17b6127822c83f3 0x15ba412c2210a61 0x209e2cc851d0552 0x20a60de847509ad)))) (q (q (q (w 0x135a329c8170ca5 0x126c23785430cf6 0x854101467b8b32 0x61c0c585849057) (w 0x20be20d80f4905b 0x154a418c34509d9 0x148c2854833874e 0x20de2538496906b)) (q (w 0x20e63c582bf0ee9 0x1d8241dc26f0255 0x20e641c82d50596 0x1d3a41ec07f01e9) (w 0x20fe078807d00fe 0x1cca420c5c50d41 0x191a421c71d05aa 0x19fc31246478c92))) (q (q (w 0x163c19286b10c4b 0x211e0f082f2908b 0x17a4313c6490c4d 0x212e167812a9093) (w 0xbcc177818d03c2 0x16f62de85f2909b 0x1e4231ac6ab0c69 0x1704302484f8172)) (q (w 0x214e35285fe90a3 0x214431e48558b9a 0x213e427876290a3 0xb7231ac6350d41) (w 0xbbc1798857831a 0x216e2dc861890b3 0x163a42ec5dd05ea 0x64417846af8d5e))))) (q (q (q (q (w 0x20ea42fc2d30b12 0x103c3d9486184ea 0x16fc2f348638816 0x1e4c201878e90cb) (w 0x21a62f086a090cf 0xa1a435c40f0f1d 0x17042fb486d83d6 0x18be34b862e8bef)) (q (w 0x18ae34886ab0c55 0x163c2f3867f0d61 0x24a437c1a10bcf 0x17aa438c26500fa) (w 0x21ce0d085eb8b86 0xb4c43ac1c705e1 0x1d3c12787be90ef 0xe443ae48798ef6))) (q (q (w 0x1a8a43dc7530e9e 0x17042e9487d8d4a 0x174e0af812a8b83 0x218243fc1cd0255) (w 0x71c0954881857a 0x1d12442c7451107 0xbd2442c885039a 0x9d409548878c26)) (q (w 0x222e16982f09113 0x16e609185b90bb9 0x220a2eec5230aa1 0x6141764883839a) (w 0x174a447c2bd111b 0x22462a885530a4a 0x224e3c984010f21 0x1e4244ac3910ee5)))) (q (q (q (w 0x75417648978176 0x226e2ac85969133 0x18da44ec4190b2d 0x2286316889f8d4a) (w 0xef2451c5990e65 0xd143f948a586b2 0x11ec3db48a78f62 0x16643ec48a98f76)) (q (w 0x169c3ec48ab8b3a 0x11f423448ad8b42 0x1d4c2d1875c915f 0x4ac441888a9163) (w 0x17ce40085f29117 0x894400c1650255 0x22ce0c685510aa6 0xb4c45ac1db05e1))) (q (q (w 0xbcc1d488b2916f 0x1a2459c26505de 0x8fa068c22301a2 0x22e644181ab042e) (w 0x3c411180c900d1 0xbbc20d807d10e2 0x10443c740c984ca 0xd643e248718e3e)) (q (w 0xd643c348bb8fc2 0x62c27848bd8efa 0x1eba45fc3450396 0x136a460c7310826) (w 0xc943d046538ca6 0x112c3e948c386ee 0x231e10c8068918b 0x2326385809f0f85)))))) (q (q (q (q (q (w 0x232e3e885a30fc5 0x13ba466c15f09e5 0x141410348cf890a 0x192435945058436) (w 0x1f542d187f08d67 0x16fc33e48d1915a 0x1f6c1f087c28cfb 0x1aac33148d38e16)) (q (w 0xa2246ac6910d57 0x4a414048d7855e 0x5b425848d9824a 0x1a5c34348db89de) (w 0x12c246fc60111bb 0x198a470c4ef0316 0x198e24684d7102e 0xbc240bc4b109dd))) (q (q (w 0x126427748e3830a 0x101e203871e91cb 0x1a0a473c6a50be1 0x101c3c946839082) (w 0x210610e82dc880f 0x1a42474c6910a85 0x10143c648eb9022 0x85410e829c91db)) (q (w 0x23c643e869291df 0x5e2479c5f30345 0x16b247ac29d030e 0x42eb88f78d3a) (w 0x11b429f48f98246 0x145e28b854091f7 0x1d9438d803b0d7d 0x23fe28a873091fb)))) (q (q (q (w 0x1502480c6a50d09 0x1952481c22f0bde 0x117c482c6850d4a 0x14543cf49078a06) (w 0x23fe47f87329213 0x8f609681eb0479 0x16b62d785ad0001 0x19522d7c88f02f1)) (q (w 0x21f433c490b90a6 0x243628a85008cf3 0x17be11885ef0a85 0x178a487c18502f5) (w 0x244e2ff89118d4a 0x1bda48ac90f0361 0xbb248bc24d049e 0x246e0f0891985ba))) (q (q (w 0x181a48ec1370345 0x62c24b45c38b86 0x4dc22f460782ea 0x204640886a0923f) (w 0x13c2490c3e70ad9 0x11bc2a14923869e 0x249e28984fe924b 0x24a6289829f0b0d)) (q (w 0x67a495c24f0e39 0x93c3ce492d803a 0x1d2c498c777125f 0x23b647687929267) (w 0x244434249358662 0xf4c28985868d0b 0x19fe33f86689223 0x24de2c482250b05))))) (q (q (q (q (w 0x16242c182250a59 0x24ee0f982869273 0x17c4332c6a50cc9 0x24fe13182ec927b) (w 0x16224a0c4e9095d 0x1a5c33349438932 0x1a1e27e848b0d0e 0x67a4a2c5c30509)) (q (w 0x1264276481d903a 0x252601f8736928f 0x150a4a5c5150f61 0xb042c3494d88da) (w 0x24962c68924929f 0x15ca4a8c12d0461 0x94c3c449538936 0x255e2af83d092ab))) (q (q (w 0x195a4acc49b09b1 0x130c19546578d2e 0x13c40b284848d2f 0x17cc0ce495b89da) (w 0x239c31b495d8462 0x239e0f582448c6f 0x15342a982210a5d 0x67422a848c92bf)) (q (w 0x19dc2f1866909ae 0x180c2e285bb0b7e 0x126c14485fd0bfe 0x1a6a2ddc58d055e) (w 0xe5c2a045bf90e6 0x17f623685528b8b 0x17fe09b825312b9 0x15342a881670905)))) (q (q (q (w 0x1a6e0b285528cd3 0x123a2ffc1c30bfd 0x115426b495d8cfe 0x16ee0e185ba88ab) (w 0xcb42c880eb07a1 0x16ec3cb49618656 0x12fc3ca87370b77 0xcc43cf84c3098e)) (q (w 0x3ac1f687630e06 0xf1c04d80bb016e 0x1e641a386c307a2 0x258e1fe8961068a) (w 0x126c0e1881d09b1 0x1e7c3cb801d1292 0x16442ac85630662 0xd14361879912c6))) (q (q (w 0xff44b08333068e 0x16ec3cc49618b1a 0x130c25c84bf0f2a 0x67c43485728b77) (w 0x12ca434c58d0936 0x1e5c4b1c4970316 0xd143cc81c310d2 0x1e7c15785bb0656)) (q (w 0xff41e383d307da 0x21a6432819e8b77 0xa240e189658c06 0x1e7c1a282af0f32) (w 0x16ec2c885590656 0x1cdc36187630e06 0xec04d80bb016e 0x20bc078801d007e))))))) (q (q (q (q (q (q (w 0xcb22ddc3fd12c2 0xcc201dc3470076 0xcaa4b3c4c7007e 0x125a4b4c4b9068a) (w 0x17fc3ce496b8aca 0x1fc1d1874b0dca 0xdf43ca806b0106 0x17fe1fe84c3070a)) (q (w 0x16fe09b85bf1249 0x11ac230815f0291 0x16fc4b6c795124b 0x1d2c372879d04a6) (w 0x20c03f83870746 0x1cdc1fe838506fa 0x70c2ff8331003a 0x259c39b89690f32))) (q (q (w 0x10243c7803b0d86 0x1e3a2dfc3fd0f22 0x1e322ffc7910812 0x25be3c8840b0b7e) (w 0x25c6179821d05e1 0x25ce093812903ce 0xbd400088f70c25 0x80c10b82ee8c27)) (q (w 0x7c447c48f79056 0x194c22d41f183da 0x14c2329c46f026e 0x4aa4bac581044a) (w 0x2364110897782c2 0x25d64ba82f105de 0x25e616082bf07f1 0x1e32329c58d0ca5)))) (q (q (q (w 0xa024bdc7910816 0x25f617882ef02c2 0xa1a4bfc3a306f9 0x14540f9854111d6) (w 0x94c28582af0f36 0x1b944ba876311ee 0xe1c04d80bb0e96 0xdf41e8808300fe)) (q (w 0xe143ce87030f3e 0x16442c683ef07da 0xf1c1fe896f12fe 0x23ae2c883fd12de) (w 0x218c3d184090f41 0x1e32431c8eb0b7e 0x52c11f486b90d6 0x217642e812292df))) (q (q (w 0x25d6179818d05dd 0xff44c0c3ed078d 0x26161fe83c69307 0x218c2dd88eb10d5) (w 0x1ecc05287068b77 0x16fe4b085be90c7 0x1542475c3ed0b0d 0x14424b0c54d02ce)) (q (w 0x26262b089878402 0x15024c5c14708d5 0x1454407c58f101e 0x263e44f86ac931b) (w 0xf644c8c58f0776 0x8ba4c9c4010b3a 0xd640f983bd0c6e 0xc1418586128c6f))))) (q (q (q (q (w 0x1d441ac874e932b 0x13ba4cbc421084a 0x126c245499983c2 0x25a620c89689337) (w 0x26761ad83530c25 0x267e184809f077d 0x13cc27681910961 0x268e2b085969343)) (q (w 0x269635b80fb0db1 0xe124d3c01100b5 0xf641df49a98846 0x13f432486889357) (w 0xb8c2b949ad8c7a 0x26c60f5850a935f 0x13522fbc5f70c65 0x51445749b38672))) (q (q (w 0x26d60ef82f2915f 0xbba4dbc1590295 0x1acc31949b985aa 0x26ee1bb86b38b1e) (w 0xbba4dec6ad0b1d 0x1a9435649bf857e 0x1a962c786a38d46 0x186417a46ad8ada)) (q (w 0x1aa440684368c33 0x18ce32486328d53 0x1a8e2c786a30ae5 0x1ad2406c0771375) (w 0x163c14589bb8b86 0x17e630885f89383 0x18462c7822f0d6a 0xa1a4e1c07104a6)))) (q (q (q (w 0x91c17949c5855e 0x27261c3837c938f 0x52a4e5c33909b1 0x163a4e6c23f024e) (w 0x98c11f48199032 0x27460ad8552939f 0xbd24e9c47f08c6 0x19e42b646158c2a)) (q (w 0x202c23549d589aa 0x11b426a480b88c2 0x2766057828a93af 0xefa4edc15f0905) (w 0x2041d849dd815e 0xbd24efc37d070a 0x86c29846178c2e 0x177a4f0c5070a22))) (q (q (w 0x11e217ac2f510b6 0x216e22c845f02a6 0x18f2354c6a90b1d 0x26ec2c7463d8c92) (w 0xa7c1764649850e 0x163c4c783bc9377 0x2d415f829c931f 0x279623684ee93c7)) (q (w 0x5d24f3c2f90641 0x13b24f4c28d030e 0x12f424b49eb88f6 0x27be133855093db) (w 0x1a5a4abc41d12ad 0x109c4b346978846 0x201e2d0880692cf 0x23aa01dc4190075)))))) (q (q (q (q (q (w 0x10044d548eb8ab2 0x20a62d088288803 0x22fa3ffc5a10ffd 0x106419548bf8972) (w 0x16d62da80009357 0x22dbc5b70001 0x16cc00045b18b62 0x16ce2eb81228003)) (q (w 0x48a2ebc5d90245 0x1ad42c741238bb6 0x163e358858e8bb3 0x171a2edc69d0c99) (w 0x1a7c2d845c78d3a 0x634780008b63 0x175a30ac68f0c29 0x190430e45d78cea))) (q (q (w 0x18a632086288c3b 0x185a2dac6410b69 0x182c2e546178c82 0x177e30585de8b97) (w 0x22e22dbc60b0b6d 0x105c1c2460b85d2 0x1936208880c8c83 0xc9a31bc4090c6d)) (q (w 0x18941e0837901ce 0x1abc2c7889f0c5e 0xc244f34675937a 0x49424284f28d1f) (w 0x1a764ad84b10322 0x201a34fc0a51389 0x2fc14e46b191e2 0x1ad6404860c817f)))) (q (q (q (w 0xdd2406c81909b1 0x165a315c5410c56 0x19fc2c748b9896e 0x271605a829c91e3) (w 0xbc2159c2b30b71 0x14c428549e785a2 0x1a8e24d86a293e3 0x20324ddc2471375)) (q (w 0x2041c0480d8936 0x27ce0ac823e8703 0x6cc4fac29f05e1 0x27e643e857093ef) (w 0x188e27e88dd0c45 0x27ee01282fd0649 0x18aa4fec6a10ae1 0x91c177462b80e2))) (q (q (w 0x280631e865a93ff 0xc2417c84590776 0x271e0d989c69407 0x15c434f84f90779) (w 0x281624c84968d3f 0x18aa503c07106e9 0xbdc4ca462b84a6 0x185c32f4a0985f6)) (q (w 0x16de2db86609417 0x112c40388d51335 0xccc22246618a2a 0x266e03580f491ab) (w 0x283625184a110b9 0x14dc17981b309b5 0x6340f34a0f848e 0x150a508c2f305de))))) (q (q (q (q (w 0x14f433b8691141e 0xaf41784a0f8d22 0x13ac1794a1383b6 0x211617c8844942b) (w 0x135250bc81909a9 0x12fc2cb4a198936 0x12a42774a1b8832 0xf84052869e943b)) (q (w 0x27c1f083bc8d3f 0x288646e8638943f 0xbba4d6c9ad0775 0x19c06e4a2384ca) (w 0x6340b181e6944b 0x32413282ef05e6 0x26461848990944f 0x19ca514c3390d51))) (q (q (w 0x126c2b646738b72 0x28b610d829c9457 0xd7a517c1e505e1 0xd7e4c9840100c6) (w 0xc9a518c4bd08c1 0xe17d83770006 0x14f42a182130a3d 0x147e33b89d68427)) (q (w 0xd824ebc5270a11 0x17e1b9837700be 0xc9419080150621 0xd8628a8a2a8623) (w 0x1422519c5130a11 0x11b42304a3583fe 0x142c04d886c946f 0xdca1e5c55f0796)))) (q (q (q (w 0x6140bc4a3985f2 0x25ac0b884b29477 0xbbc0688098947b 0x28fe289880e81a3) (w 0x262520c201047d 0x6cc472406980d2 0x290e0f282f291cb 0xbb223bca0b08ed)) (q (w 0x740794a4584ce 0x90c10a8206948f 0xe1c2a84a49848a 0x165a526c2471497) (w 0x1cc1bc4a4f897a 0xe2421b407386ba 0x12d42cb435d87c6 0x294e13c82f294a3))) (q (q (w 0x154a52ac1870b11 0x9842a74a5784f2 0xb142c34a598a52 0x237427e4a5b8a52) (w 0x7ec14e4a5d8d5e 0x8942974a5f8586 0x298e135855294c3 0x14ba532c1610aa5)) (q (w 0x165a533c483024e 0xccc2794a698aca 0x29b603a899494d7 0x1acc51cc3591471) (w 0x29be19984f08d67 0x28d250cc3391431 0x12b42c24a358a4a 0x29ce15e82ec94e3)))))))) (q (q (q (q (q (q (q (w 0x1a7a53ac20112dd 0x594241469f855e 0x120423d814a94ef 0x140c107852094f3) (w 0x12ac2c2452189fa 0x281e1c98a0694f7 0xbba53ec5150ae1 0x11b42344a7f84ce)) (q (w 0x208431e83be9503 0x2a1603085ac9507 0x1182543c2170405 0x4c5424a8988f6) (w 0x2a2e3198688950b 0x2a3623f827b0aa5 0xdca547c35906e9 0x21441444a9186b2))) (q (q (w 0x2a562b189629527 0x18da54bc1eb047d 0xa2254cc071014a 0x1c431b4a9b8b86) (w 0x2a7613b85528c6f 0x79a54fc2210b09 0x14bc2a74aa1830a 0x2a962ae85969547)) (q (w 0x81c11f4aa7897e 0x2aae03e80f49553 0x2ab610b82250a11 0x2832557c55d149d) (w 0x2842558c51d0a36 0x25c07a8163009a 0x2ad605283bc9567 0x136a55bc42306f9)))) (q (q (q (w 0xb2c37e4ab988da 0x2aee1ec83db0ebe 0x6c255ec2570eb9 0xabc2b94abf83a6) (w 0x11cc23a8a0c9583 0x2b1603081f89587 0x2b1e0da81b90b65 0x6d60da81b90245)) (q (w 0x14f2564c0bb07a1 0x85c2c34acb8a2a 0x106c05a80f2959b 0x2b461a38444959f) (w 0x77c569c27505e5 0x2b5e13782ee95ab 0x7644f34ad9859a 0x2b6e16682ee93cf))) (q (q (w 0x2b7602d8169134d 0x6256fc18d09e1 0x35606a80d70326 0x1bea570c0a511ad) (w 0x20444a94ae3822a 0x11aa408c2af11ae 0x4b40d04ae5825a 0x257c533866895cf)) (q (w 0x13f648284fc94cf 0x11ac236812d0bdd 0x72c46745ef88c2 0x19fc2464905824a) (w 0x2bae2f5819e95d3 0x5ea40ec81d12b1 0x24540a68aed824a 0x2bc62b1859695df))))) (q (q (q (q (w 0x1444283821b0405 0x2bd610d851095e7 0x23b257bc1470485 0x1baa57cc40712ce) (w 0x244c1424afb823a 0x24742f982329227 0x2bcc3cd4afd826e 0x101c041886695ff)) (q (w 0xff41c288669603 0x2c16241854e9607 0x2dc583c1110e05 0x1fc1fe86e507a2) (w 0x224c2038b0310ce 0x2bf44b64b038f26 0x1ac580874b03e6 0x1e6c00e859115f2))) (q (q (w 0x159c3b189490abe 0xe1420388931606 0x24d447683fd10ce 0x101e1fe8b030b22) (w 0x902433c55f15e5 0x52c093815b040e 0x15542cb48939492 0x24d62ab859691db)) (q (w 0x4c609c813111f1 0x14024a4c3f70b0d 0x12fc534496d83e6 0x2be62f5819c9493) (w 0x1402578c4bf15e1 0x70c3294afd9202 0x2c0625f89348ca7 0x181a581c1f30459)))) (q (q (q (w 0x16045304b09896a 0x244e48981a294c3 0x201a585c5230a0d 0x6442574b0d872e) (w 0x4b454b4b0f8b0a 0x17ac2e1819d050a 0x2c4625c8596952f 0xa12589c12d0339)) (q (w 0x12320f6c1ed0552 0x126c2b74b158896 0x2c662048790962f 0x13fa58dc5571435) (w 0x11ac2414b1d8896 0xac01b86ba963f 0x1c8401386c49643 0xcf426d4b219642))) (q (q (w 0x2c9603b83749647 0x1dfc38e81090d81 0x1c8404e8704964f 0x2743884b298eca) (w 0x153a595c7710e5a 0xce41914b2d82c2 0x1f7c17c8326965f 0x169c4d94b318f56)) (q (w 0x25164a285d89367 0xdc38e4b33854a 0x61c0bd4b358ef2 0x2ce60c382f0966f) (w 0x1d2a59dc16d0255 0x14b42c24b3d84ca 0x2d064128508967f 0xb242558557167d)))))) (q (q (q (q (q (w 0x5e425d84ae967f 0x2d0e2c8882d0b0a 0x12b4482c4bb1209 0xf362b383cc968b) (w 0x1eaa5a3c07d0e95 0x1c5a5a4c33b0686 0xe125a5c3d907b6 0x20c1c24b4d884a)) (q (w 0x1bf25a8c425169f 0x2d443a54b5387b6 0x2d5e25384ee96ab 0x113a5acc15b0299) (w 0xc825adc5b90ca2 0xe43614b5d8612 0x2d862b383d096bf 0x81414e4b638176))) (q (q (w 0x2d843c84b6591de 0x1f3a5b0c425112e 0x2d9e5a5870907ce 0x1fa24a5c94b0f59) (w 0x14543694b698a2a 0xfe42214b6b8dae 0x2dbe291858496db 0x5845b8c1850255)) (q (w 0x2dd617888ef16e7 0x26725bbc2bb05dd 0x12ba5bcc30b060a 0x2dee110858502e6) (w 0x1e5a5bec2bb0255 0x69c1784b7f947a 0x2e0e0b987969703 0x234a5c2c387088d)))) (q (q (q (w 0x9dc17948d396ce 0x2e2624d872a970f 0x110a5c5c4af0b09 0xbc25c6c3d3070e) (w 0x2dec1774b8f8582 0x153a5bdc2bb0ab6 0x2e4e2978b9193b6 0x7045cac46f09ad)) (q (w 0x2e6616082ec972f 0x11ec5cdc4b709dd 0x20843138322973b 0x12125cfc40b0612) (w 0x2e8627884f5096e 0x156c29482c50b09 0x2e9613b8b989747 0xf325d3c309077d))) (q (q (w 0x13f422c43cd8172 0x166c24d8a1689fb 0x152c0b38486942f 0x2eae1ec87249753) (w 0x18aa5d6c8490341 0xf4c2c4462b872e 0x2ec62618596975f 0xcb61968595065d)) (q (w 0x29ca197c4b909e5 0x168c3fc4bb384ce 0x20d2455c8ab0fb6 0x204c2c748358aaa) (w 0x29454148138896 0x1dcc1cb86e09507 0x1b941cb879c976b 0xfc01c8350976f))))) (q (q (q (q (w 0x2eee20d871e9773 0x1bb25dec18d0255 0x1f625dfc391072e 0x2f065df86f70726) (w 0x2f0e3da839f0dd1 0x7345e2c26305e5 0x2f045e187be978f 0x2f2e18487ec9793)) (q (w 0x2f3637383930f41 0x1bc25e7c3850f1d 0x4aa5e8c7d30726 0xb4c1764bd3830e) (w 0x6540954bd5838e 0xccc2204bd789e2 0x2f6e007809897b3 0x2c8206ec01901b9))) (q (q (w 0x141a5eec3450696 0xa4411f4bdf8aba 0x2a2c28142919552 0x6c25f0c359151e) (w 0x2f3a5f1c16502be 0x120440b4be58106 0x2fa613c82ee97cf 0xbb25b7c55516dd)) (q (w 0x154c5e44beb834a 0x7ec0954bed870e 0x2fc64b3878c97df 0x169c434c8690b1d) (w 0xbdc23b4bf3880a 0x2fd613c89be88ef 0x208c35d811f0e4d 0x203c17089f89047)))) (q (q (q (w 0x201a4fcc3d9137a 0xf6c1df4815902a 0x2fe6032809897ef 0x101a4a0c1911281) (w 0x16fc20345bb8b76 0x27b62ae89ec8b7f 0x27aa52dc55b14b5 0x20c3c749eb896e)) (q (w 0x208e4118b2697f7 0x1442593cbbf1785 0x156c2cb4bbf8abe 0x20f6212883c9787) (w 0x25624eec40d13b9 0x12d449a49598b36 0x28d62b08a34926b 0x2bc25fec5551615))) (q (q (w 0x166453e4af1883e 0x254e2cd895294fb 0x2a3a592c4111649 0x12d45ab4a8f8812) (w 0x267e205899e96af 0x287a347c40b0d1d 0x100c1ae4a1f881a 0x28e62058a3886bb)) (q (w 0x2cfa039c41100e5 0x16845cb44118252 0x28662d38a18967f 0x1cda359c40b0d65) (w 0x12dc5444b978976 0x20462cd881097ff 0x2f9a5bdc12916f5 0xbe423b4be7824a))))))) (q (q (q (q (q (q (w 0x20562d0881488ef 0x27524c6c5991319 0x103c00149d58b36 0x28a62d38a288007) (w 0x280a54ac4bf1529 0x104c33a4a03881e 0x283e2d08a0e8ceb 0x281a1aec59d06b9)) (q (w 0x102454844038806 0x2a462028b2e940f 0x2f921b0c5a106c1 0x10145144b2f884a) (w 0x26462058990880b 0x2072514c59f1665 0x62c257481d8b36 0xb0415d85309667))) (q (q (w 0x1f6c07f871697cb 0x2a7e54f82ee9803 0x4aa601c3531329 0x112c22d4c05844a) (w 0x97416782ec980f 0x12b4253817a9813 0x30360c5817a9817 0x4ac607c25d05d9)) (q (w 0x304e12e812a9823 0x5040954c1584c6 0x3066256817a982f 0x81a60dc2f908b9) (w 0xbe43f24c1d842e 0x85c1204c1f8f62 0x308e60688ce9843 0x10da612c2170a19)))) (q (q (q (w 0x2e42613c373076a 0xb4c0954c29828e 0x30b61fd83c69857 0x1c02617cb371489) (w 0x121c2314c318222 0x30d6262846a9867 0x305261bc2f90f19 0x141a61cc2f1030e)) (q (w 0xf4c46a4825904a 0x1f9423787f891ab 0x30f6168812a9877 0x2f4c1784c3f859a) (w 0x310e1d784469883 0x157c2cb4c4586a2 0x3c2624c421188f 0x7f42864c4b80fa))) (q (q (w 0x313e4db8aa8989b 0x1e92628c2250a9d 0x262a629c6cb067a 0xabc53e4c55898a) (w 0x31660d2823e98af 0x316e3f0846f0fe9 0x31763ee846f0fd5 0x1ed262fcb2f0f1d)) (q (w 0x31863eb87c3151e 0x1f02631c3090781 0x1e6a632c7bd0a2a 0x11bc3ca49099212) (w 0x31a6184849098cf 0x3052635c55513ad 0x10c0d84c6d82da 0x287c31a85708087))))) (q (q (q (q (w 0x31be15e8b7c8c6b 0xeb25d9c1db1765 0x4a40bc4c7186f6 0x24fe0f0893e98e7) (w 0x125a63ac0810481 0x8045a04c77896a 0x31ee256858898f3 0x29c263ec415078d)) (q (w 0x11bc5914c7f8a5a 0x320e63989f09903 0x5640b28a411545 0xd045064c85824e) (w 0x29d40ac8a408683 0x321e2b08c78941b 0x24243ce4c8984ce 0x29ce0e38a729213))) (q (q (w 0x322e3f985150fdd 0x323638a83e10f99 0x18225f5c2bb17d5 0x7341764c8f8bae) (w 0x14fa649c2771923 0x131c44e4c9588de 0x32662628596992f 0x256264dc67d09b5)) (q (w 0x32764a986798cf2 0x327e0ec81df17dd 0x14b4650c55b0b09 0x32961cb8a8e9947) (w 0x1402653c4af1941 0xea40434ca99516 0x8040fd852e9957 0x32be1ac8a02995b)))) (q (q (q (w 0x2fba658c4150e49 0x32ce1208243028a 0x29f265ac14508d5 0x32c439346838d06) (w 0x29f2658c3e707c2 0x15c265bc5990d4a 0x20243508a339466 0x32ee2408aa29973)) (q (w 0x165a65ec2f90e41 0x20244fe4cbf883a 0x3306211859693fb 0x330e13b847f1545) (w 0xbcc221816301a1 0x58e261889c81a3 0x90a44ec1f3045d 0x27c2662c2690282))) (q (q (w 0x108c3d14cc784ce 0x12b40954cc9883a 0x3336303817c9997 0x1c22667c8030341) (w 0x112c6574cd1813a 0x13fc342819c99a7 0x3356294812a8d0b 0xbbc66bc2cf1855)) (q (w 0x336e291854e99b3 0x33763d283090f85 0x15fc4cc84bb02ed 0x2d5c16982c10a9e) (w 0x336424081e105de 0x33460578cd082ef 0x5dc13b82711995 0x9dc1388c2a99bf)))))) (q (q (q (q (q (w 0x32bc3c64ce182ee 0x1e543c8844b0f1e 0x1e5c3cd837d12d2 0x162c2c9855707a6) (w 0x11ec2a5858511d6 0x23ae5b7846d0a8e 0x162c2c8843f09d9 0x110a657c54d0b0a)) (q (w 0x165a671c5930aea 0x111a672c4ed0876 0x3394178859509c6 0x32bc2a48ce30b12) (w 0x332c0bb8ce111d6 0x23ae0bb827704e2 0x4dc246893d0459 0x118249ec1f30896))) (q (q (w 0xd8c5054caf896e 0xc0c0aa8479062a 0x117c248850309fe 0x112c49e819d08b6) (w 0x17d433f865910ca 0x7cc11685f11202 0x9dc0954363826e 0x5dc505c2710beb)) (q (w 0x33861608ca09997 0x2f82671c2710255 0x112c3c7839300e2 0x1e4c3a5837d03e6) (w 0x1e5c37287910f36 0x15643b18795080e 0x29c467085930aae 0x13bc2a3847b0a96)))) (q (q (q (w 0x23ac0bb827904ce 0x332c1698b6f03b6 0x332a475cb9719be 0x4143c94a719426) (w 0x1c7c5cbc6e516df 0x1dc03686e899c3 0x151c5ab817c99cb 0xb4c0ed81770b0a)) (q (w 0x23ac0cc8cdf1996 0x155c0be417794e2 0x23ac0cc8a7102ee 0x162c110852c82ef) (w 0x23c2475c55502ee 0x101c49e848d1162 0xf6c3c848f18896 0x1b0a49ec7030f26))) (q (q (w 0x1ada538c703022a 0x1f425abc1150222 0x1dac3e987d711e2 0x29405786fa91e3) (w 0x1b7c037874e9997 0x30344754cdf99ca 0x13ba475c55b0aae 0x16441748ce58af6)) (q (w 0x40408286ca99cf 0xe7c2d1843699d3 0x76c4cc8c12873f 0x339c475857909de) (w 0x4dc5814ceb8b22 0x1bd436f86ef19db 0x17e4323839f0dc2 0x1e742d185d91042))))) (q (q (q (q (w 0x91c21584070e6e 0x6742f98b02873f 0x1d4c3b587d1026e 0x2a643b145f38fae) (w 0xdf43c8879b0f1e 0xfcc3a586e50e06 0x15642ad8593087e 0x1ce254cc3d30aaa)) (q (w 0x9bc1cf8a990be6 0xccc67584610256 0x13b40d981d503b6 0xf4c2bc899909de) (w 0x5dc1238ce711d6 0xe7e2aa855b0b22 0x15e647888e50be5 0xe7c2c88ce505d9))) (q (q (w 0x163c29d845a8be7 0x6742f288650cae 0x1f4422581370af2 0x1f643eb8753080e) (w 0x14ee39b84610fa6 0xbbc2bd88310f19 0x15e61cf85910816 0x13fc581853708b5)) (q (w 0x179448085bd0cae 0x112c09b819d0bc6 0x1d443e687c503e6 0x20c63e387cb0ed2) (w 0xa22475c2cf05dd 0x332c5ee88f192ca 0x67c424832292cb 0x7406080f29093)))) (q (q (q (w 0x1e3418489651092 0x1d8c2768333068a 0xbbc14f82d50af6 0x156439b85910b26) (w 0xe7c2f981b303aa 0x20c42bc87970ab6 0x5dc657853b0e6e 0x155c2ac855b0b22)) (q (w 0x17cc0ea81b30aaa 0x25bc60e82ee8a77 0x17cc0f081d50aaa 0x1644230855b073e) (w 0x2a3c3d0453b8a76 0x20c1988bed0f5a 0xc24121806b00fa 0x6741df801d025a))) (q (q (w 0x2194319863d033e 0x15e620386030c0a 0xa2c0f5846112dd 0x8fa2bcc42b0af2) (w 0x17640f585eb1626 0xf6c38a85a31382 0x15e621584070af2 0x2a5c2bdc29f05dd)) (q (w 0x1c542d185d90c0b 0x10ac2038579014a 0x212657c85d88af3 0x1c342d18965826e) (w 0x10ac20387150dfa 0x168c0f987f49333 0x214c2c7828b1162 0x10ac20385e310ca))))))))) (q (q (q (q (q (q (q (q (w 0x1d7409b87e29533 0x214c2bd828895f3 0x67457c85a3137a 0x32bc4cc80a51532) (w 0x1e5c21584070af2 0x155c2c8859302ee 0x1cdc0f081b30aaa 0x26e42f981d50a76)) (q (w 0x20c4494579873e 0x156c2bc87629333 0x270405081308af3 0x2a5c0f582ab054e) (w 0x118c418896f0f8a 0x67c0ce801f025a 0x1c242d185d90bd6 0x15e43b486c90f9a))) (q (q (w 0x15642c881771372 0x6cc1cf85550aae 0x101c39b81e503c2 0x7542ad853b0856) (w 0x9c434401f8be6 0x1b243e687250b46 0x1c7a153c42b080e 0x17ac0d9819f004e)) (q (w 0xaae21584070bb2 0x7ac0f9823f0d79 0x2bc0ce828b025a 0x214c2f582ab0d76) (w 0x7940d989bd0bb2 0xaae2d1842b080e 0x15e636981090e5d 0xaac36a81090e61)))) (q (q (q (w 0xa9c3b181e50af2 0x75429d8737003e 0xe7c2f981b303ca 0x5dc2ad85590aaa) (w 0xa9e1a4832e803f 0xc9a155c59b0b1d 0x8c2197c2f9006e 0x7fc635439f80ee)) (q (w 0x15e612e8cc68a77 0x8fa2f9c06b0709 0xac434483184ce 0x2c4e23187d09533) (w 0x25b260ec63318c1 0x144c525496d86b2 0xbe418487dc98c3 0x1232663c3250646))) (q (q (w 0x74c1784ce58936 0xf842cf863499cf 0x16ec2cb4635856a 0x33be0ec82f099d7) (w 0x2032678c2f90649 0xefa679c59b067a 0xf4c06c4a939526 0x33de20d80f299eb)) (q (w 0x185a4e6c9cd13e1 0xac415943e387c6 0xace21889528563 0x4aa1f1c3e507c5) (w 0x1409f43e582de 0x135a002c19d033e 0x3ca09fc53f0ad6 0x2ac2d6456b8072))))) (q (q (q (q (w 0x33e623d854e8157 0xaaa67dc3a90aa1 0x13c267ec49b15d2 0x2a6c2ec4cff8696) (w 0x28ce43e8a329537 0x210206ec21f01b9 0x3406179821f830e 0x21540744d0385e2)) (q (w 0x30467b48558512 0x341e33e82aa9a0b 0x342629282710aa1 0x4aa685c089105d) (w 0x50c2354d0d842a 0x2ebe24c8bae9a1f 0x874111800f0125 0x344e0c585889a23))) (q (q (w 0x4aa68ac06b01dd 0x155c4a04d1784f6 0x346622285870b16 0x13d268dc5931a25) (w 0x139c6574add95ba 0x4bc11644e793da 0x39c119425184a2 0x29c0554d1d8346)) (q (w 0x4d409785b3014f 0xa140f68d1d055a 0x170c2fc85eb1382 0xe7421b40ab8bb2) (w 0x4ac13882ee825f 0x9c413b8b7083db 0x2e72156c2f105de 0x6cc0d045b38932)))) (q (q (q (w 0xc401685b49a3b 0x28c05085b49a3f 0x48c2eb86090572 0x129c25a84f08143) (w 0xd2c22240a38696 0x16d666f87228573 0x13ca2ebc03710a9 0x9e467d4609868a)) (q (w 0x348e2ac83c69a43 0x902692c3d91465 0x10843d94d279682 0x1c1c05b883e9a53) (w 0x34a41ec83e70f66 0x21b4692483f87b2 0x7f44b7486d815e 0x33f62258cfc9a4b))) (q (q (w 0x34a65c8821b1725 0x34ae110821d0b09 0x336a696c44b0a05 0x120c52c4a7794ee) (w 0x19ce33984a49a5f 0x3bc04d88e70515 0x67c0ce801d025a 0x136a473c5eb0b86)) (q (w 0x19dc1c38d318bfa 0x85c10e823e9a67 0x32dc5c688149a6b 0x34e603e882e9a6f) (w 0x2aa269dc309091d 0x1aac6724d3d8282 0x34460938d109a7f 0x99c23d81d512dd)))))) (q (q (q (q (q (w 0x1c4c28a87169a83 0x6fc015819e9a87 0x351e1c8879c9a8b 0x9026a4cbef18b1) (w 0x164c4f04d4b8532 0xbe440987ea9a9b 0x35460d887369a9f 0x6cc00e812d0336)) (q (w 0x354e0b98be68337 0x1e6a6aac5930a21 0x323c15b4d578a22 0x247e17c891e856f) (w 0x323e37d84210e11 0x2e725a5cb4b07ce 0x14026acc195031a 0xe4436a4d5b98c2))) (q (q (w 0x1d5423d87589abb 0x1b1419c86d09abf 0x11fc0954b499692 0x358e240812a9ac3) (w 0x287a6b2c88f17dd 0x2fac0954d6786b2 0x1f526b4c23f0282 0xf644fe4d6b8b36)) (q (w 0x35b60a4846a93fb 0x2af648b8abd0dbd 0x245e48b89550dc5 0xd9c66f80710db5) (w 0x35be6568cf892ab 0x35c60e781410361 0x1c7a6b9c0770e95 0x164c05f4d75884e)))) (q (q (q (w 0x206640c84da817f 0x1dda6bbc1710255 0x21ba6bcc7930b56 0x97c095486f826e) (w 0x204a6bdc24104d2 0x35fe09b8d7d85f2 0x24943cd874b0f2a 0x164c5854d818f2e)) (q (w 0x360e0c581789617 0x164c2c483c30539 0x12040f184ee9b0b 0xd644c84d878b2a) (w 0x164c1648c7a9b13 0x29ae2368a6a98f7 0x5e26c5c5930a0d 0x7044e54d8d894e))) (q (q (w 0x1e546be87969397 0x353c3f14d7d8f36 0x70459a4d4f8fea 0x1b5c1ec86c89b1f) (w 0x364e20e878e9b23 0x28b25d5cbab0e65 0x345a516c5930586 0x185c0da4d1784e6)) (q (w 0xe0a6cbc3351b2b 0x349a6ccc06b070e 0x35ea693c5930402 0x23341214d9b8316) (w 0x23362ca826903c6 0x11726cecbef1af5 0x1f4417c8137199e 0x2eb46784ccf88da))))) (q (q (q (q (w 0x4b44244bad826e 0x36860f586489b3f 0x1c126d1cd250255 0x125a6d2c7a3014a) (w 0x2aa26d3c5950b26 0xa9454d4da9828a 0x109438f4dab815e 0x36be01386c29b5b)) (q (w 0x261a6d8c0770f1d 0x2a430949878b26 0x36d60b88d7a9b67 0x1f926dbc18b0255) (w 0x165451e4db99512 0xe1c2168d309b77 0x36f66db85889a63 0x4aa6dfc15908d5))) (q (q (w 0x14940954dc18586 0x37165f7896e9b87 0x328a52fc59314bd 0x231c0494dc79b6e) (w 0x11fc24087de918f 0x5ae096813702d6 0x67a6e4c3911319 0x164c6de4dcb806e)) (q (w 0x373e10d812a9b9b 0x1e526e8c12502f1 0x1e526e9c5951512 0x77450e4dd588d6) (w 0x12042a94dd78b2a 0x181c5798d809bb3 0x360639b85950b26 0x154c2ee815f1551)))) (q (q (q (w 0x19416b80d68bbb 0x37760ae82429bb7 0x329a6efc3ab0129 0x4dc6e94ca78316) (w 0x36d61008db49bc3 0xe0a6f1c5e70345 0x7f463a4de5874e 0xe1c5474de784be)) (q (w 0x37ae56184da9bd3 0x36aa6f6c8f30465 0x24441de4dab8b3e 0x24462c983590a02) (w 0x31d26f7c5951969 0xe9c1368551195a 0x37ce1638d7a9be3 0x16540b3815b08c5))) (q (q (w 0x37de0f986489beb 0x1c926fcc10b0f25 0x1e8a6fdc41f084e 0x37f66fd87210842) (w 0x1e326ffcdf90e3d 0x17240594e01884e 0xe3c21b40018002 0x10041ad83191806)) (q (w 0x11aa2e4c3d9077a 0x10843c84c038b2a 0x1c6421087509c07 0xf4c6c185889c0b) (w 0x164c3ee88bb1322 0x4b46ea4d838766 0x16ac2ca884912ca 0x86c6504dd58e6e))))))) (q (q (q (q (q (q (w 0x37543a54e079946 0x2d45a983be9bab 0x367c1214b538136 0x16ac136871f00fa) (w 0x24b649680ee9c13 0x1c4a705c1170e0d 0x18f408b8c8f114a 0x26c05a8b671042)) (q (w 0x24b2452c4210b56 0x1f4706c5d90bd6 0x2d44528e0a9c1f 0x1f469385ab1c1e) (w 0x1622452ce090e3e 0xef40f583d31b36 0x24461ac85931222 0x1c4c5fbc30917ed))) (q (q (w 0x1e4448887ad0fd2 0x1abc46e88210c7a 0x2fdc3834d278b56 0x349c3d987a10f72) (w 0x17ac496809b016a 0x16ac41085d90c7a 0x108403e8987084e 0x37e439b871f114a)) (q (w 0x2fde03e8d4a925b 0x1c7c2d5826d1c1e 0x3832693cdf90e6e 0x10446ce826917ee) (w 0x1f44968d271b6a 0x1cdc2d588a50e3e 0x10466ea87631bf2 0xf4c2178a3f0b0d)))) (q (q (q (w 0xcdc09748a58b26 0x37e46d68410825f 0x150c53584368823 0x20243238691114a) (w 0x3762452c5951042 0xb8c4fe492d84f6 0xd643f785070a26 0x1eac3e483d91322)) (q (w 0x164c3f987e70f76 0x117251fc1c10b56 0xbe4095818b13ca 0x165421087c5026e) (w 0x27962d5858f0cb2 0x16542778499135d 0x16ac40486a10366 0x306e09b8c1a935f))) (q (q (w 0x26bc2368d279ba6 0x2f9c51a89e507b2 0x6cc2c786590b2a 0x1e342ca8a890b56) (w 0x29ac34749e5884e 0x36e451ac5951836 0x16544f287cf0fda 0x1e342c786590c4e)) (q (w 0x109c21085ab1042 0x165447049e58366 0x26441ec87e491c3 0x306c3ee87c51176) (w 0x279454488e108da 0x1e342c786590b2a 0x6cc21384210b56 0x4ac0c58a6e93cb))))) (q (q (q (q (w 0xa74347875b03fe 0x26445a98d5f132e 0x1d7c1ec8309135e 0x1e344f28e050eae) (w 0x6cc5f381c10b26 0x208431e86270b2a 0x8b24f2c5ab084e 0x4dc14e81eb05ca)) (q (w 0x26bc1df88a90136 0x1ee43e083d90612 0x27943d987a10e9e 0x20842ec863d0bf2) (w 0x28fc0e085ab0b26 0x123a3a7c4270842 0x264433f83d31286 0x1fbc18483590b1e))) (q (q (w 0x1f9c3dd87ab0f92 0x16cc6c148a98b26 0x1e441848a35091e 0x19fc32c88210c4e) (w 0x2ebc4c845b38b1e 0x1d6c1848997091e 0x163c33f85b31c0a 0x1e5c3c784210b26)) (q (w 0x1d3c58588a90f1a 0x10840e081b30b56 0x16ce6fc8737084e 0x1d8a3a7c47b0ed9) (w 0x16ce6ff84110b66 0x93c1c8894d135d 0x1ec43d788a987b2 0x1a443d087a30e9a)))) (q (q (q (w 0x1faa4a1c5ab1012 0x1a443e387ed1152 0x17a454c5ab1012 0x26bc31483e305ee) (w 0x147428d846d036a 0x93c1c8880f0a86 0x208431987cf0f9a 0x17e2d588090d22)) (q (w 0x194428982b113f9 0x164c248844f0a0e 0x13dc2d5858f0cfe 0x93c1c8854287c7) (w 0xd644c9444f8b56 0x1f343fc87f50612 0x3534470846d089e 0x202434881b31152))) (q (q (w 0x108451f89430b56 0xb944a64651884e 0x21ec3ae83d9135e 0x20243488e050ebe) (w 0x4dc1f148a98b56 0x14fc0f58c650bda 0x26bc04d846d053a 0x21e418483d90802)) (q (w 0x1ecc3dc87c10f7e 0x1a444a188a90ca2 0x1764404863d0bf2 0x6e42d585931042) (w 0xf8e2138421147e 0x15042898ca71941 0x1fc43dd824f0722 0x16ac40486910eb2)))))) (q (q (q (q (q (w 0x93c1c888a48bdb 0x23863ce86518b56 0x1d74452c2e51149 0x21ee2d581b310f6) (w 0x17b443d88e10f1d 0x1cdc1f181c10366 0x11b44d743e39bf2 0x1a443ba844f07b2)) (q (w 0x1da43b988090ca2 0xf8c3c787470ee2 0x7040d985ab0b66 0x37fc21087370822) (w 0x16ce17c845e87c7 0x1e7c2f6c3d9135d 0x163c32c8c1b08da 0x374c213878d0b56))) (q (q (w 0x1e3c3a58dbb1c06 0x4bc6cb84368ca3 0x203c323851d0a36 0xf6412783911042) (w 0x1fc43dd87ab0f92 0x7042d587590fe6 0xe444c6805e90f7 0x38143d987cd049e)) (q (w 0x1f8a02fcdfd0f9e 0x309a470cc1b089e 0x1fe460f83210722 0x11b427985ed0666) (w 0x189c0d9859511c2 0x1a4441086470c66 0x16ac2c786591012 0x11342ed8ac691c3)))) (q (q (q (w 0x5c409585030412 0xef404d829d03d6 0x1fe43fa83d906b2 0x164c236847d089e) (w 0x36524a6c4530912 0x281c28c83d705ee 0xe4428b880f086e 0xccc3fc87f7049e)) (q (w 0x35344a684f30bda 0x18cc0d9859511c2 0x1a4441086470c7a 0x16ac35788dd1012) (w 0x185c182835e8a2f 0x145428d81b50c52 0x4bc236853f0a3a 0x1efc43c83d90bda))) (q (q (w 0x191c34885170f82 0x22a441088090c7a 0x21ec2d5805f1286 0x37e439b84110ca2) (w 0xf8c6ff8421084e 0x6d62ca8924825f 0x1e621afcba30255 0x4bc41b85178382)) (q (w 0x104439b85950b26 0x1d3c3b9412f87c6 0x1a4432c844f1836 0x17b4404858f08da) (w 0xf8e0e087710b56 0x1fba097c12f0ec5 0x1eec3f389871b12 0x10843e484270f56))))) (q (q (q (q (w 0x1fcc3e483d9147a 0x7042d585950ee2 0x35bc0a546298842 0x9b45f382410486) (w 0x2632328c07d0b2a 0x1f2c3e6839105ca 0xe44565474f8f9e 0x150a43cc7ad0f5e)) (q (w 0x1fd4470c39105ca 0x250e2d588090d22 0xd644c888e10fd5 0xf6423688791286) (w 0x16ac40486910bda 0x22bc00b812a90f3 0x26c3f280d914be 0xf0435983d311a6))) (q (q (w 0xc241ac83911322 0x1ec43f687f70ff2 0x18f43a788790dae 0x21e62ca85ab1042) (w 0xe741cc849d0c31 0x32dc4fc86ad0562 0x1efc3de8c65107e 0x21e43d987b90f82)) (q (w 0x6cc2d589870ca2 0x1d8c21084270452 0x1c7c31481b9037e 0x37e439b8411025e) (w 0xac600e81a28373 0x1764077812d0bd6 0x16ac1368bf70486 0x23843ce439980fa)))) (q (q (q (w 0x202434885ed08da 0x5c46ce439d8b56 0x367224ec07d08fa 0x12746eb8469028a) (w 0xd641c88373183e 0xe7436b87f70ff2 0x208431984270e9e 0x10842ca807d1b6a)) (q (w 0x23ec2f6439d8b56 0x1f043df8c6505ca 0x2024348839d0f66 0x1f46da81bf0b56) (w 0x6e43b183990842 0x1cdc208871f0c52 0x35f20dcc12f1bf2 0x4b43c68a7908c2))) (q (q (w 0xe662ca826d0486 0x6cc3fa83911149 0x31fc0bc439d8b56 0x244404d829d03f6) (w 0x164c1cc8791073a 0x2374410863d00fa 0x109c2d584210d5e 0x145c3b189870f1e)) (q (w 0x104409781b90e3e 0x145c41b8df90e6e 0x1cdc2ca85930372 0x4be6fc8dad0822) (w 0x203440486a10565 0x187c18841b98b56 0x128c25084770b72 0x272c26d824b0492)))))))) (q (q (q (q (q (q (q (w 0x183c33b835d05ce 0x176440486270c8e 0xce40dc85ab1042 0x35820dccdfd0f92) (w 0x1e9c124c2c70586 0x9243ef42b38e0a 0x259415984050e22 0x144c2a78551070e)) (q (w 0x10840dc83d913fa 0xb9c12381170a66 0xa7c21385d90c1e 0x318420241b98b56) (w 0x1d643a68abb13fa 0xb9c12381b91c0a 0xa7c21385d90c1e 0x8ac1bb41b98b56))) (q (q (w 0xf5c1ea84771092 0x11b42a98387086e 0x1ec4125833909b6 0x6e43af87cf0fe6) (w 0x183c33b82e7048e 0x176440486330c8e 0x108414f85ab1042 0x6e639b84270a66)) (q (w 0xe1c2a686771571 0xce420285131012 0x1eec3e083d913fa 0x16ac0dc87b30f42) (w 0x6e62138421053e 0x26441ac85070fdd 0xf6421387ab0b26 0x10843e489fd0a26)))) (q (q (q (w 0x8ac51e87e68457 0x6e40e087f30f76 0xa7c39b85ab0b2a 0x340f1816a8373) (w 0x38146f0884882d7 0x8ae693874a83c7 0x1c1a124cc1b0e19 0x6343c6822b1b82)) (q (w 0xe1c21b833309e2 0x153c2a8846d0902 0x27f42b985130932 0xb9c12381e307b2) (w 0x191c30786a10cb2 0x1764404858f022e 0xa7c2d585951042 0x5ac09541e3884e))) (q (q (w 0x91c16382c31092 0x47c17387170dae 0x1d7c2ec860f022e 0x132c14f85ab03c6) (w 0x924382416b8e6e 0x45c0f1c6fd0e0e 0x6542778b9d08da 0x163c32c8595058e)) (q (w 0x358c2f6422b8b56 0x6cc11582c31c06 0x11ec0f1422b884e 0x2d9c4d7811708da) (w 0x16ac2c786590456 0x5ac3cf8421084e 0x1d2a0b5c1b90e6e 0x176430782e7125e))))) (q (q (q (q (w 0x21ec0dcc29f0b56 0x1c1a0f1c4270842 0x45c21b87150722 0xb1c0ca84f10666) (w 0x16ac41086470b2a 0x1a44227879c8457 0x1e3c23685ab1012 0x1e7c02f88a90bda)) (q (w 0x1cdc0b581e30372 0x37fc210812f1bf2 0x1dc467c876c80bf 0x15441c3840512ca) (w 0xb9c123824f0ee6 0xf642ec85130c1e 0x1da43ba83e313fa 0x17c3c787470eca))) (q (q (w 0x16ac6ff84270842 0x17e097829f0e6e 0xb9a0b5c1170df5 0x45c38841b98d6a) (w 0x45c38141e38382 0x1012125c2cb0493 0xace19c88091a66 0x17c097824b0ec5)) (q (w 0x17c6fc8dac80bf 0x1f4146824080bf 0x17c097826d1bfe 0x1f41638d9c8497) (w 0x176400e8872858f 0x90c147812d01de 0x91c0dc43118482 0x1f414f85ab0622)))) (q (q (q (w 0x78c1158d9c8373 0x1f421082c716ce 0xa346bd41e38366 0x1f40dc81e3024a) (w 0x37e439b824b0e3e 0x231a0dcc05f025e 0x35ec134824302ba 0xb2438f807d0256)) (q (w 0x37e40dc82c50596 0x6e63b1805f025e 0x45c1008df30df5 0x2eac3988cb70e5e) (w 0x20414f8df10e66 0x5aa0f1c425083a 0x109438d81e30596 0x17c0978df90372))) (q (q (w 0x2d741b5899080bf 0x16ac6c08e00825f 0x17c6ff82830f1e 0x6e61ac850282d7) (w 0x78e03e88e70bb1 0x4b4158422b8b56 0x26c12280ef0497 0x17ac4a28a9b03d6)) (q (w 0x16ac11582e30bb2 0x1cdc0b58dff00fa 0x65440b405f80be 0xed41b9416b89de) (w 0xf541eb84770642 0xce415984db1a62 0x208431986270a66 0x17a115c8090cee)))))) (q (q (q (q (q (w 0x17e3c98df91b5a 0x9a617c844b120d 0x9a2158cddd012d 0x28e2134c35903e6) (w 0x189c319868f0866 0xb1e225891f0cb6 0x94428c81830141 0x25b44c983c1128a)) (q (w 0x208431e835903e6 0x1abc46e85d90bf2 0x94641c87008143 0x153a04ac3870129) (w 0xf6410942e38a4a 0xbfc1808303086e 0x347c2d8868d0c36 0xd6c1a98031005a))) (q (q (w 0x18cc323869106ea 0x1dc41088090c9a 0x17c3bb402d8722 0x54c2db84788063) (w 0x116418683370272 0xcbc67880731026 0x1964312844b05f2 0x17e357862f0b1e)) (q (w 0xcdc09c83550c25 0x204c1b9830d060e 0xe441978cf100e6 0x18bc2c7862505f2) (w 0x3fc38040738d5e 0x1ec2e388868273 0xf0400182f700ba 0xf541eb8a8f140e)))) (q (q (q (w 0x2644317889f0c4a 0xc2435789bd0b1e 0xf6c4cf405d86b2 0x84e0ca84ee80f7) (w 0xd6454780e10779 0xc062ca846081c3 0x2b6056830f0781 0xa22183c18b13d9)) (q (w 0xb043b18703014a 0xc3e4dc82ef053e 0xc4657c8d4f0f5d 0xc3e4de8853061d) (w 0x2472197c1f313b1 0x1d6c3f087ad006e 0xb0417743558e5e 0xc3e187803086d7))) (q (q (w 0x1f2c14f81f31289 0x108470282ef0ed2 0x372c3c6437381be 0xdcc17981b30e3e) (w 0x17642f58031061e 0x4dc603430f8e6e 0xc41b5830e8733 0xe760f0812a861f)) (q (w 0x27621dac19102f1 0x19b439683e38b86 0xc243c78491084a 0x7cc22587ab058e) (w 0x37b2208c5a70eb2 0x1cb4219c077006e 0x1f2420e84210f1e 0x1eac3b881f30822))))) (q (q (q (q (w 0xdac2d38759026e 0x5dc3f787df0fce 0xf8c39844118b4e 0x1e3c24884250cda) (w 0x168c3d782c70612 0x113e45881f30896 0x10843c784330e61 0x7cc22787cd083a)) (q (w 0x168c3d788b10ee6 0x2e640ed8178889f 0x2be43f587f5089e 0x168c20888d11196) (w 0x1e4c18787370062 0x1ea451c87dc861f 0x1db4050848e8823 0x199451c805d0612))) (q (q (w 0x281c547800b137a 0x2e357862f0722 0x1d943a68ced0f4d 0x18bc2de84110016) (w 0x28d2005c3910d5e 0x4dc3f788490366 0x1f843d687e918b6 0xe442a1800b0eb6)) (q (w 0x37c212878f0622 0x1abc32b88090d22 0x1f72005c58f0c4a 0x1763b7875719da) (w 0x2c0c050cc690ec9 0x199435785bd026e 0x1d32188c44b137a 0x1994225831118d2)))) (q (q (q (w 0xcbc3aa4311937a 0x174188876d0e52 0x1abc2de800b06aa 0x17642f589bd10a6) (w 0x1f1c6bf87c48017 0x37f4702878f0f96 0xc4606f84250842 0x1c6c197c0771b25)) (q (w 0x4dc58182310ed2 0x1074039878e8823 0x1d443a6875d006e 0x2272039c4110e32) (w 0x1ca43aa87c5065e 0xd5402e80730eda 0x16f42f5800b0622 0x371a005c6af0bb2))) (q (q (w 0x16f4676405d8582 0x1d4c3eb87d10ed6 0x1dca005c00b0d5e 0x1ce3f587f506c6) (w 0x1e4a188c2d318fd 0x22b446580730b46 0x9bc02e800b1162 0xc3c123827904ea)) (q (w 0x1cdc01882df011a 0xbcc0d9884880bb 0x36c41194073826e 0x1cac3e381f3083a) (w 0x17c3c7430f8ede 0x38143a88037083a 0x112c67284910612 0x1cc3a687570ebe))))))) (q (q (q (q (q (q (w 0x17e29989bd0cca 0x17c039c0730eb5 0x7cc2bd894480bf 0xcbe3b687550fc2) (w 0xc3a1aac57b13f9 0x1fb428a835506e6 0xc3e35785bd0fd6 0x270424883b90a05)) (q (w 0x199435788dd03e6 0x26f433280a1137a 0x39c47f40a18896 0x68c4e0823309fe) (w 0x1abc46e85bd03e6 0x364a073c5d90bd6 0x39c3b287691afe 0xc3c22580a106e6))) (q (q (w 0xdc0d140a1826e 0x7dc702813101cf 0x127c184830d0416 0x1454246849109fe) (w 0x1d5c3ae875f0896 0x237405087470e9a 0x17ac4de86650d5e 0x17c00580730bb2)) (q (w 0x17e16f808d065e 0x1ce2a78c730a5d 0x112c4de866518d1 0x1c8407f87048143) (w 0x35fc3d940a18142 0x37c21284211bfa 0x1eec472886e8263 0x1f0423780371242)))) (q (q (q (w 0x1efc391870718ca 0x1c920fbc46d0b2a 0x35fc0fb841d01ce 0x17642f588090d42) (w 0x17a073c131026e 0x1cdc018805d0b5e 0xafc51d82f080bf 0x82e2258c6883ef)) (q (w 0x1e843d78dc90f61 0x1094050430d8416 0x2864de8665061a 0x33243d080770e41) (w 0x7dc050813101ce 0x16f409b823108b6 0x1e5c22586af0cae 0x9e404682df0016))) (q (q (w 0x1cdc02e805f048e 0xc402f8b3d0062 0xccc4a387de8143 0xf645cf8a910d5a) (w 0x1ca43e280370612 0x11b43db8425083a 0x14544c6853f0722 0x2843f187a70fca)) (q (w 0x163c34886250f2e 0x9e402e85951012 0xc439b805f048e 0x39e15e812a8143) (w 0x1cba098c593053a 0x107421087bd00ee 0x4c404d8ba70f96 0x7ac0fb871307ce))))) (q (q (q (q (w 0x16f444f822d0462 0x1fdc09b86af137a 0x1d6c3f087ad0fd2 0x9d4137800b0142) (w 0x23402f824704f2 0x17439b803105be 0x199466e84908017 0x112c3da89bd083a)) (q (w 0x1d4c3eb87d11afe 0x1cdc00587a50fa6 0x19b41f187328017 0xc243c78491084a) (w 0x7cc225813704d2 0x1cca02fc75f0eea 0x1074210878f0866 0x1dd40f9805f0f9e))) (q (q (w 0x1cca02fc75f026e 0xb1c03d87c1084a 0x3004399407b8b3a 0x1ec3e784210143) (w 0x11b422d865b0c7a 0x17c5fa80730e2e 0x1ec43f681370896 0x16743af87e50fee)) (q (w 0xbca02fc8ab04f2 0x108439380371a3a 0x17ac3328c690f86 0x11b422d865d0caa) (w 0x1f4409b844b00e6 0x1e943e987530fae 0x2c455827900be 0x2e39b803100ba)))) (q (q (q (w 0x2a02ec52d0b0d 0xdc38f400b836a 0x9d41378b7080bf 0x1ee17882ef00e7) (w 0x22041794131857e 0x8b62ce879e836b 0x4aa134c1270905 0x164c57942c783b6)) (q (w 0xc3e1c8880e861b 0x1c22005c30d0015 0xd56392832f81fe 0x30ca1b9c5a30f39) (w 0xc3c3ce43e39b3e 0x17c3c643e78a26 0x9d46df82f28823 0x42435c44338b2a))) (q (q (w 0x164c556444f81fe 0x1c5457087cc88ef 0x235a23cc7730ff2 0x11dc16e449d813a) (w 0x169c2ce87f2893f 0x128e2898d8a8943 0xbc228bc2bb15ad 0xc451d81b5836a)) (q (w 0xb3c56b400b8016 0x9bc23b82ee8a33 0x99442644778062 0x16be03e82428af7) (w 0xbbc16985190255 0x234443445b184ca 0x2aa403e8cdb1642 0x2b540b281590486)))))) (q (q (q (q (q (w 0x14640d9857b0b62 0x79a2bdc26505e6 0x1cda2d8c1270252 0x15ee018800b0af6) (w 0xc4005826505e5 0x113c57186ba8b6f 0x16e6688807d089f 0x76c521812b15b2)) (q (w 0x2c13285b703c2 0x2c13282ef0062 0x2b6409545b78062 0xbbc0c68ad50b8f) (w 0x184e13285ed85e6 0x186e39580ff0e1d 0x187e3b280370e35 0x38c19c89590e65))) (q (q (w 0x214c1448b291656 0x2a5c0ce86810bc6 0xce44ac461f8c3e 0x1c6a314cb291656) (w 0x28431488f101d2 0x17a42f085c10cee 0x1f430d861f0342 0x34d40968c2100d6)) (q (w 0x6340d9861305ba 0x1cdc17782f3053e 0x15ec018800b04ca 0x2c8443445e18b6e) (w 0x564121807d0bd3 0x1cdc1798a110366 0x90a309c4a104ca 0x186e1798a1102b2)))) (q (q (q (w 0x184a30fc26500fa 0x2c2bd85b70bc2 0x327c120457b8062 0x99403e861f05e6) (w 0x145c07382ee8bc3 0x1784227826515aa 0x9942bd89bf0b6e 0x2e3c980310016)) (q (w 0x1b4a073c1590255 0x2944de8df71466 0x1b5c35c86c90b3a 0x15ee2c986bf0d7a) (w 0x33e42738d430e29 0x16745d689fd0e1a 0x1cdc38b86fd191e 0xcec01581150366))) (q (q (w 0x1eb2273c78f0e6e 0x16742dbcdf71972 0x1d943a687b11b4a 0x234c2c9857b09ce) (w 0x37dc65c87d689cf 0x333c2a7457b8b26 0x2942bd88ab19f2 0x1f6c36587c30056)) (q (w 0x1e943a9876b0e16 0x89410b88d309ce 0x1e3c66c812b15b2 0x2c06f84250842) (w 0xbbc0c6829f0e6e 0xbcc0f08a430366 0x6342e344e78062 0xbcc177844f03c2))))) (q (q (q (q (w 0x1e4c0188a4309ce 0xf6c6ae840489cf 0x1ae436485a70456 0x2eb4386422b8da2) (w 0x8ac01581150dfa 0x1c1408a86c48457 0x2b545a484330456 0x108466c878f029e)) (q (w 0x26e417981b3084a 0x8ae56a812a829f 0xbbc16782f3031a 0x139c0a7844f0062) (w 0x1e4c01889b90e6e 0x10141c88714829f 0x17221edc7110566 0x15443fc87cd014a))) (q (q (w 0x191c21b83870722 0x2a0c3e444338c7a 0xd421983190672 0x17ac0cf80358942) (w 0x12841ed88210bb2 0xacc44a840487b7 0xf6e25083db0ee2 0x1d343d88da50b6d)) (q (w 0x85c46983db0eca 0xa7c2c98ad9044a 0x10943c784210942 0x10141598d5c87b7) (w 0x2a6425086d11b22 0x153c3d744338942 0x27f421b85130722 0x191c3d88dfd07b2)))) (q (q (q (w 0x5945a488210866 0x1e3c1ed812b15aa 0xa7c06f84250842 0xbcc0d982ef031a) (w 0x139c25080310e6e 0x2b0c39843db829e 0xd742b984db0566 0x191c399872d1696)) (q (w 0x1a842c7867d1042 0x1c42159c4a11012 0xacc01b80ff17e6 0x1cb2159c209053e) (w 0xce41aec71101fe 0xace3c78ad90566 0x128454c8bf30da1 0x4ac56a8b210867))) (q (q (w 0x6cc177818d0566 0x139c018873705e6 0x2a6a159c3db029e 0x3fc38d45b79996) (w 0x2b641aa85b70dfe 0x107425082ef053e 0x4ac56a85e886ab 0xbbc0c682b306aa)) (q (w 0xc439b82f30366 0xf6c0a784e70942 0x26f42e1886c8567 0x1e321aac5930bb2) (w 0x2942bd42b38566 0x2b6410b88d30e16 0xf6e3e187db053e 0x4ac56a8a990d95)))))))))) (q (q (q (w 0x6cc0c6842107b6 0x1d4c3d280310e6e 0x1f543ed859b0ed6 0x1c9c01b886887b7) (w 0x1f6c3ea859b0f4a 0x139c0a782b307b6 0x1cdc17782f30366 0x164c584414f8062)) (q (w 0x31021edc00b0567 0xc40a7826f04ea 0x53e018814f00e6 0x4aa273c1d90255) (w 0x172656a85171426 0xbcc2f0c17110c1 0x7840ed8b7c8c27 0xbba314c61305de))) (q (w 0x18a40a7464d96fa 0x76c41d80310016 0xc4005861303c2 0x31bc1774613829e) (w 0x17840a780310c53 0x1786018800b029e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17530531315172179787726854),(1,103375480398456633684475911),(2,91284746525816695934017576),(5,70730425593216806878912606),(15,1139548710609158337),(22,11693362448917443388850230377234267539237706653711),(24,8265145753303577206878),(26,2629950939203696618837933154792850225147186553399703478287),(29,123708950962321),(33,71938687118358557056286864),(46,76473782579687913336307892),(47,86866720579599),(52,7969822201140479205512),(57,106115288670361),(61,12953551001),(74,828746454143238233),(80,1135030262004154492),(81,9335137998014946607249),(83,1751932692720738310),(85,316950432457173936011221524511),(86,104576031423285595711201291),(95,67405658070711260083896476),(100,8301904128513366237320),(104,68010268680575252851663001),(106,990878240020267152),(110,66497856887841767810113680),(112,7018560508610434882981425517879327),(115,98967926177959),(145,222104838832168),(151,55497865237397086665991318691641950287),(152,106115422724249),(156,864776896872185887),(159,62481180045575623294736281731837919280),(167,554664542815190206697560023134),(177,137454457462991),(181,76171219038350535755800752),(187,139104932995265),(205,130845172359183),(218,106115422879897),(220,13651108582384393183282),(241,453134114825059061111206576175),(246,1121502422705209512),(248,17833685210871661313736710),(251,1053948428227559581),(252,34456378341592113233592338),(261,13355960682153648021583),(265,8892402627795351896237),(271,1135011022429954204),(277,869293695672983697),(278,16912490593),(286,828762946816860199),(292,10469777473),(293,166037464145967),(296,7084400972808057208860),(308,131957033582773),(328,75869024256231153060970662),(339,1085495067438088337),(341,233104854622302),(342,16711688380),(344,7969822202790619062422),(345,1085496717779353774),(347,37478951172067865624117276),(348,1085491220154384529),(355,1085473625149415592),(369,1121529913448792245),(378,162183602864200),(384,15571149023),(387,133606435250349),(390,133605629575350),(391,38690090862204860699959352),(392,626473226892803397596241887405),(406,13960339598),(407,981870487184031775),(416,309519165997517736970058792977),(426,40379823666258866529969725925369536543),(430,1080950782457413729),(431,9335174027359171215528),(432,114852565094406983399596124),(433,2434173912501107104681488659439663),(437,139101174456504),(441,16644055137),(448,999917878961954969),(460,108203104088588605979025455),(462,1085473625149415596),(463,11437373169657520111647),(474,130307832815790),(485,777500098112332844917401813051),(486,999920078253678749),(493,596754807009627412399119343710),(497,5030631864864080667178472057471023),(498,129204697292968),(499,74962440297217211438391352),(511,6774938898422957770335480774737990),(512,12765709902292852490266),(513,12618009843415447429145),(514,508960090381549647),(515,1835103),(520,113260301246479),(537,5111761474863986527225407749873678),(551,86871888756833),(554,911162558709718156508953706535),(571,73450508687335978626654302),(572,94909975115774106667286648),(590,1414199006430748701),(591,76171292757748094084677788),(592,138554572284001),(593,16309280885),(627,869293696008650897),(638,35063091988392191936053318),(642,138005152481459),(651,106115422920857),(652,139101174407321),(655,15201166525826176221264),(656,921139219441970303187357958226),(669,139104529899701),(693,999895335215251601),(700,76171551102239317522047154),(701,2497987023684642633119082872028487802713202714),(711,28455207006),(726,213856219643910),(727,828762947891486873),(728,1080963428250927248),(729,13208332681419566997542),(730,7896026205551489368087),(731,47758325835441285238325307),(732,57128497300359510930620513),(733,131404592832607),(734,3449143),(735,113810125021279),(736,3514655),(737,3547451),(738,113643749955257344492765209),(739,869289297358069913),(740,1085473625618981009),(741,3350811),(744,2482463),(745,128105185640615),(746,3547423),(747,232756605884463907671000694806),(748,28992077918),(749,3187043),(750,626472923480504640305651679401),(751,3350823),(752,554664542815172187900601376862),(755,20335034462),(756,62265509529869416109834287),(757,3547439),(758,869295893689606289),(759,589329278888835222493649625110),(761,14899929111),(762,1121502422503948460),(763,2810167),(764,3547447),(766,136903694680169),(767,14631485535),(770,130873341245259000758796335),(771,1126030764498436270),(772,8892402627797768069296),(773,8818412965877379375279),(775,3547457),(776,4722789852024635015190),(777,596754807009627410200096088158),(778,218258695880776),(779,222656742391880),(780,224306009833544),(781,72542670448853150797578384),(782,3318087),(783,72542670444344602361274512),(785,1508769654561849426),(786,3481935),(787,3514703),(788,106115422945448),(789,316949224343168704206558650393),(791,3449175),(793,3514711),(794,37783211917454912755327005),(795,2332704912893443004169322554933273),(798,3514715),(800,15101255830),(803,3514721),(804,4722789854223926706202),(806,869297544769142952),(809,2454451367624186462040841685164049),(811,3449191),(812,3481959),(816,309521584070648513799190675530),(817,38689795678276382557487152),(818,3416427),(820,1121530463741853912),(825,37480832969660159670714408),(826,316940156329556390618482655263),(828,14056981996249687916592),(829,309521583996834513706558095408),(830,3481969),(831,3481963),(833,13688047119174080364604),(834,35063091961341453757964326),(835,35063092006408789468790858),(839,100949254004974105169363023),(842,8264979067335235330075),(843,127008023118031),(845,1121515066820534441),(846,76171477306280565729444048),(847,63145348290971402350547985950191345693),(849,38690238422652149052440636),(850,25569525854),(852,4722803383716721393744),(853,3383659),(854,4722929496601989464156),(855,28186771550),(856,14056963983500848717912),(857,38689869442725882091987023),(1021,8264925050529462878257),(1022,1360113478899326993),(1023,36574286196931022469922886),(1024,128105185681580),(1025,2941231),(1026,3449209),(1027,13872496542763753201752),(1028,27717009502),(1029,136355549921511),(1030,38690238422652149052342320),(1031,4722911482202540408888),(1032,37783101309053561691414554),(1033,38689869460746878073749542),(1034,4464634545523806421080),(1035,76171219038350535755694252),(1036,4722875446808451612720),(1037,1360143716006101039),(1038,37783101309046963883597838),(1039,202863116935206),(1040,28723642462),(1041,123158188507280),(1042,1135044561695826105),(1043,14020088512500382261301),(1044,13577348635934796931113),(1045,102266998014131),(1046,139105000128685),(1047,123705729663118),(1048,1121502422369714342),(1049,1121523864993988761),(1050,139104933011634),(1051,1139548160853393643),(1053,869296444452176025),(1054,118208171548814),(1056,9298010295746184970396),(1057,6973580914923319853086),(1058,38689426680333516856221710),(1059,132504104665257),(1060,576512432571539494),(1061,1139516821281800360),(1063,86322065391674),(1064,2842939),(1065,3416379),(1066,28411970635962052941889550),(1067,9298010295745849467036),(1068,9298028310144627409052),(1069,891425031574052344718489616454),(1070,3099395317540793450536),(1071,1139548159443738797),(1072,106115288629401),(1073,8043744272225300602907),(1074,3481903),(1075,133605361139894),(1076,576512432571539470),(1077,14362984543),(1080,14362591327),(1082,106115489980589),(1083,139101174358189),(1086,3416445),(1087,869293696008708268),(1089,106114953126063),(1090,9298028306845622304814),(1091,213310893555784),(1092,869296444989079705),(1093,1139516820677845160),(1094,106115490054317),(1095,106115422945453),(1096,9187573042176412975271),(1097,8929260061856581927062),(1099,102815008776282),(1100,1085473625686343855),(1101,139104194642139),(1102,11437499272096421175318),(1103,3416411),(1104,2842967),(1105,1134993976173994014),(1107,9298172437973059895374),(1109,138555109933185),(1113,1121520015226888345),(1114,132504104698029),(1115,139104395731117),(1116,137455128600798),(1117,8929260079443331440723),(1118,8929206021953145167936),(1119,1085491219147382957),(1120,1117005967889727583),(1121,56831271674513373186796507878004015118),(1122,8634085096041432768608),(1124,8265123215508995563547),(1126,596754504224666594391851450513),(1127,74962293218737005958398120),(1128,136355549806721),(1129,1135030266030686301),(1130,123709957054545),(1131,1414199006430732314),(1132,1116994424628682904),(1133,623994626362167588911385542831),(1134,3449203),(1135,3039547),(1137,12953551021),(1139,130872972197769393941643311),(1140,15200693644016407478328),(1141,139101174431925),(1142,139104530317534),(1143,1126002723596443802),(1144,2213875027614594449422),(1145,170977212547086),(1146,9224425981983864504474),(1147,106115355820211),(1148,1918659564040838266886),(1150,6862832853051513225232),(1152,3416435),(1153,316949224343141665564552216598),(1154,9150670557827942441133),(1156,138555110080629),(1157,2941243),(1158,13651153631026661179442),(1159,15704998065),(1161,2213875028714106175502),(1162,8781704123664878059662),(1163,1116998270905163831),(1164,623980117333645621126086623388),(1165,5111763965556690314089785361506460),(1169,72846562344933164710232208),(1170,130857387344046),(1171,1666466560019808306),(1172,1139548159443116093),(1173,7084261359569871495198),(1174,1121528812863299737),(1176,136352327213111),(1177,136352328237113),(1178,139104396075230),(1179,1139548160517701813),(1180,9335178537559559864540),(1181,11585073225236054728730),(1182,123159933321309),(1183,1085473625686335657),(1184,130307833077937),(1186,576512433376944178),(1188,76473782561663619087958172),(1189,9298248997517256466510),(1191,9335178535359059861691),(1192,1396207697464320022),(1193,14020088508102268911676),(1194,6715326495140123959319),(1195,133605361377434),(1196,13577366650333239574576),(1197,9150670558927857172688),(1198,233653469536330),(1199,1135044011537268952),(1200,136905573990569),(1201,1135044561158914283),(1203,13892968607),(1204,16175079631),(1205,130857723322555),(1206,111829918476942290041921591),(1207,8486331036855090659496),(1208,12953493680),(1209,1080970025589129360),(1210,12953518253),(1211,101716906614956),(1212,995415377369866427),(1213,14631419999),(1214,9150454358654328406168),(1215,136904298971351),(1216,1139548159779520731),(1217,1139548159779496031),(1218,137453719216223),(1220,16308986039),(1221,130857387352239),(1222,4612231017210527285304),(1223,4722789871818260496410),(1224,4722848418613416312911),(1226,27506161805062804009533446),(1228,73148498557335158211854495),(1229,122056462155799),(1230,27506272503542194532073478),(1232,9298244511517399384272),(1233,133606636503227),(1234,702645114417438744),(1235,7674638260566769148044),(1236,14430101654),(1237,130856984903887),(1238,287236849347507371761057022026),(1240,137455330025523),(1241,13577312604388730871887),(1242,106115221495953),(1243,126455716888743),(1244,139101174431901),(1245,106114683740217),(1246,27918336094),(1247,106115422945437),(1248,576512433309761562),(1249,38690090763120168722120729),(1250,9224218816401005338781),(1251,12952477745),(1252,14899929177),(1254,5111786265102230606628070207406254),(1255,869295345343209638),(1256,1121523865060974759),(1257,1121527164602876073),(1258,37783212016548400826384464),(1259,1139548160987144370),(1260,1414180314733232159),(1261,131957033582759),(1262,12765561280205473407007),(1263,1117015867790123191),(1264,138555244347635),(1265,9224241334399142191261),(1267,106114483200145),(1268,12685041838),(1269,1121528814205984976),(1271,1121530462130938039),(1272,9298285049412207411378),(1273,828762948696940713),(1274,12953452605),(1275,12952510513),(1277,100949106390483070995275783),(1278,38690238436157450376405052),(1279,12953550905),(1280,2941275),(1281,2170475350252355925755882562535503),(1282,137454927306861),(1284,27506272508047443628711954),(1285,136902151184556),(1286,73450729886136926427553966),(1287,124526480408516941180502096),(1288,8855306451275415355536),(1289,132504104689837),(1290,1085495617328259256),(1291,4612194984016132948048),(1292,111225787599529900205940815),(1293,137454725898447),(1294,8892402629447505019053),(1295,12765709898993713274909),(1296,3039579),(1297,106115490046105),(1298,8117414168128732201100),(1299,594279228055603321694535753872),(1300,563001634830377010),(1301,114852675792886373922201692),(1302,9039909001651069100186),(1303,132504104698001),(1304,15772483815),(1307,15973802089),(1308,103367400792108542938767439),(1309,15704924334),(1310,1135039063466533051),(1312,1094477526137757862),(1313,132504104665233),(1314,1121502422705299632),(1315,122056462254095),(1316,129207516127419),(1317,136905573728345),(1318,136905572950073),(1319,137454725947614),(1320,137455128633566),(1321,136902151110809),(1322,1139548160517701805),(1323,1121523865061171353),(1324,1139547610493149365),(1325,1139547609687875765),(1326,4722888963654916227154),(1328,134706416558269),(1329,1121523865061089449),(1330,1121523865061040297),(1331,9298280542513844240600),(1332,130857656107195),(1334,1845914700889494800027449255190534),(1336,10470162529),(1337,869297544769167533),(1338,73450729886136926427529384),(1339,76473745663680668939780273),(1340,1121528814004191399),(1341,9335178535360066453677),(1342,14020088512500852293692),(1343,136902151209143),(1344,130857387212905),(1345,38689094629935189449990173),(1346,1751928294405693446),(1347,103916332564659),(1348,136905372844263),(1349,3039575),(1350,1121523315305160857),(1351,12618090910408166268950),(1352,12322934001327489499150),(1353,28413151371721600211050522),(1354,1135039063265075407),(1355,130873009199294454394388527),(1356,4722789864668548947985),(1357,576512433376944154),(1358,1121523865061171369),(1359,9335178530959201370293),(1360,1080961229026295952),(1361,9298280542513306992820),(1362,133606636609758),(1363,133606435176655),(1364,8929061902373466046630),(1365,999899733261754510),(1367,133606435250398),(1368,37783396502006285545832488),(1369,39881343103327921289228064639639822486),(1370,104575551798932480008347677),(1371,14497276111),(1374,1116992773347090489),(1375,8781519470032237764750),(1376,114852675792881974466011165),(1377,37783396483989687744757812),(1378,34456378341592113233592347),(1380,1126021967331680415),(1382,9335178535359059763379),(1383,1013412731167154318),(1384,1013431976714690705),(1385,106114684625049),(1386,106114214731921),(1388,106115020071065),(1389,106115221594269),(1390,72846488431829688402452620),(1391,8892402629995650326701),(1394,15973802023),(1395,1360178899908419598),(1396,233653469536354),(1397,238047489024014),(1398,15704998057),(1399,71939720379227113057017998),(1400,15772377295),(1401,137455262449846),(1402,137455397134517),(1403,1040432681274695830),(1404,9150620988537844391975),(1405,981868288160776257),(1406,1878064824006098994),(1407,137451437211762),(1408,139103993315535),(1409,11437499272096421175334),(1410,9187577558973266985128),(1411,10469777433),(1412,1126032413765877934),(1414,113643491678320666228744217),(1415,76473782561672416254722225),(1416,137455128527055),(1417,8781695137355739742304),(1418,1630366294275350631),(1419,114852675792886373922201660),(1420,14630510679),(1421,139103993340111),(1422,13651113095330943262770),(1423,1080994768090366118),(1424,927828394320977935),(1425,111225898279992691517685777),(1426,12617969311018801094687),(1427,1008923974476701785),(1429,8855274911783164182555),(1430,1121530463204548777),(1431,118209782210646),(1432,6774919088359350094984720541106190),(1433,16108069098),(1434,7600923336362504347663),(1435,15705022650),(1436,12953452717),(1437,102816418226344),(1439,111225640025577860217970735),(1440,9298285049412207452338),(1441,1139544862184259772),(1442,9335169526511208620205),(1443,87421443301430),(1444,1080977169931051089),(1445,76170554586208780323364894),(1446,14429708438),(1447,122060220588191),(1448,14429905055),(1450,14429708342),(1451,83572548182045),(1452,126456253825191),(1453,4206317070397085155368),(1454,100949253964441708053258310),(1455,96217938911248),(1456,118210050646106),(1457,122060489056415),(1458,75566792796825545541599386),(1460,8929278042715825545322),(1461,9298248963432396005392),(1462,9298172445126194561180),(1463,15032639513),(1464,12081045672),(1465,12416614577),(1466,9224241334949502197914),(1467,106115422945461),(1468,27506272503543844001349638),(1469,9335133471323024957615),(1470,869298644482097320),(1471,1135039063466139754),(1472,106115489980559),(1473,12550791274),(1474,123709957996633),(1475,136902151110825),(1476,8633787863964255625246),(1477,76473782561672416254722220),(1478,123709957054553),(1479,139101174456496),(1480,9187577558973266985127),(1481,623997044361407791257462669479),(1482,111225898316026438285582384),(1483,15033630751),(1484,1139516821147680944),(1485,1085497268139516080),(1487,4722848418062922276878),(1488,9150670557826466054312),(1490,9335174003719671251113),(1491,104576031423286146071388186),(1492,131957033476281),(1493,9298140884736309698590),(1496,137454457438415),(1497,9187564022332975931565),(1498,9150422813659485626426),(1499,136349643120727),(1500,1080978821279375503),(1501,15101321246),(1502,103915929870504),(1503,16309248178),(1504,1117015863091470423),(1505,139104194642107),(1506,106115154444457),(1507,106115154436265),(1508,1117015867252736089),(1509,9298212923638247186507),(1510,7896134288640320413774),(1511,14899396694),(1512,8634085116382599127127),(1513,12685050024),(1514,1139516820946280621),(1515,72846562218813131945541800),(1516,1013431976714764369),(1517,7969822194543208071312),(1518,8892344068353730928655),(1519,16376553707),(1520,284755831186615783449415794710),(1521,1071984816164249742),(1522,1117027410715844795),(1523,76171514199768713148104873),(1524,136902151209113),(1525,7121285486749423100071),(1526,8560298174177856389209),(1527,842273747646120104),(1528,11745353806),(1532,7969822201690302128264),(1533,100615985487958),(1534,16980582643),(1535,16712081639),(1537,15503974566),(1538,134702859387048),(1539,13208386729564038815782),(1540,1139516820879220912),(1541,139104396091578),(1542,15906717882),(1543,869298094457921712),(1544,7121289989798959087784),(1545,869296445190406312),(1546,106115288719532),(1547,824257699600760999),(1548,1139543212782600378),(1550,1062225701984066208323351543830),(1551,9298194954321929101383),(1553,614091106047884545612613812392),(1554,134156727591093),(1556,75264635363083714307678375),(1557,1139516821281865896),(1558,9298285036216658911388),(1559,9187532497135517229232),(1560,864776896872185881),(1561,9150666055327893749926),(1562,15503581350),(1563,113256610586695),(1564,106115288719536),(1565,9298276032309361516649),(1566,869298644012302493),(1567,106115557032093),(1569,9150598492536249647256),(1570,614090803336760244048592306320),(1571,133606636503259),(1572,133606636478623),(1573,999899733261762713),(1574,134156727541941),(1575,599232499111769452597506089134),(1576,1121523863249158325),(1577,8265069165717538734161),(1578,15503646895),(1579,114852565094406981989916701),(1580,828762948696940719),(1581,9150675058121249792105),(1582,9150639029324163661929),(1583,12282224726),(1585,104576031423285595711594522),(1586,9298249001915302977622),(1587,126451958292585),(1588,1630361895557619791),(1589,139104529850546),(1590,869297544836341935),(1591,106115557187752),(1592,1008928926641356951),(1593,15704957102),(1594,968375087236792473),(1595,137455128641771),(1596,76171551124784803583828151),(1597,9335137991417541386413),(1598,137454054768859),(1599,626473226892803397595906343085),(1600,911162559004888579685101207569),(1601,76171551124784806737887406),(1602,76171513956544643033604265),(1603,9298276039460415545527),(1604,9298253493974487998647),(1605,9298249016208954138736),(1606,9150566931049000927325),(1608,869298094524981417),(1609,1121502422705234089),(1610,113643749955257346237980728),(1611,137454054662319),(1612,137454457438383),(1613,15680308985534809243696),(1614,37783101309053563100954672),(1615,7121285486199533084817),(1617,76473708765686720051503284),(1618,103367622207080622914215958),(1620,1544798451580682290),(1621,9187491977934889271447),(1622,1135041808822624435),(1623,16175136999),(1624,8227959494341302665245),(1625,8523238036351483216022),(1626,130857387352233),(1627,4612231017210527318076),(1628,619043468453849145890615033916),(1629,76171514204273958687506601),(1630,7600770183740147687454),(1631,137454927175895),(1632,137454927143119),(1633,76171514204268461733347497),(1634,824254950418882710),(1635,6774904233074746505169469876854798),(1637,711654509138894875),(1638,137454926905518),(1640,981870484633411611),(1641,284758551638698843234070356047),(1642,1139547611365474472),(1643,139101174472872),(1644,139101174431912),(1645,1139547611231748280),(1646,8265123242997524987979),(1647,963870386016215063),(1648,15033680024),(1649,1121502422503882920),(1650,1630371792169033826),(1651,106115489980561),(1652,123154966241305),(1653,1126021965586620511),(1655,106115489964177),(1656,100949106390486919353589774),(1657,37783101309054662545375249),(1658,846763051944345693),(1659,123705729695886),(1660,1121530463808970936),(1661,1121530462734844057),(1662,4612203994514123972702),(1663,8892402629996791070865),(1664,9298028311794029035676),(1665,1135013221453136028),(1666,8302016720153317965966),(1667,202868284858462),(1668,1121529912375124149),(1669,8301998703555785195662),(1670,101716839465128),(1671,130857387286697),(1672,851279845644222608),(1673,1139548159443697837),(1674,87421510336535),(1675,136901614207129),(1676,76473561115165242275889329),(1677,1139533316036722861),(1680,1121530462734917785),(1681,139103120883931),(1682,73450729872625577655386280),(1684,623997044361407791257462661287),(1685,1139548160517415093),(1686,13651108587333000773682),(1687,76473745650164369345388712),(1690,103916131229862),(1691,37389040385904353703804702304569638972),(1692,1013410532143865998),(1693,1630362445917413455),(1694,73146875104243433854066857),(1695,1860055373164929122),(1696,616566985941803192001534238888),(1698,1360130522537648145),(1699,136345952133207),(1700,56524071293059089365827752),(1702,138555110088927),(1704,1071953479478657070),(1705,623997044324505272270751916201),(1706,16309280946),(1707,16778674290),(1708,1121528813870096557),(1709,111834825621627465345155122),(1712,1121524415823511724),(1714,7121285486749557350568),(1715,104576695600647841765384221),(1716,58337570707452373748801708),(1717,1080987064529297504),(1718,1071983717122425000),(1720,8781474434036165386382),(1721,100061396852759),(1722,14966972446),(1723,129205167095976),(1724,15033958529),(1725,824256599887650966),(1730,76473265958251212253388978),(1731,9187564045974891733137),(1732,38689869460740830558609487),(1733,16376553695),(1734,1139543212782108844),(1735,62266763971508573785415695),(1736,9298140877039728304144),(1740,14429134871),(1742,6899906536868456636566),(1743,752171512823676975),(1744,6604510890821396422682),(1745,73450729872625577185607848),(1746,8043708243427744768027),(1747,15839617247),(1748,73148535320217816925634729),(1749,4612109406824502353951),(1751,79167991570447),(1753,225330477396380492665574211590),(1755,15906275496),(1757,1135039063265108155),(1758,9335178522162772738216),(1761,1121531013698519208),(1762,69520134538887693346373800),(1763,76473708765660331705270440),(1765,1360130521396797471),(1766,9335056924972833734824),(1767,134702188298408),(1768,15704899753),(1773,9335043392731394293913),(1775,74961665921323516306833556),(1777,576512432504356878),(1778,136903627317398),(1779,1094492919233421465),(1780,12618550290764498919446),(1781,61147084264056981564232900480975929392),(1783,127008559784105),(1786,127008559800489),(1787,38689869402176441069002778),(1789,122609438769182),(1795,76473708765686720051503283)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1951303,get4 s1951303 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1951303 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165417782c11479 0x178413a86130016 0x4aa005c031029e 0x9040a7c18d042e) (w 0x99403e82f305de 0x184e07d870a8bc3 0xdc0d088650555 0x1c7c07f87050e22)) (q (w 0x19460d987370142 0x2740d085d101d1 0x1dac393870b006e 0x90403586510f4a) (w 0x2b6469a8217025a 0x1784132884b0256 0x1cdc1ed80310016 0x994179818d0366))) (q (q (w 0x99417780310016 0x99431480310016 0x187a1edc0310016 0x174656a8ad303c2) (w 0x204121815905e5 0xf6c2e882650852 0x1aea214c0310016 0x178625087211532)) (q (w 0x178408484330d89 0x166c42244339642 0x1ed43ed87d118a6 0x37bc21987a50faa) (w 0xb5417981b303c2 0x107456a8b2104ca 0x1c9c30986ca8867 0x10cc309c44f0bc3)))) (q (q (q (w 0xf6c2e88ad50852 0xbbc018800b0e6e 0x2e018800b04ca 0x16541a4897117ad) (w 0x10a6179803087b7 0x10a41378c3d089d 0xc4005842707b6 0x9c05788548853)) (q (w 0x1c9c36587c300ee 0x10a4219c7530ed6 0x1cdc14f878f07b6 0x2c211841f084e) (w 0x171c22743db8062 0x7940c6800b084e 0x794219803107b6 0xc439b842707b6))) (q (q (w 0x2c20f84230f1e 0x3fc38143db853e 0x10ce3c9871f0853 0x2b6461e45d185aa) (w 0x28426785728c3f 0x11e41c884370a86 0x191c2e186910d42 0x91c41085d91012)) (q (w 0x234c1ae82f314a6 0x1744250829f0c3e 0x332c40844cf8f1e 0x37ec395871b0df6) (w 0x1a8c387461f884e 0x109c050861f01fe 0x171c1ae841f11a6 0xa7c25084cf031a))))) (q (q (q (q (w 0x107c21384230ba2 0x2bc2cd8a9a8143 0x1c9c3ea87c30fb6 0xf6c2e880a10ed6) (w 0x107c0188427053e 0xb1c17840a18016 0x113a267cad907b7 0x794227461f884e)) (q (w 0x1e4c21384cf05e2 0x133e050800b0062 0xf9e2c983e71715 0x144c18781090da9) (w 0xf9c0c881d90b0a 0x91c13c88d10e3e 0x1e3c2c989b905e2 0x18a617780308323))) (q (q (w 0xf9c328c1d9089d 0xbc4314824704f2 0xf9e018800b084e 0x6441f385a706b9) (w 0x108c3c78031084e 0x1e4c26780a10016 0x67c5ca802c8323 0x1b2436a849b06c2)) (q (w 0x1b446c886cf0d7a 0x19f42ec85eb0dae 0x128440486a10b1e 0x1c7c09581d90ffa) (w 0x9e40d985d90bd6 0x128456c82ef05e2 0x187c13784e6805b 0xc5c01682f105de)))) (q (q (q (w 0x107c211878f084e 0x11dc13c89f0805b 0x7ac0f987d705de 0x1f543ed859b0156) (w 0xb43a9876b0e4e 0x164c05084cf0322 0x2c0188737084e 0x2866d0857a805b)) (q (w 0x1742016c2b30059 0x2ae0058031084e 0x9bc0c8cb7105e1 0xc4055826f85de) (w 0xe441a184368157 0x1cb45d587310d76 0xd7608486be8567 0xc456c8c3d0321))) (q (q (w 0x16dc07f86fe88ef 0x109c2508d75065e 0x107c0558477005a 0x282197c29f0016) (w 0x1f543ed88c90b36 0xcbc3a9876b0e4e 0x11dc469802d084e 0xa7c005841f0156)) (q (w 0x2182016c03104de 0x113a050c9bf1426 0x28400584270b92 0x1c8a050c031005a) (w 0x1e4a137c70701fe 0xb045f440a18142 0x109c1f3826e865f 0xcbc46884230582)))))) (q (q (q (q (q (w 0xc4016800b0262 0x218417741318142 0xf9e1608171065f 0xc41f381310f25) (w 0x7dc0164131805a 0x19440bc41f78062 0xb463781f705e2 0x7de018800b084e)) (q (w 0x184428989b11211 0xc3e3ce8593061e 0xc3a1f3c61f0015 0x35dc0fb430f80ee) (w 0x7de018802d15b2 0x294c23bcbbd05dd 0xc3a267c2790a2e 0x139c179874b048e))) (q (q (w 0x145c25083e70e3e 0x7dc09880a1099e 0x2c0188427005a 0x109c21181f704de) (w 0x113a016c7930016 0xb456a82751372 0x178400584270062 0x9d400584271372)) (q (w 0x286018802d15aa 0x210a098c275108d 0xa7c2138dfb13fa 0x9be4fe86d683ef) (w 0x144c0fb81090d92 0x2e1c14f81650a9e 0x9d420f82df05de 0x2b5422784a115aa)))) (q (q (q (w 0x2daa0fbc4270262 0x1b5c36a826f06aa 0x424364426f8212 0xacc1ae826f061f) (w 0x1e3c14f88210c8e 0x113c25089bf05de 0x107c211813103ee 0x2b5413a800b084e)) (q (w 0x4c60508031005a 0x1c2c07482bf0d29 0x208407d85c105de 0xbcc0f087d50b36) (w 0x1f6c3658077004e 0x1d4c39387b50f86 0x9d456a80a10262 0x108c0188737005a))) (q (q (w 0xb60058427083e 0x109c0558ad5089d 0xb413289b90016 0x2a050c7930062) (w 0x30f417740ab9aea 0x9940fbcad90263 0x994521844e84df 0xc4016842704de)) (q (w 0x2bc54d42b38016 0xbbc37f8709053e 0x99413780ab01fe 0x2c20f8031005a) (w 0x145c2738a108157 0x99415980ab05e6 0x1afa055c031005a 0xc3c08486d706aa))))) (q (q (q (q (w 0xa7c0ac8aa90e3e 0x107c4df82ef05e6 0x2b54093842704ca 0xb40558ad5089e) (w 0x2c21380a10062 0x2e3c980a1045a 0xb6379811d0f09 0xc608581050dc5)) (q (w 0x286085811d0db5 0xbbc0ec81df1825 0x41437240ab85e2 0x2c159c71f04df) (w 0x1b62187c42b0332 0x1bea1aac10501fe 0xd561aa86db0222 0xbba1aec2630255))) (q (q (w 0x46c36143e784c6 0x66400584cf8dca 0xbc412e84e70856 0x46c35c457b85aa) (w 0x1b922e4cb570db2 0xb4c47145d1960e 0x2c2bd85d08bc3 0x15ee66c842b0332)) (q (w 0x26e430fc9b50b91 0x664005857b04c6 0x21a2bdc7770856 0xe4c3e046298846) (w 0x77c5c346518df2 0x196e1318c848cab 0x1c5a32ec28d047d 0x1a3637c868181f2)))) (q (q (q (w 0x1a56084811b0db5 0x1a5435d81050d6d 0xbbc56d8c3c8d2b 0x98c42346a384ce) (w 0x1af61d689ee8d6b 0x1b223a3c1fd0255 0x30ca3a7c7a30056 0x89435e4235846a)) (q (w 0xbbc179818d05ba 0x66400582670d46 0x1a8e18784250856 0x1eca35ecadb0255) (w 0x1da43d18709006a 0x108421588d3084a 0x4443824035884e 0x2a0c38847598dce))) (q (q (w 0x1d6420283190ee2 0x190c0d08437006a 0x163c404882110ca 0x79469a8225025a) (w 0x1af42e488d305ba 0xbbc17981b3031a 0x1a8c5e48421084e 0x109421581990016)) (q (w 0xf6437c4035861e 0xc666c8811b0dd6 0x1c42351cbd30321 0x1a8a3adc6f30222) (w 0x2dc201ac03504ba 0x1a8e17782f104ba 0xd435182bf0ba1 0xd621581990016))))))) (q (q (q (q (q (q (w 0x5945a48bed0d51 0x26d4179831903c2 0x1094213803504c6 0x664005830f0842) (w 0x34d455440358856 0x1efc6328570861f 0x56432e46a38f82 0x15ec01a87768cbb)) (q (w 0x34e03380d2806b 0xcaa2bdc1d905d5 0x157c1e347bd8972 0xc4609483108fd3) (w 0x155c41cc4b5106d 0x22e463c8a74907f 0x15844f048438ac2 0x211e25e8a68908b))) (q (q (w 0x2782425c3f10799 0x99c4f0484d8abe 0x2942437c55f10db 0xb3409548738aba) (w 0x21ee168857a90f3 0x16440ed821305d9 0x1dd405787ce9103 0x1a5e1a48696912b)) (q (w 0x4aa452c87b0d79 0x2bc35f48a993ce 0xb3460748ad8d92 0x22c6261880a915f) (w 0x1fba463cd3505dd 0x1fc2465c7f3131a 0x1fd43f187eb19fa 0x49c6d447f58ff2)))) (q (q (q (w 0x99c5d98dc491c3 0x23ee11c8c3291cb 0x2a8a465c8cb0fe1 0x99c4b781fb0906) (w 0x51414888b891ff 0x98c0f082ed024e 0x98c0938cba920f 0x23a640488e89223)) (q (w 0x23a248ec2d314f5 0x155c527491f88de 0x155c296891c9243 0x8d611a8b40925f) (w 0x4940f0847d102d 0x251e082871e9287 0x25360a2847f08cd 0x34d24b2c1090d85))) (q (q (w 0x25124c3c2dd1b3e 0x77c11f86bf03d6 0x1b944c381f7028a 0xbcc14f81b3031a) (w 0x261e4a3810905de 0x367a4c9c22514fd 0xbcc55489978366 0x664550499f95b2)) (q (w 0x26c60408384935f 0x13624dac4b3092d 0x77c09549cb9bd6 0x7dc0b28a5293cb) (w 0x2aa24f6cad91546 0x85c4b749f99726 0x281e2ae89e093fb 0x66417782d102e9))))) (q (q (q (q (w 0x206623788189467 0x25d40ef8d2505b9 0x246251ac2ef05e6 0x2466093812503be) (w 0x5d251fc20712dd 0x297e48c8a3f0252 0x29ae17981d902e9 0x1b3c368849b1729)) (q (w 0x25bc0fe813094df 0x251435f41318332 0x56411f81eb0212 0x4c417782f3053e) (w 0x29d60cc8da28263 0xacc4c385ed0261 0x29d22f6c44f0263 0x246417782f3031a))) (q (q (w 0x4c64c381310bda 0x1fbc3f38c8b1639 0x246624d8b688bdb 0x1f843ee8515162d) (w 0xaca53ac7df0fca 0x113c4cfc131133e 0x664098899f14be 0x1b92098c71f130e)) (q (w 0x4c64a3813104ca 0x4c416a8a230dc9 0x4c638f8429128e 0x320a227c49b0d59) (w 0x251e42385610402 0x118e0a2816508c5 0x26fa2bdc2bd0af5 0xacc07f870304ca)))) (q (q (q (w 0x2912098c71f0262 0x49448d4987830e 0x267e54b85d89237 0x118e4f0859108c5) (w 0x297e37983930f75 0x4c253dcbd10f71 0x2a0e16f8035169e 0x279254cca330b91)) (q (w 0x21ee43d82f315b6 0x29aa4f2c55f0a11 0x2052535ca990332 0x10143ac4a998a2a) (w 0x56452947598eb6 0xac400741f783ee 0x7dc42b42b1812e 0xac41d58a7f14a6))) (q (q (w 0x90412181fd070a 0x8646ef41f780fa 0x1f41208b4f040e 0x344442b420793da) (w 0x7dc10382ef05e6 0x157c61641f780fa 0x1922158c87b0182 0x1e7c38181eb055e)) (q (w 0x3c404d82410ec6 0x3c40fb82b1040e 0xd42158a6b00fa 0x133a0fbc13105be) (w 0x1c12103c1f704ca 0xac6384870f1a76 0x84e0ed821305e1 0x170c402854308f1)))))) (q (q (q (q (q (w 0xccc21b864b0c8a 0x84c0ca846d09e2 0x2f2461f884111a6 0x79451782470856) (w 0x12dc2af8b510757 0x99416f80351172 0x81c0fb826304ce 0x12f411a44cf8262)) (q (w 0x6640be42358aba 0x99c13184cf046a 0x4402a423583ee 0xeac2c8886c8023) (w 0x2d44437826704ca 0x4c410381f704c6 0x1e7448f8798840f 0x2f2410383ab8f2a))) (q (q (w 0x4c4215823516a2 0x7dc1338265048e 0x1e744c6879e840f 0xb4445a42358f36) (w 0x2d3c5e48234899f 0x4c416f80350856 0x7dc1338265048e 0xac3d741f7840e)) (q (w 0x12d453442078daa 0x192e20c878c8c8b 0x1b92005c3fd0015 0x1f4372485780fe) (w 0x22d6114895490db 0x33aa48ec5571239 0x157c65f495587fa 0x29ae2078cf093db)))) (q (q (q (w 0xae2556c40b16b9 0x106456842b98836 0x2aee2b48b4a9573 0xc42056c40d0159) (w 0x4a4497431182ee 0x2b1e0938cc2925f 0x3502068c27501a1 0x16845ca4acb8902)) (q (w 0x24460bb891095a3 0x177256bc12918fd 0x102466345dd84d6 0x2b8e1338aa295c3) (w 0x4ba070c40901c1 0x16644e5412f881e 0x102e2058ba6881f 0x2faa2eec1270bb9))) (q (q (w 0x10245f049cb84ba 0x20362cd880c8813 0xe72585c33b0645 0x284c17782f30576) (w 0x7dc58bca13182a 0x1e9c4a58806963b 0x17b43ef494b8f56 0x126c36745ed8fe2)) (q (w 0xd0e26d84d70686 0x1fc43dd8c8b0b89 0x28ec1754b298de6 0x6645388b3d857e) (w 0x14543564b4b83ee 0x1e643cf879b0936 0x21b2356c79d0f2e 0x1ab25a9c0f1160e))))) (q (q (q (q (w 0x2cf456486ad91a6 0xafc5a94b3d8856 0xa5e59e82ef052e 0x2cf615d865b0255) (w 0x15ec14b8a7f05e6 0xb7c01a81991696 0xa5e58e81f70262 0x2d2e0fb89bf14e1)) (q (w 0x32cc40288070f29 0x4441de886d0c72 0x1c0c1c8851506b2 0x1e643c7879f0f36) (w 0x2d4c04d88970f3a 0x23fa403c42b11a6 0x201c52782f30cb6 0x26fc5648b4b0af6))) (q (q (w 0xd40cc82970aca 0x2c740fb813105be 0x79a14bc1f71312 0xafc06982f1031e) (w 0x99412e8263016a 0x99458e81990b92 0x63e09881f7052e 0x196e5b1842b0d59)) (q (w 0x3cc069804905e1 0x63c32d80b5057e 0x7dc09882df006a 0x994133825d163a) (w 0x9942e84049852e 0x8dc078418f852e 0x15940c780b513c6 0x4c416f80350092)))) (q (q (q (w 0xa5c644829703ee 0x328a024ca8303ee 0x63e1608c73076a 0x7de131825d1aed) (w 0xbbc1788a7f031e 0x63e02481990582 0x2aca14bc44b0f29 0xbcc1c38bc900fa)) (q (w 0x17440f18762876b 0x4c44dc82f30366 0x4aa0c7c18f0092 0x63c131825d0bc2) (w 0x22dc095418f8092 0xb4c0738aa883c7 0x196e0b2846681cf 0xed65e482650769))) (q (q (w 0x23aa356c1df1789 0x5642d7480784ba 0x26e41798a110b92 0x23ae12383aa8b5f) (w 0x23ac5d88b490d51 0xbc40f3885f07a6 0x98c13285c905aa 0x155421583b50b5e)) (q (w 0xd40988049031e 0x1b0a1dac19905be 0x1ad409545af8676 0x201c1da86a9916e) (w 0x1ab409543b58092 0xed447fc5e111d7 0x63c5fe8049100e 0x4c60988b510092)))))))) (q (q (q (q (q (q (q (w 0x15ba0c7c49b0fa5 0x21f41f4853d1586 0x26f465b8255100a 0x1454157898d0d5e) (w 0xed6098879284ab 0x147428d82590681 0x14f42a184d709b6 0xd060e1886884b3)) (q (w 0x1be21f4ccbd0e51 0x15644c044d7872e 0x293e1e98bd893c7 0x2b4433b86ab1629) (w 0x9745bb46ab8936 0xbcc32e8a109507 0x2632559c19905de 0x2b0e372879d072e))) (q (q (w 0x2b0a58acaa105e1 0x1e7c3cd8ab3048e 0x51432d4ab38f1e 0x2aca32dc2f31422) (w 0x289e1da8199144e 0x2aa21d7c3af0885 0x28442d88ab382b2 0x2b0e0cc8a2705e6)) (q (w 0x26321b0c67906c1 0xa7c33cccb7171a 0xbc258ec1b305e2 0x2d2e1318aa1043e) (w 0x289c5a58c3f1629 0x289e56182630332 0x8d2561c8e11421 0x8d63c78247176e)))) (q (q (q (w 0x30fc38383e1196d 0xa7c3e087bf0f66 0x15ee2bd864c962b 0x15ea5a5c2bd11c5) (w 0x15ee5a586ad1826 0x1341794b53944e 0x1f413280c9105e 0x2d5e0528716809b)) (q (w 0x2d76155867d081d 0x2edc12a86bd0e05 0x1e743cc879f0ec6 0x6343cd878f0dca) (w 0x2d4c35682ef05e6 0x8d41da8a27009a 0x8d61da8a27009a 0x193235ec3e10e05))) (q (q (w 0x134007464d9826 0x1932026c6b50192 0x97416340c99426 0x1ad4513c2ef05e2) (w 0x2d8e1e983ae96a7 0x2d9e3f2846d1735 0x1e6a5b4c3ef075d 0xf4c3cf879d196e)) (q (w 0x134177829f075e 0x29ac5b38542875f 0x229c01587c1072e 0x132c33c86d70df2) (w 0x18943ce8c430666 0x1e6c404858f0d22 0xa7c0ca8c430696 0x97409581db05e2))))) (q (q (q (q (w 0x1ad402683af048e 0x2082026c3b5046a 0x2f24376806f183a 0x30ea11ac7b50e4e) (w 0x1cc21d7c8e9131a 0x1ed636a86f70202 0x26ba346c68d0e65 0x229e17782f104c6)) (q (w 0x229a4d7c06f1949 0x97413182f109ce 0x4043754b6785de 0x1c4a5bbc7250d92) (w 0x1bd43978b8d81f2 0x2e6e08086b8972b 0x32dc1f086fb0db2 0x1a343da8b77172a))) (q (q (w 0xafc15d88eb172b 0x1345b3829f057a 0x1f6c4698cb696cf 0x1f3a5cec7d90fae) (w 0x38653e873301c2 0xe1c07086bd0f21 0x1abc31789bd113e 0x1c5a070c8090d42)) (q (w 0x2e8e39986d701f6 0x3843d983e10e0d 0x1c4a070cba3196e 0x1cbc5d3c6d301f6) (w 0x1f346b38730975b 0x2eb407087bf0e2a 0x99450880d11746 0x6645ce89bd113e)))) (q (q (q (w 0x2d9c511829f057e 0xaf44758131009a 0x3465b38a230576 0x111c070c333081d) (w 0xe1c5da838b0552 0x1be2475c98d0cf2 0x2d9e39986d70202 0x4043634b9d91d6)) (q (w 0x1b4a391c6e90e46 0x2e7437a872f0202 0x4ac0ec87b50e46 0x98c12e81b31652) (w 0x34417782f1048e 0x1a4433b8131046a 0x284211ac04d1012 0xd740cc82f31566))) (q (q (w 0x3445ca82cd05a2 0x1c8e11a829f009a 0x1b925cacb63196d 0x18bc38f8791135e) (w 0x1e6c58a879d0d5e 0x13411a87230d5a 0x16c451982dc846b 0xbbc179818d0332)) (q (w 0x346068823504ca 0x1e443cf86bd196d 0x1ab43ce85c7053e 0xbbc179818d01a2) (w 0x3463cd823504ca 0x1cca11ac9a50db5 0x98c55045c78d02 0x1c42340c2ef05e2)))))) (q (q (q (q (q (w 0x171a35ec72d01f2 0xa7c15f8235172a 0xed402687b5114e 0xfbc1e6457b8af6) (w 0x15ee2bd879a879b 0xf4c3cf8cb70f39 0xa7c2b38723878e 0x15ec3cd826505de)) (q (w 0xaa4070457b81a2 0x1ba43b384470736 0x19e44c688eb070e 0x91c0d98b2916ce) (w 0x1a4433b82ef05e2 0xf1a070c7b51012 0x56416e829107de 0xbcc508818d0b62))) (q (q (w 0xed407080d10332 0x1a32154c04d0af6 0x9741ae867905a2 0x38414f82a9048e) (w 0x1342bd83b50f6a 0xaa614f8b9481c3 0x1be409582cd0b8d 0x1a32154c18d0552)) (q (w 0x91c1ae867913ce 0xa7c154897105e6 0x1ab402683b50156 0x1c4a055c79d01c2) (w 0x1bd439780f916d2 0x34409880ab0fae 0xa4439140ab809a 0xa7c0f385b102b2)))) (q (q (q (w 0x99417782f3031a 0xb3405e83c881c3 0x1a8453e83d3177a 0x384356879f053e) (w 0x15ec40480d10332 0x99417982ef009a 0x2ae3cd879d0156 0x1c7c068c0f90dc9)) (q (w 0x13438f40e18e06 0x8d407c8b9a8553 0x30fc2bdc04d046b 0x2ac0f286b50552) (w 0xaa22e3c0ab16a6 0x133c621834b0af6 0x171c4b882f306ba 0xaa605581310f26))) (q (q (w 0x3a446182fb014d 0x1d8c3c7878d0bf6 0x96c199834517ba 0x14f41e98157088a) (w 0x2e9c28a8cb7131a 0x3c04c83870f3e 0x8241118d1100d6 0x23416f822905ba)) (q (w 0x18bc40486911486 0x17042c786250d5e 0xbcc0c68b7d1042 0x4c43c9871f0d6a) (w 0xaa413282ef053e 0xbbc61f804d0156 0x2ac35a82a904ca 0xd2c621400f8f3a))))) (q (q (q (q (w 0x29e0c68b3c809b 0x2ae093816515c5 0x34d20abc8a505b9 0x29c5088157132e) (w 0xbcc0558a7f031a 0x55e007819904ce 0x85c1128acb0a9d 0x11ec51f425b84ce)) (q (w 0x2ac0ab825b15c6 0x99c53f82f3014e 0x136a007c199001e 0x1e5419988150a6e) (w 0x310c5db83ab0f32 0x202433b878f0f3a 0x55e022882e8157 0x1cb2154c1b30155))) (q (q (w 0xb7e36886f30202 0xbbc1608ab305e5 0x24e229bc00f100e 0x335a2bdc55907da) (w 0x14de00782ef0a6e 0x34622e3c3f30e05 0xf8c05545fb8a5a 0x24bc2968b0f0b22)) (q (w 0x9940d987930256 0x14dc13182f10262 0x98c66b800f100e 0x201c354800f0a6e) (w 0xb0407340ab801e 0x2ac1338a7f05e6 0xf8a007c00f100e 0xc4c17a40ab8986)))) (q (q (q (w 0x126c4ac848f000a 0x11cc19f885c800b 0x203428e851b08ea 0x1afc3b785c504b2) (w 0x1dcc3ba8771176a 0x1a4433b87670dc2 0x146c00240e79012 0x30ec23a846f08e6)) (q (w 0x202433b88e9101e 0x163c43289bd0cca 0x1be4199880c84b3 0x9641c38397088e) (w 0x126c22a8ce485eb 0x212417a87f90fc6 0x26f433288090cee 0x1f741cb891e85eb))) (q (q (w 0xbd617a87eb0de2 0x1ee4189c49b15a1 0xbd43e087bf0f6e 0x2d6a17ac8090cee) (w 0x126c6728829104e 0xe5c54088e887c7 0xac3d884c30f82 0x19dc1f186f90dae)) (q (w 0x26f433288090d42 0x163c432819f08a6 0x81a22ac849025a 0x21940cf84550156) (w 0xcfc30b40ab8b1e 0x11d42398123081e 0x1714474851d0a36 0x1ee436786f1072e))))))) (q (q (q (q (q (q (w 0xbd405587eb0fda 0x202434886770452 0x115c18182fe8157 0x54c09183770c3a) (w 0x1474035802b0046 0x239c0cf884911d2 0xb7c36883970b8a 0x1fc43f987bb0de6)) (q (w 0x18bc43280e70156 0x1abc2c785d90d22 0x320437340239012 0x29aa055c6b70dde) (w 0x2a9c62240e7867a 0x304c0bf81d90046 0x32243c981b309ee 0xbc4177824704ca))) (q (q (w 0x289c098800f07ce 0x251c50642df87ce 0xcfe1998c4285ff 0xb7c17482ff0ec5) (w 0xa7c4cf8199001e 0xbfe16f82e90366 0xbfc1798c890ec5 0x115412c440f801e)) (q (w 0x8c3ec87d3164e 0x2c9c33d40238452 0xbd43e887d90fa6 0x2d7419989a685eb) (w 0x1bc42e2851d0a36 0x1a4433b83e30f72 0x26f433288090d42 0x115e437847888ab)))) (q (q (q (w 0xbd617a845308a9 0x26c00e80f30e65 0x1c5c144819f01f2 0xbd422b44558df2) (w 0x13dc09882290046 0x11540c9817f048e 0x21941318c1305a2 0x103c4de88530b1e)) (q (w 0xbcc132800f1912 0x8e16f829f05fe 0x67c04d8a471655 0x304c16880230512) (w 0x26f44298263053e 0x3224207858f10ca 0x3c16f82ff05e6 0xa244138ac48047))) (q (q (w 0x1a843cb849b128a 0xbd64de88531012 0x2514144820f1589 0xbd43e086f90b8a) (w 0x8a40de81b70f3a 0x994123829f09ee 0x26f442988090d22 0x1e6400782df05e6)) (q (w 0x8e17f840f0046 0x8a0dbc0a51021 0x185a011c00f140e 0x267a091c12307d6) (w 0xb7c17981b3053e 0x16442bc41bd881e 0x12c44a288cf03d6 0xbfe2c889e085eb))))) (q (q (q (q (w 0xa7c17a8195119e 0x8c35a800f10e6 0xb7c0de82e9081e 0x218c0978da485eb) (w 0x21940cf8a9b0e9e 0x1bc2097c58f0c4a 0x1ada1f5c7b9072e 0x218c0fc83970376)) (q (w 0x4bc1078a9b00c2 0x110c1e983eb128a 0x11b4474853f070e 0x5fc267821308f2) (w 0x310c19983450256 0x12dc2af8793009a 0x1a4442982f51172 0x4c41148809137a))) (q (q (w 0x1ad4421829f09ee 0x3c01188730332 0x99412e8247081e 0x1d8a011c2df037a) (w 0xb0414f804d928a 0xbcc0ac89cf03d6 0x4be011826305de 0x64640382c10321)) (q (w 0x6ee011812f0ec6 0x4c417882a90f25 0x7e20dec2ef04ca 0xef43d0820d06b6) (w 0x26c20589c11536 0x2c8429f80f302a6 0x212400e82070e9e 0x227c4048691033e)))) (q (q (q (w 0x54e2c78865137a 0x54c3f583eb101d 0x76442f83d307da 0x6f45d8812b02fe) (w 0x4c411487930376 0x91c097880709ee 0x144c0d982ef04ca 0x3c2aa82f1161e)) (q (w 0x201c0978c2b0046 0x2ac37941538046 0x1c3405287c48157 0x1e9c58686e68377) (w 0x39a0dec7ab0f5e 0x1fc43f186d5040e 0x7e42e280aa83f3 0x32543db40ab837a))) (q (q (w 0x189405587bf0f76 0x20242c786770d22 0x6640f3891d0a26 0x91c13284e70366) (w 0x2a9c40382ef05e2 0x8c0078153155e 0x201c0978c2b025e 0x8c40386a90046)) (q (w 0x51c2628c32801f 0x1f5454c87d08047 0x1daa055c7db0fae 0x1e52097c7670722) (w 0xebc62d41538626 0xe5c37741bd91d2 0xabc53a41e78f6e 0x135c3e041f98fca)))))) (q (q (q (q (q (w 0x1bd462b86f8840f 0xabc351420d8db2 0x8341cb87c10e0e 0x136c199844107a6) (w 0x11bc40486770d42 0x262c39b420d870e 0xabc36c420f896e 0x1d9a16fcbb5072e)) (q (w 0xb7e16f8707055e 0x73417acc1305dd 0xebe0e68c6f038e 0xbc417982bd06b9) (w 0x1cdc1d7840f92e2 0x73460943af801e 0x17240554455838e 0x2ac2e487d88157))) (q (q (w 0x8a055cbc903a6 0x1f43094457839a 0x99417782dd1a22 0x74c0e384570156) (w 0xe4440a40ab9a06 0x1e4c3ce89090f2a 0x11e622b878f0f32 0xbc417982d106b9)) (q (w 0xebc055847912e2 0x283a055c00f0e6e 0x29f219fc46f067e 0x110c3f787f307a6) (w 0xcfa106c387041a 0x2d8c53e433f9012 0x1a8419f87ef0fe6 0x1154177829f1012)))) (q (q (q (w 0xcfe055800f0e6e 0x1bbc38682550ed9 0xcfc3f287e10fbe 0xebc007873708ae) (w 0x8345da86a284ab 0x1a941c3844307a6 0x6cc055825503ce 0x115c22a82ef053e)) (q (w 0x1e7400783af0e6e 0x73422a82ef187e 0x252a106c00f0e6e 0x283c59183330656) (w 0x20245b586770d22 0x1e543cc846f102a 0x88c3058bdb070e 0x74c0e681b305ba))) (q (q (w 0x88e13282ef038e 0x1e544848d370f35 0x88c1668799110a 0xebc39b84570156) (w 0x994177829f001e 0x232a055c79d041a 0x30e417941bd837a 0x4aa055c0ab041b)) (q (w 0x1cdc0ea822392e2 0x76c59c42558d6a 0x3c0558255067f 0x27c44e58a408157) (w 0x8042b08737190e 0x285c5278952875f 0x11e62608aa488ab 0x81c1c382df08a9))))) (q (q (q (q (w 0x81e48f846f07d6 0x135216fc2251899 0x19f414f895311aa 0x1a4c34c82f110fa) (w 0x126c33d85430366 0x11bc1a1445588de 0x6cc0e987930f2a 0x247c3ca434385e6)) (q (w 0x202433b8343048e 0x3c39b879d1792 0x1b5c43d87168687 0x247c08d8111048e) (w 0x1fe43ed87e50df2 0x3c39b84790686 0xd0e3cc8bc90156 0xaa61a182a905e5))) (q (q (w 0x4ac560817f0245 0x146c3b6870d1562 0x247c23a84730a3a 0x97413185430a82) (w 0x1a8434882a9048e 0x2ac00783af1012 0x323428983ca8247 0xabc560856f07a6)) (q (w 0x1dcc3f587150936 0x91c10381e682ff 0x11e40bf82a90246 0x26f442988090d42) (w 0x2ac00783af0e6e 0x91c10341238686 0x48c3fc87e50552 0x1cdc40486a108f2)))) (q (q (q (w 0xd0c055800f075e 0x6cc0a987968247 0xccc50b415385e6 0x247c1c383eb088e) (w 0x54c123879508de 0x22120bfc8090cee 0x91c17982ef059a 0x1be461d839711d2)) (q (w 0x48c3ce817f0f82 0x2ac007873708f2 0xb4443a41238686 0x1e620f3c12b02ff) (w 0x2cdc17841238246 0xb7c177420788ae 0x19f40a942a984ca 0x22143cc879d0556))) (q (q (w 0x48c13282f30552 0xebc39b8479040e 0x2732091c0ab001e 0x8042b08c870976) (w 0x62c48241539346 0x54c39b82a982f6 0x2ac0918873001e 0x2ae091800f041e)) (q (w 0x1f643ed86ab0fa5 0x48e3eb87d50fa2 0x83e568849b0f2d 0x24641998b851029) (w 0xb7e2378ad109b6 0x1a321a1c6bd0de5 0x6cc53a834305be 0x1a8433b82ef053e))))))))) (q (q (q (q (q (q (q (q (w 0x2ac5a7879d1012 0xb7e0d981310246 0x2db21d7cab70991 0xe1c1d785970ace) (w 0x4c409180ab037a 0xb7c3ce82470366 0x126c22586628247 0x1cec3a0873d08de)) (q (w 0xb7e39f87430e8a 0xdf41c381bd0f39 0x48c15f82ef048e 0x103c05581b305be) (w 0xb7e07c870a8247 0x25d415d865d0255 0x48c0fb82f305de 0x7346a44123908a))) (q (q (w 0x305c11f41f794e6 0x7dc17682bb051a 0x48c636812314e6 0x1e5c18987988247) (w 0x14fa0fbc1b30f2a 0x1a443cc890918ce 0x130453443139012 0x2ac4d88122875f)) (q (w 0x313c09389fc8247 0x7da1e5c2f305de 0x66444287991a0e 0x1db40fc870c83ef) (w 0x1fdc22587ec83f3 0x83e237820f08b6 0x34d453a812d0686 0x2d3c177829f059a)))) (q (q (q (w 0x1abc33b86a10cae 0xf2c0d981f71012 0xd0e3ce80ab0246 0x17b21f5c44b15d1) (w 0x240432b81f9041e 0x26f435786770d42 0x6cc0fb8ad91012 0x90c0968c7503d6)) (q (w 0xbcc1e583430102 0x7e63ce81230156 0x6f41c3837d0155 0x6f63fa81f9048e) (w 0x2b440fcc1b305e5 0x7e4302420f8936 0x83c3cb41f98eea 0x202433b85d903f2))) (q (q (w 0x20c080873283f3 0x379c36b82410df2 0xbcc0fb81d303fa 0x20c080872a8687) (w 0x379c53782410de2 0x6cc0fb81d303fa 0x1cdc1a1820f05e6 0x2ac404867703f2)) (q (w 0x1e643ca81bd0246 0x111c0c787da83f3 0x2b4426d83870666 0x202433b846f123e) (w 0xe6c0908004831f 0x1bbc12c83e30742 0x63c3f2876d0fba 0x17ac33b86a10cca))))) (q (q (q (q (w 0x4c42ec8809137a 0x48c11481f70e6e 0x97412381bd09ee 0x160fc81b304ca) (w 0xa7c4a9842d0f25 0xe1c19982f1088e 0x202448f8a170d42 0x11bc00281f9048e)) (q (w 0x1e643ca879f0f2e 0x6944b740058f3a 0x6340ac82dd042e 0x48c17782f3061e) (w 0x25d44b982dc8243 0x48423c82ef146a 0xc4a090c0050246 0x281c090818f848e))) (q (q (w 0x49c69e4121800a 0xb344418c4e837b 0x48c09082ef05e6 0x1e740028a07031e) (w 0x48613188e0800b 0x48e4d184c5128d 0x20441e987e911a5 0x1dac39387d3013a)) (q (w 0xf840db418f8e16 0x1c6c39586fb0e4a 0x4ac0ef865a836f 0xbcc0c680050576) (w 0x2e3437a41f785de 0x4b4424873683f3 0xbcc0d981f7061e 0xd4422341f785de)))) (q (q (q (w 0x83e3ea88cb070e 0x27412cc03711e1 0x1c0c3c68763055e 0x8e423343138366) (w 0xd0e1318487070a 0x121cdc9f51535 0x7de05581f70686 0x2ae20dbc1b70e59)) (q (w 0x63c3ea434387f2 0x3e4370418f8fb6 0x3e412c86e68743 0x1c4212cc3a1013a) (w 0x2a5c33682b10936 0x6dc12c86ff0e1e 0x1ec404e85d684b3 0x9643ba87170e66))) (q (q (w 0x2794035818f0686 0x379c11285b10482 0x6cc0c682dd03fa 0x2d3c17782f3053e) (w 0x63e39b8131155e 0x130c23482391351 0x2e8c11a81b68473 0xac62af882484b3)) (q (w 0x21040c980470021 0x9940db831305e2 0x964346873704c6 0x2d3c24382390562) (w 0x48c0c7826504c6 0x1405581f7155e 0xbc414a821e831f 0x63c64c845705e6)))))) (q (q (q (q (q (w 0x1fec679418f800a 0x1f4c3d287d50d96 0x22a415f8680836f 0xafc177825d04c6) (w 0x70c36941f7831e 0x6dc2f4821f963a 0x1b5a0dbc7370262 0x2c8410781b70682)) (q (w 0x2ac5a781311162 0x7dc56182470e6e 0x1fec43441b7800a 0x87c0d042398e6e) (w 0x91c11c8c33025a 0x1cdc09881211586 0x91c09885e7041e 0x6dc4588b21097a))) (q (q (w 0x7dc5a787371586 0x9945b380ab000a 0x2ac0028b4f1586 0x265c18741b783ee) (w 0x48460982ef05e6 0x279c0fb8737000a 0x28420dbc18f036e 0x23ea0fbc2f308c6)) (q (w 0x98c4f083850b22 0x7de00280ab03ee 0x1ab44f38c131149 0x31540c781b703ee) (w 0xe941c04005800a 0x16002879c831f 0x6de3a281310fb5 0x2b6a0fbcb170009)))) (q (q (q (w 0x1274381420f84ba 0x1c7c2ec85c30ec6 0x1a340fb80ab1332 0x1cdc4cc83b5031e) (w 0x28fa10fc0ab03ee 0x7dc60982ef059a 0x1435a821f099e 0x8e60d98ae6843f)) (q (w 0xabc04e8a9b0ed5 0x1dac0db87270e16 0x32204ec7370262 0x63c11a40c9920e) (w 0x65c42042598e3e 0xd2c17989a709e2 0x96425b8a2f03ca 0x32404e8197831e))) (q (q (w 0x2ac10f8b4f120e 0x83c095409d800a 0x27412cc4cf0193 0x276002821f120e) (w 0x7ac0528bbf0f85 0x1c2c15789451536 0x1cdc098876b036e 0x49c131891a843f)) (q (w 0x1c9415785b6852b 0x8d438d86fb0e66 0x2e840ca88408563 0x28bc0f2834b05e6) (w 0x213410f818f0562 0x140a986b516a2 0xe6a0a9c0ab013a 0x3c4473809b0366))))) (q (q (q (q (w 0x54a10fc5d90106 0x54e00286b504b2 0x2a4c66e86970c25 0x1f0c46988c9055e) (w 0x6dc393870b0fa6 0x6de39b81310ed6 0x1bec36d810d0d75 0x65c0db4235846a)) (q (w 0x12dc62388731286 0x48c4a18b4f04b2 0x2744398153096e 0x303204ec0050156) (w 0xa5461140ab892a 0x165c24a81d50976 0x75425d8295119e 0x48e002809d03ee))) (q (q (w 0x4aa0a9c2630379 0x48c15484a9115e 0x12ec0fb8153119e 0x48e002809d03aa) (w 0x48c23c89a30551 0x262c002809d0976 0x16002809d0976 0x2a0c17782631b8d)) (q (w 0x2764c480050582 0x24fc0ea8b451821 0xef427c853e8247 0x1e44668846f13b2) (w 0x1e543ce879b0e3e 0xfb41f987630f32 0x20143c985fb07a6 0x1764357863d0b86)))) (q (q (q (w 0x313c12382e91042 0x4c400288071332 0x65e04e8737001e 0xbcc16a826501c1) (w 0x140cb82f11332 0x65e04e8737001e 0x25ba070c18f01c1 0x8dc1c2418f93e6)) (q (w 0x7de2aa8980836f 0x141a12ccb4f001d 0x7ac02642958b02 0xbbc179829f031e) (w 0x6dc288404d813a 0x1cdc007804d0aaa 0x1dca026c005032e 0x734179412f825e))) (q (q (w 0x6de403812a832f 0x1345e3800510ee 0xaa65e3812a809b 0x1e32158c3b50e6d) (w 0x1e4418482e992d2 0x123424884990af6 0x1e5c3ca879b0896 0x7dc6684313926a)) (q (w 0xbc414f82d50512 0x1e3401b819f0366 0x1c7c18988ed0972 0x87c2f585c30cca) (w 0xac43b185d9137a 0x2740028737001e 0xa4441b41f7809a 0x48c131814102f6))))))) (q (q (q (q (q (q (w 0x2d1460488ed0256 0x1340fb81d50976 0x642026c005013a 0x27616082ef04c6) (w 0xbc2091c2590e6d 0x6461f982d50bf6 0x3820fbc2d319dd 0x201c15881230322)) (q (w 0x48e0028737001e 0x111417889410b11 0x2d3c07083f305aa 0x1cdc00781230aaa) (w 0x1402689210562 0x2f0c0a98022801f 0x13400784c511da 0x201c0f1400f800a))) (q (q (w 0x1425b88ed120e 0x1c72002c04d001e 0x1b02007c0310142 0x363c0d1404d8236) (w 0x47c5af40a1833a 0x47437240e18eee 0x1b820c8c7770247 0x3d20f1c761023a)) (q (w 0x1c7a10fc07d01c2 0x1e5212cc7770216 0xa460e084351032 0x642158c0050eed) (w 0x48c158421f843e 0xd06040878e8627 0x42c1898c4b0e3d 0x1f438f43138562)))) (q (q (q (w 0xe0605a87028687 0x45c08583130e3e 0x13437142b18562 0x4e609c871c809b) (w 0x1cda1cdc3410dc9 0xd0c37242918522 0x68411e82868687 0xce42f585c311fa)) (q (w 0x20642ec824705c2 0x42c08f81c1123e 0x26c07a8795003a 0x1c7c085811d0686) (w 0x1ddc08587370522 0x1e6400282b10626 0xa1e2638330847b 0x4e408b810b0df5))) (q (q (w 0x1de408587208273 0x1df463187788523 0x87c12c42b18f06 0x87e3ce823d000a) (w 0x1e3211ec3591a59 0x155c41b43138656 0xe8612b85c48687 0x1ada1dac21b1599)) (q (w 0x1c821e5c11f023a 0x7a21f1c72b0816 0xdbc27e41e982c2 0x104c3d3436986d2) (w 0x104c3d5436f8e52 0xff444d440f8e5a 0x1e7c515879688af 0x1c0a22dc58d0f32))))) (q (q (q (q (w 0xec05b86c30226 0x1ddc20383fd07a2 0x21ac438855f12aa 0xf1c1f780bc8077) (w 0x101c1fe808312ae 0xff41c289890abe 0x1c7c209878c88c7 0x1ccc20987b088e7)) (q (w 0xee231803a88eb 0x103638f840d0f21 0xe1401d85ff0106 0xee01d85ff07fa) (w 0x118e2068983080d 0x1a9c40289c90a79 0x1276237858d07fa 0x127422d83d31309))) (q (q (w 0x116e3cc879f0a2a 0x116c3ce83a314cd 0xec203879b0f2a 0x116e206846310e2) (w 0x62c1e383ed0965 0xff423984bf092e 0x116e206845b080e 0x1ea2231c4130f59)) (q (w 0x1cba209c72b0826 0xff4195446388c6 0x1b0a254c591093b 0xd1c38f86e50202) (w 0x116c20383a50952 0x21c41fe837d10e2 0x198418e878c8953 0x145422583870ffe)))) (q (q (q (w 0x118c23a88c106fa 0x12a41b7840f0826 0x158c01d83fd10e2 0x21c218ec45b0ab2) (w 0xc7420383fd12fe 0x15644c1431d881a 0x1ac2206c40706df 0x15b4237844b06d2)) (q (w 0x1e543cd85150936 0x1e643c7879d0f2e 0x224a1b4c58d0f3e 0x26142b385bf17e2) (w 0x103e18e83170076 0x254c209cd3f0d41 0x1e5c4aa8777056a 0x104c560445b95e2))) (q (q (w 0x112c22d85670ec6 0x1e543cd87030936 0x16343cf87990f2e 0x101c1f783d315e2) (w 0xc7401d840f0827 0xff45a7886b081a 0x2cbc2ff803b863a 0xee01d8b19063a)) (q (w 0xee01d8969080d 0xec239431d90d6 0xee18e836718be 0xc7601d84c30939) (w 0xc74239440d90d6 0xc76206836718be 0xc74203834508e5 0x22c41d18ab6881b)))))) (q (q (q (q (q (w 0x11cc01d840d080e 0x103e40f8958881b 0x2d44206c40d10e1 0x103a231c86b08b7) (w 0x1e5c361812d0386 0x259c3cf87990e6e 0xd1c1a2833308d6 0x103422b831d080e)) (q (w 0x158c01d84630986 0xec231840702c6 0xf142df80f08077 0x116c01d85fe82c7) (w 0xc7646f893a8077 0x101c01d80850c81 0xdf44388407074a 0x16d2206c87107fa))) (q (q (w 0xe8c3ce440f916a 0x116e1fe837c88af 0x118e20383fd0889 0x1e52239c03b0e95) (w 0x1e643cb879f08aa 0x3c403585ef0d3a 0xff42dd8955078a 0xfb41c3840d0b1a)) (q (w 0x115c1d286e504a6 0x43c38143c5880e 0x11d6203845587de 0x1ddc4aa85630789) (w 0xe94372840d08ea 0x118c239897b080e 0xe121e2c86b08b6 0x116e20683fd0b7e)))) (q (q (q (w 0x11ce2ff8463878a 0xbfc23ac49d0789 0x11141e9836885ff 0x12e426184bf05fe) (w 0xf1420383fd08ea 0x101c1fe89e308c6 0x2ec57942ff88e6 0xda60e28c9c8177)) (q (w 0x23e21e2c2b512a5 0xe8c2ff413b8276 0xbfc20383fd088e 0x111c1d1886a88c7) (w 0xbfe20382ff07fa 0x130c1e880bb0825 0xec19589690b22 0xff422283ed081a))) (q (q (w 0x2ee23182ff080e 0x25ea17fc12d1605 0x104e58c878f08b6 0x2ec231c3450f31) (w 0xccc3294473880e 0x1d2c361844b0176 0x1cdc3cb879b0f2a 0x103401d89670f3a)) (q (w 0x11d605d8407068e 0x240a24ec84d0825 0x215c28a81f304a6 0x1d8c3a5838700d6) (w 0xdf43ce83850f36 0x103401d858d07fa 0xf1a254c4130ace 0xff4254837d087e))))) (q (q (q (q (w 0x127420980bb080e 0x2364420449d8f3e 0x1272254c2f305e2 0x104c20383fd13c6) (w 0xff44bf8406893b 0xff44bf849c8993 0xad41b4449d880e 0xda624e886a856b)) (q (w 0xd842dd8c490f35 0x1cdc15a81c30eee 0x1e7c3cb86c30e06 0xccc20689670f3a) (w 0xd1c1f783ed07a6 0x104c1b483450f32 0xda215ac0bb080e 0xd8605d840708c6))) (q (q (w 0xec4b3892508e9 0x16441b08369081a 0xff41e384130abe 0x58a15ac2b50826) (w 0x1b0a0b1c40d07fa 0xda41a386e50232 0x104a1b0c4070176 0x7440e416382c6)) (q (w 0x1cdc19886c30386 0xff44b3879f0f2e 0x2ec1a38333081a 0x16ec1b48473080e) (w 0xd8620683610eee 0x104c2b38ac90819 0xdbc1b0446387fa 0x20421b0c413080e)))) (q (q (q (w 0xf443b187030136 0xfb41e9879f0f2e 0x11cc231841307de 0xea4221836902c6) (w 0x101c1b083fd056a 0x1b9422a897a82c7 0x7544b142b5880e 0x1ddc2dd84a90c0e)) (q (w 0x25ec2b183ef056a 0x101c0b1840d0076 0xec264886a8077 0x58c2b183c68077) (w 0xee01d83fd12f6 0x10341fe8ac912f5 0xee0b1803b0aca 0xea15aca951631))) (q (q (w 0x2a5458c878f08b6 0x101c01d834502c6 0x1fc1bf403b8176 0x103420383fd074a) (w 0xd86435803b8076 0xd1415a803b0f1d 0x58c05d840706c2 0xda458d81628077)) (q (w 0x1d2201dc4070076 0x16643f940bb922e 0x102c3e741638b42 0x1f3a15ac7ed0f62) (w 0x166c3f8436196ae 0x3f435c43698b32 0x2bc1de436f820e 0x33a4393437f8076)))))))) (q (q (q (q (q (q (w 0x1e921fec6950dda 0x42c3c142918522 0x42c3be44078fa6 0x1b2408f877c881b) (w 0x103620687248827 0x1c7222ac9f712a5 0x116e38086e301f2 0x2a4a231c1030db1)) (q (w 0xc2401d80a5055e 0x126c4ae82aa88e7 0x2bec3be44758076 0x1e0c08e86f0893b) (w 0x13261388ada8953 0x222ac45512b1 0xcec58589fb0042 0x94c2f740018076))) (q (q (w 0x1c7c08187768043 0xec041800509af 0x8434e83aa8107 0x1b94041874b04a6) (w 0x10fc1d183a50b32 0xfd422b838700d6 0x15743cf837d070a 0xec2c985910aaa)) (q (w 0xec6d08cb88043 0x139e25d85968107 0xf2c37681190d95 0x146e0f08b868797) (w 0x147601d81371bc5 0x20a23ac30908e9 0x285a041c2af014a 0xce4202844f0a6a)))) (q (q (q (w 0x2e2439645358076 0x9dc34d8b868a6f 0x58e0b187f88a7b 0x1b0a231c0fd08c5) (w 0x9d40cb45418056 0x12a625487d28a87 0x1dfc38580fd0e4d 0x75c0d841398272)) (q (w 0x15be0e082e68adb 0x1361e5804d0efd 0x1b0a1b9c3730f25 0xe9406843cb81f6) (w 0xfdc381841706fa 0x15e61b38c5f0e3e 0xfd42bdc41712fd 0x170c145458d93c2))) (q (q (w 0x125c3cb840b0c7e 0x148c1f989df0b2a 0x2bc2bc858d0afa 0x141c62f81eb0e3e) (w 0x1e443c68af30a22 0x841e983670506 0x1b6c08786fa8517 0x58a22dc45b08c6)) (q (w 0x3e4373416386d2 0x3e439844638e0a 0x1c822bcc6f70e2a 0x1d222dac705143e) (w 0x16de59a87810a3a 0x12862508d6b0fb5 0x16ee37d81130d75 0xb1a2dfc03b131d))))) (q (q (q (q (w 0x58453b45c583c2 0x179e1d883828baf 0xec3088d99101d 0x1ddc49885a50bd3) (w 0x14440f589890e96 0x17b63ce85070a26 0x26fa2f7c3a512f9 0x17bc1fb83b10122)) (q (w 0x26e2048c37d070a 0x168c2f485ef848e 0x24420b879307ee 0x1604291879d0bda) (w 0x141c3a581eb0a26 0x163429d89890a22 0x86010828b0ec6 0x2461a5836f0b75))) (q (q (w 0xefa074c03b01d1 0xec1de428b8076 0xeee01d83ba86df 0xdda1dec03b086d) (w 0xec1bc43778076 0xdd601d837486f3 0xc8a1dfc03b0781 0xec19243238076)) (q (w 0xc8601d8320864b 0x2632193c03b064d 0xec30843c18076 0x14ee01d89c2886f) (w 0x203a2c0c03b1011 0xec2ec458d8076 0x176601d86ae8b77 0x20822f6c03b1379)))) (q (q (q (w 0xec2c745fb8076 0x17fe01d89ac8b1f 0x2702302c03b0c55 0xec34f460b8076) (w 0x187601d8b308c23 0x2ad2315c03b1451 0xec50b46418076 0x196e01d88128ca7)) (q (w 0x32da32ec03b14b9 0xec32446618076 0xaae01d82aa8c93 0x2122331c03b10a9) (w 0xec54d466d8076 0x19ee01d8daa8cf3 0x37da01ac03b0069 0xec09846818076))) (q (q (w 0x12601d80488263 0x113a346c03b123d 0xec585444f8076 0xeae01d83aa8d27) (w 0x1234ac03b11d1 0xec15840058076 0xee01d821e8563 0x2a7210fc63d0bf5)) (q (w 0x9dc55146978902 0x1a660bb81270902 0xdda34eca610a9d 0x103c38c469f8c66) (w 0x76c179440f99be 0x1432352c2670d47 0x153c24086a50e8e 0x285422246a584ce)))))) (q (q (q (q (q (w 0x1434415854f0b26 0x1a9628385610d4a 0x1a9e3cf859f0eed 0x1a9a352cbfd0d4a) (w 0x1a9a1cec817073a 0x16442ae839d1102 0x15242a2852517fa 0x10f42cb439d8d4a)) (q (w 0x138c17946a99342 0x1aa42ca86a7088a 0x1a942a4854517fa 0x139c4f444e3873a) (w 0x1714279843d05d6 0x138c25a86a70a22 0x14942a28549073a 0x141a1cecbfd0d4a))) (q (q (w 0x151c17944e39b86 0x149409581db0426 0x110a109c6970a0e 0x84e1ce82130b26) (w 0xe7410985950885 0x84c5fe86a68427 0xd843ba42138f36 0xbe41bc42b5856a)) (q (w 0x4ac26783f8873b 0x2ff43538d090d2e 0x165a2e2c79b0426 0x1e6c2e2855f082a) (w 0x2bcc13382f28b8b 0x1a5c09581db1426 0x1a9c2e285911a12 0x4aa2e2c79b17fa)))) (q (q (q (w 0x141c292854912ea 0x1e6c5fe86a70a36 0x309442c46978b8a 0xbbc0ed887905de) (w 0x26842a2854b05e6 0x16442ae85610a36 0x1e6c5fe86a70d2e 0x171610985c5087e)) (q (w 0xbc42a5819509e9 0x1a722a5c1db12ea 0x9c44b882ef09c2 0x1a6421f854b0256) (w 0x111a270c5c509ee 0x5dc270895f09be 0x31f42e284f7082a 0x2f605e83d089bf))) (q (q (w 0x138620a83c707de 0x137e20a84df0b2d 0x16d22a5cc6f1131 0x1e843d887a306b2) (w 0xc2457087b88b6b 0xbe450f870c8d2f 0xd641b385b5183e 0x1e3c20b837c8b6b)) (q (w 0x9f6110827c8d3b 0x2b7a352c5670b2d 0x2d407846a9895a 0x17ec32383bc8d57) (w 0x3a42ea85ba8c8f 0x1ac62e080e88d5f 0x1ff235ec87d0bd9 0x2a3c3be41c38386))))) (q (q (q (q (w 0xd601a877e8d83 0x8ca2dfc3590b7d 0x1ba62ca85bd15ca 0x1c062ca82f91625) (w 0x16542408b2d09e5 0x2bc04f82508e47 0x1cee1ac83be84a3 0x154239ec21d0b0d)) (q (w 0x1cfe2c985291a56 0x1d066bc83f31b99 0x1d0e3bb85a90f31 0xc243438461052d) (w 0x1e443c6879706b2 0x165424082130f1e 0x1e7420c8415082e 0x162424c85a5094e))) (q (q (w 0x84e2c985870a26 0x1e623a2ca8b06f1 0x1ddc2d487410426 0x25b2109cd7907e6) (w 0x10f44b0431d863a 0x1d0c3ce812b0e46 0x1c8e6bc87770b4a 0x29923a0c4150f21)) (q (w 0x120427684ef087a 0xb6409584818b2a 0x1d0c391879d0afe 0x1ddc2d2821305b2) (w 0x14a43ce42139af2 0xfcc10982d70b0e 0x1ddc2d28d790b26 0xb5e2d2879c8427)))) (q (q (q (w 0xd641df895d0c75 0x1d043cb863b8612 0x1264253878f0c96 0x1ddc16b85c5082e) (w 0x24dc09547239af2 0x1cfc095474f8b26 0x1aa239fc74f0872 0x1654240873f0122)) (q (w 0x1ddc10982d70836 0x27c3a040919af2 0x106c04887230e3e 0x24610987031af2) (w 0x1e5a240c44b1405 0x1e346d3879519a6 0x13b4236878f0f22 0x16241e9843b13d6))) (q (q (w 0x106420a84170b2a 0x12043cb46a98b26 0x1e5c04f863a8903 0x1c7c25384990e06) (w 0x106c16b85c50d52 0x18ee20b878e85af 0x18ec32582d70f21 0x1ddc6bc84150122)) (w 0x1ddc2d487990426 0x918d4e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,454634357984408866426618853557634712354833),(1,103375480398456633684475911),(2,1117014766332076160),(5,123160269013145),(7,105563720712289),(8,6494010602255776071820),(15,1139548710609158337),(16,1094496220117393614),(17,9150666051476381884584),(22,1080969473886650465),(24,105563317608479),(26,67708074011067850603102255),(29,74962256289212361784426593),(33,71938687118358557056286864),(36,9298028308491601190959),(38,123158188458128),(46,76473782579687913336307892),(47,86866720579599),(52,7969822201140479205512),(57,106115288670361),(61,12953551001),(65,619043466609161209578634305565),(72,14966849665),(74,828746454143238233),(78,139101174456503),(80,91281500304240868482998310),(81,9335137998014946607249),(83,76171513983568989845381297),(85,16846266554),(86,12765628834200420605963),(93,9150449851754151936057),(94,9224371956381058842780),(95,67405658070711260083896476),(100,869295344940548253),(104,10200801309),(105,6936786505969716887692),(106,990878240020267152),(110,66497856887841767810113680),(112,864787346394046561),(115,100949475365900790123339790),(116,1288046537603203086),(144,8929264569304701395113),(145,10201342017),(151,9150593984536695742522),(152,869295341987176495),(156,123158188507292),(157,255032272741467601822619418634),(159,62481180045575623294736281731837919280),(167,103915862761640),(169,8929093428670369226921),(171,8301962670360719704208),(177,138555110064257),(181,76171219038350535755800752),(187,139104932995265),(191,106114617548957),(199,8486331036855090684078),(200,12886147169),(203,106115221545129),(205,130845172359183),(218,106115422879897),(219,1139516820879147176),(220,13651108582384393183282),(221,8486484144393913065499),(222,8929061902373466005673),(225,1360149213027229713),(241,864793393237860410),(243,869293695874433181),(244,8855301948225745158288),(246,1121502422705209512),(248,17833685210871661313736710),(251,139101174341777),(252,1089956881932107807),(259,614090803668842158225796554927),(261,13355960682153648021583),(262,12953510064),(263,106115154485405),(271,2842752),(273,106114684649640),(277,869293695672983697),(278,16912490593),(282,86871888822416),(284,1360184405452513294),(286,111829881547431942942285874),(292,10469777473),(293,166037464145967),(296,58035412769258448464633883),(298,1085473625350701102),(300,12886196321),(301,75264524470952838343073969),(308,131957033582773),(311,10201341983),(318,9039769388963176186008),(323,122059683651726),(325,1558296054712582170),(328,1008919579114848334),(330,1139548160987472061),(331,126451555590243),(339,1085495067438088337),(340,869295345477476524),(341,28455182449),(342,16711688380),(344,856725237389638869256136818714),(345,10604445793),(346,7018337715373481954060030478090332),(347,37478951172067865624117276),(348,1085491220019667089),(355,1085473625149415592),(367,1008892084880662553),(369,1121529913448792245),(372,16175079502),(378,869298094457847976),(383,11437733490063571353655),(384,15571149023),(387,133606435250349),(390,133605629575350),(391,8929075414271926919334),(392,9335178534260957520045),(393,130856783577166),(396,9298140881440928964701),(398,287236849089221411937397956634),(400,1504246261309063238),(401,1504246261309063182),(402,1504246261309030414),(403,1504245711217672206),(406,13960339598),(407,106115489955993),(415,16174817453),(416,100615582834774),(417,139104396099819),(426,86871888822369),(430,869296445190471852),(431,9335174027359171215528),(432,9298140883638609731611),(433,2434173912501107104681488659439663),(436,136355549028477),(437,139101174456504),(439,1558296054712647706),(441,16644833409),(442,1540279456911474710),(443,1540279456911376406),(444,1540278906820018198),(447,12765561280206010277919),(448,102815008776220),(460,108203104088588605979025455),(461,100615448084504),(462,12618036865013211848726),(463,11437373169657520111647),(464,113643749955257344492838937),(469,9150666050922934370360),(471,129207515963567),(474,1139548159443640499),(477,1558296054712647754),(478,12987084341976316444752),(479,1558295504352788506),(480,563016481593032760),(482,114852565058373786924490781),(485,9663930397),(486,1013431976647418013),(493,1085473625686311080),(497,856725236946700783730016108570),(498,129204697292968),(499,106115490046121),(500,8486430102296889712670),(501,1914093070799691879),(510,123155906756752),(511,6774938898422957770335480774737990),(512,12765709902292852490266),(513,12618009843415447429145),(514,508960090381549647),(515,1053965470992777247),(516,34760233285634986286137366),(517,12765628834750780792858),(518,981890282487029850),(519,963870386419859479),(520,113260301246479),(521,981890281547505754),(532,10469777439),(537,15033680028),(539,576491542320398358),(551,4722929496602325114972),(554,940945658153299779342303985744),(555,123709622509688),(557,105563720745112),(561,927827295346475039),(569,37782879880570134352846877),(570,563012083009675343),(571,869295895233306792),(572,133606435176623),(576,4746368604899398270307625645785167),(590,981890282084376666),(591,76171292757748094084677788),(592,138554573062273),(593,16309280885),(596,1053965470993154154),(612,136902151151773),(615,132504104575133),(619,12886196249),(623,75567051289954250728677505),(624,1126023616599113886),(625,1126036812349145256),(627,137455128527023),(638,35063091988392191936053318),(642,138005152481459),(651,106115422920857),(652,139101174407321),(653,136905372475561),(654,576517380843626510),(655,15201166525826176221264),(656,921139219441970303187357958226),(666,316950433453541338961872126031),(667,8855491084563197567006),(669,4722911466257004249113),(670,136903694753961),(672,79170139185167),(673,106114617516185),(677,8892199941072773046440),(693,999895335215251601),(694,8892402596457726746766),(695,96718788444595699669467183),(700,1116979579476705400),(701,16711950551),(704,3383424),(710,576527280542253112),(711,3473536),(726,213856219643910),(727,79171347423311),(728,1080963428250927248),(729,13208332681419566997542),(730,3858371962191381063645832264262897345717919775),(731,569514684835354546162752815151),(732,57128497300359510930620513),(733,3539072),(734,3449143),(735,4722884447410435317786),(736,3514655),(737,3547451),(738,1121528813466951794),(739,139103322218524),(740,85772108693601),(741,3350811),(744,10470228065),(745,128105185640615),(746,3547423),(747,76473745663680668939722921),(748,3440768),(749,3187043),(750,9335174016363987919017),(751,3350823),(752,16980123821),(755,1117015867319845014),(756,64984485715768518130458674),(757,3547439),(758,3408000),(759,139101174210617),(761,14899929111),(762,1121502422503948460),(763,2810167),(764,3547447),(765,3506304),(766,136903694680169),(767,35063091961364546388115530),(770,38690090862199362336251929),(771,1126030764498436270),(772,8892402627797768069296),(773,70372704010266),(775,3547457),(776,7708172398800220013494626989596701),(777,123155906789520),(778,218258695880776),(779,222656742391880),(780,224306009833544),(781,72542670448853150797578384),(782,827016490278240978391219650574),(783,7121271967702525870177),(785,1508769654561849426),(786,3481935),(787,3514703),(788,1004416526961541271),(789,68723839295538),(791,3449175),(793,3514711),(794,37783211917454912755327005),(795,2332704912893443004169322554933273),(798,3514715),(800,12765561280206010277917),(802,132506923548859),(803,576514084792107088),(804,576493741612089370),(805,15101321294),(806,869297544702034088),(808,9298122867041077305433),(809,563012083009781840),(810,136902151053457),(811,3449191),(812,3481959),(813,4722884455657577693222),(814,576524531696156754),(816,563016481593065532),(817,2213875018267336294414),(818,3416427),(820,1121530463741853912),(822,70371965788198),(825,37480832969660159670714408),(826,316940156329556390618482655263),(828,70372771192858),(829,562999985562935327),(830,3481969),(831,3481963),(832,4722884429816101527578),(833,13688047119174080364604),(834,35063091961341453757964326),(835,35063092006408789468790858),(838,4722911480553876947000),(839,100949254004974105169363023),(841,12322861933837510909966),(842,576527279736946744),(843,6774904233079173723743311811403790),(844,1121529364297031849),(845,1121515066820534441),(846,15101263958),(847,1932092624492609558),(849,132504104665261),(850,130856783667387),(851,16913006721),(853,999901932285042838),(854,106115154387089),(855,576477796478664718),(856,1932061284317184014),(857,38689869442725882091987023),(858,132504104657065),(862,3121280),(864,846816880412436791966988501014),(884,15533198964176602939414),(896,574471886302310373981977960519),(925,12765664862997775466522),(926,9335178535359059796149),(928,15101321306),(929,16107700353),(930,1670883296013762582),(931,1094475326778867880),(940,72543149938081230081458264),(941,1080949682677350497),(990,132506051018959),(1024,128105185681580),(1025,2941231),(1026,3449209),(1027,139101174423733),(1029,136355549921511),(1035,76171219038350535755694252),(1037,1360143716006101039),(1041,123158188507280),(1045,102266998014131),(1046,139105000128685),(1048,1121502422369714342),(1049,1121523864993988761),(1050,139104933011634),(1051,1139548160853393643),(1052,139105000104171),(1053,869296444452176025),(1054,118208171548814),(1055,16980517099),(1056,9298010295746184970396),(1059,129208120230075),(1061,1139532766213791901),(1063,86322065391674),(1064,2842939),(1065,3416379),(1067,118208171532312),(1068,9298028310144627409052),(1069,891425031574052344718489616454),(1071,1139548159443738797),(1072,106115288629401),(1074,3481903),(1075,133605361139894),(1078,100615985487896),(1083,139101174358189),(1086,3416445),(1087,869293696008708268),(1088,9261351020068693541037),(1089,106114953126063),(1091,213310893555784),(1092,869296444989079705),(1093,1139516820677845160),(1094,106115490054317),(1095,106115422945453),(1096,9187573042176412975271),(1097,8929260061856581927062),(1098,9298140900131283918875),(1099,102815008776282),(1100,1085473625686343855),(1102,11437499272096421175318),(1103,3416411),(1104,2842967),(1105,1134993976173994014),(1108,869293695404581009),(1109,138555109933185),(1110,8043618164834973212688),(1113,1121520015226888345),(1114,711652309847171095),(1115,139104395731117),(1117,8929260079443331440723),(1118,8929206021953145167936),(1119,1085491219147382957),(1122,8634085096041432768608),(1123,869295895434666150),(1126,596754504224666594391851450513),(1127,74962293218737005958398120),(1128,136355549806721),(1129,1135030266030686301),(1131,1414199006430732314),(1132,1116994424628682904),(1133,623994626362167588911385542831),(1134,3449203),(1137,12953551021),(1138,616566985831122729758635704488),(1142,139104530317534),(1143,1126002723596443802),(1144,2213875027614594449422),(1145,170977212547086),(1146,9224425981983864504474),(1147,106115355820211),(1151,1139516820879212689),(1152,3416435),(1157,2941243),(1158,13651153631026661179442),(1159,15704998065),(1160,9187568552321285021865),(1161,2213875028714106175502),(1162,8781704123664878059662),(1163,1116998270905163831),(1168,139103993389278),(1169,72846562344933164710232208),(1170,130857387344046),(1171,1666466560019808306),(1172,1139548159443116093),(1173,7084261359569871495198),(1174,1121528812863299737),(1176,136352327213111),(1177,136352328237113),(1179,1139548160517701813),(1180,9335178537559559864540),(1181,11585073225236054728730),(1182,123159933321309),(1185,76171219038350535688724649),(1188,76473782561663619087958172),(1190,136904701305001),(1191,9335178535359059861691),(1192,1396207697464320022),(1197,9150670558927857172688),(1198,233653469536330),(1199,1135044011537268952),(1200,136905573990569),(1201,1135044561158914283),(1202,9664471071),(1203,13892968607),(1204,16175079631),(1205,130857723322555),(1206,111829918476942290041921591),(1207,8486331036855090659496),(1208,12953493680),(1210,12953518253),(1211,101716906614956),(1212,995415377369866427),(1214,9150454358654328406168),(1215,136904298971351),(1216,1139548159779520731),(1219,1121502422369697965),(1220,16308986039),(1221,130857387352239),(1224,4722848418613416312911),(1225,1121531010343166133),(1226,27506161805062804009533446),(1229,122056462155799),(1230,27506272503542194532073478),(1236,14430101654),(1237,130856984903887),(1241,13577312604388730871887),(1242,9298285045013825806508),(1243,126455716888743),(1244,139101174431901),(1245,106114683740217),(1250,9224218816401005338781),(1251,12952477745),(1255,869295345343209638),(1256,1121523865060974759),(1257,1121527164602876073),(1258,37783212016548400826384464),(1259,1139548160987144370),(1261,131957033582759),(1262,12765561280205473407007),(1264,138555244347635),(1265,139103322226907),(1267,106114483200145),(1270,133606636478679),(1271,1121530462130938039),(1274,12953452605),(1276,5111783787408652625982233968566452),(1279,12953550905),(1280,2941275),(1282,137454927306861),(1284,27506272508047443628711954),(1285,136902151184556),(1286,73450729886136926427553966),(1288,8855306451275415355536),(1289,132504104689837),(1292,111225787599529900205940815),(1293,137454725898447),(1294,8892402629447505019053),(1296,3039579),(1297,106115490046105),(1298,8117414168128732201100),(1299,1085473625686335656),(1302,9039909001651069100186),(1303,132504104698001),(1304,15772483815),(1307,15973802089),(1308,103367400792108542938767439),(1309,15704924334),(1310,1135039063466533051),(1311,599232499111769452597506064552),(1312,1094477526137757862),(1314,1121502422705299632),(1316,129207516127419),(1317,136905573728345),(1318,136905572950073),(1320,137455128633566),(1321,136902151110809),(1322,1139548160517701805),(1323,1121523865061171353),(1324,1139547610493149365),(1325,1139547609687875765),(1327,8855401009271242760281),(1329,1121523865061089449),(1331,9298280542513844240600),(1332,130857656107195),(1333,12322888959833724805134),(1334,1845914700889494800027449255190534),(1336,10470162529),(1337,869297544769167533),(1339,76473745663680668939780273),(1340,1121528814004191399),(1341,8634085150470546735193),(1343,136902151209143),(1345,106115422937269),(1346,1751928294405693446),(1347,103916332564659),(1348,136905372844263),(1350,1121523315305160857),(1351,12618090910408166268950),(1352,12322934001327489499150),(1354,1135039063265075407),(1359,9335178530959201370293),(1364,8929061902373466046630),(1365,999899733261754510),(1366,12322906976431257542726),(1373,8227950487142316875806),(1374,1116992773347090489),(1375,8781519470032237764750),(1379,9298280542513239957673),(1380,1126021967331680415),(1383,1013412731167154318),(1384,13577348635934797389872),(1385,106114684625049),(1386,106114214731921),(1387,76473782579687914745594029),(1388,106115020071065),(1390,72846488431829688402452620),(1397,238047489024014),(1398,15704998057),(1399,71939720379227113057017998),(1401,137455262449846),(1402,137455397134517),(1403,1040432681274695830),(1404,9150620988537844391975),(1406,1878064824006098994),(1407,137451437211762),(1408,139103993315535),(1409,11437499272096421175334),(1410,9187577558973266985128),(1411,10469777433),(1412,1126032413765877934),(1415,76473782561672416254722225),(1416,137455128527055),(1419,132504104689847),(1423,1080994768090366118),(1424,927828394320977935),(1426,12617969311018801094687),(1433,16108069098),(1434,7600923336362504347663),(1435,15705022650),(1436,12953452717),(1437,102816418226344),(1439,111225640025577860217970735),(1440,9298285049412207452338),(1441,1139544862184259772),(1443,87421443301430),(1444,1080977169931051089),(1445,12953542829),(1446,14429708438),(1448,14429905055),(1449,132504104698039),(1450,14429708342),(1452,126456253825191),(1455,96217938911248),(1456,118210050646106),(1458,75566792796825545541599386),(1463,15032639513),(1464,12081045672),(1465,12416614577),(1466,9224241334949502197914),(1467,981871590387089498),(1468,27506272503543844001349638),(1469,9335133471323024957615),(1470,869298644482097320),(1471,1135039063466139754),(1472,106115489980559),(1473,12550791274),(1475,136902151110825),(1477,76473782561672416254722220),(1479,139101174456496),(1480,9187577558973266985127),(1481,623997044361407791257462669479),(1483,15033630751),(1484,1139516821147680944),(1487,4722848418062922276878),(1488,9150670557826466054312),(1489,1134993977986121852),(1490,9335174003719671251113),(1492,131957033476281),(1493,9298140884736309698590),(1494,1089957981712416882),(1496,137454457438415),(1500,1080978821279375503),(1501,15101321246),(1502,103915929870504),(1503,16309248178),(1504,1117015863091470423),(1505,139104194642107),(1507,106115154436265),(1508,1117015867252736089),(1509,9298212923638247186507),(1510,7896134288640320413774),(1511,14899396694),(1514,1139516820946280621),(1519,16376553707),(1521,1071984816164249742),(1522,1117027410715844795),(1523,76171514199768713148104873),(1524,136902151209113),(1526,8560298174177856389209),(1527,842273747646120104),(1528,11745353806),(1532,7969822201690302128264),(1533,100615985487958),(1534,16980582643),(1535,16712081639),(1537,15503974566),(1538,134702859387048),(1539,13208386729564038815782),(1540,1139516820879220912),(1541,139104396091578),(1547,824257699600760999),(1548,1139543212782600378),(1556,75264635363083714307678375),(1558,9298285036216658911388),(1559,9187532497135517229232),(1560,864776896872185881),(1561,9150666055327893749926),(1562,15503581350),(1563,113256610586695),(1572,133606636478623),(1573,999899733261762713),(1576,1121523863249158325),(1577,8265069165717538734161),(1578,15503646895),(1580,828762948696940719),(1582,9150639029324163661929),(1583,12282224726),(1588,1630361895557619791),(1589,139104529850546),(1590,869297544836341935),(1591,106115557187752),(1592,1008928926641356951),(1593,15704957102),(1595,137455128641771),(1597,9335137991417541386413),(1598,137454054768859),(1603,9298276039460415545527),(1608,869298094524981417),(1609,1121502422705234089),(1611,137454054662319),(1613,15680308985534809243696),(1615,7121285486199533084817),(1617,76473708765686720051503284),(1618,103367622207080622914215958),(1620,1544798451580682290),(1621,9187491977934889271447),(1622,1135041808822624435),(1623,16175136999),(1624,8227959494341302665245),(1625,8523238036351483216022),(1626,130857387352233),(1629,76171514204273958687506601),(1631,137454927175895),(1632,137454927143119),(1634,824254950418882710),(1637,711654509138894875),(1638,137454926905518),(1640,981870484633411611),(1642,1139547611365474472),(1643,139101174472872),(1645,1139547611231748280),(1648,15033680024),(1649,1121502422503882920),(1651,106115489980561),(1658,846763051944345693),(1659,123705729695886),(1660,1121530463808970936),(1661,1121530462734844057),(1663,8892402629996791070865),(1664,9298028311794029035676),(1666,8302016720153317965966),(1669,8301998703555785195662),(1670,101716839465128),(1671,130857387286697),(1673,1139548159443697837),(1674,87421510336535),(1675,136901614207129),(1677,1139533316036722861),(1680,1121530462734917785),(1681,139103120883931),(1684,623997044361407791257462661287),(1685,1139548160517415093),(1687,76473745650164369345388712),(1690,103916131229862),(1692,1013410532143865998),(1698,1360130522537648145),(1699,136345952133207),(1700,56524071293059089365827752),(1702,138555110088927),(1704,1071953479478657070),(1705,623997044324505272270751916201),(1706,16309280946),(1707,16778674290),(1708,1121528813870096557),(1709,111834825621627465345155122),(1712,1121524415823511724),(1714,7121285486749557350568),(1716,58337570707452373748801708),(1718,1071983717122425000),(1720,8781474434036165386382),(1721,100061396852759),(1724,15033958529),(1725,824256599887650966),(1730,76473265958251212253388978),(1731,9187564045974891733137),(1732,38689869460740830558609487),(1733,16376553695),(1734,1139543212782108844),(1736,9298140877039728304144),(1742,6899906536868456636566),(1751,79167991570447),(1753,225330477396380492665574211590),(1755,15906275496),(1757,1135039063265108155),(1758,9335178522162772738216),(1765,1360130521396797471),(1767,134702188298408),(1768,15704899753),(1773,9335043392731394293913),(1778,136903627317398),(1780,12618550290764498919446),(1786,127008559800489),(1795,76473708765686720051503283)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1951303 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84e3a183451af1 0x24410987bd0e85 0x1f5c2d587868427 0x1e742d2877685af) (w 0x16a631e840a8b4b 0xedc29083650d0d 0xd96245866711ba 0xede09b81f30d09)) (q (w 0x1692290c2130f19 0x1d2231dc4f70b8a 0x2ea342c6e300e2 0x19fc63440bb957a) (w 0x1e5451c844b0c62 0x1e5c3c78bff0f22 0xe8c3cd83870a42 0x2604290cd790b4a))) (q (q (w 0x20e46bc86a70122 0x156429046318d4e 0x18ec35386310aae 0x188a290c7431af2) (w 0x188e1ac868f0896 0x17fe184844b0bfd 0x110a318c3d30815 0xdf43c7463b87e6)) (q (w 0xd6429080910d0f 0x17145fe82d68d53 0x1d0c35485a50d4e 0x1aa61f68c7c85af) (w 0x278c3c847238ab2 0x35e416b86a70122 0xbf400985ac85af 0x11041998aad0646)))) (q (q (q (w 0x1841b283d30d16 0x18f428183bf0776 0x199c33588dd0c4e 0xc24299844b0916) (w 0x156c26e85968027 0x6ec1e9876d0882 0xc2431e83bf0776 0x19ac24741bb8c76)) (q (w 0x15a418480130376 0x35e42e28bff0932 0x1a9c290874305ae 0x129c3cb87910122) (w 0x1a9c4f186a70e86 0x31da009cd790122 0x188c0ddc7970aae 0x1e5434387230f22))) (q (q (w 0x1104199854d0a26 0x188c34342fd8b8a 0xccc3cb87950f22 0x1e5a1b2c4ed106e) (w 0x12d43ca87910bfe 0xf4c2e282d706ca 0xbf42ba851307da 0x14843a18d790026)) (q (w 0x14842a686a70122 0x6ea17ec743195e 0x1a1c17c84fd0896 0x11ec23685130f2a) (w 0x116450083be86cb 0x1e44052844b0612 0x155c2ac87630f2e 0x1c0c17c85970ab6))))) (q (q (q (q (w 0x11b431d87950d0e 0x35e42e282fd08f6 0x1a9c290874305ae 0x120434344418122) (w 0xf4c1f687910f2a 0x11042c884b50b06 0xbf4236847b06ca 0x1a9c04885c50026)) (q (w 0x35e416b87430a42 0xa436140138b4a 0x22c04b40918e3e 0xc8c34b8790812f) (w 0x84c009878c85af 0x84e1ac836e8027 0x176217ec35906f1 0x110627f836591ba))) (q (q (w 0xdd2240c67d0b1d 0x1362245c39700de 0xf8404141c5838a 0x123e0a38c028107) (w 0x6c226ec21b1609 0xde2276c5951106 0xfcc42f44fd8c66 0xb2468d45218b26)) (q (w 0x160e57e85ec8aeb 0xf741df80ad1b65 0xbec17b889f07be 0xc2433a85ed1322) (w 0xf761318c90815b 0x29cc1ee8d4905d9 0x2b22d2c2bb07bf 0xc7c1bc40ad86b2)))) (q (q (q (w 0xafc67345ff81d2 0xd2425c84f08c47 0x199e14980f28c77 0x1622335c95d0b1d) (w 0x87462846758ab6 0xb8e13882e28cfb 0x154a345c00b0759 0x163a13ec54d04fa)) (q (w 0x21940e146978cfe 0x1a9e20d800a8387 0x1cfe09485291715 0x11923a1c03901dd) (w 0x11f625d847d0286 0x25f23a7c6270bf5 0xafc26782ef01ba 0x1d9e63781ec81bb))) (q (q (w 0x363469547a18a36 0xc2433547a38ab6 0x1e9e45187308cd7 0xefa158c8bd0561) (w 0x14e44b647a98612 0x17e403b8b25113a 0x18e446e862f0c7e 0x129c0dd453986b2)) (q (w 0x1af635e8572894f 0x1eb61c4838f0c31 0x1a3a3dac41711d9 0x2dcc177468f8e9e) (w 0x61c50547b785e2 0x17ea3ddc2f105e6 0x1ef617c869f8d3e 0x4a35ec2a50d79)))))) (q (q (q (q (q (w 0x188c00547bf92ea 0x1b4438886f30f0a 0x42407f81050216 0x131401d47e98faa) (w 0x112c32e47ef8b2a 0xe1c2fe84588cbb 0x112c2ec87bd0cae 0x4c2f645fd85f2)) (q (w 0x1a5e34b84908fe3 0x6860d085eb0b75 0x2bc3b847f5825a 0xc43bf47f78f92) (w 0x1fee0c588ce8063 0x1ff609284ad119d 0x6723ffc1f30c15 0x124c5a148098382))) (q (q (w 0x29fc05382f2901b 0x9742d240a784ce 0xddc2fb889c8b4b 0x153a407c39700e2) (w 0x26e2134c9f904d2 0x204605a82cb16ea 0x2712409c3f30889 0x106400548158596)) (q (w 0x207611b8d649033 0x29c5d28c9f0081 0xa346494041903a 0x4aa020c81d0082) (w 0x40c1cd41cb8396 0x4c035871f0bfa 0x24040dc439b8eee 0x39c1e886210f22)))) (q (q (q (w 0xe6c5af80eb17f6 0x131c0d6878d1732 0x1e5c225801d0b2a 0x6b63cd855b02e6) (w 0x40c3c98cfb0dc9 0x6e63bb871f04b2 0x2a3a310c2370082 0xf443c883591ab6)) (q (w 0xe4c3c9481d8b22 0x1e446f48550903f 0x165c2ad8567195a 0x1764480862f103a) (w 0x8dc03581eb0bda 0x1022410c2010f36 0x156c3c88cad1496 0x1ac0f585970d4a))) (q (q (w 0x112c100879b046e 0x1e6c11d846b0f2a 0xca461b48258402 0x1e4c319844706f2) (w 0x140c1c383930d12 0xca61ac844b0812 0x11fc09587bf1041 0x1e44194879508ce)) (q (w 0x7ac412859107a2 0x8ec11b806b03f6 0x3ac07682010f36 0x2082194cbfb10da) (w 0x153c24186ad0026 0x18b448085010a26 0x1e3402282f906f2 0x7ac25e84bf0f2a))))) (q (q (q (q (w 0x1e441ac823700d6 0x8043cd80eb07a2 0x5cc0768a5117f6 0x29a419487970aca) (w 0x3ae07683290f2e 0x3b65808173008d 0x12ec3ca81ad0f31 0x112c22041ad898a)) (q (w 0x6b402384c30f2a 0x156c2cb80ed0f2e 0x7ac3108513195a 0x4c100879b046e) (w 0x1e4a076c0eb0082 0xca620c81ad84b2 0x1e340b9839b0f2d 0x1e543cd8329008e))) (q (q (w 0x104076859508d6 0x8ec11b820101d6 0xdec655868a8083 0x140448087f081d7) (w 0x21c3c783591166 0x1e6c20a84170f22 0xca60bb879881db 0x1e4c137c00b04dd)) (q (w 0x3ac2a8851301da 0x80438f823703d6 0x2374493854e81d7 0x2dc422585d902ca) (w 0x13b40d887970026 0x11ac3ca80eb02e6 0x8dc0fd81eb0b2a 0x104100879b0476)))) (q (q (q (w 0x3b614b879681d7 0xd0214bc3af098a 0x40c04d86e5103a 0xdee035803701d2) (w 0x1e3426184bf01d9 0x165c14b873706f6 0x144c65684ff0ab6 0x8043cd823703d6)) (q (w 0x3b63bb80eb0e3e 0x21e459897f010d 0x16742d383290f3d 0x21e04387930262) (w 0x18bc2e080ed0371 0x1fc42ec85fb1202 0x1cdc0438013046e 0xa6c2cb408781d6))) (q (q (w 0x4c184869681db 0x6a41e882ed0f22 0xa5c2c8828d0532 0xa1c3cb878d01da) (w 0x1e6c11b808702e6 0x21e07580410402 0x3ae098811d0eed 0x1b0c1478c9f05d9)) (q (w 0x43c08680f30eee 0x33dc14782ee821b 0x2b3c08687028353 0x10411b80eb0f26) (w 0x3ae043873710da 0x4c2d381a90f25 0x10411b80eb021b 0x244447240eb810e))))))) (q (q (q (q (q (q (w 0x6a400985fc8353 0x2ffc32287950f2e 0x8dc03580eb0f32 0x21c100879b17f6) (w 0x144c654837481d7 0x1e4c2a883590726 0x108420d868b0f22 0xd9428141a98f36)) (q (w 0xf420dcc1eb06b2 0x4340dc8791112e 0x1e543cb87990896 0x164426184bf0972) (w 0x6a4075878d0662 0x1e6c11b806b03d6 0x21b40208b510402 0x140a075c08717f6))) (q (q (w 0x2b243c883590e8a 0x131414b879505f2 0x1ac0f580ed0b22 0x1e6c4b3878d17f6) (w 0x3b607580870402 0x6c41d6869b16e1 0x3ac07685950836 0x1040438b5100fa)) (q (w 0x10611d823703f6 0x21e2ca85931369 0x1bb439381030061 0x1f42076c00f01d7) (w 0xbe417e410d918a 0x1e1c360877a8353 0x1b343de86c68373 0x1ef445d8374851f)))) (q (q (q (w 0xa6e00985fa852f 0x4c2194ca5f0fa9 0x7043c543658b4e 0x2eac393437b8fe6) (w 0x2d2462987d48737 0x10260058628875f 0x34a2241c26b1975 0x9ac24182431966)) (q (w 0x1040fd82010256 0x12602487928907 0x122276c7370942 0x5b439b80499156) (w 0x27604e888f04ce 0x7ec16083e70255 0x12602483e7813a 0x12602483df0e6d))) (q (q (w 0xf7e3c981310e6d 0x7ec1ae828d0091 0x2741f38483013a 0x2762d28c168093) (w 0x52c6398bff1479 0xd7604e85950256 0xd740af8c7114c5 0x223c04e800b0482)) (q (w 0xd7613380491062 0x1e643c983650e6d 0x2741ae817706cb 0x1241338831111e) (w 0x1e742d1813086bb 0xd741f3c7930e6e 0x12411f888f013a 0x12463683e68093))))) (q (q (q (q (w 0x86c62c404986ba 0x164c2c28d2b1812 0x27b46608020813b 0x222a1aec5950b26) (w 0x5ea04ec3dd013a 0xb4c2ca8593092e 0x6f204ec049013a 0xb3c09582630a0e)) (q (w 0x6f62c982d30afe 0x1e543cc848115a1 0x12642d1859508d6 0x2740de825d1132) (w 0x69460481b30092 0x6f41ee812b1812 0x2740c58049013a 0x74c2dc409d8f3a))) (q (q (w 0x99417782f310b2 0x74c6808ce6837b 0x79a0dec1bd0b92 0x71c59c43dd841e) (w 0x15fe4f0879a8a03 0x12404e817f0379 0x16960e38986813b 0x6f204ec793013a)) (q (w 0x1e4c0248807041e 0x5d204ec09d0552 0x2aa20dec09d0092 0xbca2dcc1590bae) (w 0x99c50845d783b2 0x99c2eb8a108bfb 0x1a8c0de809d024a 0xf9a0dec1bd04ce)))) (q (q (q (w 0x1cca0dec1bd013a 0x126c3c143e78b3a 0x136c26a837b0382 0xcf4192437b8026) (w 0x18860e982f28baf 0xdda314cbff0f31 0xbb2316c39300e2 0x1916637816d1416)) (q (w 0x29e53f82c1014d 0x1a2664b809d0b2d 0x156c5e18c970139 0x131c344469b898e) (w 0xbb423c8b368d13 0x27e2351c00504ce 0xc3c6148577044a 0x99c62a82ed0d46))) (q (q (w 0x9a2187c689000a 0x20c4554821b08d6 0x131c0028267034a 0x2aa458f8a5884d3) (w 0x15de263800504ce 0x15dc61485291105 0x734002826704d2 0x30a4292888284d3)) (q (w 0x71c13487471062 0x99c3c6830f039a 0x15743e941c7800a 0xc3e4db82f284d3) (w 0x15de00282670986 0x2842187c267061d 0xc3e1878267028a 0xc3c4b8804f0655)))))) (q (q (q (q (q (w 0x13e00285770662 0xcae3568bbd05e5 0x99c1878a7f009e 0x214c2f6404f800a) (w 0xc3c1428762861f 0x20c40f58a7f053e 0x2842027c005009e 0x26aa187c2f302b2)) (q (w 0x1ab40a74347868e 0x53e1338a7f05e6 0x13e0e3804f0f19 0x71e403832b14fd) (w 0x99c3d5859b0f62 0x63c26183468657 0xd1e133862105e6 0xd1c2508267038d))) (q (q (w 0x1e720e3c04f0656 0x71a195c7990b42 0x53e027832b029e 0x98c0a78141061d) (w 0x71c5fe8aa8838f 0x1e7a0e3c263024e 0x12863cc83478b36 0x13c195804f038e)) (q (w 0x15de195804e838f 0x15dc0e3814f0bf9 0x17f6263898a829f 0x1e342fe8d2f0255) (w 0x99c0e3814f17aa 0x276c418414f8aee 0x1e7a0e3c1fd05c6 0x13c3cc859b029e)))) (q (q (q (w 0x29142758312809f 0x14142a784b91a6a 0x13c13388311622 0x53c3df812a829f) (w 0x974463414f84ce 0xd161a2831285c7 0x12e40a785059156 0xb1c179414f809e)) (q (w 0x53c002826705c6 0x33e4449414f809e 0x99c11d81fd0436 0x7f4314818e83fb) (w 0x25ba0fec2670996 0x291410b822519f2 0x4aa0fec26703fa 0x29e444042c79ab2))) (q (q (w 0x7f41338b110256 0x7f4282800483fb 0x53e02784b9029e 0x53a0fec8ab0009) (w 0xdca0a7c04f0d6a 0x141600284cb82ee 0xd14027814f02ee 0x1eba0a7c04f0972)) (q (w 0x53c3c643458b32 0x98c45f812a829f 0x262c3fe457784ba 0x1409585771156) (w 0x75412e826704c6 0x1e340ea82f30976 0x6f2027c04f029e 0x63a027c04f0c96))))) (q (q (q (q (w 0x9740248c73108e 0x1e320a7cc0903f6 0x11020fdc04f0d36 0x1f5c0f58513021a) (w 0x12fc506818f161e 0x99c52287a51762 0x165c16080050262 0x1cdc027855b0092)) (q (w 0x169c3cc410d83f6 0x43608681318f26 0x120c6b4418f89da 0x7f4133818f14e6) (w 0x4360278049021a 0x192c0c7c32b0009 0x104121410d821a 0x7ee13388310083))) (q (q (w 0x43602780a70219 0x13e0868b17009d 0x8fa086c4b90f19 0x9d417540418082) (w 0x8844be425d83be 0x11060de801284eb 0x2052241c55b129d 0x12dc4a144ed8ab6)) (q (w 0x17f625c86088aef 0x204226fc4df0025 0x108456446098ab6 0xd622080348d13) (w 0x1e3a220c3e108e5 0x12ec3f74473907a 0x102620c84088d37 0x203a351c1290f45)))) (q (q (q (w 0x193400946c184a6 0x113e2cd844e8c9b 0x14d209fc5a1027d 0x16d41f445358b46) (w 0x1b3620d88128b6b 0x1022344c5670d11 0x2df40094409884e 0x1a362d0868c8e8b)) (q (w 0x16da2cfc59f0d79 0xecc2da45b78026 0x16d649587188767 0x7f21cec0770739) (w 0xf7a0dec1bd0a0a 0x23420fec005013a 0x58a0dec1fd037a 0x16643cf41fd944e))) (q (q (w 0x105400283ed0a0b 0x1e7235ec79d037a 0x105400285058a0a 0x16843684747837a) (w 0x348c3a346d18daa 0x1af60de84150d7a 0x1d1e1df84fb18d1 0x1dee3e685990f9d)) (q (w 0x1e8e36b85990da9 0x2bb23d5c7b50f35 0x64c09547af8582 0x794517805712e2) (w 0x6f419586ad0696 0x13c2a082548f6b 0x7f23dac01d0f6a 0x1ad43da88b7030e)))))))) (q (q (q (q (q (q (q (w 0x106c04847b58656 0x6f43da8005009e 0xe5e1cb868c8123 0x1f4e0e985010445) (w 0x1cda048c0910d5a 0x106c027809100be 0x17e0de87b5000a 0x2b72048c1d91671)) (q (w 0x1dd20c9c193032a 0x1c520ecc7730b32 0x1dec05283610b32 0xb8c0d987f486c3) (w 0x17c42082dd05e6 0x1ad417a833f04aa 0x2df45a942dd867e 0xb7619f86b505ba))) (q (q (w 0x6cc0ec836111e1 0xa7c02f812b12e2 0x1af435a864d03fa 0x6dc19f825505ba) (w 0x1ad4064833f0d6a 0xaf43db40c9867e 0x16fa0feca83036f 0x3a439286fb1962)) (q (w 0xd6448642558f1e 0x1c5216ec7250e62 0xbd61ac809f121a 0xbd436480fb0e11) (w 0x2eb412a878f05ba 0x17ec48085c11746 0x90c0f5806b0bda 0x1420b841b047e)))) (q (q (q (w 0xb0415f8a4102c6 0x1ab45e382ef061e 0x2a0c0fe812b04c6 0x32402f86bd037a) (w 0xeec04d8cf4800b 0x2bc35841fd877e 0x2ddc08086bf0bf6 0xaaa12ac36900de)) (q (w 0x95435b86f30386 0x98e07387c484ab 0x192431280af0fee 0x11a2155c3690b1e) (w 0x39c3b642dd8b2a 0x163c31282ab0ee2 0x22b407442ab86d2 0xb742fd85c10556))) (q (q (w 0x273c12181eb00d6 0xbcc508830f02ca 0x9545118265053e 0x106c20b805f0f1e) (w 0x140648369037a 0x1c7c02781990d7a 0xf7212ac1bd0836 0x20c37d42ab978e)) (q (w 0xb761b487250e36 0x8e5e380c90045 0x1ecc36482630f91 0xbd607d86be84c7) (w 0x163c31282630106 0x1ae4073870c861f 0x1894383833f8e22 0xb74011858f061e))))) (q (q (q (q (w 0x105c2c9805f009e 0x1406483690836 0x95439b82ab0d7a 0xecc3f042dd837a) (w 0x39e18b80e70bae 0x39e07380fb0e59 0x39c35f86110da5 0x1894131878f067e)) (q (w 0x163c429889f10fa 0xf92073c5690bda 0x39c103814705c6 0x1cdc5e382ab05ba) (w 0x17c35e804f04aa 0x6f420d8417000a 0x3402073c0c906d2 0x15a40e98ce70556))) (q (q (w 0x4aa103c0e7000a 0x8e417140918122 0x2194048805f12e2 0x3241b480918b1e) (w 0x81c39b80e70d5a 0x1c542d0871081cf 0x16840e1858e840f 0x32407d87150e22)) (q (w 0x70e0de841b0e3e 0x1ac11a82650c35 0x27c2fd85c101d2 0x1aec36486d10d72) (w 0x32402f86bd0386 0x70e0cc81bd0836 0x1ab4064832b0121 0xe5c37c40918386)))) (q (q (q (w 0x1f943fc87f30f82 0x105c064802311fe 0x1884132824701ce 0x1cdc0e98971037a) (w 0x201c5d140238122 0x6f401180e70836 0x70c4458ba28387 0x24439b8bc70046)) (q (w 0x8e07381bd0836 0x1484178897705dd 0xaa430d409185aa 0x288c132806b05a2) (w 0x4042e086f901d2 0x1ccc36b88950bf6 0x17c35e809102c6 0x39c20d80050192))) (q (q (w 0x160de8023041e 0x83c00286ad1151 0x16064818f0046 0x49c00282670b71) (w 0x11fc66d81208047 0x8e011800504ce 0x29c17988070256 0x17e0028267068e)) (q (w 0x99c02f82d31119 0x1e642cd879f000a 0x49c61a8d2e80bf 0xc6c64d4091800a) (w 0x17c3c7869f0b1e 0x1ac027846d0366 0xe8c1c382170482 0x4ac11289ef0cfa)))))) (q (q (q (q (q (w 0x29fc13382f3031a 0x30a439b81a1000a 0x4ac171812d044a 0xbcc0d98a7f031a) (w 0x1e6402f800504ce 0xe1c3de8794814f 0x1ac4a6878f009e 0x99c17981590486)) (q (w 0x14053853d0746 0x4b4233404f80be 0x4ac5ea8a3e814f 0x99c53b80231a5e) (w 0x24409540c9800a 0x141338bd5028e 0xf7c10680c90046 0x2dc2011c04f00be))) (q (q (w 0x5642cb81ab029e 0x8c020855b0092 0x13c0028267041a 0x12602783648047) (w 0x99c4fc815309b9 0x20c40248c550046 0x30ba02fc00503f6 0x11e4441800503f6)) (q (w 0x3154002805f038e 0x13e024804f013a 0x140e385a50255 0x12462a804f0282) (w 0x17c4c98b9280bf 0x31541338b910046 0x8e024804f000a 0x1c2c041847504d1)))) (q (q (q (w 0x1f543ed876b0f86 0x13e0ea82f28093 0xbcc0c6825b0255 0x141338a7f0a36) (w 0x52c02040058046 0xf4406683c68047 0x78c3b5405f817a 0xd5416f86ec8107)) (q (w 0x27606b845a8123 0x179a064c24f086d 0x10941008085082e 0x141c2a28382819b) (w 0x16542c980e788c2 0x8042128085019a 0xce41ec89d4819b 0x1e343cf87990936))) (q (q (w 0xc0423687970f22 0x108c2838bfd0a26 0x2c5ff8173083a 0x4862c98417019a) (w 0x4ac4f08c7b1015 0x4841ae85950b26 0x1654066800b1a1e 0x144420b8793082e)) (q (w 0x2bc3d440cd8b26 0x1654256880a8243 0xd742c9852314aa 0x300c11d80e6829f) (w 0x4aa073c5930b2a 0x39c298814f196a 0x164c2838d550b2a 0x3362c980cd15e6))))) (q (q (q (q (w 0x26d2073c17315e5 0x53e2ca8593024a 0x109420b800b19c1 0x1dda073c59301ce) (w 0x140d641538216 0x39e20b842501ce 0x39c0928a4102f5 0x9ac643817a82c7)) (q (w 0x30c04e418f824a 0x2c1ae841d05b6 0x26240028417084a 0x105c0a0800b00ce) (w 0x8dc0b1409d824a 0x50604e85930a22 0x2740a0818f0485 0x15241c1409d81ce))) (q (q (w 0x90c2c9850713c2 0x36e06180da8283 0x58e00b80c301a9 0x36e0b1818701b5) (w 0x2624212841d06ba 0x20404e812b00ce 0x1420b81390282 0x8ec2884139884a)) (q (w 0x11043b141418b26 0x1e7c3c8878d0f2e 0x107407384230e06 0x362c6f2853082c7) (w 0x4aa09cc1390282 0x10941ae841d01b6 0x4e40338163013a 0x36e186809d9312)))) (q (q (q (w 0x4e6212841719c1 0x1c9a0a0cbcb0f9d 0x87c1f1416387ce 0x2a0c7c7250736) (w 0x105c06d813902da 0x20cc52b81e881b7 0x36c6a68801074e 0x109421185950086)) (q (w 0x1b3a021c4170016 0xc8a09cc72b0212 0x1b24205830901c6 0x17b444f81091b22) (w 0x6862ce85fb0c4e 0x264403181150001 0xe6c0c786bb0612 0x189c0d087250e52))) (q (q (w 0x62ce81390bf6 0x2f9c31288ab0b1d 0x1b5c01481d10d26 0x18e399812b0282) (w 0x603185af0001 0x439081090d89 0x108c02187930b2a 0x109420e80e7019a)) (q (w 0x105c005828301b6 0x109456a82588003 0x105c00087930256 0x1e4c21282b301b6) (w 0x105c3c94001882e 0x57c0ac88168087 0x1cb2031c5950256 0x14d43c440cd8fd2))))))) (q (q (q (q (q (q (w 0x10343c5883307b2 0xbcc0078291080e 0x108c0af815902b6 0x42c212841d082e) (w 0x18c066871f0256 0x105c21280010086 0x27457980db01ce 0x20466240018b26)) (q (w 0x36f2021c4170016 0xd740958593030e 0x1cc2031c00115da 0x1407540818b6a) (w 0x4ac0218005001e 0x164c2ca84970956 0x18c1868425082e 0x2ff4000400f8002))) (q (q (w 0x1e4c43082588087 0x262420b8425010a 0x18e0928383001e 0x24c44418be505d9) (w 0x1e4c3a585a30bd2 0x262402184170f3a 0x144c28881eb001e 0x2c04ec5930a0e)) (q (w 0x10940428063082e 0x18e1c1800f1312 0x164c288828d001d 0x1d2c12385e8819b) (w 0x2624021809d0f3a 0x144c28881eb001e 0x27600985930a0e 0x27409288611921)))) (q (q (q (w 0x10c20b83b1019a 0x2c1d8409d80c6 0x10c20b8063013a 0x10c2ba812a8087) (w 0x61ae8001001e 0x42c98af51b15 0x3e06180d68003 0x184a021c1d10395)) (q (w 0x125a031c3fd15b2 0x17dc1bc409d9b6e 0x14945ef40cd8466 0x1ef43bc40db813a) (w 0x116a073c0130f02 0xd52075c2c10596 0x42639380ed057e 0x4e632088511275))) (q (q (w 0x1c0a0a0c26d19f5 0x4aa0c7c71f0796 0xb3c43b81a18a86 0xc8a0d5c6e519ce) (w 0x164c42f41bd8612 0x71e15182888387 0x171c0e5c0fd0eed 0x1bfc4778b7083a3)) (q (w 0x164c04d809f1996 0x72c38141e382c2 0x7460e88bba8397 0x1bfa0f4c1670255) (w 0x1da40fdc09f1996 0x7dc115420d99a2 0x14641f9841b031e 0x6ac36e41d183a2))))) (q (q (q (q (w 0x122c11a8463006e 0x18e42ea862f01d2 0x1e3c1e9836f0c7e 0x74438f8005081e) (w 0x106c20c841707e6 0x6ac1ac81f88357 0xfcc0e8871f0f1e 0x15e40d5c41b082e)) (q (w 0xb3c17781e304e2 0xfcc4b881d10e3e 0x3e437b41e38836 0x142c0f141f78e2a) (w 0xbbc11082150b26 0x3e437541e3859e 0x1c7c0f1820f8e12 0x106c20a83f303a2))) (q (q (w 0x14f414a897c83c7 0x17840f180050256 0x85e2c9843903a2 0x25e40fd81ab03ed) (w 0x1e44002853d12fa 0x10e40e8871f03c6 0x85c20d841507e6 0x116c2f081e30256)) (q (w 0x6ae1f981d10836 0x116a0e8c52312c1 0x3f437f41e38836 0x170c0e341f78ec2) (w 0x1c0c3bb81c78b76 0x3f438141fb8026 0x7dc10681fa842f 0xac20fbc41b082a)))) (q (q (q (w 0x1c7a0fdc013043e 0x2bca0fbc41b03ee 0x87e2c981f7000a 0x214c44e89bb1275) (w 0x8ae2e785bd0b9a 0x8ac3a88ca50eb9 0x8ae2e7862f000a 0x1b041df831f01d1)) (q (w 0x1bf41ac822b0a72 0x3e438487130e2a 0x28c11a422b800a 0xd6429c81210de2) (w 0x1bac36f86f70dea 0x2eec106878f0456 0x142078415043e 0x2b4c32584170836))) (q (q (w 0x1bfa051c1f702ee 0x28c115c6e101f2 0x28e0fb8ad31776 0x7dc569822b1775) (w 0x1bf40f9853a8457 0x2e1c07c82070e2a 0x81e20b80050f1e 0x1a0211bcad303f1)) (q (w 0x14e42d0837f018e 0x1bcc36f86f706b2 0x2e1c10386eb0db2 0x2b4c051822b046e) (w 0x2eec10681f7000a 0x1e3c10f84150836 0xbd437f40a3882e 0xbbc14f8662818f)))))) (q (q (q (q (q (w 0x1cdc01b8161018e 0x28c0ef864b039a 0x7dc5dd841b041a 0x105c3c78d73082a) (w 0x28e5dd81f7000a 0xd6411e8a210241 0x14640e1812a818f 0x48605181f70356)) (q (w 0x10545dd80c70f21 0x7cc32584170f1e 0x1bbc07c870c818f 0x2eec06381f88387) (w 0x70a063c121043e 0x2eec2ca80c708d6 0x3e438740c78242 0x4845dd80c70de2))) (q (q (w 0x1b7c07c86fc818f 0x7dc00280c701f3 0x25b2063c1211776 0x2404429893b1252) (w 0x164c2e6879b0387 0xdc55f8736840f 0x8340748235003a 0x1f342558cd48457)) (q (w 0xa7c12985890b0e 0x1bac3e5893b113a 0x164c06380f9040e 0x87c106878f0356) (w 0x16f42e688530146 0x103c325822b0b9e 0x2eec0908417000a 0x165420d841503ee)))) (q (q (q (w 0x17c411940a38ec6 0x6ac0fc81f30386 0x10545dd820d0b26 0x14207878f043e) (w 0x48420b841b03ee 0x83c3b180a3025a 0x3e40908bbb082a 0x7dc0028bbb0242)) (q (w 0x31e05787908147 0x1ddc07cc0050e95 0x106c38f86e50206 0x1416a897c8243) (w 0x484114830c8387 0x1bd4081878683ef 0x10dc0f981f98e5e 0x22d448b82078026))) (q (q (w 0x106c20b878f0242 0x9d42c3420d83ee 0x164c10682d505de 0x48411480a30356) (w 0xbbc0b08ce2841b 0x83e29082d505e2 0x1e3c45a8247040d 0x8ae12686f4843f)) (q (w 0x8d6375824d0ef9 0x240411a896d03f1 0x144c45a87f1040e 0x106c20b878f082a) (w 0x83410781f70242 0x2a3c11541f98146 0x81c31982350372 0x87c2a883870bf6))))) (q (q (q (q (w 0x834107801303f2 0x105409088b503ee 0x28c20d84170f1e 0x146444441218ec6) (w 0x28c09089b90a42 0x7de3a782d68373 0x144405781eb0c15 0x106c3c8871f0ec6)) (q (w 0x6e40098593082a 0x164c0d585870a5a 0x1d8c057867883f3 0x4c20d87910e3e) (w 0x10540fc829f0372 0x81e257893883f3 0x105420d80c31bb5 0x83605181210356))) (q (q (w 0x16042a9851f0f31 0x4c095827b125a 0x162424c83330372 0x6ac09083a90892) (w 0x62c10681f90b26 0x6e60d585930b12 0x1d2a0e8c1d10255 0x17740578513063a)) (q (w 0x4ac3cd876312c2 0xa7c16c81d10e3e 0x7e41d487910372 0x1e3c0518121041a) (w 0x28e20a84170836 0x1e543a583590739 0x18cc3c7871f0f36 0x4c0af85fb0082)))) (q (q (q (w 0x2a341b585530c96 0x28c20b841b04f6 0x1b92090c4150f22 0x6e63bb871f0206) (w 0x4ac0e88121041e 0x106c0d580a314b6 0x1cbc1f482fc83f3 0x48422d420d8e4a)) (q (w 0x296c0e8841b0256 0x4860fc81ab0146 0x161a0fcc27706d5 0x6ac2c9854901d6) (w 0x3ae1d4841b0146 0x1e3c2078633052d 0x11fc0af80410bf6 0x83e14b878e82bf))) (q (q (w 0x1bac37a86b30ddd 0x87c037871e843f 0x17ec319820f0f1e 0x4c1c383a917fa) (w 0x105c20a80a303f2 0x57c2ca84610836 0xe1c1d480eb17fa 0x105405181f90026)) (q (w 0x484325841b082e 0x6ac52d812b03f2 0x372c39440eb8146 0x2be42db8b3f0382) (w 0x6ac2c9805c8243 0x3f4388405d81d6 0x2020afc72d0f0a 0xb9c01b8247047e))))))))) (q (q (q (q (q (q (q (q (w 0x20600981c1033e 0x1dc22d8d7b0e91 0x2cd412880e900d6 0x4b4040871d0efa) (w 0xa340af80a10f1e 0x17ac02e829f0596 0x16ec39b860d0b82 0x15a400985810bf6)) (q (w 0x105c075864b02e6 0x106c20c84150146 0x20616087b680bb 0x48202ec0a300ba) (w 0x2840968c33047e 0x1cdc33b85eb0f32 0xbbc00985810b76 0x12642c3822102e6))) (q (q (w 0x49c49b83b5058a 0x106420d859500ba 0x3ac05185930356 0x6ac07582070c96) (w 0x106c05f405d8b26 0xed43db40a1882a 0x37205fc5930356 0x5e400280a119ce)) (q (w 0x2fc0bc889910c2 0x6ac075805d0146 0x1e3433587968143 0x162424c84190f22) (w 0x28400985930356 0xe8437540a1882a 0x4c3d9877d0f9a 0x85c12881fa817f)))) (q (q (q (w 0x106c38f8419082a 0xb2c3c884170f1e 0x28c2b480a10582 0x17602e883f082a) (w 0x1d2c0f580770191 0x1c7c3ce89890a22 0x286009878f0eee 0x282064c1cb0e3d)) (q (w 0x1740758593082e 0x37620d80a30582 0x3742c385270f6d 0x3760d5805d0b26) (w 0x282090c33d0389 0x106c075805d01ba 0x15d40518593082e 0x344a02ec1ab0146))) (q (q (w 0x1972050c2c90ab6 0x1e5c3cd879506b2 0x28e21f87910d0e 0x8a06ec05d088d) (w 0x372011c1250a92 0x2841f685130146 0x325c01180050026 0x4a40c58ca30b0a)) (q (w 0x1742ad8bb10592 0x1e3a011c05d1492 0x1e443cb879b1b12 0x5c43c683ed07a6) (w 0x1400980a10046 0x317c1d2845a8047 0x8c1b3800506fa 0x262405083f300ba))))) (q (q (q (q (w 0x164c110873c8047 0x2a3c45086408143 0x2940e340a386b2 0x3ae3538c4a81bb) (w 0xe43ec811f0da9 0x57e07880ef0836 0x158414e81ff0f6d 0x71600088ec8357)) (q (w 0xc9a0e3c10f0e15 0x14e41bf41f98c4e 0x143bb420786b2 0x6fc0138aea841f) (w 0x9140b38bee804f 0x9c2dd42178486 0x1cb408186f2804f 0x8ae25d88da843f))) (q (q (w 0x7a211bc3d90f25 0x7a617989711426 0x1fea115c5690456 0x105400542398976) (w 0x8f625d856c8477 0x902115c1d50455 0x1f457b423f84da 0x90e2ad84e68483)) (q (w 0x140a122c0af01d1 0x16b430a81ef06ae 0x1294339866f0ce2 0x1c0c0815509a2) (w 0x68c3368303002a 0x19642dd85eb180e 0xc542f689010b1e 0x1982003c44b0d2e)))) (q (q (q (w 0x1d3c5564015855e 0x60616082ac82ab 0x7be1c3827d1781 0xe3c21a8b790641) (w 0x189c17c87bd06f2 0xdba127c5fb0c66 0x140a128c42f06da 0x176c059844d00c2)) (q (w 0xc2c3d688870b96 0x10bc4c883bb060a 0x42c2d5838f0712 0x221a030c359022e) (w 0xef2059c3d507ae 0x18aa12ac3d7066a 0x2efc3cd425b83e6 0x1bdc0bb86f284c7))) (q (q (w 0x167437c85a30b4e 0x99e4eb812a84cb 0x7540e68b7b0255 0x7360b682c105e2) (w 0x202132c2650dd9 0x16c44be40818252 0x734160800505e2 0x1a8c4be42698302)) (q (w 0xb04002826905de 0x2f0a134c181039a 0x8846958b8b0926 0x9a451782ef12fa) (w 0xb042ad800500ba 0x1f32134c1810102 0xf0c3e287c90d1a 0xf4c3cd85bf0b2e)))))) (q (q (q (q (q (w 0x2e2c249850f0136 0x85447788d10906 0x91c35182211a56 0x143c782ef12fa) (w 0x2040e682c10ab6 0x9a60c082691792 0x9ae243814908c9 0x1a8c1108d2b101a)) (q (w 0xbbc178897d02c2 0x156c002818104d2 0x20419781cd0582 0xd143d840818582) (w 0x4c50987a084d3 0x9f62b0879a84eb 0x1f92036c06d0dc9 0x1b2a148c7d10b3a))) (q (q (w 0x4a14ac6d70b3a 0x994009429798de 0x206c401839884cb 0x1d4c2ce875e8553) (w 0x153a155c013000a 0xbba158c2a908da 0x4c0f081db1a1a 0x1d7c2cc875c8597)) (q (w 0xb66002882a85a3 0x25f2165c2cb0941 0x4c00282ef00e6 0xbbc10a82d90302) (w 0x4a039c2cb0026 0x1ce039818185e2 0xb42102c4f70409 0x1dd2165c013000a)))) (q (q (q (w 0xb1a168c76b0b3a 0xb1e45580130aee 0xa340098005150d 0x144434c407380e6) (w 0x1cc0f08be70b22 0x2c0a16cc0131156 0x21942de881b138e 0x7cc14286030c02)) (q (w 0x1e3a16ec1370026 0x1ac03880f50002 0x16f40d18231003a 0xb7e301860110ca) (w 0x16546c5854702d5 0x74479823085c7 0xb8c07880f300d6 0x91c16f82890136))) (q (q (w 0x99409b88ab05e6 0xa5c16882dd0f36 0xaac009829f05b2 0x896112850c85bf) (w 0x1e6c16f818d0256 0xa7c155807305ba 0xb7e16c829705a2 0xb7409582250f35)) (q (w 0xb4416f82790f7e 0x22ac03982d9052e 0x89614f80130556 0xa4423d867d058d) (w 0x31ca112c8ab044a 0xb641ed42918332 0x89614882250026 0x18e11280630025))))) (q (q (q (q (w 0xa4638b859d0e15 0x7940ed80630255 0x18e009818103c2 0x8940b18b6f04c9) (w 0xb3407d829084cb 0x7840f2812b052a 0x9e41798013031a 0x8940b1806304ca)) (q (w 0x2d02031c0131156 0x233c3cd81638b22 0x4ac0ec819505ba 0xbcc52989710596) (w 0xa7c039801315a6 0x58c40b418d88a6 0x236416e81670f36 0x4c00282cb0502))) (q (q (w 0xb743a5416380e6 0x18c00281630b8a 0x1d8c10e8013053e 0x58e00982f3031a) (w 0xbcc15d82bd0be9 0x1e9a0c6c01302c6 0x8c4035815700da 0xac0d185e50b7a)) (q (w 0x2b4c0b385fd04d2 0xb2c3a287a3026e 0xaf41798247031a 0x18c0cc801302c6) (w 0x1b65ff87948057 0x4a015c5050056 0x294c242415792e2 0x64c67f84f5096e)))) (q (q (q (w 0xd2c009812b032a 0xae031802b02ae 0xac009851b0a09 0x3e4009402b8302) (w 0x1b409b874a82af 0x137a036c013000a 0x31a43c841638ace 0x1d8a0b1c1630f1a)) (q (w 0x1714177829f05ba 0x58c095801304e2 0x19942e2844b12d2 0x1e5c3ca819d0bc6) (w 0x7845ff806d02ae 0xac03181b303b6 0xa12015c5050026 0x18e0f98c071216))) (q (q (w 0xac0bb82e906e5 0x132c015406d8026 0x33dc38f41638026 0x1c0c02280c101f6) (w 0x2040c081e50d86 0x16241f683f30042 0x3062aa81990026 0x12b42aa807304cd)) (q (w 0x1b418b81630182 0x6640bc406d8056 0x14b2060c02b095a 0x4c07dc585153e) (w 0x7c27582f082c7 0xac009817702c6 0x3ea00fc0c100da 0x3ee009802b02ee))))))) (q (q (q (q (q (q (w 0x5dc0028d6d12b5 0x4c0cc80fb0b22 0x304015801f00da 0x7e009802b19ae) (w 0x7e00f81991ba1 0x602015c8350f35 0xcaa036c1991476 0x7c25040c1803e)) (q (w 0x29e05381a281f7 0x1e6c14281f302ad 0x29c2f188530ec6 0xb0414f8073106a) (w 0x29e009806d01f6 0x1e540f981371225 0x20d43cd87630e96 0x1cc00280a702c7))) (q (q (w 0x1b407d82c1053e 0x140b140a78026 0x3ec160829f00e6 0x29c6b0801300da) (w 0x1b407d82cf05a6 0x29e00f832b0026 0xe8c6858daf0e3d 0x140ef853d0752)) (q (w 0x30400980a7003a 0x304009827705e6 0x4ac167873e814f 0x7c00980a70942) (w 0x4a053c0c10b22 0x7c25080c18bc2 0x29e00f8131014e 0xedc12385130561)))) (q (q (q (w 0x199424684cd06c6 0x206c22582a90bc6 0xe8c34340fb8a66 0x11843ca41638f1e) (w 0x3ec2698062831b 0x1e5c3b18795026e 0xb0414f801f0f32 0x24940ab801300da)) (q (w 0x29c0cc8013000a 0x7c19580730056 0x33200fc01f0942 0xae03882f906b2) (w 0x7cc09b879102c6 0x1e6c3ca878d0d52 0x165425e84bf0942 0x23dc3038b090a22))) (q (q (w 0x1d2c00f81990ec6 0x202031c013000a 0x9d4250805d12fe 0x1e3a031c01300c6) (w 0x7cc09b857b0056 0x12843cd879505d2 0x157449287630f22 0x16442b285630aae)) (q (w 0x143a586e500c6 0xae00f81990026 0x18e05282af0271 0x14142d084a70f31) (w 0xac036c4890f3a 0x1b400f402b803e 0x348429e8c04803f 0x9e43df8be90752))))) (q (q (q (q (w 0x7e009802b003e 0x4c0bb822d0f25 0xdc122402b803e 0x7c015813080e7) (w 0x29e5fe879a8057 0x7e00f802b06e5 0x1cdc0c081d50655 0x7b2015c013003e)) (q (w 0x7c39b8c930182 0x4a015c0130056 0xb4c095806d170e 0x220c009802b059e) (w 0xac167801f0e6e 0x335c015406d8026 0x1ebc01540c18026 0xae00980c100da))) (q (q (w 0x1b617881e902d5 0x1282060c02b0a09 0x1eec060402b8056 0x7c39b801303aa) (w 0x21fc3bb40138056 0x7c5298776803f 0x24200fc6e503fe 0xae06f803102fe)) (q (w 0x1ddc018c8830369 0x7fc215801f0056 0x10ac13781050216 0xafc13b861e803f) (w 0x26c0db81ab0256 0x17ec184863d0802 0x109c62486e70dd6 0x165436d86f10df2)))) (q (q (q (w 0x10ac005801f03fe 0x146c09540c18026 0x1c5c55d8b4b0eb2 0x336213801f03fe) (w 0x33405a82bf0355 0x1e3c1c9842b0016 0x30606081110002 0x103c08489ff086d)) (q (w 0x7ac00080c10e32 0x10ac0058201003e 0x1c437240c18026 0x1e045ff802c819b) (w 0xf6434287bd080a 0x4741c9878b0ef2 0x109c624849d0dca 0x165400580c101da))) (q (q (w 0x80421580010f1e 0x2e1c09540c18026 0x3ee0c888830a02 0xc4084c11f0eed) (w 0x1dda07dc1ff01f6 0x113c3cc41318492 0x12c428983d91b0e 0x1e443cb812b0f3e)) (q (w 0x31240ff85930a0e 0x3ec0b686c30b2a 0x144400f871f0182 0xebc323401f8b26) (w 0x14f432a83870632 0x306009842b0a36 0x194452f84750dd5 0xef41c98bcd14f6)))))) (q (q (q (q (q (w 0xc641d785810c86 0x30409589e7099e 0x3124000878f0992 0x2c15984270b2a) (w 0x15c207dc0130856 0xad4009829f0946 0x16042fd86a10c7a 0x4c21588d3003e)) (q (w 0xacc624842711c6 0x115432841398b2a 0x1d643ad8797086a 0x1a8409c849f145e) (w 0x172446985810cee 0xacc2138c4901f6 0x2c00f80010b2a 0x39a07dc0130856))) (q (q (w 0x11d4342802d17fe 0x1de43be878b006a 0x109c624811d0726 0x3ec07684a90dca) (w 0x1e3c2ca87370016 0x2672016c42b0002 0xc20583370162 0x189c31e83bd04aa)) (q (w 0x17642fd86430c5e 0xf644c883090b02 0xe4c3bc877d0f16 0x20c2138c49023a) (w 0x165407684a90dca 0x4c21580010f1e 0x5fc060812a8007 0xacc62484270992)))) (q (q (q (w 0x127c67340c18b2a 0xb406085c90272 0x1e7a001c01f0006 0x7ac3bb87630c56) (w 0xb6002807d047e 0xb438f810b041d 0x1b0a001c003003e 0xc579402d823e)) (q (w 0x36a001c593003e 0x1742ca8593029e 0x1a3c3cb401f8696 0x1e343c88497031a) (w 0x164c27584e90d3a 0xccc20a84190b2a 0xd4403ec013087a 0x10641a840c18832))) (q (q (w 0x1e5c347879481b7 0x13943c68791092e 0x10642ca859308f6 0x39e0098333082a) (w 0x17420c895f06a2 0x3ee20b878f087a 0x1c7c36181070eed 0x304529811f8836)) (q (w 0x10f402e8a668183 0x1e5a09cc0c10696 0x1e7c04e814f815a 0x16542c9871f0f22) (w 0x4c20d805d082a 0x192c20b82730f1e 0x10f409c8a8d0f36 0x33ec02e852e813b))))) (q (q (q (q (w 0x53c3cf409d813a 0x125c34e871f0f22 0x1e6c04e81290966 0x17420a85950b26) (w 0xd2c325843d0836 0x1e5a04ec0130182 0x1e443cf801f08ea 0x192c02e84150f32)) (q (w 0x27604e80c10696 0x15ba060c21f0f09 0x1a3c0c641398026 0x1e4428387970a8e) (w 0x10542ca85930d3a 0x4c325843d0666 0x287200fc01f029f 0x10641a8859500fa))) (q (q (w 0x55e00c8a2480fb 0x19c21d829301a9 0x10ec04e815705b6 0x106c29e80c900ba) (w 0x151c00f807d0256 0x7e0a7843d1b16 0x61c156406781f6 0x1f621e853d0256)) (q (w 0x116c09280170021 0x28940f140d58836 0x61c21d80d50096 0x12e04e806700fa) (w 0x116c04e843b1449 0x106c0c3804b00a2 0x12e04e807d00ce 0xb5c00e80371aa1)))) (q (q (q (w 0x17ec3178627041a 0x103c4da89d30bb2 0x56c0b08a630f1e 0x192c025812b02ce) (w 0x164c00f80670696 0x105c20a84190b2a 0x10f4199841b00ba 0x1d5a00fc013013a)) (q (w 0x1c643a8875f015a 0x16f4235812d0462 0x1e3c2ca879b0bb2 0x192c20d8417081e) (w 0x12e009805d082a 0x136a028c5930a11 0x12a033c0130902 0x12cc3348051092e))) (q (q (w 0x1742ca85930696 0x98410a8129048e 0x10f400f8221013a 0x15343c780e701b6) (w 0x10f420b801f0442 0x154c073869c803f 0x19a028c43d003e 0x68c01b872d0382)) (q (w 0x106c2dd85eb0c96 0x28141bd40378026 0x19dc01b878509aa 0x276c0a387370b02) (w 0x16542c98041025a 0x154c236833300ba 0x4c028843d003e 0x2b46dd8782806f)))))))) (q (q (q (q (q (q (w 0x17438e878b0efa 0x1e6c028864b0836 0x4c20b878f082a 0x276c172804a80fb) (w 0x7460182d68097 0x105c20a85950362 0x126439b84970096 0x19c26a81b30382)) (q (w 0x27419985950b26 0x10f400f855308da 0x1f401b80510c96 0x17ec31385810cee) (w 0x27420d821f0026 0x1cea01bc07d00a2 0x1bc05783590bfe 0x1b8c38e87610efa))) (q (q (w 0x18bc3f8889f0f36 0x4c2fd85c10bb2 0xa9405782888097 0x40c37086f90dd6) (w 0x192c02587f110a6 0x105c01b878f00ba 0xde20d8415013a 0xdc39984970a6d)) (q (w 0x19dc06084d50932 0x1742ca85930b02 0x11b404e83330836 0x14421e801f0aa6) (w 0x19c3cc40378026 0xccc01b82f30366 0x10f400f855308da 0x14f423b403780a2)))) (q (q (q (w 0x154401b852505e6 0xd42025c43d003e 0x61c5124017802e 0x10ec20c812b002e) (w 0x15442928051013a 0x12c064843d003e 0x1e5a00bc41b006e 0x1e643cf84970ca6)) (q (w 0x11b419985950b26 0x12cc21e801f0aa6 0x1740288017024a 0x2bc03b86ae802f) (w 0x1b0c3b1874b0052 0x1e3c20c878d0f22 0x105c08f8005082a 0x7e009841b0e3e))) (q (q (w 0xdd44ca838b0f39 0x1abc31783b90152 0x4c17d82f70bb2 0x17ec31383231ae6) (w 0xde400983330f1e 0x189c07483230772 0x17642fd862f0b82 0x5c36180291ae6)) (q (w 0x4c19984170f1e 0x1e3420d871f0e82 0x9c39b40378832 0x1b0c3cb802782e6) (w 0x192c3cd80ad003e 0x12e02e879f0026 0x14601b8989003d 0x12e028804b0e81))))) (q (q (q (q (w 0xa45cf80270f71 0xccc02587b30d8e 0x105c20a864b003e 0x1c7c01b820f0026) (w 0x62c043401f8836 0x11d43ef4027892e 0xccc02e868f0fca 0x4c00f834b0c96)) (q (w 0x9c62e87e6806f 0x164c2368461006e 0xd2c00b805d0b2a 0x164c013404b803e) (w 0x7c1a5805d0b2a 0x195c0cd845c80a3 0x1f742ec806705f2 0xdc02881f70fce))) (q (q (w 0xccc20b84150b2a 0x12c00f834b0c96 0x5c2ca880b0026 0x1f1a01bc01f0696) (w 0x121c3298125010e 0x1f3c00b833308da 0x7c1a587c900ba 0x9c3e3404b882a)) (q (w 0x11843e2846f0ca6 0x1f343e787c90096 0x10542ca8593006e 0xd2c00b833300ba) (w 0x5e20b878f003e 0x10da00fca090645 0x1ffc0f9809b1a2a 0x15043c640278026)))) (q (q (q (w 0x12e00987fe806f 0x1e6a028c55f0f35 0x141c3cd406783fe 0x1f6287879a80df) (w 0x1e6a043c50d0f35 0x13dc295409d8aba 0x30627b852c8153 0xb9a06ac4f70a5d)) (q (w 0x15543cd40db8026 0x3ee009853e81cf 0x15ca08fc01309b1 0x22443cd41478026) (w 0x55e4c4879a829f 0x16020b1c013086d 0x4c2c641678026 0x60600985ba82d7))) (q (q (w 0x17b20c9c0130bb1 0x4c2fd41958026 0x676009858e8337 0x18120d5c0131321) (w 0x4c30541b78026 0x76e009861083b3 0x1e6a0f0c0130d65 0x13dc44941e390ce)) (q (w 0x7b6009865a83d3 0x2b5a0fbc4f716c9 0x31ac3cd41ff89ee 0x83627b8ca28403) (w 0x1e6a10ac4f7158d 0x4c324421f99b6 0x8b6009866c844b 0x381a11fc0130cf1)))))) (q (q (q (q (q (w 0xc1c3cd424589ee 0x95600983aa8493 0x1a52132c4f70621 0x4c01d42678026) (w 0x86010879a8077 0x16fa134c0130a39 0x138c3cd426f8026 0x9d600987bc84e3)) (q (w 0x1a5a056c0130159 0x4c33542818026 0xa56009869a8523 0xa3a14bc0130d1d) (w 0x1243cd428f8026 0x4c2c140498026 0x7ee27b81fa8553 0x3720e8c1d10f35))) (q (q (w 0x4c09040dd8026 0x6000879a8243 0x552003c013000d 0x4c12741558026) (w 0x7160e2879a8027 0x122001c0030f35 0x214c3b580c503b6 0x1f0c0ca887d113e)) (q (w 0xc243a340498fb6 0x12ec0ea806c818b 0x7dc5cc406d82e6 0x1b40e2855b0582) (w 0x1b600281d50976 0x1b0c3c9811b10ad 0x46e21280f10ad6 0xcf431381bd16c1)))) (q (q (q (w 0x1e5c3c687990336 0x15ac00e803f0d86 0x5cc212811b19ee 0x16a40cd403f80da) (w 0x7343cf406d87c2 0x225c1c0809b00da 0x259c3c681730f2e 0x9340b1403f807e)) (q (w 0x18f433f80c48237 0x9340cd819d02c6 0xe146ab806b10ae 0x1ddc04d84250532) (w 0x5cc3cb88970f1a 0xfc5a8874b12ce 0x156c036879e818b 0x5cc3c68797018a))) (q (q (w 0x26c1c0889712ce 0x13144a8846a818b 0x1ac42b8795049a 0xc2414083850896) (w 0x64c2de8777084a 0x2d8401f89670f1a 0x1ac08d8856838b 0x355c21281eb070a)) (q (w 0xfc3bb81c504fa 0x2bfa01fcb551706 0xfac0ce411b81ce 0x2ac2ad84b0838b) (w 0x11aa055c18b092a 0x30c06c41cd835e 0x75609187928187 0x29413741db8eee))))) (q (q (q (w 0x2a3c317819283ef 0x2c56a87d2849f 0x2bfc0b689248557 0x322158c12b096e) (w 0x8a40f18689116e 0x1a2406441e387e2 0x15640f18a548567 0x45c3c941e3895a)) (q (w 0xad63818777022f 0x78c13283f107da 0x15642568a550ab2 0x9960c381fe83c7) (w 0xc4c1a4802d0f25 0xf4c0d5878d05d2 0x61c0ff858b0b22 0x6ec3bb80c106b2))) (w 0x1e3c0f181290f22 0x16c4ad116e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14967038066),(1,9298280538114655928417),(2,1581239),(3,307043890381960378622180450342),(5,123160269013145),(7,66498963705999737104867476),(8,6494010602255776071820),(9,31133418933302401050001414),(10,4612231017210392829981),(11,15101321425),(15,6774550139004043850762386988482574),(16,995415378846400626),(17,1139534413333717165),(19,5866704189812602503223),(21,8264929570074625835039),(22,626472622171549086412423716919),(24,869297544500732057),(26,8265145753304180457519),(27,113259361722383),(29,9150666050929243381857),(31,118210050777247),(32,1121499123901980838),(33,132503232192687),(36,623994323614131768301311352861),(37,63225878470682),(38,123158188458128),(39,132504104665263),(40,16846119026),(46,16980386015),(47,9224371956381260398750),(48,4126108831633705345393153301944409424080093211),(49,309519769833269771526138683421),(51,102816485367922),(52,7969822201140479205512),(54,4612167953620597448730),(55,16779214962),(57,86441553765684210439544854),(61,12953551001),(62,137455329493106),(64,139102583791803),(65,1008911882130751546),(67,16376021106),(72,1008893188419813407),(74,828746454143238233),(75,65289890294415920720978056),(78,16846250098),(80,1139533316036698293),(81,284754017687192385712879280150),(83,16980582514),(84,138555110105203),(85,2056429),(86,37783175096029308653264927),(89,1747449987975569480),(93,1116998272919207993),(94,9224371956381058842780),(95,931005870987166365753912754266),(97,66498963705999737104867468),(98,968376735967207579),(99,119850727104539),(100,12886196380),(102,83568722632727),(104,10200801309),(105,6936786505969716887692),(106,138554908246131),(109,1441187618913452080),(110,50032141623325),(112,864787346394046561),(115,16980598898),(116,1288046537603203086),(117,824254399991988377),(118,123158188507288),(124,1581110),(125,1693419988130267192),(132,12885696529),(134,16175194190),(139,15032918045),(141,139100704653426),(143,1657386792527724592),(144,13577312604387052888081),(145,10201342017),(151,9150593984536695742522),(152,12886179937),(156,11806425149670160793647),(157,255032272741467601822619418634),(159,7627097172625338603273428251639856),(160,1121530462734835865),(163,1711436585126035516),(167,9187451427393482580082),(169,12885696543),(170,481935193277063238),(171,12550856818),(175,74959857892689820389408833),(177,30790016974870),(179,413),(181,66528238829624),(187,139104932995265),(191,106114617548957),(192,432),(198,15973810278),(199,10604478608),(200,12886147169),(201,420),(202,416),(203,106115221545129),(205,428),(206,424),(208,869293695874465945),(212,103367400792108542871592982),(213,481935743771099215),(214,15033958558),(218,106115422879897),(219,4464634531228745654297),(220,12886196376),(222,12322906976431257542670),(225,9335169500119573962904),(226,63229167231079),(227,1008892084880941081),(229,12886179871),(230,130857387286671),(232,9335174016363585175666),(234,15033630785),(236,3959832602),(237,15033958552),(240,4243215057748501389391),(241,1139543211574140983),(243,869293695874433181),(244,8486340044054076768371),(246,517972787932479526),(247,574471885158684338592804446295),(248,17833685210871661313736710),(251,4243165518152532975645),(252,1932087675817869326),(253,579421832443650278667359617050),(254,104579020079579251822182474),(256,139100369076338),(258,100067639189619),(259,299616249518986732075724759071),(261,13355960682153648021583),(262,76473708738638733941047411),(263,1499200),(265,12765664863547799822362),(266,9298280536463375671411),(267,8597025012095827361942),(271,1139547610493157490),(273,106114684649640),(274,32989308665882),(277,8892384591956231446653),(278,3221610534),(282,8043645190834743615543),(283,123153691680859),(284,74962293182675219899588776),(285,122610244763801),(286,1085463728604979342),(287,4027015194),(288,8523224525002308313241),(289,1139543211775582383),(290,76473708738638733941039219),(292,129208119828594),(293,166037464145967),(295,517963990832963606),(296,104575662474892223461933079),(298,1117024664418975800),(300,12886196321),(301,563013179702468663),(302,869298093518168209),(305,14698299506),(306,9335178537559492239475),(307,66527433523256),(308,56628540203022),(309,74962256325246106538983592),(311,517964540790104090),(312,1126036807584383090),(314,463919145969901590),(318,16845856882),(320,7181451338),(323,122059683651726),(325,1558296054712582170),(327,69521130482871455388450832),(328,59380809293903),(330,1117024111509758049),(331,3948067152569081397327),(333,3506368),(339,1085495067438088337),(340,63779392602162),(341,1008928925030752401),(342,16711688380),(344,75566756096989432984698994),(345,120409409675420),(346,15033958556),(347,37478951172067865624117276),(348,1085491220019667089),(372,16175079502),(383,11437733490063571353655),(393,130856783577166),(400,1504246261309063238),(402,1504246261309030414),(403,1504245711217672206),(404,8855446079355061403737),(406,13960339598),(416,100615582834774),(417,139104396099819),(431,9335174027359171215528),(442,1540279456911474710),(443,1540279456911376406),(444,1540278906820018198),(448,102815008776220),(463,11437373169657520111647),(477,1558296054712647754),(479,1558295504352788506),(480,563016481593032760),(482,114852565058373786924490781),(486,1013431976647418013),(498,129204697292968),(511,6774938898422957770335480774737990),(513,12618009843415447429145),(514,508960090381549647),(516,122609439457431),(519,963870386419859479),(520,113260301246479),(521,981890281547505754),(532,10469777439),(537,15033680028),(555,123709622509688),(569,87421443227734),(570,563012083009675343),(574,132506654728361),(583,127008559784111),(590,981890282084376666),(619,12886196249),(624,1126023616599113886),(627,137455128527023),(630,1139513522008613021),(638,1932092074401251350),(651,106115422920857),(653,136905372475561),(666,37783396483988587696324687),(670,136903694753961),(673,106114617516185),(677,8892199941072773046440),(693,999895335215251601),(701,16711950551),(703,138555244347506),(719,563009333223759931),(727,79171347423311),(729,13208332681419566997542),(734,3449143),(736,3514655),(737,3547451),(739,139103322218524),(744,10470228065),(745,128105185640615),(751,3350823),(752,16980123821),(757,3547439),(759,139101174210617),(761,14899929111),(764,3547447),(771,1126030764498436270),(772,1139516821147476125),(775,3547457),(779,222656742391880),(780,224306009833544),(782,827016490278240978391219650574),(784,106115221545105),(785,869297544165040273),(786,3481935),(787,3514703),(788,16711999600),(789,68723839295538),(790,12618009843414642122777),(791,3449175),(792,12766142253354638237722),(793,3514711),(794,37783211917454912755327005),(795,2332704912893443004169322554933273),(797,1085497266461343889),(798,3514715),(800,12765561280206010277917),(802,9187347846251589001384),(805,15101321294),(809,563012083009781840),(811,3449191),(812,3481959),(819,999903033675735182),(826,1139540462862303419),(829,562999985562935327),(831,3481963),(833,13688047119174080364604),(834,7084369463005371957271),(835,14899937366),(836,14698373279),(837,1008928926641864878),(841,12322861933837510909966),(846,15101263958),(850,130856783667387),(851,122607224742041),(853,999901932285042838),(870,1139534414742806685),(884,15533198964176602939414),(896,574471886302310373981977960519),(913,16980386011),(925,12765664862997775466522),(927,76473782584190414391574709),(929,788217356300238993),(947,1121502422638100648),(981,1139541562709696626),(1022,76473708761184222754242733),(1026,3449209),(1028,1360149214235320358),(1029,136355549921511),(1033,1139534415682732189),(1036,122609439457433),(1037,1360143716006101039),(1039,123151275712537),(1041,123158188507280),(1046,139105000128685),(1053,869296444452176025),(1054,118208171548814),(1055,16980517099),(1061,1139532766213791901),(1063,86322065391674),(1064,2842939),(1065,3416379),(1067,118208171532312),(1069,891425031574052344718489616454),(1074,3481903),(1099,102815008776282),(1102,11437499272096421175318),(1103,3416411),(1115,139104395731117),(1126,596754504224666594391851450513),(1127,74962293218737005958398120),(1129,1135030266030686301),(1131,1414199006430732314),(1134,3449203),(1137,12953551021),(1143,1126002723596443802),(1146,9224425981983864504474),(1158,13651153631026661179442),(1159,15704998065),(1162,8781704123664878059662),(1168,139103993389278),(1169,72846562344933164710232208),(1170,130857387344046),(1176,136352327213111),(1177,136352328237113),(1182,123159933321309),(1188,76473782561663619087958172),(1201,1135044561158914283),(1202,9664471071),(1203,13892968607),(1204,16175079631),(1205,130857723322555),(1226,27506161805062804009533446),(1229,122056462155799),(1236,14430101654),(1241,13577312604388730871887),(1244,139101174431901),(1256,1121523865060974759),(1262,12765561280205473407007),(1267,106114483200145),(1274,12953452605),(1292,111225787599529900205940815),(1293,137454725898447),(1298,8117414168128732201100),(1302,9039909001651069100186),(1303,132504104698001),(1304,15772483815),(1307,15973802089),(1309,15704924334),(1310,1135039063466533051),(1316,129207516127419),(1318,136905572950073),(1325,1139547609687875765),(1333,12322888959833724805134),(1334,1845914700889494800027449255190534),(1336,10470162529),(1346,1751928294405693446),(1348,136905372844263),(1352,12322934001327489499150),(1354,1135039063265075407),(1365,999899733261754510),(1383,1013412731167154318),(1384,13577348635934797389872),(1388,106115020071065),(1399,71939720379227113057017998),(1407,137451437211762),(1411,10469777433),(1412,1126032413765877934),(1424,927828394320977935),(1433,16108069098),(1437,102816418226344),(1443,87421443301430),(1445,12953542829),(1446,14429708438),(1448,14429905055),(1450,14429708342),(1452,126456253825191),(1455,96217938911248),(1463,15032639513),(1464,12081045672),(1471,1135039063466139754),(1472,106115489980559),(1479,139101174456496),(1483,15033630751),(1488,9150670557826466054312),(1492,131957033476281),(1500,1080978821279375503),(1508,1117015867252736089),(1510,7896134288640320413774),(1511,14899396694),(1521,1071984816164249742),(1526,8560298174177856389209),(1527,842273747646120104),(1528,11745353806),(1532,7969822201690302128264),(1535,16712081639),(1537,15503974566),(1539,13208386729564038815782),(1541,139104396091578),(1548,1139543212782600378),(1558,9298285036216658911388),(1560,864776896872185881),(1578,15503646895),(1583,12282224726),(1631,137454927175895),(1638,137454926905518),(1648,15033680024),(1651,106115489980561),(1659,123705729695886),(1660,1121530463808970936),(1666,8302016720153317965966),(1675,136901614207129),(1685,1139548160517415093),(1692,1013410532143865998),(1698,1360130522537648145),(1699,136345952133207),(1705,623997044324505272270751916201),(1707,16778674290),(1720,8781474434036165386382),(1730,76473265958251212253388978),(1742,6899906536868456636566),(1767,134702188298408),(1786,127008559800489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1951303 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xb6016859304c9 0x4a40ee82b10ff9 0x3060738595024a 0x208c2138b711245) (w 0x165402e88b70182 0x12b409281290452 0x7ac03581628183 0x139c0be84ed0d56)) (q (w 0xfdc0d6883f01ce 0x39c2c480c103c6 0x30601688b7095a 0x1ddc2e381130d85) (w 0x6ea0f1c34b0377 0x3040f18ba103ba 0x12b40928589116e 0x2bfa060c02d01ce))) (q (q (w 0xb407380c10592 0x171c2c5402d8452 0x1ddc0b5810f0a26 0xe1c1d286e5116e) (w 0x12b402e879d06fa 0xe12060c02d030e 0x964091842500fe 0x30445b87930eee)) (q (w 0x22dc498402d805a 0x43c372402d805a 0x1e4a03fc7770e06 0x20ec17540c18852) (w 0x1e4a087c1e504ba 0xb54087816b92ca 0x1d2c0bb802d0866 0x1c7c0d68b97000a)))) (q (q (q (w 0x24406885c6805b 0xfcc5b7409181be 0x1da2048c6e50122 0x3460b1824f03e6) (w 0x34444e83930ed5 0x1c40c085f90bde 0x1b9400280810e96 0x76c1f983f10f1e)) (q (w 0x17cc0b1410f87e6 0x1094304876303e6 0x143a589b9048e 0x76c048871f021e) (w 0x4740e3410f87e6 0x5dc618877e82ef 0x43c03f41778dca 0x18dc04780a28377))) (q (q (w 0x58a047c0a500e2 0xdf4035845704a6 0x23c3b140a3870a 0x1d2c1e9878f0102) (w 0x206c3ca41c7800a 0x1cdc49081b30bd6 0xfc0bc82f10302 0x28c0f987630582)) (q (w 0x1b940e385e100ba 0x143a5810f0e06 0x1c7c1f687910376 0x43c58340918122) (w 0x24637280910f26 0x28e37f81150d7d 0x1a72087c2e90f31 0x27c1e9843f04de))))) (q (q (q (q (w 0x27e2e383ed0f22 0x1e3c04082070ec5 0x111c1d483a50f3a 0x143a58791013e) (w 0x171c38f80fd0eee 0x2441e9805d07da 0x864102409f8866 0x1e4a06bc29d01ae)) (q (w 0x12438540e181c2 0x1b43cb40498f4a 0xe0444b8bf10f3e 0x1d9a036c09b02e6) (w 0x14540db41bb842a 0x1dac5a581bb0fb2 0x1f6c3768359011e 0x10943c787c30e16))) (q (q (w 0x1d2c210841b11a6 0xc2047c5d1000a 0x18c3b240318a2e 0x6ac382874d0f62) (w 0x45436441b786b2 0x71e3e181bb8e12 0x1c3c3ab80630edd 0x71c1ac81b70fda)) (q (w 0x23c00580310556 0x143c7841b11a6 0x18e2108427084a 0x235c3ed81150dad) (w 0x1904052863f0b86 0x5bc41d411586b2 0x13e20d800b009e 0x28c0dd81150e05)))) (q (q (q (w 0x18c155804f0092 0x23c00585430062 0x1e3c20d842711a6 0x682018c421084a) (w 0x1260058ad902fe 0x1e3c210824f0f21 0x1d2c038881f084a 0x14212878f0836)) (q (w 0x106c01880490dca 0x26e413c86e48063 0x1d8c49e81f68093 0x124027c7030f22) (w 0x108401880810836 0x2a024c4250f1e 0x282031c1c303ce 0x5840318ad90122))) (q (q (w 0x13c16a89b905e2 0x1e3c210841b0092 0x12621280310102 0x20420d89b9009d) (w 0x13e212878f0842 0x18e3a5807101a1 0x1d4c3b580711139 0x23c1c98062811f)) (q (w 0x20420d804f048e 0x64c2de80490062 0x1094002878f0842 0x237444f80608063) (w 0x10140c9819504de 0x26c0af404987b2 0x93c13783c100d6 0x106c0058d47009f)))))) (q (q (q (q (q (w 0x1e241c883c080c3 0x2432030c03100c2 0x1f640f982a50d06 0x9cc03087530efe) (w 0x91c018841b04be 0x123c005406386b2 0x1843c9408f8836 0xf943cb40618836)) (q (w 0x10943c783590356 0x91c031806104f6 0x10943c7841b0016 0x1863cf841b046e) (w 0x1ac04d87430825 0x7cc1528163044a 0x1d443e1877d0f9e 0x91c018842100c2))) (q (q (w 0x1e34047841b0016 0x1863b186e5084e 0x16543a582ff08d5 0x91c13681930b7a) (w 0x9fa031c7630dca 0x2c018848f1bea 0x121c0c6408f8836 0x49c22980918b2a)) (q (w 0x164c0478d2b1816 0x18603080630dca 0x18e1e980a111a5 0x164c110821d1291) (w 0x225c1c8804e811f 0x106c3c9879d0f3e 0x5cc0fd8063011e 0x23bc3c7809b016a)))) (q (q (q (w 0x109c212859304e6 0x2c12380310842 0x2c6fa8b3b0836 0x13e03086e50836) (w 0x2ccc0b6835f0f3d 0x1e4c3bb80910092 0xa0c3c687990f22 0x1e3c213841b0016)) (q (w 0x114c0a18421084a 0x11ac20d800b0062 0x106c00581730b2a 0x1ac49981628093) (w 0x89c0f580e101de 0x2d451680650586 0xad43a5841b0016 0x2ffc23e816d0256))) (q (q (w 0x1b9400582410092 0x12602780310836 0x18636181090f25 0x18e07781af1805) (w 0x2d1c0f986e90325 0x234024876300d6 0x2860258762811f 0x23c02480630136)) (q (w 0x106c00582410e96 0x1e92031c08d009e 0x18c026408d979a 0x1d2a047c41b0062) (w 0x3bc04d80b50142 0xc420d81770072 0x1094044808f00c6 0x334374408980c6))))) (q (q (q (q (w 0x1e3c3a581f30326 0x106c01880630106 0x100c3bf4083884a 0x8d4126808f86b2) (w 0x23e047877c8143 0xa7c04d83d301ad 0x4e439d83bb02ee 0xe541c68329132a)) (q (w 0x18f41ac824f011a 0x7d40c0860f0536 0x1c4118813502c6 0x1e3c3a581930b7a) (w 0x33624e87c28147 0x1b94050808f0146 0xa6c319874b0106 0x108420d84270b26))) (q (q (w 0x1cdc212878f00c6 0x1c02041c0310112 0x7bc5f6837902b6 0x93c319808d0726) (w 0x3343c783590536 0x22623d878f00e2 0xd640f985130551 0x12437586e119f2)) (q (w 0x106c2138089009e 0x10943c780630842 0x1263a580830062 0x1f0c05f84f90805) (w 0x93c0b18633100a 0x1c45e4829b0326 0x13e05d878f0e96 0x12402780630dc9)))) (q (q (q (w 0xc4210841b084a 0x28dc133403180c6 0x1f62024c11d0fb2 0x2f240248257023a) (w 0x1f5409688088093 0x83c2ca8a8908d6 0x106c0c085eb0062 0x10940318049023a)) (q (w 0x106c018820f0b2a 0xc624780308093 0x18c39b80490dc9 0x13142cb80318062) (w 0x1e32024c7370ab6 0x225c39d87970612 0x1b4079404f8136 0x732024c0490062))) (q (q (w 0xaa2024c049098a 0x183c06d406d86b2 0x12439b40838302 0x23624d81c48113) (w 0x66a047c4150799 0x4a410240a189fa 0x7b2051c8f502f2 0x1d2c3ca8797026e)) (q (w 0x2fe006834e8177 0x165a00fc01f0649 0x12f449240cd84fa 0x93c2898a4c81a3) (w 0x6a06bc2a902c6 0x9dc0cb401b8312 0x187419e828e81b7 0xbdc4ca801f08d2))))))) (q (q (q (q (q (q (w 0xddc1ad835305f6 0x674317862506ea 0x192c2078b210326 0x1cdc345841b0832) (w 0x36c1c3815902ca 0x146c29e82f303be 0x1e442ca800504ee 0x135a00fc0010f1e)) (q (w 0x7c084c6e50836 0x1ce408e8734822b 0x454000868a823b 0x1e0423f8a30826b) (w 0x1a141c9800304ea 0x1e3c3bf80350ef2 0x3b421386e50002 0x49409381d103aa))) (q (q (w 0x454372811d026a 0x41d64003803e 0x6c201ac01f0212 0x73c01c8be313a2) (w 0xd408480ed009a 0xe2ca801f0006 0x2c0d880e10359 0x41c361401f8b2a)) (q (w 0x1c7c067877700b6 0x7c20d80170892 0x5a40b2809900d2 0x49c29e814f0aa6) (w 0x7e001827b024a 0x87c1a68d5315fd 0xe45f18d7100b2 0x9ec2ca8593001a)))) (q (q (q (w 0x2c06d81ad084e 0x184001801f0752 0x7c1d4800b01b6 0x73c03040358006) (w 0xea400580db006a 0x18b2001c003003e 0x2a14059400b85f2 0x1f8c1df81bd01ae)) (q (w 0x189417d83710eaa 0x6740aa8297113e 0x6ac184842d032a 0x7e1ac838f0722) (w 0x7cc2a8851300d9 0x5cc0b7876d1a2e 0xc437787dd0fc6 0xc8201ac4250f1e))) (q (q (w 0x265401cc3bb085a 0x1d403c889f0c4a 0xbe40508195033a 0xe3c1c88387006a) (w 0x7c1ac83890726 0x1d2c212878f0062 0x24536813c803f 0x116422f885b08e2)) (q (w 0x177c327865f08a2 0xc2417c86190c2e 0x195c3128039060a 0x64c0ce80a1113e) (w 0xe241c78391032a 0x10943c7819905f2 0x5b457f4009803e 0x164c0378d571b9e))))) (q (q (q (q (w 0x4aa001c4210006 0x10c2798be30472 0xffc199821b003a 0xa5c6ab806f064e) (w 0x16542c987eb0612 0x114c20d8421084e 0xd6212878f05f2 0xa8405881510275)) (q (w 0x76411782330422 0x355c09781eb050a 0x109420d859302e6 0x64c2de819510a6) (w 0xc3ae8789006a 0xd6c1b6819d0c4a 0x10943c783910012 0x1744094003803e))) (q (q (w 0x7e20d856a8013 0x67201ac2af047d 0x34201ccc070cb2 0x11d4314404382e6) (w 0x80c3c680870a62 0x1e440d781290662 0x2494235817b0f2e 0x164404e80510f3e)) (q (w 0x13657f811b0b26 0x1b9438f806301ed 0x16e035807100ee 0xe1438f841d018d) (w 0x1ac02d878f169a 0x64c04d85bd0466 0x4b43b181f30096 0x16e262846b035e)))) (q (q (q (w 0x8a402d80d102f9 0x1861a081b880b7 0x18e0028c5f179e 0xae455589690089) (w 0x1e4c5128141090e 0xf4c1f083d90e06 0xa244288212808b 0x1b607580d280d3)) (q (w 0x26c03680a50e05 0x1ddc152804500d2 0x18c33d871f000a 0x155c3c8879f01aa) (w 0x61c23085930ac6 0x181c09481250312 0x1ddc0be8175097a 0x16c3a5800518aa))) (q (q (w 0x9240ba40458ec6 0x1140268c5502fa 0x13608b8702808b 0xf841e281ab021d) (w 0x1c0c02680230f3e 0x1363c880050eee 0x1a8402680b500d9 0x317c3c8835902ce)) (q (w 0x1360948c550d12 0x130c198824b08d5 0x7f202dcc550e6e 0x10645cb40638612) (w 0x18c3c6805b1032 0x66c0ce863d10ca 0x26a202dcc5506b2 0x602030c00500c2)))))) (q (q (q (q (q (w 0x102031c1a30bd6 0x12dc34384871752 0x1a623584670b2a 0x1044034812d00c5) (w 0x1cdc02d878f00c2 0x16e38f8c550f2e 0xf4420a823b03a9 0x16c3c8884f0ace)) (q (w 0x315400287770506 0x1e5c026871f0396 0x4940b88189030e 0x1360228157000a) (w 0x16e0028c5f0191 0x145401886350e3d 0xd0c3ce879f0b2e 0x8b2018c4bd17fe))) (q (q (w 0xd6401887990382 0xc415987908063 0x1ddc0ab870300b6 0x4b42b28737000a) (w 0x5e425e846b008a 0x89a018c04d18aa 0x2a40dc806504be 0x12f40028bff0686)) (q (w 0x984065822680b7 0x28f44058a5b0a52 0xb0c14e80b500b6 0x5145f7812b0062) (w 0x5e425e856508d6 0x1140ab8c55009a 0x2ffc021873e8063 0x9aa026c2c50ab6)))) (q (q (q (w 0x16e0b984bd0686 0x1394148832d0f19 0x17401640618932 0x13142ad880b09ce) (w 0x49c026805b02f2 0x12402281290062 0x16c0bc82010332 0x1140188127009a)) (q (w 0x2040a9402d8252 0x13144058243083a 0x912031c7230f26 0x11ac40581af00c2) (w 0x18c3c884c508c2 0xb403380490e3e 0x16c3cb81790332 0x49c09482c5009a))) (q (q (w 0x119a016c0450062 0x5e40928149090e 0x174a024c4c5096e 0x2494230846b02da) (w 0xb40188045009b 0x16c25e804880b7 0xf4c14540498062 0xc240c3809b0cea)) (q (w 0x1e340bc88f50c7a 0x2ccc26184c50336 0x814021804d0f2e 0x1e440248bff014e) (w 0xb4022855b0062 0x165442580c08093 0x1c8c02686890e3e 0xc4022802d0092))))) (q (q (q (q (w 0x1263528044805b 0x18a4123854b1261 0x16f450c839f0f32 0x4b40b381930cee) (w 0x1e343cb812708da 0x1184235878f0f26 0x107c021804d124a 0x1c7c024841d082a)) (q (w 0xc43a580450d12 0x242024c02d0f3e 0x114c0d6822b0c8a 0x19c6ab405b824e) (w 0x1ac119406184fa 0x1e3c2de84fb070a 0x2b40d581930502 0xcc43c6830900c2))) (q (q (w 0x4b40d781a500b6 0x134492846b0f2e 0xc43a580450086 0x1e443c983d901be) (w 0x16e016879f0092 0x132031c419050d 0xe94042404d80c2 0x105c030c38506fa)) (q (w 0x18c3c680ad0f1e 0x24942358797035e 0x1e44016879f0086 0x114018804d0092) (w 0x222021c05b01be 0x10c38f89250332 0x10e0188045009a 0xcf402380570d85)))) (q (q (q (w 0xa4432988970666 0x1e5c24d878d0146 0xa443c840478f3e 0x11c6ab829907a2) (w 0x126c0a4846708da 0x28ec3cc81250312 0x12dc3c6879702f2 0x164426184bd098a)) (q (w 0xb43cf80430b2a 0x1c7a016c0450062 0xe1407b878f00ee 0x4dc00e823300d6) (w 0x64c2de859504d2 0x1e3423a87988063 0x5cc26384bb0f2e 0xf443c880310e6e))) (q (q (w 0x24c2021c5910b2a 0x1a4401080fb0102 0x2ccc0b3846f0cea 0x5cc12184c70f32) (w 0xf440378513051a 0x1e7c053879d0b2a 0x355c0f582990086 0x1e540ab874b0b22)) (q (w 0xc439b4021805a 0x1d2c0f582990042 0xb43ca81571aae 0x2e3c3bb40218b22) (w 0x12d43cc80438382 0x1c0e240458366 0x15a402287970176 0x1cdc09b822d0452)))))))) (q (q (q (q (q (q (q (w 0xc7c08640078f2a 0x112c04684910f32 0x67433f87970176 0x199c17840458f2a) (w 0x10443cc81c10eee 0x1e7c0228a49096a 0x8b400e81b3000e 0x1654114813704d2)) (q (w 0x8439b802d0f2a 0x1164cd81a8800f 0x10443448c5f0f22 0x1e640e0819f003a) (w 0x11e52484b50f1a 0x143bb85950f2a 0xf4405c80c88093 0x1e3418487910d12))) (q (q (w 0x23424887990972 0x1e7c02487970896 0x66c31985910b2a 0x1e540ce867f10ca) (w 0x9b40914049800a 0x8340a587930082 0x4940c581870046 0x12400287770252)) (q (w 0x8439b80070e96 0x11c0bc4023805a 0x1d2c00287770046 0x6743198865000e) (w 0x842ca87370336 0x27a003c02d0f2a 0x1a241e883c70172 0xa043cf83090f22)))) (q (q (q (w 0x1e343cc844b011a 0x5cc26384bb0f2e 0xb43ca8021000e 0x4c2003c5910b2a) (w 0x1e4c0f9874b000a 0x144c1f683f109fe 0xc2441685890f22 0x64c140879f11ba)) (q (w 0xb43ca844b011a 0x131c3c687630b22 0x12ec59987990f2e 0x1c260817b030e) (w 0xa542e387928043 0xa1405385890546 0x60431585c30f3e 0x83c2c88d5703d6))) (q (q (w 0x2ccc0c3802115fe 0x164426084bb02f6 0x1e42010c0070ec6 0x1e4c39185c701ba) (w 0x1e7c05385890076 0x140f587770c56 0x8e3b18aff1aae 0x742088aab0021)) (q (w 0x7046a2819f0d86 0x463c680050eee 0x7cc025809b0061 0x67443280110e96) (w 0x61c0c287990046 0x12fc24981250312 0x1cdc0be81751612 0x164400387630042))))) (q (q (q (q (w 0x1e01687950b2a 0x11b426884ef0f31 0x71401c818b045a 0x1c3cb81791476) (w 0xb43ca874b026e 0x109c67040118e6e 0x8e50d80219032 0xc6372839303c1)) (q (w 0x1a9c3c887930f1e 0x1044344841b084a 0x8e39b80230f1a 0x51c14f82f10321) (w 0x6cc0b386a107b2 0x2b3c1fc82b88073 0x114239403b8d12 0x1e4401d87930072))) (q (q (w 0x1e3420880370d12 0x18cc00e80230662 0x1e7c0cd8269045a 0x126439b81370686) (w 0x6cc021402392d6 0x1cdc09b8737045a 0x440118a3d0f32 0x333401687950e96)) (q (w 0x109c0d64011800e 0x85a011c3310832 0x102427882a70316 0x1e6436183490626) (w 0x4b40d981c1037e 0x8c00e81a3033e 0x1cdc18b819d10ca 0x1e4a011c0050eee)))) (q (q (q (w 0x1a9c62f87910062 0x3672018c6890836 0x1ac37286c3119a 0xde40b881031a8a) (w 0x1e5c5bf863310ca 0xd640cd819d05f2 0x1e7c3c8878f015a 0x17420a8417002e)) (q (w 0x1ddc018871f035a 0x44011878d000a 0xb43ca8737199a 0x460038597000e) (w 0x159c3cb820b0f21 0x1ac0d440178aca 0x1dda011cc5f03d2 0x8c471874b04b6))) (q (q (w 0xc5c3ca87370822 0x18ec36140318ec6 0x1ddc0e081bf0f32 0x67c3a581b3000a) (w 0xde198801d04d2 0x8c03580730e3d 0xc4134874b03d2 0x158c0c3879f0f22)) (q (w 0x1d8c0be81750aae 0x19fc01b878d002e 0x6742e0863310ca 0x442c980ab0336) (w 0xb43ca8737000e 0x27413e817c8023 0x55c134874a802f 0x440038017199a)))))) (q (q (q (q (q (w 0x8e39b802d0f2a 0x1e3c3c9800b0dc9 0x165c000841b0d4e 0x8c208819b0c66) (w 0x33340ab874b0e6e 0x1e540088007002e 0x182005c317005a 0x11bc4d940018002)) (q (w 0xcc400e82688047 0x5c66681570e96 0xb43ca8011000e 0x46005878d0e6e) (w 0x1e3400884190041 0x1ec3bb400b8016 0x404083829f0dca 0x4605786c3047e))) (q (q (w 0x41c37281b50eed 0x5ea00bc6c30202 0xba43bb8a9502fe 0x5ac0c78107002e) (w 0x1b0c0d389670e3e 0x86005878d007a 0x1e4400880170ec5 0x259c38f80210023)) (q (w 0x2c3c6803d034e 0x259c008871e802f 0x2c3c6803d034e 0x44391816a8023) (w 0x259c38f803d002e 0x88a008c00b0f1a 0x6b40e989e70a86 0x41438186e502d6)))) (q (q (q (w 0x106400bc79301fe 0x259c38f8011050e 0x1e3a008c00b0f1a 0x37c11480770002) (w 0x355c073879e8043 0x76411f81eb054a 0xde04e8afe8063 0x1c066403995de)) (q (w 0x1c01c403b8836 0xe601d802d0016 0x2bfc00186230d85 0x4c0d48275004a) (w 0x164c21287930f1e 0x18cc00e80f319ee 0x12c01b40038336 0x26c05a876315de))) (q (q (w 0x44003874b0006 0x1e4400e802d0f2a 0x10d43c940038016 0x26c1dc8cf70642) (w 0xd640ab87630062 0x9d40cd80a10c4e 0x2d443bb878f05f2 0x1e540088003000a)) (q (w 0xe3c8801d005a 0x4c403f8d390f25 0x5cc0274013800a 0x1d8c01c878f003e) (w 0x3743c9883d0d86 0x1ddc098807f0226 0x18f43818791062e 0x4400580130336))))) (q (q (q (q (w 0x6a4062878e804b 0x1e4401c8cf71a0a 0x44005819b0c66 0x152018c02d0f2a) (w 0x6c0a68057017e 0x4440e986e50362 0x94018879314e2 0xb400187030026)) (q (w 0x740088317000e 0x7643b140038016 0x7846ab81eb0532 0x1e3c0cd863d04a2) (w 0x164c20d84250f26 0x1ac07780f50136 0xb43ca80110006 0x1c7a001c791003a))) (q (q (w 0x2d640d84013802e 0x25a00bc1d30c42 0x56c498857b0752 0x4b40a68231001a) (w 0x24c1d2808a801b 0x9d200dc06517f2 0x963c7808b012a 0x82c0258b7f0ec5)) (q (w 0x14c00480250002 0x4ac032874b0036 0xada004c1c9039e 0x11bc0c1813f03e2) (w 0x8c43ce813315a2 0x91c13981630106 0x1e6409582090012 0x8f40d981c9039e)))) (q (q (q (w 0x72c07e800d0362 0x1d2c00b87770372 0x59c34886770e3e 0x64c2de819d0cfe) (w 0x30a004c7950026 0x6240c387970c62 0x44005816f02da 0xfcc007400d8f22)) (q (w 0x8fc152829f0f3e 0x82c3cb400f8ec6 0x194007815702e6 0x6e40e5800d0256) (w 0x240028d710eee 0x66c0ce863d0cfe 0x1e5400880070026 0x1c7c0058791005a))) (q (q (w 0xbc07280e30d86 0xc38f80290066 0x5a001c01d0022 0xa943bb4009800a) (w 0x1c8c3cf8009047e 0x72a006c7630026 0x34009808f0012 0x2638f801d01c6)) (q (w 0x36146ab84990389 0xf3c14982990ace 0x1b0a006c567078e 0xc38f80290012) (w 0xb4003800b0022 0x125c2be807c8013 0x143a58aef0096 0x76415181eb0eee))))))) (q (q (q (q (q (q (w 0x2dc38183fb047e 0x741e883c70136 0x2434487630842 0xb4003800b0006) (w 0x16cc62f400f8856 0x2bbc32c844b025a 0x158c0ce8797122a 0x743ca801100a2)) (q (w 0x2c00180090d12 0x1e7a009c02d000e 0x1e4c3818723006a 0xf44007809b016e) (w 0x1a2421087630026 0x1c0a001c0030012 0x26c05b823f055e 0xccc535878e8013))) (q (q (w 0x1e643ce84f10af6 0x243c381808d002a 0x158c1e983ef0f2e 0xf441e480510156) (w 0x1e7c0cd86270012 0xc3ca80110e46 0x1c34487630842 0x15ac491400f805a)) (q (w 0x1e7c04680090f32 0x158c2ac8797121e 0x4418b80510156 0x1a243b184210f2a) (w 0x3c01680070016 0x1d2c02582628013 0xa8c0f58777000a 0x2dc381823f03b2)))) (q (q (q (w 0x1d8c00483d10136 0x2f2004c6890842 0x13c2007c3c707e2 0x1b0c1a181d71832) (w 0xccc19c833b0f32 0x3c20e878f14d6 0x2c003802d0f2a 0x13843c980030022)) (q (w 0xa7c673400f8012 0x1a842cf81470eee 0x13c424c843102ce 0xcec3cc86c303ae) (w 0x1e3c53583330672 0x4e0cd8627083a 0x258c3ce85350f2d 0x5ac51782ad0f32))) (q (q (w 0xf1c02f83d304b2 0x189c007879f0026 0xc3ca80110336 0x1c00587630e3e) (w 0x242708793005a 0x1e4c085802a801f 0x1e3c343857b074e 0x13c4467833314d6)) (q (w 0x189c092808d0f32 0x5ec3cb890f0f3e 0x2ac2b185590336 0x1c007859300a2) (w 0xb43ca80110016 0x3e004871f0006 0xcec27881d70d85 0x32fc3c78a6b0666))))) (q (q (q (q (w 0xf4405c8c2c8027 0x4c3cc40158ace 0x10743c78a6b0672 0x5cc3ca84b1002a) (w 0x10ca009c42b0ace 0x10ac009800d07e2 0x1e5c0b680090006 0x3c0cd862702e6)) (q (w 0x1e5400880070016 0x339c0c7400d805a 0x10541e882930396 0x1c7c0068793011e) (w 0x2c00785670012 0xbe40fc819a8013 0xa345178258801b 0x9f46ab86c30f32))) (q (q (w 0x189c22586931522 0x1e3c01f819b0502 0xb43ca8309001a 0x5cc3cb80030022) (w 0x3e00487910016 0x20fc6b882710afd 0x1b0c5af816f013a 0xce419d87970f32)) (q (w 0x317c0068a6b0612 0x143bb810b0e3e 0x66c3138003000e 0x4400580090f22) (w 0x1c7a009c02d0f2a 0xc244ee869316be 0x1e7c3cb8aef07b2 0x4c57f811b013a)))) (q (q (q (w 0x18f43138003000e 0x1e4400787630336 0xb4008800b0012 0x96402580f88027) (w 0x15aa00ac71f015e 0xd6400c878f084a 0x1e7c1fa890d01b2 0x126401140178f22)) (q (w 0x155c1a184970f32 0xa7c156879d002e 0x26c05282850e06 0x143a5804b03e6) (w 0x59c33b842b000e 0x6042e1819311ba 0x19fc105879702de 0x1d8c0098015033a))) (q (q (w 0x243c8800b001e 0x5e01687950022 0x2d4402c815d0299 0x2d7c0d9878f0362) (w 0x48408f8a6b0d86 0x1e641a684990672 0xc5c2ab8343092e 0x16ba00cc42b0f2a)) (q (w 0x1e3c2c98a6b0ad6 0x126404d8b55092e 0x18ac2cf823f03e6 0x643cf83d9054a) (w 0x1e5c00a80170eee 0x19dc33f80130416 0x66c0b3819d0c4e 0x44003800f0ec6)))))) (q (q (q (q (w 0x1e44001802d0f2a 0x215a007c00b0012 0xee405040138232 0x4c3c782f9001a) (w 0x7c07886c300d6 0x26c057871f0836 0x4e3ca82a5047e 0x55c3c7803f0001)) (q (w 0x1e5c184820b001a 0x19fc3c8800302e6 0x240078793033a 0xb43ca80110016) (w 0xea41a582548003 0x111436182e1070e 0x6e4083823f0886 0x1ddc3b1871f015e))) (q (q (w 0x24c45dc8026801b 0x15ec3d58b550686 0x29ac0de878f0f2e 0x17400686cd0666) (w 0x1c0c009879f07e6 0x66c313877701ba 0x8fa006c7630f2a 0x341405281a713ea)) (q (w 0x400687630e06 0x243c8800f0f26 0x1c00580110006 0xa7c5c04013805a) (w 0x7cc04d828519ee 0x2742cb40158096 0x4c0bf817b002a 0x1d8c0c085c30836)))) (q (q (w 0x400680050e96 0x243c8800f0f26 0x1c00580110006 0x12c0104013805a) (w 0x4c38f80af01d2 0x1d8c00680050e96 0x1e4c0cd85c10002 0xc0048791001e)) (w 0xb4003800b0022 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h55 h59 h61 h67 h69 h73 h85 h95 h123 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u21 := (R u85 Z1023 85)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1659 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u17 := (R u97 Z3990 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have good : Claims4 f s1951303 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1274,(R u63 Z2385 63),Z3593⟩,⟨Z548,Z1444,Z2691,Z3832⟩,⟨(R u16 Z782 16),(R u34 Z1800 34),(R (R Z2935 u59 59) u61 61),Z3946⟩,⟨(R u18 Z1089 18),(R (R Z2219 u105 105) u123 123),Z3222,Z4073⟩⟩,⟨⟨Z304,(R u82 Z1329 82),(R u127 Z2424 127),Z3682⟩,⟨Z624,Z1502,Z2767,Z3873⟩,⟨(R u18 Z890 18),(R Z1979 u55 55),(R Z2991 u50 50),Z3969⟩,⟨(R (R Z1154 u31 31) u55 55),Z2243,(R u63 Z3269 63),Z4103⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z1390 u95 95) u123 123),(R Z2482 u128 128),Z3756⟩,⟨(R (R Z669 u69 69) u73 73),Z1530,(R u127 Z2847 127),Z3903⟩,⟨Z948,Z2030,(R Z3094 u59 59),Z4031⟩,⟨Z1191,(R Z2302 u61 61),Z3337,Z4123⟩⟩,⟨⟨(R u1 Z423 1),Z1424,(R (R (R Z2641 u99 99) u113 113) u123 123),Z3800⟩,⟨(R u16 Z725 16),(R u16 Z1618 16),Z2892,Z3924⟩,⟨(R u82 Z1007 82),(R Z2089 u33 33),(R u127 Z3163 127),Z4050⟩,⟨Z1226,Z2339,Z3536,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1288,(R u63 Z2394 63),Z3602⟩,⟨(R (R Z562 u67 67) u73 73),(R (R (R Z1471 u21 21) u31 31) u61 61),Z2700,Z3840⟩,⟨(R u16 Z786 16),Z1866,(R (R Z2960 u113 113) u123 123),Z3951⟩,⟨(R u85 (R u82 Z1108 82) 85),Z2224,(R Z3227 u128 128),Z4077⟩⟩,⟨⟨Z309,Z1341,Z2430,Z3704⟩,⟨Z631,Z1507,Z2783,Z3880⟩,⟨(R u82 Z910 82),Z1994,Z3004,Z3975⟩,⟨(R u85 Z1159 85),Z2268,(R u63 Z3273 63),Z4109⟩⟩,⟨⟨Z382,Z1395,(R (R Z2487 u80 80) u128 128),Z3763⟩,⟨Z703,Z1535,Z2855,Z3908⟩,⟨(R (R Z964 u67 67) u81 81),Z2047,Z3113,Z4035⟩,⟨Z1211,(R (R Z2324 u101 101) u105 105),Z3445,Z4129⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z1428,(R (R Z2645 u99 99) u123 123),Z3806⟩,⟨(R Z750 u31 31),Z1643,Z2901,Z3929⟩,⟨(R u82 Z1012 82),Z2171,Z3177,Z4055⟩,⟨Z1234,Z2348,Z3542,Z4159⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R u18 Z1299 18),(R u63 Z2401 63),Z3620⟩,⟨Z601,Z1480,(R (R (R Z2726 u21 21) u55 55) u61 61),Z3858⟩,⟨(R u16 Z790 16),(R Z1877 u33 33),(R (R (R Z2964 u105 105) u113 113) u123 123),Z3957⟩,⟨(R u82 Z1115 82),Z2229,(R u127 Z3254 127),(R u97 Z4084 97)⟩⟩,⟨⟨Z317,(R (R Z1366 u31 31) u59 59),(R u16 Z2450 16),Z3721⟩,⟨Z638,Z1513,(R (R Z2804 u102 102) u114 114),Z3884⟩,⟨Z924,(R (R Z2010 u99 99) u101 101),(R (R Z3017 u106 106) u114 114),Z3979⟩,⟨(R Z1180 u95 95),(R (R Z2275 u100 100) u106 106),Z3319,Z4113⟩⟩,⟨⟨Z395,Z1403,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3774⟩,⟨Z716,Z1540,Z2872,Z3914⟩,⟨(R u18 Z972 18),(R (R Z2060 u100 100) u102 102),(R (R Z3120 u123 123) u128 128),Z4040⟩,⟨Z1215,(R (R Z2328 u101 101) u105 105),Z3464,Z4135⟩⟩,⟨⟨Z522,Z1433,Z2654,Z3813⟩,⟨(R (R Z773 u80 80) u95 95),(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2909 u128 128),Z3935⟩,⟨(R u85 Z1058 85),Z2179,(R Z3200 u61 61),Z4061⟩,⟨Z1247,Z2365,Z3574,Z4163⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),(R u82 Z1322 82),(R u127 Z2416 127),Z3641⟩,⟨(R Z617 u80 80),(R u85 Z1490 85),Z2753,Z3862⟩,⟨(R u16 Z794 16),Z1962,Z2969,Z3964⟩,⟨Z1129,Z2235,(R u63 Z3265 63),(R u97 Z4096 97)⟩⟩,⟨⟨Z334,Z1375,Z2462,Z3737⟩,⟨Z654,Z1526,(R u127 Z2840 127),Z3896⟩,⟨Z936,Z2019,Z3087,Z4025⟩,⟨Z1187,Z2294,Z3328,Z4119⟩⟩,⟨⟨(R Z404 u80 80),Z1414,(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨(R Z721 u80 80),Z1546,(R Z2883 u55 55),Z3918⟩,⟨(R u82 Z997 82),Z2076,(R u127 Z3153 127),Z4046⟩,⟨Z1222,Z2332,Z3493,Z4139⟩⟩,⟨⟨Z532,Z1439,(R Z2673 u50 50),Z3827⟩,⟨(R u16 Z778 16),Z1763,Z2922,Z3939⟩,⟨(R u85 (R (R Z1072 u69 69) u81 81) 85),(R Z2196 u59 59),Z3211,Z4067⟩,⟨(R Z1259 u17 17),(R (R Z2380 u102 102) u106 106),Z3579,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z1282 u73 73) u81 81),(R u63 Z2388 63),Z3594⟩,⟨Z557,Z1447,(R (R Z2696 u100 100) u114 114),Z3833⟩,⟨(R u16 Z783 16),(R u34 Z1802 34),(R (R Z2938 u59 59) u61 61),(R u97 Z3948 97)⟩,⟨(R u18 Z1094 18),(R (R (R Z2220 u99 99) u105 105) u123 123),(R Z3224 u128 128),Z4074⟩⟩,⟨⟨Z306,(R u82 Z1331 82),(R u127 Z2425 127),Z3683⟩,⟨Z626,Z1503,Z2768,Z3874⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1982 u55 55),Z2992,Z3970⟩,⟨(R (R (R Z1155 u21 21) u31 31) u55 55),Z2255,(R u63 Z3270 63),Z4104⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z1392 u95 95) u123 123),(R (R Z2484 u80 80) u128 128),Z3758⟩,⟨(R (R Z670 u69 69) u73 73),Z1532,(R u127 Z2849 127),(R u97 Z3905 97)⟩,⟨Z950,Z2031,(R Z3096 u59 59),Z4032⟩,⟨Z1192,Z2306,Z3339,Z4124⟩⟩,⟨⟨(R u1 Z424 1),Z1425,(R (R Z2642 u113 113) u123 123),Z3801⟩,⟨(R u16 Z726 16),(R u16 Z1620 16),Z2895,Z3925⟩,⟨(R u82 Z1008 82),(R u34 Z2125 34),(R u127 Z3164 127),(R u97 Z4052 97)⟩,⟨Z1227,Z2341,Z3538,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1290 18),(R u63 Z2396 63),Z3613⟩,⟨(R (R Z564 u67 67) u73 73),(R (R (R Z1473 u21 21) u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z3842⟩,⟨(R u16 Z787 16),Z1867,(R (R Z2961 u105 105) u123 123),Z3952⟩,⟨(R u85 (R u82 Z1109 82) 85),Z2226,(R Z3229 u128 128),Z4078⟩⟩,⟨⟨Z310,Z1349,Z2435,Z3716⟩,⟨Z632,Z1508,Z2788,Z3881⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2005 u99 99) u101 101),(R (R Z3012 u106 106) u114 114),Z3976⟩,⟨Z1162,(R (R Z2270 u100 100) u106 106),(R u63 Z3274 63),Z4110⟩⟩,⟨⟨Z383,Z1399,Z2499,Z3764⟩,⟨Z704,Z1536,Z2859,Z3909⟩,⟨(R (R Z966 u67 67) u81 81),Z2057,Z3117,(R u97 Z4037 97)⟩,⟨Z1212,(R Z2325 u105 105),Z3449,Z4130⟩⟩,⟨⟨Z512,Z1429,(R (R (R Z2646 u99 99) u113 113) u123 123),Z3808⟩,⟨Z761,(R (R Z1653 u80 80) u95 95),Z2904,Z3930⟩,⟨Z1021,Z2172,Z3195,Z4056⟩,⟨Z1235,Z2349,Z3543,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u18 Z1303 18),(R u63 Z2402 63),Z3632⟩,⟨(R Z612 u80 80),(R u85 Z1481 85),(R u85 Z2730 85),Z3859⟩,⟨(R u16 Z791 16),(R u34 Z1906 34),Z2965,Z3958⟩,⟨(R u82 Z1119 82),Z2230,(R u127 Z3255 127),(R u97 Z4086 97)⟩⟩,⟨⟨Z318,(R (R Z1367 u31 31) u59 59),Z2452,Z3722⟩,⟨Z639,Z1515,(R (R Z2805 u102 102) u114 114),Z3885⟩,⟨Z926,Z2011,Z3071,Z3980⟩,⟨Z1182,Z2276,Z3321,Z4114⟩⟩,⟨⟨Z398,Z1404,Z2594,Z3784⟩,⟨(R Z718 u80 80),Z1541,Z2877,Z3915⟩,⟨(R u18 Z974 18),Z2065,(R (R Z3122 u123 123) u128 128),Z4041⟩,⟨Z1216,Z2329,Z3465,Z4136⟩⟩,⟨⟨Z525,Z1436,Z2664,Z3817⟩,⟨(R (R Z774 u80 80) u95 95),(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2910 u128 128),Z3936⟩,⟨(R u85 Z1064 85),(R Z2191 u59 59),(R Z3201 u61 61),Z4063⟩,⟨Z1248,Z2371,Z3575,Z4164⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),(R u82 Z1323 82),(R u127 Z2418 127),Z3644⟩,⟨Z618,(R u85 Z1491 85),Z2755,Z3864⟩,⟨(R u16 Z795 16),Z1965,Z2977,Z3965⟩,⟨Z1135,Z2239,(R u63 Z3266 63),(R u97 Z4098 97)⟩⟩,⟨⟨Z335,Z1381,Z2463,Z3738⟩,⟨Z660,Z1527,(R u127 Z2841 127),Z3897⟩,⟨Z937,Z2020,Z3089,Z4028⟩,⟨Z1188,(R Z2297 u61 61),Z3331,Z4120⟩⟩,⟨⟨(R Z405 u80 80),Z1415,(R (R Z2616 u55 55) u59 59),Z3791⟩,⟨Z722,Z1548,(R Z2884 u55 55),Z3919⟩,⟨(R u82 Z998 82),Z2077,(R u127 Z3154 127),Z4047⟩,⟨Z1223,Z2333,Z3495,Z4140⟩⟩,⟨⟨Z533,Z1440,Z2678,Z3828⟩,⟨(R u16 Z779 16),Z1764,Z2932,Z3940⟩,⟨(R u85 (R (R Z1074 u69 69) u81 81) 85),Z2203,Z3212,Z4068⟩,⟨Z1262,(R (R Z2381 u102 102) u106 106),Z3581,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z1285 u73 73) u81 81),(R u63 Z2390 63),Z3595⟩,⟨(R (R Z559 u67 67) u73 73),(R (R (R Z1469 u21 21) u31 31) u61 61),(R (R Z2697 u100 100) u114 114),Z3835⟩,⟨(R u16 Z784 16),Z1854,Z2945,Z3949⟩,⟨(R u85 (R u82 Z1103 82) 85),(R (R (R Z2222 u99 99) u105 105) u123 123),(R Z3225 u128 128),Z4075⟩⟩,⟨⟨Z307,(R u82 Z1332 82),(R u127 Z2427 127),Z3684⟩,⟨Z628,Z1504,(R Z2779 u50 50),Z3875⟩,⟨(R u82 Z906 82),(R Z1983 u55 55),Z2995,Z3971⟩,⟨(R u85 Z1156 85),Z2256,(R u63 Z3271 63),Z4105⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z1393 u95 95) u123 123),(R (R Z2485 u80 80) u128 128),Z3760⟩,⟨Z671,Z1533,(R u127 Z2850 127),Z3906⟩,⟨Z952,Z2045,Z3111,Z4033⟩,⟨Z1202,Z2312,Z3341,Z4127⟩⟩,⟨⟨Z497,Z1426,(R (R Z2643 u99 99) u113 113),Z3803⟩,⟨(R u16 Z729 16),(R u16 Z1623 16),Z2897,(R u97 Z3927 97)⟩,⟨(R u82 Z1009 82),(R u34 Z2134 34),(R u127 Z3165 127),Z4053⟩,⟨Z1228,Z2343,Z3539,Z4157⟩⟩⟩,⟨⟨⟨Z184,(R u18 Z1293 18),(R u63 Z2398 63),Z3614⟩,⟨Z565,(R u85 Z1478 85),(R (R (R Z2722 u21 21) u55 55) u61 61),Z3848⟩,⟨(R u16 Z788 16),Z1868,(R (R (R Z2962 u105 105) u113 113) u123 123),Z3955⟩,⟨(R u82 Z1113 82),Z2227,(R u63 Z3235 63),(R u97 Z4080 97)⟩⟩,⟨⟨Z314,(R (R Z1363 u31 31) u59 59),Z2446,Z3718⟩,⟨Z633,Z1509,Z2794,Z3882⟩,⟨Z917,(R (R Z2006 u99 99) u101 101),(R (R Z3015 u106 106) u114 114),Z3977⟩,⟨Z1165,(R (R Z2271 u100 100) u106 106),Z3317,Z4111⟩⟩,⟨⟨Z385,Z1400,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3765⟩,⟨Z707,Z1538,Z2870,Z3912⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2058 u100 100) u102 102),(R (R Z3118 u123 123) u128 128),Z4038⟩,⟨Z1213,(R Z2326 u101 101),Z3462,Z4131⟩⟩,⟨⟨Z518,Z1430,Z2647,Z3809⟩,⟨Z768,(R (R Z1654 u95 95) u128 128),(R Z2906 u128 128),Z3931⟩,⟨(R u85 Z1051 85),Z2174,(R Z3198 u61 61),Z4059⟩,⟨Z1236,Z2358,Z3553,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u82 Z1316 82),(R u127 Z2411 127),Z3635⟩,⟨(R Z614 u80 80),(R u85 Z1482 85),(R u85 Z2735 85),Z3860⟩,⟨(R u16 Z792 16),(R u34 Z1911 34),Z2966,Z3959⟩,⟨(R u82 Z1120 82),Z2232,(R u127 Z3260 127),(R u97 Z4092 97)⟩⟩,⟨⟨Z319,Z1369,(R u16 Z2453 16),Z3733⟩,⟨Z647,Z1516,(R u127 Z2834 127),Z3886⟩,⟨Z934,Z2013,Z3085,Z4019⟩,⟨Z1184,Z2281,Z3325,Z4115⟩⟩,⟨⟨(R Z400 u80 80),Z1410,Z2598,Z3786⟩,⟨(R Z719 u80 80),Z1542,(R Z2880 u55 55),Z3916⟩,⟨(R u18 Z983 18),Z2067,(R u127 Z3151 127),Z4044⟩,⟨Z1217,Z2330,Z3467,Z4137⟩⟩,⟨⟨Z528,Z1437,Z2665,Z3823⟩,⟨(R (R Z775 u80 80) u95 95),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2911 u128 128),Z3937⟩,⟨(R u85 (R (R Z1070 u69 69) u81 81) 85),(R Z2193 u59 59),Z3209,Z4064⟩,⟨Z1251,(R (R Z2376 u102 102) u106 106),Z3577,Z4165⟩⟩⟩,⟨⟨⟨Z300,(R u82 Z1325 82),(R u127 Z2420 127),Z3649⟩,⟨Z621,(R Z1496 u95 95),Z2761,Z3866⟩,⟨(R u16 Z796 16),Z1969,Z2978,Z3966⟩,⟨(R (R (R Z1151 u21 21) u31 31) u55 55),Z2240,(R u63 Z3267 63),(R u97 Z4100 97)⟩⟩,⟨⟨Z336,(R Z1388 u95 95),Z2466,Z3739⟩,⟨(R (R Z665 u69 69) u73 73),Z1528,(R u127 Z2843 127),Z3901⟩,⟨(R Z938 u17 17),Z2021,(R Z3092 u59 59),Z4029⟩,⟨Z1189,(R Z2299 u61 61),Z3333,Z4121⟩⟩,⟨⟨(R u1 Z417 1),Z1421,(R (R Z2619 u55 55) u59 59),Z3792⟩,⟨(R Z723 u80 80),Z1551,Z2888,Z3922⟩,⟨(R u82 Z999 82),Z2080,(R u127 Z3161 127),Z4048⟩,⟨Z1224,Z2335,Z3496,Z4153⟩⟩,⟨⟨Z544,Z1441,Z2680,Z3829⟩,⟨(R u16 Z780 16),Z1765,(R (R Z2933 u59 59) u61 61),Z3944⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R (R Z2217 u99 99) u105 105) u123 123),Z3220,Z4069⟩,⟨Z1265,Z2382,Z3589,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z1286 u73 73) u81 81),(R u63 Z2392 63),Z3596⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z1470 u31 31) u61 61),(R (R Z2699 u100 100) u114 114),Z3837⟩,⟨(R u16 Z785 16),Z1855,(R (R (R Z2959 u105 105) u113 113) u123 123),Z3950⟩,⟨(R u85 (R u82 Z1107 82) 85),Z2223,(R Z3226 u128 128),Z4076⟩⟩,⟨⟨Z308,Z1337,(R u127 Z2428 127),Z3686⟩,⟨Z630,Z1506,Z2781,Z3876⟩,⟨(R u82 Z907 82),(R Z1984 u55 55),Z2998,Z3972⟩,⟨(R u85 Z1158 85),Z2259,(R u63 Z3272 63),Z4108⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1394,(R (R Z2486 u80 80) u128 128),Z3762⟩,⟨(R u16 Z687 16),Z1534,(R u127 Z2852 127),Z3907⟩,⟨Z961,Z2046,Z3112,Z4034⟩,⟨Z1210,(R (R Z2323 u101 101) u105 105),Z3422,Z4128⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),Z1427,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3805⟩,⟨Z735,(R Z1628 u31 31),Z2898,Z3928⟩,⟨(R u82 Z1011 82),Z2170,(R u127 Z3166 127),Z4054⟩,⟨Z1231,Z2345,Z3540,Z4158⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R u18 Z1297 18),(R u63 Z2399 63),Z3619⟩,⟨(R u16 Z584 16),Z1479,(R (R (R Z2724 u21 21) u55 55) u61 61),Z3854⟩,⟨(R u16 Z789 16),Z1872,(R (R Z2963 u105 105) u113 113),Z3956⟩,⟨(R u82 Z1114 82),Z2228,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u97 Z4082 97)⟩⟩,⟨⟨Z315,(R (R Z1364 u31 31) u59 59),(R u16 Z2448 16),Z3719⟩,⟨Z634,Z1510,(R (R Z2802 u102 102) u114 114),Z3883⟩,⟨Z922,(R (R Z2007 u99 99) u101 101),(R (R Z3016 u106 106) u114 114),Z3978⟩,⟨(R u85 Z1167 85),(R (R Z2273 u100 100) u106 106),Z3318,Z4112⟩⟩,⟨⟨Z389,Z1401,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3773⟩,⟨Z715,Z1539,Z2871,Z3913⟩,⟨Z970,(R (R Z2059 u100 100) u102 102),(R (R Z3119 u123 123) u128 128),Z4039⟩,⟨Z1214,(R (R Z2327 u101 101) u105 105),Z3463,Z4132⟩⟩,⟨⟨Z519,Z1432,Z2652,Z3810⟩,⟨(R (R Z771 u80 80) u95 95),(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2907 u128 128),Z3934⟩,⟨(R u85 Z1053 85),Z2175,(R Z3199 u61 61),Z4060⟩,⟨Z1245,Z2359,Z3572,Z4162⟩⟩⟩,⟨⟨⟨Z287,(R u82 Z1319 82),(R u127 Z2414 127),Z3639⟩,⟨(R Z616 u80 80),Z1483,(R (R Z2747 u101 101) u113 113),Z3861⟩,⟨(R u16 Z793 16),Z1958,Z2968,Z3960⟩,⟨(R u82 Z1121 82),Z2233,(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),(R u97 Z4094 97)⟩⟩,⟨⟨Z320,Z1370,Z2456,Z3735⟩,⟨Z648,Z1525,(R u127 Z2837 127),Z3895⟩,⟨Z935,Z2016,Z3086,(R u97 Z4021 97)⟩,⟨Z1186,Z2283,Z3327,Z4118⟩⟩,⟨⟨(R Z403 u80 80),Z1413,Z2604,Z3787⟩,⟨(R Z720 u80 80),Z1545,(R Z2881 u55 55),Z3917⟩,⟨(R u18 Z985 18),Z2074,(R u127 Z3152 127),Z4045⟩,⟨Z1218,Z2331,Z3488,Z4138⟩⟩,⟨⟨Z531,Z1438,(R Z2671 u50 50),Z3826⟩,⟨(R Z776 u95 95),Z1751,Z2912,Z3938⟩,⟨(R u85 (R Z1071 u81 81) 85),(R Z2195 u59 59),Z3210,(R u97 Z4066 97)⟩,⟨Z1254,(R (R Z2377 u102 102) u106 106),Z3578,Z4166⟩⟩⟩,⟨⟨⟨Z303,(R u82 Z1328 82),(R u127 Z2422 127),Z3670⟩,⟨Z622,Z1500,Z2762,Z3868⟩,⟨(R u16 Z797 16),Z1971,(R Z2990 u50 50),(R u97 Z3968 97)⟩,⟨(R (R (R Z1153 u21 21) u31 31) u55 55),Z2242,(R u63 Z3268 63),(R u97 Z4102 97)⟩⟩,⟨⟨Z346,(R (R Z1389 u95 95) u123 123),Z2472,Z3741⟩,⟨(R (R Z666 u69 69) u73 73),Z1529,(R u127 Z2846 127),Z3902⟩,⟨(R Z941 u17 17),Z2027,(R Z3093 u59 59),Z4030⟩,⟨Z1190,(R Z2300 u61 61),Z3335,Z4122⟩⟩,⟨⟨(R u1 Z421 1),Z1423,(R (R Z2620 u55 55) u59 59),Z3799⟩,⟨Z724,Z1606,Z2891,Z3923⟩,⟨(R u82 Z1000 82),(R Z2088 u33 33),(R u127 Z3162 127),Z4049⟩,⟨Z1225,Z2337,Z3506,Z4154⟩⟩,⟨⟨Z545,Z1442,Z2682,Z3830⟩,⟨(R u16 Z781 16),(R Z1769 u33 33),(R (R Z2934 u59 59) u61 61),Z3945⟩,⟨Z1076,(R (R Z2218 u99 99) u105 105),Z3221,Z4070⟩,⟨Z1268,Z2384,Z3591,Z1268⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
