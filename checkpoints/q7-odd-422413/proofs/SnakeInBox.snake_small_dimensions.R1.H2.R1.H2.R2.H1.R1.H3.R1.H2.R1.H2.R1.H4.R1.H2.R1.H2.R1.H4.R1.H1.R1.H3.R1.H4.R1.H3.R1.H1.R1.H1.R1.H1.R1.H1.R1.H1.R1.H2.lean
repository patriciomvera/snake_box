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
private def s1951303 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131953073193006) (lf 155655) (lf 155655)) (lf 62125695688721) (lf 136903762043033) (lf 2056415)) (node (node (lf 29139004497941) (lf 138552827412566) (lf 29139004497941) (lf 29139004497941)) (lf 12282405017) (lf 15101321375) (lf 3391797)) (node (lf 119859250970779) (lf 1581121) (lf 1630362445917470794) (lf 3162467)) (node (lf 56628540203047) (lf 62128917192721) (lf 137455330025650) (lf 1179664))) (node (node (node (lf 5033385995) (lf 105565599039546) (lf 5033385995) (lf 5033385995)) (lf 7084346957107568115856) (lf 138003542139035) (lf 3227907)) (node (node (lf 30238650327059) (lf 133056342933606) (lf 30238650327059) (lf 30238650327059)) (lf 1116998272919437480) (lf 123710025212121) (lf 3408193)) (node (lf 1288046537603203086) (lf 12027664488512367419398) (lf 132507057873069) (lf 3506539)) (node (lf 15637749927) (lf 63227757748243) (lf 139104664576181) (lf 1245208))) (node (node (node (lf 43432789794827) (lf 123158187999296) (lf 43432789794827) (lf 43432789794827)) (lf 133602945179827) (lf 68725718605853) (lf 3162391)) (node (lf 48929945346057) (lf 68723839311931) (lf 194621209395299) (lf 3359055)) (node (lf 88521357631641) (lf 7315497035) (lf 8855513644349823500462) (lf 3506547)) (node (lf 4094042157) (lf 48934106587159) (lf 16980599027) (lf 1277980))) (node (node (node (lf 114909770817679) (lf 117661569302606) (lf 114909770817679) (lf 114909770817679)) (lf 1548469) (lf 138553297944732) (lf 3260709)) (node (lf 32437539397643) (lf 103916399665309) (lf 66528037642343) (lf 3211609)) (node (lf 123705863905425) (lf 122059751022734) (lf 132507057660081) (lf 3441021)) (node (lf 166029477404686) (lf 53332287348809) (lf 14020102025498824769596) (lf 113260301500446)))) (node (node (node (node (lf 2617368583) (lf 105565330604086) (lf 2617368583) (lf 2617368583)) (lf 106114751783081) (lf 136354006220952) (lf 8658067569)) (node (node (lf 99516339658901) (lf 131956025983066) (lf 99516339658901) (lf 99516339658901)) (lf 16711688375) (lf 14967038159) (lf 3473719)) (node (lf 10478164998020038606868) (lf 175930450911280) (lf 16040960235) (lf 3408231)) (node (lf 100617059377319) (lf 132505178595473) (lf 16779206834) (lf 123154966773776))) (node (node (node (lf 11543904397) (lf 119859250413626) (lf 11543904397) (lf 11543904397)) (lf 8855301943827363070096) (lf 1126021967399051418) (lf 3350935)) (node (node (lf 47832447049751) (lf 133056611369066) (lf 47832447049751) (lf 47832447049751)) (lf 172627352576050) (lf 123710025113761) (lf 3522881)) (node (lf 1288081172555022350) (lf 5973286983) (lf 138554371817644) (lf 3309933)) (node (lf 1908905) (lf 12470512453668838203410) (lf 138555110105268) (lf 123155503644696))) (node (node (node (lf 96217938927759) (lf 136352327729216) (lf 96217938927759) (lf 96217938927759)) (lf 133053122248883) (lf 53332555702301) (lf 3244315)) (node (lf 119307280507029) (lf 68723570860061) (lf 57731273252903) (lf 3490127)) (node (lf 88521357598865) (lf 1695823) (lf 62129722695729) (lf 3252619)) (node (lf 1548461) (lf 12617996333166656897046) (lf 16846315755) (lf 123155772080156))) (node (node (node (lf 7674638256168252850312) (lf 128656685744206) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1499191) (lf 6510338135) (lf 3309863)) (node (lf 32437673615371) (lf 139100906021021) (lf 66528037642281) (lf 3440987)) (node (lf 8265006124671624773784) (lf 130856783569038) (lf 1085498367919390896) (lf 3408255)) (node (lf 11879702671) (lf 48934106505241) (lf 139105067180221) (lf 126454441230366)))) (node (node (node (node (lf 13745036271623) (lf 119858981978166) (lf 13745036271623) (lf 13745036271623)) (lf 132504104607919) (lf 51133398278171) (lf 8658034785)) (node (node (lf 17044108140563) (lf 126458870415456) (lf 17044108140563) (lf 17044108140563)) (lf 12953493657) (lf 1843297) (lf 3391803)) (node (lf 6936696433977169445004) (lf 12953460897) (lf 68727060930667) (lf 3539303)) (node (lf 100067236446375) (lf 131955422773392) (lf 66528306159669) (lf 133050571571216))) (node (node (node (lf 25839664226315) (lf 131953878499386) (lf 25839664226315) (lf 25839664226315)) (lf 63225878454323) (lf 53332555817045) (lf 3514795)) (node (node (lf 118208171548823) (lf 136355548954736) (lf 118208171548823) (lf 118208171548823)) (lf 12685107379) (lf 123709622460577) (lf 3227973)) (node (lf 122606352326811) (lf 50033081294923) (lf 16175194319) (lf 3408241)) (node (lf 15772115117) (lf 5704933397) (lf 1693423836756607064) (lf 133051108442136))) (node (node (node (lf 95668115996815) (lf 1785946) (lf 95668115996815) (lf 95668115996815)) (lf 4094074931) (lf 105181121531399715324264476) (lf 3359007)) (node (lf 14563942553) (lf 68723839311901) (lf 1612345298024710182) (lf 3277139)) (node (lf 123705863954577) (lf 52232104534087) (lf 13577380161132188991568) (lf 3449251)) (node (lf 11879686285) (lf 122060287959190) (lf 16846250171) (lf 133051376877596))) (node (node (node (lf 3422740499) (lf 138552290541646) (lf 3422740499) (lf 3422740499)) (lf 170427993604118) (lf 6376087631) (lf 3440943)) (node (lf 85232590957988797898440714) (lf 139101174472877) (lf 132506789404841) (lf 3244381)) (node (lf 160532187676712) (lf 53331750412361) (lf 64329148555315) (lf 3539327)) (node (lf 35737416622125) (lf 66526426865689) (lf 1139548161054703836) (lf 136350046027806)))) (node (node (node (node (lf 11275534473) (lf 131953610063926) (lf 11275534473) (lf 11275534473)) (lf 132503030833297) (lf 12765570287955625000986) (lf 8657838145)) (node (node (lf 30238650343447) (lf 136354475212896) (lf 30238650343447) (lf 30238650343447)) (lf 16711688361) (lf 12987084341976450695256) (lf 3522875)) (node (lf 8117414155484147122316) (lf 56630151028807) (lf 68727060930605) (lf 3359083)) (node (lf 7046766631) (lf 63228026200147) (lf 13724918087124272185396) (lf 86871619387416))) (node (node (node (lf 25840603766799) (lf 1572928) (lf 25840603766799) (lf 25840603766799)) (lf 11289668611578937106450) (lf 68725718605909) (lf 3457291)) (node (node (lf 117658348617879) (lf 138555109113976) (lf 117658348617879) (lf 117658348617879)) (lf 1548349) (lf 1013431976446263456) (lf 3162439)) (node (lf 999887088878043286) (lf 58829174300683) (lf 16040943791) (lf 3506545)) (node (lf 15704899756) (lf 7852433429) (lf 16712114409) (lf 95667980976156))) (node (node (node (lf 1187857) (lf 1966192) (lf 1187857) (lf 1187857)) (lf 11363716799950764785684) (lf 139103322218653) (lf 3490079)) (node (lf 17044376608779) (lf 106115557187765) (lf 15571148966) (lf 3424599)) (node (lf 123705863938201) (lf 12322848423588720590862) (lf 132507192107217) (lf 3219847)) (node (lf 15906218125) (lf 14899929238) (lf 68727329366109) (lf 100066161770526))) (node (node (node (lf 5570453523) (lf 128657222615126) (lf 5570453523) (lf 5570453523)) (lf 12282290327) (lf 6375989279) (lf 3162419)) (node (lf 120409073901723) (lf 7084401006900703232156) (lf 136355080093864) (lf 3440993)) (node (lf 12081004712) (lf 62127843434513) (lf 1666395641519816754) (lf 95667175669776)) (node (lf 26941189333009) (lf 66526426767385) (lf 1139544861982818492) (lf 1425454))))) (node (node (node (node (node (lf 141838208024582) (lf 136351119769646) (lf 141838208024582) (lf 141838208024582)) (lf 62126769446929) (lf 136904298930329) (lf 1958111)) (node (node (lf 46731190542357) (lf 123159932829786) (lf 46731190542357) (lf 46731190542357)) (lf 16711606453) (lf 14967070935) (lf 3359031)) (node (lf 1286173) (lf 1441222253865304112) (lf 199018853261410) (lf 3309923)) (node (lf 56628003266567) (lf 101553901350691461164236816) (lf 137455330025650) (lf 113259361976336))) (node (node (node (lf 9814001127880497659915) (lf 1523770) (lf 9814001127880497659915) (lf 9814001127880497659915)) (lf 8855234388183685070992) (lf 137453853442267) (lf 3260675)) (node (node (lf 47830836371475) (lf 136354877866086) (lf 47830836371475) (lf 47830836371475)) (lf 1116992775226982552) (lf 123710025212113) (lf 3440961)) (node (lf 10551960965571011592206) (lf 12027736546106405347334) (lf 139104127639725) (lf 3539307)) (node (lf 1450153) (lf 63228026183699) (lf 139104933028021) (lf 113259898847256))) (node (node (node (lf 25840603750407) (lf 128655746220096) (lf 25840603750407) (lf 25840603750407)) (lf 133603213615283) (lf 68725987057749) (lf 3211543)) (node (lf 10330573011789929414664) (lf 33539064504349) (lf 1892455) (lf 3408207)) (node (lf 88521357631633) (lf 6241787981) (lf 1974385) (lf 3178869)) (node (lf 7315267629) (lf 52232775721031) (lf 16980599019) (lf 113260167282716))) (node (node (node (lf 7674566190327676371080) (lf 119860592590926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1482901) (lf 138553499295900) (lf 3309861)) (node (lf 50031738724379) (lf 139100906021045) (lf 66527500755017) (lf 3277145)) (node (lf 123708011454617) (lf 130855844044942) (lf 132506789224625) (lf 3539325)) (node (lf 1360113478899384334) (lf 66526963769431) (lf 14020102025498287898684) (lf 117658348077086)))) (node (node (node (node (lf 4764852231) (lf 1490998) (lf 4764852231) (lf 4764852231)) (lf 97318524493969) (lf 136354476007576) (lf 8658067553)) (node (node (lf 12080840853) (lf 133055537627226) (lf 12080840853) (lf 12080840853)) (lf 12282306713) (lf 14967038111) (lf 3506487)) (node (lf 10478164998020038606860) (lf 12953559217) (lf 16846266603) (lf 3424615)) (node (lf 127005338443943) (lf 132506252353681) (lf 2007157) (lf 126453501706256))) (node (node (node (lf 11544002701) (lf 123157785346106) (lf 11544002701) (lf 11544002701)) (lf 1466419) (lf 137453719216282) (lf 3416479)) (node (node (lf 84022336846697872777953286) (lf 136355146301546) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1414163272303001626) (lf 123709890961617) (lf 3547567)) (node (lf 10551960965571011592206) (lf 7047028807) (lf 138554573168812) (lf 3342701)) (node (lf 15637749897) (lf 5973385299) (lf 2039929) (lf 126454038577176))) (node (node (node (lf 113810124972175) (lf 138551351017536) (lf 113810124972175) (lf 113810124972175)) (lf 133053390684339) (lf 68725987057693) (lf 3326235)) (node (lf 10805780631) (lf 35738221977629) (lf 1612345848116297798) (lf 3539279)) (node (lf 106113677910169) (lf 44535523139655) (lf 70926084186161) (lf 3375481)) (node (lf 1417357) (lf 12617996333166656798742) (lf 16846315739) (lf 126454307012636))) (node (node (node (lf 7674638256168252833928) (lf 131955220676686) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 30239992635415) (lf 6510338127) (lf 3326247)) (node (lf 50029859659787) (lf 106115557138589) (lf 13282160193960348811304) (lf 3473755)) (node (lf 8265006124671624773776) (lf 1712209) (lf 1085498367650955440) (lf 3441023)) (node (lf 11745419407) (lf 66526426882073) (lf 139104664527069) (lf 128653464518686)))) (node (node (node (node (lf 40133852274697) (lf 123157516910646) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849681) (lf 51133398212635) (lf 8658034753)) (node (node (lf 30238247673875) (lf 128657893703776) (lf 30238247673875) (lf 30238247673875)) (lf 16711688373) (lf 53332555800657) (lf 3440955)) (node (lf 8117288054694580748428) (lf 106115489988768) (lf 62129722712141) (lf 3178857)) (node (lf 126455515512999) (lf 131956429430928) (lf 68727329415221) (lf 136349106503696))) (node (node (node (lf 17043571204103) (lf 133053390143546) (lf 17043571204103) (lf 17043571204103)) (lf 63225475784723) (lf 53332555817037) (lf 3547567)) (node (node (lf 118209782161559) (lf 138554572243056) (lf 118209782161559) (lf 118209782161559)) (lf 12685107355) (lf 1013431976714764496) (lf 3260741)) (node (lf 122606352326799) (lf 58829174317131) (lf 16175194287) (lf 3441009)) (node (lf 15772115119) (lf 6241853525) (lf 1693419988130267224) (lf 136349643374616))) (node (node (node (lf 113260302041231) (lf 1835104) (lf 113260302041231) (lf 113260302041231)) (lf 3557187605) (lf 139103322218715) (lf 3408159)) (node (lf 7969714099905612644488) (lf 68723570810909) (lf 15973810407) (lf 3293523)) (node (lf 123708011454623) (lf 43435743043599) (lf 13577380161132188991536) (lf 3473785)) (node (lf 15906250925) (lf 122060287959190) (lf 16846119099) (lf 136349911810076))) (node (node (node (lf 5570224147) (lf 119861129461846) (lf 5570224147) (lf 5570224147)) (lf 1396146124410372118) (lf 6376087583) (lf 3457327)) (node (lf 102815008792731) (lf 139101174472861) (lf 136904835915945) (lf 3318163)) (node (lf 1417385) (lf 44535523123217) (lf 64329148424243) (lf 83572547584016)) (node (lf 26941189365777) (lf 66526963769417) (lf 1139548161054703804) (lf 138549069316126)))) (node (node (node (node (lf 1006739467) (lf 133053121708086) (lf 1006739467) (lf 1006739467)) (lf 132504104607913) (lf 12765570287955624935450) (lf 3162371)) (node (node (lf 47830836387863) (lf 138553498501216) (lf 47830836387863) (lf 47830836387863)) (lf 16711688345) (lf 12987084341976450695248) (lf 3277117)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 13429734148749316948012) (lf 3391851)) (node (lf 7046832169) (lf 63227623530515) (lf 13724936103172250435636) (lf 100065759117336))) (node (node (node (lf 43432789811215) (lf 113262583201856) (lf 43432789811215) (lf 43432789811215)) (lf 11289920813158069854226) (lf 51133398294557) (lf 3522833)) (node (lf 117659959230615) (lf 35738222026805) (lf 63229100089443) (lf 3211591)) (node (lf 999887088878043278) (lf 58829979607051) (lf 16040911055) (lf 3359091)) (node (lf 15704998060) (lf 1761367) (lf 16712114393) (lf 100066027552796))) (node (node (node (lf 44533509398543) (lf 1982578) (lf 44533509398543) (lf 44533509398543)) (lf 1482931) (lf 138553499295962) (lf 3522847)) (node (lf 32437673631771) (lf 106115557187757) (lf 130857454854310) (lf 3473751)) (node (lf 106113677893777) (lf 12322848423038629232654) (lf 132507192074449) (lf 3375485)) (node (lf 1433647) (lf 1777753) (lf 68727329235005) (lf 102265185058846))) (node (node (node (lf 82814444134824463330082835) (lf 131955757547606) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 100617327796375) (lf 15101321435) (lf 3277107)) (node (lf 102265185861787) (lf 9298023808194401697964) (lf 136355549880488) (lf 3490145)) (node (lf 1368103) (lf 53331750395921) (lf 1666395641519685682) (lf 100065222246416)) (node (lf 62125695688745) (lf 103972048106303450790821912) (lf 1056863) (lf 113261375242286))))) (node (node (node (node (node (lf 4764803079) (lf 138550143057966) (lf 4764803079) (lf 4764803079)) (lf 106114751783085) (lf 136354476007638) (lf 16779165918)) (node (node (lf 10182981059645284720658) (lf 126458467762266) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12953510057) (lf 14967070927) (lf 3408183)) (node (lf 51131384569883) (lf 175930450911292) (lf 199018853261386) (lf 3342691)) (node (lf 56628540137479) (lf 132506252353743) (lf 16376553650) (lf 117657408552976))) (node (node (node (lf 15944059559947) (lf 113262180548666) (lf 15944059559947) (lf 15944059559947)) (lf 8855301943827497320592) (lf 122060556427418) (lf 3293443)) (node (node (lf 30238650327047) (lf 138553901154406) (lf 30238650327047) (lf 30238650327047)) (lf 1116998272785121432) (lf 123710025212065) (lf 3473729)) (node (lf 1288081172555055126) (lf 12027736550504451858438) (lf 139104396091565) (lf 3178861)) (node (lf 15637815465) (lf 12470404365078758055954) (lf 136355885498548) (lf 117657945423896))) (node (node (node (lf 43432789794823) (lf 131954281152576) (lf 43432789794823) (lf 43432789794823)) (lf 133603213631667) (lf 53332555767837) (lf 3424537)) (node (lf 1261056275853262868) (lf 68723570860085) (lf 57731273482311) (lf 3440975)) (node (lf 106113677910173) (lf 7315529805) (lf 70926084186217) (lf 3309941)) (node (lf 7315365933) (lf 48934106488855) (lf 16980599003) (lf 117658213859356))) (node (node (node (lf 7674638247921714299016) (lf 123159127523406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 2007221) (lf 1826911) (lf 3326245)) (node (lf 32437673615379) (lf 103916399599773) (lf 66527500754985) (lf 3359067)) (node (lf 123708011454609) (lf 1071978771065200782) (lf 1085498367919587536) (lf 3359103)) (node (lf 166029410222094) (lf 53332287348761) (lf 139105067245789) (lf 119857371365406)))) (node (node (node (node (lf 2617434119) (lf 113261912113206) (lf 2617434119) (lf 2617434119)) (lf 132503030849705) (lf 1794139) (lf 8658067521)) (node (node (lf 12080873621) (lf 136354072559706) (lf 12080873621) (lf 12080873621)) (lf 16711606441) (lf 14966972575) (lf 3522871)) (node (lf 121506840682651) (lf 12953559201) (lf 137454927315179) (lf 3457383)) (node (lf 127005875314855) (lf 131956429430990) (lf 68727597867123) (lf 128652524994576))) (node (node (node (lf 1171471) (lf 126456320278586) (lf 1171471) (lf 1171471)) (lf 32439284441139) (lf 137453853434010) (lf 3449251)) (node (node (lf 84023517546404981246148614) (lf 138554169589866) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 172627352576026) (lf 123709890961569) (lf 3178821)) (node (lf 88521357615255) (lf 5973352521) (lf 16175194347) (lf 3285391)) (node (lf 12550791341) (lf 6241820755) (lf 13872528070710125199448) (lf 128653061865496))) (node (node (node (lf 113811198713999) (lf 1687630) (lf 113811198713999) (lf 113811198713999)) (lf 133053390700723) (lf 68725718491165) (lf 3391773)) (node (lf 14563877015) (lf 68723839311925) (lf 1612345848116297766) (lf 3244369)) (node (lf 123705863954585) (lf 44535523139599) (lf 70926084153393) (lf 3408249)) (node (lf 1941677) (lf 12617996332616565440534) (lf 16846315707) (lf 128653330300956))) (node (node (node (lf 1543675923) (lf 133054732320846) (lf 1543675923) (lf 1543675923)) (lf 170427993702438) (lf 6510338079) (lf 3359023)) (node (lf 50031738740763) (lf 139101174472885) (lf 13282196226605859799080) (lf 3490139)) (node (lf 8265006124671624741008) (lf 53331750412365) (lf 1085497268139327664) (lf 3473791)) (node (lf 1071953480082833550) (lf 66526963769429) (lf 139104664527037) (lf 131951999451166)))) (node (node (node (node (lf 92919001391241) (lf 126456051843126) (lf 92919001391241) (lf 92919001391241)) (lf 106114751766673) (lf 50033349713947) (lf 8657969249)) (node (node (lf 47830433718291) (lf 131956428636256) (lf 47830433718291) (lf 47830433718291)) (lf 16711590041) (lf 106390194929471084095537232) (lf 3473723)) (node (lf 8117414157133615939732) (lf 178126521466952) (lf 68726792478797) (lf 3211625)) (node (lf 126456052383911) (lf 50033618231379) (lf 68727597867093) (lf 138548129792016))) (node (node (node (lf 25839664226311) (lf 136351925076026) (lf 25839664226311) (lf 25839664226311)) (lf 63225878470707) (lf 68725987057755) (lf 3383707)) (node (node (lf 118209782210711) (lf 136355683172466) (lf 118209782210711) (lf 118209782210711)) (lf 12550824091) (lf 1013431976714764448) (lf 3293509)) (node (lf 87421577519247) (lf 58829979639883) (lf 16040943847) (lf 3457393)) (node (lf 12483674284) (lf 7852466261) (lf 1693423836756508760) (lf 138548666662936))) (node (node (node (lf 113261375783055) (lf 1884262) (lf 113261375783055) (lf 113261375783055)) (lf 7852171315) (lf 123709890977949) (lf 3440927)) (node (lf 1269787) (lf 95509714816837451367415836) (lf 130857454854310) (lf 3342675)) (node (lf 88521223381137) (lf 12322848423588720623686) (lf 13577380161132188794928) (lf 3539321)) (node (lf 12684992653) (lf 14497276054) (lf 9298289549712696230074) (lf 138548935098396))) (node (node (node (lf 3422773267) (lf 123159664394326) (lf 3422773267) (lf 3422773267)) (lf 12282388647) (lf 6376054863) (lf 3506479)) (node (lf 120407194837147) (lf 139100905971869) (lf 136905372803241) (lf 3375457)) (node (lf 1482921) (lf 62128917192783) (lf 63228563054643) (lf 85771570872336)) (node (lf 62125695688749) (lf 53332287234073) (lf 1139548161054572732) (lf 100067235512366)))) (node (node (node (node (lf 1812062219) (lf 136351656640566) (lf 1812062219) (lf 1812062219)) (lf 132503030800529) (lf 12765570287405265141786) (lf 3187075)) (node (node (lf 47830433718279) (lf 128658296356966) (lf 47830433718279) (lf 47830433718279)) (lf 16711491737) (lf 12987084341976450662480) (lf 3350935)) (node (lf 1302559) (lf 47834057990151) (lf 13429788193594314162220) (lf 3441003)) (node (lf 1384615) (lf 63228026216531) (lf 139104933028083) (lf 102264782405656))) (node (node (node (lf 43433863553039) (lf 117660629778496) (lf 43433863553039) (lf 43433863553039)) (lf 11289920815357093109778) (lf 68725718605901) (lf 3391763)) (node (lf 117659959279767) (lf 35738222026797) (lf 194620672491619) (lf 3293511)) (node (lf 999887088878010510) (lf 5436448843) (lf 16040911023) (lf 3391859)) (node (lf 15704998062) (lf 52232775721043) (lf 16712016089) (lf 102265050841116))) (node (node (node (lf 44531361882121) (lf 2031736) (lf 44531361882121) (lf 44531361882121)) (lf 12685058227) (lf 123160135155868) (lf 3178789)) (node (lf 50029859676187) (lf 106115557187741) (lf 15973802150) (lf 3490135)) (node (lf 123708011454621) (lf 122609573945487) (lf 132507191877809) (lf 3391869)) (node (lf 26941189316623) (lf 53332287348821) (lf 14020102025498824900700) (lf 105563719991326))) (node (node (node (lf 1220629) (lf 133055269191766) (lf 1220629) (lf 1220629)) (lf 100617260679318) (lf 15101321431) (lf 3309875)) (node (lf 119857371906203) (lf 9298010295745849426076) (lf 1925227) (lf 3514795)) (node (lf 30239724216359) (lf 62127843418129) (lf 1666395090623021106) (lf 102264245534736)) (node (lf 35737416622097) (lf 136904298930391) (lf 25636634718) (lf 117659421818926))))) (node (node (node (node (node (lf 1543626759) (lf 102266795671606) (lf 1543626759) (lf 1543626759)) (lf 132503030849709) (lf 1117015867454570648) (lf 8658067577)) (node (node (lf 10182981059645553156114) (lf 128657491050586) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12953510041) (lf 14967070879) (lf 3424567)) (node (lf 10478164980977407000588) (lf 1441222253865304112) (lf 199018786078794) (lf 3359079)) (node (lf 10847144912192706764806) (lf 123709085573265) (lf 137455330025650) (lf 119856431841296))) (node (node (node (lf 95118293082253) (lf 117660227125306) (lf 95118293082253) (lf 95118293082253)) (lf 8855301943827497287824) (lf 1126021967399051418) (lf 3326211)) (node (node (lf 47830836371463) (lf 131957099724906) (lf 47830836371463) (lf 47830836371463)) (lf 1531963) (lf 123710025179345) (lf 3506497)) (node (lf 1288081172555055118) (lf 5436416071) (lf 131957302050988) (lf 3244397)) (node (lf 1384585) (lf 12470512451469814947858) (lf 138554908754100) (lf 119856968712216))) (node (node (node (lf 43433863667727) (lf 133053792796736) (lf 43433863667727) (lf 43433863667727)) (lf 102266796671155) (lf 68725987057741) (lf 3490073)) (node (lf 1261056275853262856) (lf 33539064438813) (lf 57731273482279) (lf 3457359)) (node (lf 123705863954589) (lf 5436448781) (lf 62129722695761) (lf 3342709)) (node (lf 1450157) (lf 12617996333166656897094) (lf 16980598971) (lf 119857237147676))) (node (node (node (lf 7674638256168252850316) (lf 126457662455886) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16443220149) (lf 6510338139) (lf 3211559)) (node (lf 50029859659795) (lf 139100906021037) (lf 66528037642313) (lf 3391835)) (node (lf 8264866511433774596240) (lf 1071978771065200782) (lf 1085498367919587504) (lf 3383707)) (node (lf 11879702695) (lf 66526426882121) (lf 139105067180253) (lf 123155906297886)))) (node (node (node (node (lf 4764917767) (lf 117659958689846) (lf 4764917767) (lf 4764917767)) (lf 106114751783057) (lf 51133398278219) (lf 8658034801)) (node (node (lf 1237015) (lf 138553095848026) (lf 1237015) (lf 1237015)) (lf 16711606425) (lf 8265145767599913156766) (lf 3359035)) (node (lf 121508719763613) (lf 106115557105825) (lf 1941613) (lf 3506535)) (node (lf 127005875364007) (lf 123159329751184) (lf 66528306159701) (lf 131951059927056))) (node (node (node (lf 17043571204107) (lf 128655343566906) (lf 17043571204107) (lf 17043571204107)) (lf 63225610018867) (lf 1810525) (lf 3482023)) (node (node (lf 100615985504407) (lf 133057014022256) (lf 100615985504407) (lf 100615985504407)) (lf 172627285393434) (lf 123709890896033) (lf 3195205)) (node (lf 88521357615247) (lf 7047094345) (lf 16175194343) (lf 3375473)) (node (lf 15772016813) (lf 7852433491) (lf 1693423836756607080) (lf 131951596797976))) (node (node (node (lf 113811198828687) (lf 1753174) (lf 113811198828687) (lf 113811198828687)) (lf 1482805) (lf 105181121517887267174711324) (lf 3490077)) (node (lf 10805780629) (lf 68723839311917) (lf 1612345848116068390) (lf 3162451)) (node (lf 106113677910161) (lf 44535523106831) (lf 62129454063665) (lf 3424633)) (node (lf 12685025453) (lf 14899937495) (lf 16846250203) (lf 131951865233436))) (node (node (node (lf 1812127763) (lf 136353267253326) (lf 1812127763) (lf 1812127763)) (lf 170427993702422) (lf 6376087639) (lf 3408175)) (node (lf 50031738707987) (lf 106115557073053) (lf 136905372803303) (lf 3539291)) (node (lf 368681) (lf 44535523155985) (lf 1990771) (lf 3506559)) (node (lf 1450033) (lf 53332287332377) (lf 139104664395965) (lf 133051511095326)))) (node (node (node (node (lf 11275468937) (lf 128655075131446) (lf 11275468937) (lf 11275468937)) (lf 132504104607917) (lf 12765570287955625001034) (lf 8657969217)) (node (node (lf 17044108140551) (lf 133055940280416) (lf 17044108140551) (lf 17044108140551)) (lf 12953395353) (lf 12986944728738600517712) (lf 3506491)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 68727060930637) (lf 3309929)) (node (lf 3288670247) (lf 63227757764691) (lf 68727597867061) (lf 85772107743256))) (node (node (node (lf 43431850270727) (lf 138550948364346) (lf 43431850270727) (lf 43431850270727)) (lf 63225878437907) (lf 53332555816989) (lf 3391755)) (node (node (lf 100066162573463) (lf 138554706460786) (lf 100066162573463) (lf 100066162573463)) (lf 1126003273486450842) (lf 1013431976714698912) (lf 3342661)) (node (lf 720663361889681550) (lf 50033081278475) (lf 16040943823) (lf 3482023)) (node (lf 128655344124076) (lf 7852499029) (lf 136905641238745) (lf 86871887822876))) (node (node (node (lf 113261375897743) (lf 1917034) (lf 113261375897743) (lf 113261375897743)) (lf 7852236853) (lf 139103053766813) (lf 3473695)) (node (lf 17044376608787) (lf 95509714830349899516968988) (lf 130857454854310) (lf 3359063)) (node (lf 106113677893785) (lf 12322848423588720623630) (lf 13577380161131920359472) (lf 3187075)) (node (lf 15906349229) (lf 122060287959190) (lf 2072701) (lf 95668115193886))) (node (node (node (lf 5570256915) (lf 126458199326806) (lf 5570256915) (lf 5570256915)) (lf 12282388631) (lf 6376054815) (lf 3522863)) (node (lf 120409073885339) (lf 139100905906333) (lf 131957033582760) (lf 3408225)) (node (lf 1482925) (lf 53331750412305) (lf 1666395641519816786) (lf 86871082516496)) (node (lf 35737416622121) (lf 66526963769369) (lf 1139548160517701820) (lf 105564793733166)))) (node (node (node (node (lf 5033287691) (lf 138550679928886) (lf 5033287691) (lf 5033287691)) (lf 132504104607889) (lf 122610379350171) (lf 3195139)) (node (node (lf 47832447000599) (lf 131956831289446) (lf 47832447000599) (lf 47832447000599)) (lf 864791196094234776) (lf 12987084341976316444752) (lf 3375425)) (node (lf 17044242358287) (lf 56630151012359) (lf 139104396091627) (lf 3457387)) (node (lf 11342766217) (lf 50033618214931) (lf 136905641320629) (lf 105563317338136))) (node (node (node (lf 25840603750411) (lf 119859653066816) (lf 25840603750411) (lf 25840603750411)) (lf 102816619602099) (lf 51133398229021) (lf 3178773)) (node (lf 1253401) (lf 35738222026781) (lf 194621209362531) (lf 3342663)) (node (lf 999886538786652302) (lf 6241755211) (lf 16040714415) (lf 3424627)) (node (lf 1417261) (lf 48934106587207) (lf 136905574121688) (lf 105563585773596))) (node (node (node (lf 10035389090457605750792) (lf 2064508) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 16443154611) (lf 1135030266232520860) (lf 3195173)) (node (lf 32437539397651) (lf 139101174472891) (lf 1908841) (lf 3539287)) (node (lf 106113677861009) (lf 130856783577295) (lf 132507057856721) (lf 3416479)) (node (lf 166029477404710) (lf 66526426882133) (lf 14020102025498824900668) (lf 1294366))) (node (node (node (lf 15944596496403) (lf 136353804124246) (lf 15944596496403) (lf 15944596496403)) (lf 12953510069) (lf 15101321423) (lf 3326259)) (node (lf 119859250954395) (lf 9298023808193998979228) (lf 59930565173323) (lf 3539297)) (node (lf 30239724199943) (lf 53331750363153) (lf 16779215091) (lf 105562780467216)) (node (lf 62126769446959) (lf 123709622509721) (lf 2056431) (lf 123156980039726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ee3c482010ffd 0x1fde10082030fed 0x1fdc3bc81ff0efd 0xdd423583548ef3) (w 0x22f601c81e08fef 0x1942383c7670e0d 0x230634f88bf8ece 0x1c2c461c7510ce1)) (q (w 0x22442708898918b 0x23261fb87aa918f 0x1eba465c7670d3d 0x2336458889507ee) (w 0x1952354c6330d51 0x2242467c70b0ea2 0x1a9a464c8a31192 0x234632c83090c62))) (q (q (w 0x1d3a469c0d5056d 0x235e35188d58ea2 0x1cce3a787510e65 0x19b246cc2030611) (w 0x22fc3a548db8ece 0x237e3a886f891bb 0x238624e874f8e9e 0x1bd2471c4e10b59)) (q (w 0x239e09488e5917e 0x23a631a87650bf9 0x1bd2475c7670e95 0x1d9c3b248ed8ece) (w 0x17f4478c6f511df 0x1d2a47ac49d11e7 0x138447184cb0e0e 0x23de3b3868e8e0f)))) (q (q (q (w 0x23ee15688f98dea 0x23f644f83810f15 0x1344386c62f0e19 0x24060ce827c91ff) (w 0x17f4477c8ef0e95 0x2416465866c9207 0x13ea475c8eb0d05 0x1d9c39749078342)) (q (w 0x16c2485c7651213 0x1bd424e490d8e9e 0x196e319865a921f 0x782488c18103bd) (w 0x1cba489c6350cda 0x245e0ef891591b6 0x1f3a48cc1ff0611 0x17f248dc889086e))) (q (q (w 0x1964318891d8ede 0x19cc39b8656923f 0x248e1c0849c9243 0x2496233846910e5) (w 0x1f5a493c0ed024d 0x5043e247d783c2 0xfdc43987a5086e 0x24a624e849b07c6)) (q (w 0x19e2495c69f0611 0x5c411d865d0eae 0x24b613285a88cf3 0x181c2cb82c50bbd) (w 0x7ec2748552858b 0x16d43998552925f 0x1cce303851109c2 0xc1409382b911a5))))) (q (q (q (q (w 0x18d4317869f0cae 0x4a2336c66d0ce6 0x96c12348d38132 0x7240e685f29263) (w 0x24d647b869e9267 0x24de24081530279 0x24e60ab81591081 0x160a49dc51f0ac9)) (q (w 0x147c286493d8b3a 0xc1c4608128927f 0x212c16e88369283 0x251614881789287) (w 0x250c17982e91041 0x1d743af86f69043 0x2bc058880e8def 0x18d43ad49438272))) (q (q (w 0x252637e86fa928f 0x253624d894b8d4e 0x1b22363c7370d8d 0x254633a894f8dfa) (w 0x126a316c62d0d0d 0x1d7c350495391ca 0x1d9c37249558eba 0x21424abc6f50dcb)) (q (w 0x18c434b495981ee 0x25763af869092b7 0x256c376495f8ca6 0x2586306889a92b7) (w 0x258e4418619107d 0x1d6a4acc9591045 0x253418349658dca 0x25a631486b692cf)))) (q (q (q (w 0x17f24b5c665062a 0x74c189476b8ed6 0x25124b6c2f10bee 0x11d4439496f852e) (w 0x18bc339497188e2 0x214c234884e92e7 0x236e46d875a92eb 0x1a0a4bbc475109d)) (q (w 0x23ac13849798ece 0x25f646b85b092f7 0x25fe13889790d3d 0x1a2a4c0c22b0555) (w 0x196413889838c62 0x261e3a886d8930b 0x262e1e589898caa 0x1d2c4c6c7670dad))) (q (q (w 0x19464848650931f 0x9ca484c62d0ca9 0x264611a86591306 0x17f433987370ed9) (w 0x19da4cac1e31327 0x265e0f186778c66 0xbc44ccc2050625 0x203c1f1881c9337)) (q (w 0x263437a499d9026 0x26863af875c933f 0x5e24d1c6310cb1 0x232c36b49a58342) (w 0x18c437d849a8daf 0x26a616d896e934f 0x20144d5c20502f1 0x26b41048804935b)))))) (q (q (q (q (q (w 0x26be3568314935b 0xc4a4d8c29702f1 0x18a433249b385e2 0x8244d5462982e2) (w 0x26ae16f82b68ccb 0x26d6429846710a1 0x21424dbc94b060d 0x257434249b981f2)) (q (w 0x18124ddc2730556 0x11fc30249bd8b8a 0x1b063b386c0937f 0x270e1ac89c18dea) (w 0x1fca4e2c75f0dcd 0xe7420c49c78c0e 0x272e1ac87e09393 0xd644e6c6c70cad))) (q (q (w 0x21ec2778876939f 0x182c303889893a3 0x1f9c30887f093a7 0x183c30a889893ab) (w 0x2104308884893af 0x1864309889893b3 0x13c426d49d993b2 0x204c308881c93b7)) (q (w 0x5e433289b293bb 0x1a1e46186869367 0xbc4461c2170625 0x1b2409489ca93bf) (w 0x19d431786310cae 0x262c09446318ce6 0x1f7c23b884e8ce7 0x22841ce88848d93)))) (q (q (q (w 0xb0415f87d49397 0xc1c465876493c3 0x232e16887658bfa 0x278e41f839d108d) (w 0x21ba4f2c1cd0ad1 0x4a24f3c7f108f2 0x12ec3f549e991a2 0x37444149eb8fde)) (q (w 0x184445149ed8f92 0x248409449ef9122 0x13e42b349f183c6 0x1dbe37e876e93e7) (w 0x247c09446598cb2 0x225430888b093eb 0x18bc39a49f793ae 0x226c22088828e6b))) (q (q (w 0x1d9c38c49f98f92 0xab23b3c74b0e33 0x5dc15149fb8592 0x7f418449fd82e6) (w 0x159c0d6852893ff 0x280e3a8873e9403 0x7342944a058d26 0x14a42b34a078ace)) (q (w 0x282e0e383129413 0x1f7a506c50f0acd 0x50409c4a0f88da 0x5dc1504a118162) (w 0x25541824a1382e6 0x28563af868492ab 0x214a39dc9470e75 0x98417e4947941e))))) (q (q (q (q (w 0x283e3a585b485fb 0x213250bc8f70e95 0x23e424f4a1988d6 0x96c13082b6893f) (w 0x286e4d0874c91f3 0xaaa50ec69f0609 0x1a1c1364935926a 0x1a1c0f24a1f83ca)) (q (w 0xadc0e481b89443 0x28963ab861a9447 0x289e0b880030cba 0x16c2514c4df0b5d) (w 0x16343f8458f8b1e 0x28b63af873c9457 0x28be13788eb0b61 0x1cf639e875f0e11))) (q (q (w 0x217a518c04f0fbd 0x28ac3f94a338b1a 0x78448283069457 0x187430d8002946b) (w 0x18764ae87088c37 0x1c2631a868304dd 0x15ea398c9a10e61 0x23ac2da4a378b1a)) (q (w 0x71c0dd48eb84e2 0x1a443af866e9473 0x28f651c81ec9477 0xadc34f82b90609) (w 0x290611a82ae947f 0x1a62521c18103c9 0x73428646338c66 0x6042684699836a)))) (q (q (q (w 0x291e47b875a948b 0x15a2524c44b0bb9 0x1d3c2da4a4b871e 0x293e27085b4949b) (w 0x29462c582b90be9 0x214a529c02d03c1 0x29561b48a199432 0x10bc52bc58b0be9)) (q (w 0x296e39b871e94b3 0x29762fb82670be1 0x17dc2f882670b49 0x298611a82aa94bf) (w 0x1a1438dc75f0e35 0x143c2c585f294c7 0x15862b0852694cb 0x1c72533c50f0bed))) (q (q (w 0x15dc280873f0ea2 0x29a631982a88e7f 0x159248ac91503c1 0x1d5c3674a6b8a1e) (w 0x13c3fc46cf8d5a 0x29be2c585b094db 0x12ca538c09f0f51 0x137c2da4a73870a)) (q (w 0x23662fd88d894eb 0x1e3a53bc2df0be9 0x7fc400c80103fa 0x1de44004a7983b6) (w 0x29ee2fd8a4e9003 0x178a53ec17b04e1 0x172c2164a7f8a22 0x2a0e28885549503))))))) (q (q (q (q (q (q (w 0xda2385c7510e15 0x14ec1af4a858a76 0x25ee4bd85ae950f 0x15942b481a509f1) (w 0x2a2e0a384b69513 0x9c4546c68703bd 0x285650a86e6951f 0x169a548c22b04f9)) (q (w 0x140a549c5bf04ca 0x1c7c2a981df098e 0x18ac317872f0cde 0x1a3c34886950c6a) (w 0x17ec1648511055a 0x18be4cb87548c57 0x89231ac3eb0b61 0x2a3a112c22702e6))) (q (q (w 0x96c14f42278302 0x16fc0d484f68d1f 0x89e10082268d23 0x154a38fca5b0a09) (w 0x80431544c7898e 0x265e09a842c8c57 0x2a3e1af83610bfe 0x1fe4315c62b10ad)) (q (w 0x14ec29f853710aa 0x208c3e0836910be 0x3e407a813508a6 0x1e04216842301aa) (w 0x2a3c1c28859070e 0x24542aa413588ca 0x29b42888201152b 0xda442f8857005a)))) (q (q (q (w 0x4d42ff85c50b9e 0xe1c1c2878110b2 0x17ec2328a8f06d6 0x21543158858826b) (w 0x18ae29d85310a6e 0x14440f088db0bc5 0x73429548db8bf6 0x236c42b8a8f8a1a)) (q (w 0xd7c1c288590402 0x114c42f82c90c56 0x18ae2328423085e 0x1a5446dc97303c1) (w 0xb2442c82ad0402 0x17141af885f070a 0x208c3e0862b0bfe 0x3e407a87f90f02))) (q (q (w 0xb4027804b01aa 0x119409a89370272 0x12c1b0462b82a6 0x13c1b44a97870e) (w 0xe141af4a998a7e 0x143254ec5311537 0x89c4054a9f8ba2 0xf6442a808f016a)) (q (w 0x29ea113c4650a76 0x642317c1810c5e 0x29ee26e84d30342 0x21743178aa190aa) (w 0x2d41ed83fd1016 0x1fe423283d9079e 0x8041138369005a 0x2a643fc8a9d10b2))))) (q (q (q (q (w 0x11bc4278a970f02 0x213a113c46510a2 0x64a317c85108de 0x2a5e13e8193833a) (w 0x214423882271099 0x2a9613083129547 0xc540018a250d59 0x1fc00980110d5b)) (q (w 0x4606280c70106 0x28962f782670b51 0x994553c1a302f1 0x2aae18989fd1553) (w 0xb742304aad944a 0x11c44264aaf85be 0x68c1514ab190a2 0xff41e74ab38626))) (q (q (w 0x16c450b82aa956b 0xb2442d858d046a 0x2ab441189310b06 0xf6c06a80f91016) (w 0xf3c21680b50162 0xf6442e87c110be 0x17fc2fd845508a6 0x11940a98aa3156a)) (q (w 0x17fc2328aa30846 0x2a8e122827c942f 0x25c4431846f10c1 0x21324b8ca17044e) (w 0x25ac0b8497792ee 0x2ab6229842292d7 0x11942114ab788ca 0x18ac50b89769573)))) (q (q (q (w 0x17fc211462b92e2 0x21cc07187c492e3 0x1e0c0fe87fa942f 0x89a3fdc8010a62) (w 0x2a341394135826a 0x182c30c884a844f 0x26de4db8498951b 0xc1a39cc6fd0e71)) (q (w 0x114c2fa4935926a 0x2af60d485be9577 0x1fd63fa80390ef5 0x49455fc8e50931) (w 0x11dc04d81249583 0x2b1612285889587 0x1d7c3294ac78b9a 0x2b2e0c784dc9593))) (q (q (w 0x23be2fe88ef0b61 0x23cc24c4acd8b1a 0x2b464e28768959f 0x10d4569c5fd082e) (w 0x9ba56ac4670c16 0xe7411a8419142a 0xcc419b86ac942b 0x2b664af82ac95af)) (q (w 0x4a256dc0db1586 0xc1256ec26f1212 0xc1256fc60d05a2 0xada4bec61312fa) (w 0xe744074ae181f2 0x2b8e243848b1022 0x1402572c21b0acd 0x11fc54e4ae78a22)))))) (q (q (q (q (q (w 0x2bae277856a95d3 0x267c24e4aed8c06 0x3b40924aef8796 0x1b9e56486e695e3) (w 0x2b26076841b15e2 0x2bce1cf83950d59 0x16d40f784df0ad5 0x37420d4af58612)) (q (w 0x74c2944af7866a 0x127257cc56b0aca 0x2bf60938afb91ca 0x49257fc03b06ee) (w 0x23842da4b0181b6 0x262a470c4e107ee 0x2c0e561809b07ca 0x1aa582c5cd0c09))) (q (q (w 0x12241ec4b078032 0x2c2e21a841a9613 0x255e20c89570931 0x19662fe8659024d) (w 0x1bf43a04b0d808e 0x4f2587c6ed0aee 0x1ce437d4b118292 0x1ce612285808df7)) (q (w 0x160a589c0f50275 0x260c36e4b158456 0x2c5e484826e9307 0x1b6636c88df0931) (w 0x237e1e489890251 0x154258ccafb0249 0x10dc5674b1b86ea 0x262e4c58124963b)))) (q (q (q (w 0x6344ed4b1f8152 0x2c861b8849c93b7 0x132a591c3f70931 0x1b72260c7030982) (w 0x17f23b7c5fd0ede 0x112c5674b258ed2 0x2ca621a8ace964f 0x17f43ae875f0ed1)) (q (w 0xc523b4c5dd0ebb 0x23b434146b78d6e 0x1b7637e86dc8d07 0xabc476c6330ee1) (w 0x23940924b2b8bfa 0x1bfc3548ade965b 0x1a36355868c965f 0x2cc62fe826f0ee2))) (q (q (w 0xdac1af4b33813e 0x2cde16482aa966b 0xf3a59cc68d04e5 0xff42594b3b87b6) (w 0x2cfe0548124967b 0x132a485c90b0bf9 0x67426a4b4189c2 0xc525a2c4f31687)) (q (w 0x1cc42ee46b18d62 0x241c26e47318aa2 0x13bc2df490789a6 0x2d2607682ae968f) (w 0x12525a5c0ed0835 0x102a5a6c3cb133e 0x2d3e1e783d90166 0x17f235ac6b50629))))) (q (q (q (q (w 0x97c2d44b5188e6 0x19aa5a9c57f0b12 0xc524b4c31512d2 0x1bf437646cf8d9e) (w 0x23b647685fc8ddb 0x12625aac0a904dd 0x23b41554b2f965e 0x2d5e04783d491db)) (q (w 0x10d45a888f10935 0x17f4568841891e3 0x2d4626f856695a3 0x1fda5acc31b06a9) (w 0x11fc53947f78636 0x2d6e277856494e7 0x49a5aec5350a19 0x273c0934b5f8076))) (q (q (w 0x67c00c49cf8076 0x2a062418a8096c3 0x2002543c489150d 0x123454c48018602) (w 0x2cf623e8b3c9533 0x234a471c60f11c5 0x11cc57848d388da 0x1fee18087fa95e3)) (q (w 0x2c2a55dc5c51575 0x18544914b0b88ce 0x24be307892e9247 0x249a383c60f0e0d) (w 0x24944944b6388da 0x24a62348aee924b 0x2bfa4dbc619136d 0x119c5944aef88f2)))) (q (q (q (w 0x2c0e2368b0295ff 0x2c625a6c4691699 0x119c4ab4b1988da 0x273e23c89ce92af) (w 0x2382478c46d11e1 0x184c49548e18c22 0x1896312800296cb 0xa313c6270005)) (q (w 0x1884001461f8c3e 0xe31180028c43 0x8a311c6390045 0x18f403d40238c6e) (w 0x18de32e817080f7 0x5c231cc65f02e1 0x198c0b8463d8cc2 0x966340825882e3))) (q (q (w 0xc5232ec6af0629 0x1dc42fe43158d66 0x17f63b685fc8cbf 0x8a326c75f0c99) (w 0x1d7c03d40238ebe 0x9663af825880f7 0x188a322c7510c89 0x1bf432346238e6e)) (q (w 0x193e37e864e8c8f 0x1c0231dc6ab0c75 0x1d5c35c46618eae 0x19063ab86408cc7) (w 0x18e230fc7590c3d 0x1d6432e46398eb2 0x18863a486208cbb 0xa340c7490d61)))))))) (q (q (q (q (q (q (q (w 0x1cb431e40038e5a 0xc5639683148c7b 0x1b4a355c6f30d79 0x1bcc31246af8de6) (w 0x1ac637986b48c4b 0x19aa325c69d0c95 0x1a7433f466b8d3a 0x189e34e86268cff)) (q (w 0x2b2234ec477167d 0x184449246b388e6 0x1ae623e83d88d6b 0x285235ec60b15fd) (w 0x182c47846d388de 0xf3408f835a8de7 0x27144c386c7083a 0x1bf6592876b0bfa))) (q (q (w 0x15aa380c33516b1 0x74c0b9872d89f2 0x2cda39bca890a52 0xafc182474981c6) (w 0x1d5e50d88e28ea3 0x1d6627184e512d5 0x1a7a3afc0fd056d 0x242c2aa476d91d2)) (q (w 0x23c6312867c8ee3 0x24962d8898f0791 0x19544c7c8d50b69 0x286e06e869c942b) (w 0x2b261ad89cd024d 0x189a57fc52f0c09 0x2cde09480a70146 0xc4a59fc2cf0c51)))) (q (q (q (w 0x110457b4b5985de 0x2da639a855496cf 0xc225b5c5a90b05 0x235c2da4b6d8eda) (w 0x189c36a48d78612 0x2dc606e8ac296df 0x27a25b9c2df0bed 0x14443b84b758152)) (q (w 0x2de605983d296ef 0x15fa213c0d5084d 0x268c0924b7b8b16 0xae41894b7d923a) (w 0x15dc50186c496ff 0xdc18f83589703 0x2e0e1d18ad6806f 0x10625c2c6a90609))) (q (q (w 0x1d6c2f04b8792ca 0x249604f89249713 0x105c5c5c6ed0e1d 0x2e3619a831b0996) (w 0x10625c7c76d0609 0x143c2b44b918dce 0x38c5c385e09727 0x13fc2ee4b878592)) (q (w 0x13fe4d084170aee 0x17843a485730831 0x2e5629085688e93 0x48a5cbc09b16f9) (w 0x143c2864b999312 0x2e7604783d69737 0x2b5a5cfc09f0791 0x1ac438b4ba1862e))))) (q (q (q (q (w 0xfac04d88de8e2f 0xc1452885b09747 0x1b7c4c686a90e96 0x146c3588728974b) (w 0x1c542754729838a 0x1d9c57347158c72 0x1d9e2c684bb11c6 0x12da573c02d06cd)) (q (w 0x11045c34ba786d6 0x2ea6047813c970f 0x145e28c851712d5 0x146610b82db0625) (w 0x18125d5c90b0aa1 0x1a725d6c47f0a6e 0x38c3a44baf81aa 0x110420c47498882))) (q (q (w 0x8ac15b4bb181ba 0x1ba25dac0d51767 0x2c3c20b46e99406 0x2ede045811a961f) (w 0x2b4a5dcc6cf074d 0x189c35f4ad3866a 0x2ef603b86269777 0x1772395c6290e55)) (q (w 0x87c1894bbf8a22 0x2c2c03b83a69783 0x14d426943a795aa 0xf2c003835a9787) (w 0x16842c04bc5863a 0xf2c03983a8978f 0x1b3e3678bc9878e 0x113e34086f1089d)))) (q (q (q (w 0x126249dc52d1275 0x2f2e2f086f78dee 0x2efa5e6c94b0931 0x162c2c04bcf8b1a) (w 0x2f4e17381b897a3 0x1d925eac2430b01 0xc6c1e34bd78582 0x2f6e04d89f497b3)) (q (w 0x14aa5eec1c70371 0x23ba5efca9f0362 0x29441824be18b16 0x27341ab4be391de) (w 0x28360f78a0c97cb 0x15a24d3c9a71239 0xb409d4be7843e 0x9f412d824a97d3))) (q (q (w 0x2fae29a86048497 0xe861d080a30799 0x17da5f6c52d0c09 0x2fc62918bef8392) (w 0x17e02f80c10251 0x17d2060c2c10609 0x2bb25f9c5a305c6 0x8fc15b4bf586d6)) (q (w 0xbdc2fb4bf785c2 0x2fee2e1852317f3 0x2ff627a81a30acd 0x169a5ffc51f0a5a) (w 0x2e0a27bc4f702ea 0x174430243998732 0x2e0e1b5856a8b4f 0x1dbc5ecc39d17b1)))))) (q (q (q (q (q (w 0x30061b585688edf 0x12724aac9550bc1 0x2640924c039296 0x301e12282b6980b) (w 0x17ca5eac59f17a9 0xb243a44c098a4a 0x15f412a859a8e93 0x148c2f94c0b8aee)) (q (w 0x2e7e1f28b9e981b 0x2cde09380d9166d 0xc8a607c6fb0aa9 0x30461e483c7001e) (w 0x1262609c58d0bc1 0x197435d474f8e9e 0x305605481288d77 0x166635887450b31))) (q (q (w 0x15aa60bc4df09b5 0x2a45784c198346 0x307612e82469837 0x134a60fc1450625) (w 0x8ac2be4c2189de 0x154437d849c9847 0x30961f1849c8df7 0x141a3a0c6dd0e81)) (q (w 0xe741e44c27897e 0x30ae1ce83c69853 0x237a616c58d12f9 0xab246fc09b073a) (w 0x173c5474c2f92b6 0x8e433f86b69863 0x30ce04c86b28cff 0x1b4e04f80e30da5)))) (q (q (q (w 0x17ca61ac09915b9 0x18cc1564c378b42 0x30ee34682709873 0x17ca5c8cb910d39) (w 0x17243024c3d84ca 0x248a620c537187f 0x4f2607c381181e 0x99c2c04c43815e)) (q (w 0x17245f54c4584ba 0x31260718418988f 0x2cba625c489079d 0x1bfc24d4c4d8896) (w 0x31461018818989f 0x212629c2c90bc5 0x145a042c61b0c7e 0x19e228bc4e709d2))) (q (q (w 0x24140f04c5580ea 0x315e1f6896a920b 0x316607280e90c4d 0x18da62dc2cd0609) (w 0x189262ec1f103ee 0xc1262fc0e701d6 0x7dc0b84c618576 0x3e42164c6383e2)) (q (w 0x319e21b895698cb 0x17d2634c58d0b59 0x26c339425d84ba 0x3cc0a3813a8ce7) (w 0x27041ab4c6b8902 0x2d6610a8b5898db 0x235a637c6191239 0x2c1a46bc1ff09c2))))) (q (q (q (q (w 0x652638c06b0356 0x73c2b441a18342 0x31d637a849898e7 0x44c08a81d50051) (w 0x31de07189fa8227 0x31e606e8473024d 0xb244fd8a4714fd 0x31ee0bd84dc948f)) (q (w 0x13de54984f70d21 0x9222bbc73d0aed 0x5ec475469184be 0x1cf626984dd09be) (w 0x81e0b9820713e5 0x78263eca5b0a05 0x24545414c7f8cee 0x25fe4bf8308922b))) (q (q (w 0x654640c1730375 0x173c3024c83947a 0x15fc12f8246990b 0x97c2c44c878b12) (w 0x251c54c8a189913 0x323620083d29917 0xc22647c2bf060d 0x28ec1544c91920a)) (q (w 0x290c34382729477 0x321c42d4c938302 0x251c05a8974992b 0x11944cb89b4992f) (w 0xf644ba4997928e 0x265e4cb8c9988ca 0x321c42d849f1481 0x10bc1ed836b1046)))) (q (q (q (w 0xf3c1b080d501f2 0x1194405842d0846 0x25d450c80b50bf6 0x214c4da89471932) (w 0x324c550449f932e 0x23c64b880b046a 0x216c01685ff1916 0x174c4118a6d0b96)) (q (w 0xf644a389b5093e 0x295450c846512ea 0x127e232849f0bfe 0x92a4a3c5cb190d) (w 0x170430249758326 0x26d62e18604932f 0x15ea50cc2010ef9 0x14dc2d34a55846a))) (q (q (w 0x2a8635d832094db 0x19dc0ef4c8b806a 0x321629b8c849927 0x15ea64bc42f0849) (w 0x14dc4da4c99945a 0x327611a826c9937 0x79264fc52d0d31 0x31fc37f4a3b9476)) (q (w 0x32862ce857e98ff 0x238a5e9cbd3056d 0x74c2934ca387d6 0x14c43024ca58be6) (w 0x32a60c08890994f 0x25fe2fd809f12fd 0x2eb2655c46f10a1 0x11c3bb4cad8b86))))))) (q (q (q (q (q (q (w 0xe43c14caf807a 0x27d2657ccaf0fc2 0xde42ab4cb18132 0x18541ba86fa9967) (w 0x32d602389f48df7 0x1272654cca91025 0x31b630a837518da 0x1f0a65bc0a90791)) (q (w 0x32e641287e101b6 0x20c43f680db0f9d 0x32f60548adc9977 0x2c6a65fc37506ad) (w 0x29a432f4b1b8c2a 0x1f72660c2c114d3 0x2dca661c83b008e 0x7240dd4b738b8e))) (q (q (w 0x331e0e48312998b 0x202a664c1ad02f1 0x24b42c04ccb850e 0x1d3e3a785b0999b) (w 0x67412d82750541 0x33462998526999f 0x17fc49985f30372 0x81e299820699a7)) (q (w 0x174c2144cd58a4a 0xddc1c0886a8853 0x10d421b87d499af 0x336e29089f299b3) (w 0x1e5a66ec48b07b1 0x1e9a66fc7d307ee 0xf62670c88d07ee 0x33962458ce3816a)))) (q (q (q (w 0x339e41584370f79 0x202a674c4370f75 0x147c2b34ceb99ca 0x33be0ce819499db) (w 0x33c63148705097d 0x1e02679c33506a9 0x174c2164cf58092 0x33e621a895699ef)) (q (w 0xada26dc53509b5 0x214267dc8f90492 0x33de24589b919ee 0x33643e3844b111d) (w 0x1e542c6879099fb 0x34062ce85f299ff 0x68c681c1c702f1 0x341e18988f91a0b))) (q (q (w 0x2bca36cc6d91851 0x149a684c3370662 0x994685c5f30366 0x343e16c81789a1b) (w 0x215a688c1e90625 0x33f44fc4d138366 0x345629385f293f3 0x345e29981b31411)) (q (w 0x343616c85c71a19 0x126a68cc0b707a5 0x13842a94d1b86ea 0x159a68fc1ff1a3b) (w 0xd5a690c4ef0a5e 0xcd4691c91d129e 0x14bc27c4d2588e2 0x17ca693c5690ada))))) (q (q (q (q (w 0x34a62e385a305c6 0x106a695c36b134d 0x3dc2144d2d866a 0x15de2bb84ca8853) (w 0x2eae30485111755 0x13ea697c2f50be9 0x1f92698c5bd0352 0x34d624c8d33886a)) (q (w 0x17da492c3eb1249 0x14ec3024d37885e 0xd8430183629a73 0xd8e298856a86c3) (w 0x274c44d86111171 0x2a344b0884093a7 0x24f62e0893c92c3 0x12e2546c61916d9))) (q (q (w 0x23fc2fe4d3b82a6 0xfac3ce48ff8976 0xfac42e4d3d906a 0xfac3cd4d3f8f42) (w 0x1241c84d41903a 0x12043ef404f809e 0xf8c1f587a89a87 0x1ecc1f288989a8b)) (q (w 0xfdc3d24d479a8a 0x1cd46594d4990ea 0x351c6a4887e9a97 0x353e19a88ac9a9b) (w 0x35463d183e510c1 0x1f7a6a9c3d9109d 0x7240bc4d5582a6 0x15a40eb81789aaf)))) (q (q (q (w 0x356e1b584b29ab3 0x1f8a6aec5391369 0xa408d4d5f87c6 0xe141c58cae8237) (w 0x30a43a0857c9ac3 0x2d46a94741873a 0x359627a8a089ac7 0x1dc630b82030ee1)) (q (w 0x5e2680c5c11a01 0x2a644264d67847e 0x35ae46d85fc9ad3 0x106a481c90311c5) (w 0x247c63c4d6d886e 0x1adc01f86269adf 0x2bf61ba8afc9ae3 0x127a2b0c1d30ac1))) (q (q (w 0x4d424f462b8c56 0x2d762e48b5c826b 0x2fca6b9c483079d 0x14bc5ad4bf38b8e) (w 0x2a162448a8496b7 0x16226a2cd451a91 0x171c3024d498b96 0x2d2e2398b4a9aeb)) (q (w 0x2a0a589c4871625 0x14b44da4a838c12 0x2f562e68bd49aef 0x32126bcc5c11941) (w 0x181c6094c85890a 0x29fe3048a7e9827 0x30a265bc477196d 0x14b46764c2988de)))))) (q (q (q (q (q (w 0x35ee29d84dc99db 0x1c0257bc47115ed 0x11cc5d8470188e2 0x2d7e23c8b5e9763) (w 0x249a5b3c47116cd 0x11c45ec492788e6 0x2fc62e18bf097b3 0x316a1d0c4770741)) (q (w 0x11dc60a4c5b8c0e 0x31be2368c6e982b 0x346a37dc46b0df5 0x183c68f4d1b8c2a) (w 0x35f630c83049a3f 0x1fe23b7c4710edd 0x14bc6104d7f8a66 0x291e3048a469b03))) (q (q (w 0x34326c1c53b14f5 0x5cc66d4d0d82ee 0x35960b98d6499b7 0x2b32481c60f1205) (w 0x18243984acd8c0e 0x2f1623a8bc48e63 0x25525d1c4771745 0x185460749558c1a)) (q (w 0x30c629b8c30981f 0x19ca46fc47311bd 0x1864567467388ee 0x2e3623a8b8c9b0b) (w 0x2e9237ec4790df9 0x184c57a4ba58c26 0x2e7e2348b9e95eb 0x32fa615c46f1855)))) (q (q (q (w 0x11ac68d4cbf88d6 0x2f3e3078bce9a37 0x2462636c46b18d9 0x14b466d4d878c2e) (w 0x358e2458d6299b7 0x2f5a569c47115a5 0x18346604bd78c1a 0x235e30b88d69983)) (q (w 0x149a48ac6091229 0xf41ac4d89839a 0x362e234831b06ee 0x13326c6c2d112a9) (w 0x147c0dd4d8f8976 0xddc3ca4d918a4a 0xddc3e14d9390e2 0x7340dd4d958eea))) (q (q (w 0x366613f81789b2f 0x14940dd4d9b850a 0x367e6cb85689b3b 0x7b26d0c31b099d) (w 0x22926d1c02d02f6 0x27ca6d2c8710636 0x369e299818f0312 0x103e1e3840f0929)) (q (w 0x108a6d4c2f102f1 0x13ec26a4dab88c6 0x36be29e84dc9b5b 0x36c618981c91b35) (w 0x2c1a5d3c42f174d 0x138445c4db383aa 0xbbc0bc4db5914a 0xc4a175c2eb1b6f))))) (q (q (q (q (w 0x102425c4db99aae 0x1e1a1c8c3911b77 0x172c3024dbd886e 0x370605781389b7f) (w 0x370e3c4837910c9 0x22d26e2c53d1595 0x21726e3c8a109c2 0x358c4274dc98512)) (q (w 0x220c61488749b97 0xcd420e4dcd912e 0x21f42c688809b9f 0x28ce519885a9ba3) (w 0x141a6e9c4e110a9 0x17045e34dd5866a 0x37660d68d9a9baf 0xf3a6edc05303d9))) (q (q (w 0xcd45f24ddd8962 0x25942f04be58246 0xe140b349659762 0x1340324ddf8712) (w 0x378616d8d0e809b 0x2dca6f1c1770371 0x14b42864de588a6 0x37a61228ccc9bcf)) (q (w 0x108a6f5c5250bed 0x10bc2114ded88f6 0x37c624185a69bdf 0x32ca6f9c5a51811) (w 0x378c5b54df589c2 0x37e62e68de89bef 0x28cc42e4dfb8512 0x22cc2c688ae9467)))) (q (q (q (w 0x1f4c220888c9bfb 0x380631e869a9bff 0x16ba701c0f70855 0x14fc4df4e0589c2) (w 0x3826242842c9c0f 0x189a705c53d0c09 0x189a706c0d901ae 0x1cd45414e0f812e)) (q (w 0x384e2e385f29c23 0x114c07e4e158b4a 0x10bc0e68b729c2f 0x386e1f58c289c33) (w 0x169470ec5271c25 0x149c5b94e1f84ca 0x388e10087769c43 0x1372712c39d1719))) (q (q (w 0x1cec6094e27831a 0x181c3ae8c128e77 0x2f465e885e08ebb 0x1f82609c8e90eb6) (w 0x120c3024e298636 0x2e264748b889c57 0x23aa716c4890c09 0x26fa475c3eb013e)) (q (w 0x17fc61049bf8a76 0x38c611a826e9c5f 0x38ce2e382e3056d 0x2daa468c61911a1) (w 0x12244314e358512 0x6044064e378906 0x14940bc4e3990ce 0x38f634c81bc9c77))))))))) (q (q (q (q (q (q (q (q (w 0x249c71fc0db0f8d 0x12ec7124e41824e 0x39161768da89c87 0x391e43283351105) (w 0x38fa581c31b1605 0xa4c71d4e3f81da 0xa4c6d44e498532 0x38944264e4b8532)) (q (w 0x215442884bb109e 0x215c42d83cf15d2 0x17e430085c3085e 0x13bc2de85f31576) (w 0x389668084df0b72 0x17e42ff84ab0ac9 0x12d2726c5bf0be6 0x17fc2f285670622))) (q (q (w 0x128c3024e4f8c02 0x157425c4e518aca 0x15b22aec6030622 0x39442ae8313095e) (w 0x39342dd8e4f0bee 0xa4c71d8e4b1c4a 0x298c136455d8532 0x1aca531c1810a06)) (q (w 0x12ec53146b3866a 0x14bc2694a63846a 0xd041d787169c4b 0x15e4195819b09da) (w 0x133426885070afa 0x25cc25d8a6303be 0x28b43448a5b0e1a 0x60411a826d0d0a)))) (q (q (q (w 0x1c5e14c817889db 0xb7c7094a638526 0x393614981789c97 0x213c1f2809f0e81) (w 0x202c1e782350976 0x1e84428885b10a6 0x1d0642a849f10ae 0xf94614899f092d)) (q (w 0x1d044114497813e 0x392c30085c30b8a 0x16e427785bd1812 0x157414d82890ace) (w 0x298c1788d01042e 0xe3a3a0cd7f1c92 0x14642ae845d02b6 0x16e42b685670a62))) (q (q (w 0x298c10b82f11c26 0x2c0c427438f9c92 0x213442a8d1901aa 0x1f7c3d0842d10a6) (w 0x171c2ae829b0512 0x14c429786030b76 0xbc470985b90ace 0xe3c53182171c92)) (q (w 0x157407c8cfa8abb 0x340414485c7071e 0xe3e7248a6305e2 0x157605480990f49) (w 0x17cc2dc8ced0379 0x392453182f1042e 0x2c0e1c7874103b6 0xe3c58185c30379))))) (q (q (q (q (w 0x159a1c7c74103b6 0x17dc2fc85ff0b72 0x298c10b82f1071e 0x9942d2438f9c92) (w 0x1d062e0838f0bf2 0x2142581c611134d 0x33b63e08853086e 0x1eda6bfc61111e9)) (q (w 0x3012724c0e301da 0x24267248c9d1212 0x792727c0dd0f79 0x209a728c65712e6) (w 0x394e3ce87db0136 0x15743cd809b101d 0x170c6cb87408abb 0x17a42b347418b8e))) (q (q (w 0x249a2f4c5ff0616 0x1252490c1e11242 0x366272ac3f70c22 0x179c2b3821715ca) (w 0x395e2ff85e90e82 0x1eac72cc1811939 0x39543ce87b10f36 0x197c48e868d1292)) (q (w 0x127c3fc885d0c22 0x1a1c64e4e558922 0x2244343c18103be 0x396e44b88131056) (w 0x216c42786d31045 0x1e843e083cf10a2 0x180425584591016 0x10bc2e085c50b8e)))) (q (q (q (w 0x1b4c72d87fe8da7 0x134c0bc82911caa 0x84410b836b1cae 0x2b942b3856503de) (w 0x17a43a0842f0bce 0x17042e385ff071e 0x1e2c0c089088bd3 0x248401c87730f22)) (q (w 0x1fa434387ee8da7 0x6044f846878da6 0x20b43ed80990072 0xd5a369c79d0efa) (w 0x24823a0c1e112a2 0xd9465747ff8072 0x195a1b2c02d1ac2 0x324c32f48db91b6))) (q (q (w 0x228a490c1811213 0x25d24a8c81d0302 0xe43ef4ae5816a 0x39561c483629927) (w 0x2b2272bc48307b1 0x18242fe4ac988f2 0xc6c023835a9cb7 0x397e05482709cbb)) (q (w 0xc4a730c0db1809 0x90c6eb4e63829e 0x38d613f8e349ccb 0x2242733c08f07b1) (w 0x1b746e64e6989aa 0x7f401c89e89cd7 0x29561ce8a549cdb 0xd5c18d83351139)))))) (q (q (q (q (q (w 0x1de44224e6f86b2 0x1444281477994f2 0x39ce10783129ce3 0xb44220860d12c9) (w 0x39d6315860492cb 0xd6273bc2150625 0x147c5f34e798636 0x30bc20d4e7b8a5a)) (q (w 0x39f62178116985f 0x3b473fc039024d 0x12040a9813a9d03 0x3a1622186b09d07) (w 0x1ada59fc2cd167d 0x2c52743c4470886 0xfcc5904b158b16 0x3a162238e849643))) (q (q (w 0x61a744c1af02f1 0x3a2e0ef81e10012 0x4ea746c3ed0d61 0x189c7434e8f8092) (w 0x3a4e22587c49d23 0x186a74ac047024d 0x36c3e240e981d2 0x144463e8e5a9d2f)) (q (w 0x3a6e1c585689d33 0x2e3a61ccc390cbd 0xddc4d34e9d88da 0x2f464d08bd09d3f) (w 0xbf208dc2630235 0x257c0954ea18392 0x3fc741412b855a 0x3a9639a8e5a9d47)))) (q (q (q (w 0x1ab2753c0a50c35 0xee40368007065a 0x126c2f083470036 0x42409381250932) (w 0x268c4a4875b0216 0xaac34b88f70c9e 0x11b416480db0896 0x96c0bc406d8c16)) (q (w 0xee60c584dc868f 0x126c236c50f1a6d 0x1a9c39a89490aaa 0x1b9c57b464f8d4a) (w 0x154a69bcb5f11ef 0x166a532c5af14ca 0x7342fb43af875e 0xbe60e482f89d53))) (q (q (w 0x23ba755c08f026d 0x17d2756c49f1a9a 0x5e2757c5c10b3a 0x170c2b04eb1853a) (w 0x3ace25b85f50bf2 0x17d42fc85c31b2d 0x247c5af4eb584ca 0x3ae621b89a69d6f)) (q (w 0x3aa275dc48d10c1 0xdac5ad4ebd8c02 0x137c72a4ebf8a1e 0x3b0e28785029d83) (w 0x3952638cc710ad9 0x5f41364ec5843e 0x79408f82729d8f 0x39607280e89d93))))) (q (q (q (q (w 0x1252074c0a11d4d 0x10d42f04ea787e6 0xa4c14c8d029d97 0x143c6904ecd8626) (w 0x15e41d7857c9d9f 0x18a43308747097a 0xfc31243af8c6e 0x37c31246378086)) (q (w 0x18f434d82d701c2 0x14b42b440df82e2 0x12da16bc51f01c3 0x1f8a31ec1510716) (w 0xe142b5469b8aba 0x3b462e284228e8f 0x21ca5e8c43517a1 0x18645c74ed3890e))) (q (q (w 0x3d40a089429dab 0x10d422588730f8a 0x2f424a1c4351da6 0x5e24c0c0ed1302) (w 0xfea5e8c283051a 0x5e232ec65d0dc2 0x3b4e10e86e18432 0x7b274cc4bb1d31)) (q (w 0x9842f9435d86ba 0x12ec2be4ed784ca 0x3b6e2178ace9db3 0x375a76ec42f134d) (w 0x1cac28e42418482 0x35454882ae8e57 0x77c016817b026e 0x2a4633b863303c2)))) (q (q (q (w 0x12ec592871b0a0d 0x3b860ff8bd69dbf 0x1412771c047124d 0x1c647384ee5866a) (w 0x384670886a48e33 0x182c21a8abf1d01 0x36c16488fa9dcf 0x3ba6136880a91f7)) (q (w 0x3bae3e8858d0fa9 0x3bb60fe803d03c1 0x1bfa777c3051095 0x20fa778c499170a) (w 0x3a7c4374ef38d7a 0x12344b08acf07c6 0x3a7e0b5848713f2 0x3ba2778c2b91de1))) (q (q (w 0x180477882b70456 0x1bfc34681ed02f6 0x23c411e4ee98932 0x1f7472f880891e3) (w 0x5ec77486ff0d1a 0xc22774c49903da 0x1a7c60a849d00b6 0x1a2c4bc89a31292)) (q (w 0x20fc40887e51cbe 0x3bde2088cb69deb 0x1a2c4d186dd0d3a 0x10d440f87f31cbe) (w 0x10d44464ef59dea 0x3bd47744ef99172 0x23d2774c1ed02f6 0x3bf64068efb86ee))))))) (q (q (q (q (q (q (w 0x18047788bb304d9 0x1bfc34681ed02f6 0xec60a4bb38932 0x196c5d987dd1076) (w 0x2e3a5d9c4990dfe 0x180415b8ef18572 0xc142ed85b09dff 0x9b44bc869f0e96)) (q (w 0x7b40bd8eff0456 0x3bfc77d883a9dff 0x12743418e5e9dff 0x2ecc77f8d930fe6) (w 0x121477e81ed02f6 0xddc48746839dd2 0x1a0c77d886e921f 0x1f7a341cee9090a))) (q (q (w 0x1bfc32d880b0d3a 0x3dc0bd8ef50932 0x7b40a0868301aa 0x2ece1f1885c8d07) (w 0x1a0e74f89610d06 0x3ba64058c150fbd 0x126437f865b005a 0x22fc1158a3e9deb)) (q (w 0x1f9451fcc15197a 0x3bd421a883f1022 0x3bd601689610c02 0x137c3f681b31401) (w 0x1f7418485b50406 0x196c46a8efd182a 0x280637f86f90d52 0x15ac60a84df1429)))) (q (q (q (w 0xddc66b880d0fc2 0x1214500849d06d6 0x280601689611dea 0x212c40f8a3f0fe5) (w 0xb44b086011402 0x2234242886e9403 0x127421a8377142b 0x305445f86f50932)) (q (w 0x3bd645c881d0fe2 0x3bf660a8435157d 0x1f7c42f89591016 0x25841538ef51402) (w 0x5043418bb3005a 0x305469a46839d3e 0x1a7c35388bf1292 0x1f7477e883e9403))) (q (q (w 0x202c69aca0113fe 0x3bf63ec803912c2 0x20341bb8c7f0939 0x7f401c8efd090a) (w 0x3bf64b088090fb2 0x1f7421a8bcd13fd 0x2f3669a80390fca 0x305424e83770fc1)) (q (w 0x1a7c35388bf1292 0x30541bb8afa9a6b 0x34d44ff87dd1076 0x3bf45e68485195e) (w 0xe45ba4bcd92c2 0x207c3f98efd83fa 0x2f364b08bcd1096 0x26744248efd0fe1))))) (q (q (q (q (w 0x1a0c3fc8bcd07c6 0x3a7c0a089610776 0x3bf61ce857a8d07 0x32dc325807701e1) (w 0x1f9435b802f0d3a 0xedc223843506fe 0x25242d88499093a 0x280445f898d11aa)) (q (w 0xc2434f86a30d4e 0x2ef465b464b9de6 0x1adc01780330d3a 0x111c1bb837f0fc2) (w 0x16c424c849d076e 0x22fc4c688d51292 0x1a7c35186a71a6a 0x239c24e4a018612))) (q (q (w 0x2a41bb803b177b 0x121450087dd1076 0x40c153880b0c96 0x1044447464b83de) (w 0x1a7465b8499090a 0x22fc4c6894910e2 0x27a434f86a70076 0x207c3f980a90612)) (q (w 0x192e0f7864b1096 0x280637f86a90611 0x121444684350932 0x1fc477a803b10de) (w 0x7bc32588491172 0x189c0738b908c97 0x126c1bd86b715e6 0x121444684351402)))) (q (q (q (w 0xec017803310de 0x212445c87f116ea 0xf8c1f083dd133a 0xeec34181ef0c96) (w 0xce74f814112c2 0x2142325c43510a1 0x71c11046838d7a 0xc142ed84988443)) (q (w 0x1a7c37a8a018b62 0x2dd632a88bf11aa 0x252434f874b1401 0x397a500c68b12f2) (w 0x2cba5c8cc151b46 0x504243877513f2 0x165c11e4b2f8f2a 0xae433d8c2d12fa))) (q (q (w 0x8ac03a82b70006 0x9bc06a801d0012 0x2a460a869d1cbe 0x2dd45008b2f0eee) (w 0x258430082a70ef6 0x261f1877f0f2a 0x1a7c47c88bf175d 0x7bc0d183090542)) (q (w 0x243c9423d8c02 0x176c3b240098066 0x23544a485b10932 0x7f418486a30d4e) (w 0xce4b08cc90ff2 0x22cc1b582210ad5 0x16d4491849d09be 0x1a8c35388d51292)))))) (q (q (q (q (q (w 0x33243fc81fd0612 0xce4b083e30066 0x2172110c1cb0231 0x21ba2edc8390066) (w 0x126424d83e306ee 0xa0414585da965f 0xc12004c7810012 0x1a7c34e8499020a)) (q (w 0x1a2c4bc89a31292 0x176e242880c820b 0x180415b81c905fd 0x7bc2b588b285ff) (w 0x16d418484df0a9e 0x22fc1b588d50d3e 0x153e0928b190caa 0x21243df83e3164d))) (q (q (w 0x31343dd4b199096 0x19240784baf87c6 0x1d435e80f18c42 0x4a4092817f007e) (w 0x28046268e5f04de 0xf8c5d780a916ea 0x188462687b68c43 0x11c4f4462187c6)) (q (w 0x1214127887118c6 0x8ac312888f05fe 0x36406b80dd02fe 0x153c72f826f01aa) (w 0x1f543f980a9020a 0xa9c1f18621103e 0x286c0238a1482ff 0x39440944649982a)))) (q (q (q (w 0x2ebe3008b52942b 0xc5c59083711385 0xc6c47f88aa9387 0x1ee411e8b90985b) (w 0x280415386210f76 0xf8c62687b716ea 0x91456687d0847b 0x3baa310cc4d05fe)) (q (w 0x1be446a85b11bd2 0xdc474847b98c02 0x27e424287c30082 0x28c3dc8499093a) (w 0x3540928127014e 0x1edc11e82810c42 0xf8c4b08c4d16ea 0xbfa11ec9611632))) (q (q (w 0x354115862191f2 0x2a4082854f04de 0x1f5442583e30c02 0x22cc10c89e48a9f) (w 0xdac242887106ea 0x23cc24c849d13f2 0xa2c140817912c2 0x8f43f9854f103e)) (q (w 0x217410cc96107c6 0x240aa8149047b 0x153e46081268013 0x2b7a004c00910a5) (w 0x1ee6420876d8eda 0x165c2ca801b0109 0xb444aa810b0212 0x6e56f86a10c9a))))) (q (q (q (q (w 0x1dec40883770bb5 0x7740f687f8810b 0x4260f7802d02f6 0x1e1a085c07511e1) (w 0x77601c8caf090a 0x2df44fa81091d91 0x197c34686770152 0x23c61ed8c748bb7)) (q (w 0x3a1a500c6010b11 0x2c6624c849d06fe 0x17725bac58910b5 0x3a1c35b849b068a) (w 0x28025c8c3e107ba 0x2c5c34e4c758486 0x16c3794b178152 0xc24093877b1022))) (q (q (w 0x2df434f865b0152 0x3dc06a88e90cbe 0x1a7c05487089a6b 0x1c2615c83051016) (w 0x1c2408c81cb02f1 0xae474e47098456 0x34d438482b71b47 0xa7406787df0c02)) (q (w 0x5040048961052a 0x380416a470982aa 0x1c26384885e85ab 0x26384828f0011) (w 0x1f02384c31b1489 0x29164b08b8f05a2 0x291269ac0a916f9 0x1fe2004c85f0012)))) (q (q (q (w 0xc240bc81ad0bb6 0x2a413789790d3e 0x121c3e345db8456 0x33642258a458f6e) (w 0x75c0e78d209c03 0x3a4655f8c149ca3 0x20e274fc17b03c9 0x1d92004c8530012)) (q (w 0x2a465a4ec983fa 0x7741f18e909de7 0x2afc50d4e91911a 0x3bd645887cf07c6) (w 0x22fc37a8bb30931 0x305401c87749dff 0x239463c4f019436 0x1eec3fa88110932))) (q (q (w 0xf8c5674f03933a 0x1f4a783c88d1e0b 0x3c1c77f8a1b1e0a 0x202c0ab89f913a6) (w 0x112c5974eff8536 0x1f0c43887830dea 0x2a460a8cb5117e 0x2142258b029e0f)) (q (w 0x3c1c3dd881d103e 0xf8c3c94f07995e 0x3c2e59784991e13 0x3c363e98d951849) (w 0x112c45c8d931849 0x23cc612cf0b1e1a 0x57c0ab8eff090a 0x52c3ef829b13a6)))))))) (q (q (q (q (q (q (q (w 0x205427788189dff 0x3c4601d89f49e1f 0x2ec41ce85891169 0x12641f188b90fa6) (w 0x194c45f89c50dea 0x27e47818e911e02 0x1fe44e986010776 0x10342428f069d23)) (q (w 0x3a464e987f91d22 0x335c3c183750f1d 0x13ce279817899af 0x27d44a783c506b1) (w 0x2cb2780c91d11ea 0x3745604b2d81aa 0x3c0e1438efe9583 0x3052004c8530012))) (q (q (w 0xdec3564f078212 0xf8c242888c9e27 0x117a597c499165e 0xada78ac141090e) (w 0x43e300810f021a 0x258440585db1071 0x117a2edc29d052a 0x176c08782ff083e)) (q (w 0x3c2217fc009052a 0x25243fc84990072 0x9bc016868b03da 0xc222edc0a9197a) (w 0x1fe43548d1718a2 0x267424c8bcd0dfe 0x5542ed88090ef6 0x3c544b0842f0776)))) (q (q (q (w 0x333c1158a130012 0x96c15081a90346 0x8f40b545db85fe 0xbfc0048f150bb6) (w 0x117c20f8620847b 0x1f7a17fc601021e 0x2478a82ff047a 0x243222fc28f047b)) (q (w 0xf8c019849919fe 0x8fc4b0842f10ba 0x914145800902aa 0x118c41c823d08be) (w 0x3c0c00482ff0012 0x182444a400990a6 0x8f61bb88628067 0xbfe24c849d086a))) (q (q (w 0x15aa22fc4351711 0x176e1c484f5043a 0x32f2310c19109b9 0x252c35a490d808e) (w 0x157404f87988d6b 0x1dc0784a138776 0x7940fb81869713 0x19ac0108e5d03c2)) (q (w 0xdc409386b701e2 0x253c33b8443088e 0x197c56788f51346 0x11c05380a3123a) (w 0xddc3c34447996a 0x2f3602381288cd7 0x6240f64c518136 0x68c0f64ccf8416))))) (q (q (q (q (w 0x7fc3b24d178312 0x3c263fc88891e07 0x1e4278aceaf0491 0x2c9401c8a2d1dfa) (w 0x24cc2c5859d13ea 0x8ac75887f90c02 0x3bf4054880a9dfb 0x11742fb4efd852a)) (q (w 0x3c660bc81cd1e2f 0x3c6e40881dd1979 0x3c763008ca10491 0x12140aa8efd1e35) (w 0x3bf611587f9091a 0x3aba78dc2951d61 0x11745f94f1f88ba 0x3c7e2428f1f0492))) (q (q (w 0x3c22790ce0d0d6d 0x22784c1790bb6 0x22ba78fc6031e3e 0xac478f4f2383fe) (w 0x3bf630180091dfa 0x1f7a78fc48d0fbd 0x3aba77ec48d1dfa 0x30a424c8847085e)) (q (w 0x195445f89870dea 0x5543bf8039182a 0x2afa792c0a905d2 0x1efc793ca1b086e) (w 0x1f74404883f1e4a 0xe4c02883609e4b 0x17dc0e681b90a3e 0x18041748155021e)))) (q (q (q (w 0xf0420c4051891a 0x18043af43938dda 0x3cae24684851e53 0x2af42f68a9f0371) (w 0x180c79582e702f2 0x3c22796c3db052a 0xc1a784c4850c06 0x261c34f8c291e46)) (q (w 0x2a434e8655117e 0x3c0e78187ce9e47 0x26dc79181ff1031 0x24f4781843701ba) (w 0x180c78481790bb6 0xb8c17382b90ff2 0x1fe42428f250fbe 0x3cb47958853091a))) (q (q (w 0x3bf4028848d02d6 0x2142028c6030012 0x33b456745db890a 0x6c40bc49b7890a) (w 0x14614780509dfb 0x214c781c6191071 0x1bca028c0511e13 0x6044ca4f238702)) (q (w 0x3c9607489ae932b 0x31e41d5833d007e 0xcb432d84190836 0x269c32f8acf138a) (w 0x37421b8b7d164a 0x3cb6244884e9e57 0x35c2797c2e702f1 0xe8c1d5833d0086)))))) (q (q (q (q (q (w 0x196c20c841b18f2 0x197c56789c5065a 0x37421b8b25134e 0x2b430f86429ae3) (w 0x1460288f2c9e63 0x77408281550f8d 0xf8c0548cbd04de 0x1f944468811107e)) (q (w 0x3cd60548b309e67 0x3cde11589d91016 0x25242d88a590931 0x27fc35186a711aa) (w 0x1f743f8877707c6 0x18040aa82e91e6e 0x1444ec86030012 0x3cd2351c48d0ff2))) (q (q (w 0x2c743dd4a598456 0x122452c899d1e6f 0xf8c7934a5993b2 0x3ce642487bf1012) (w 0x16d40f78ec10fd9 0x1aa446a83091232 0x10dc24c86ff0df2 0x1f743f887b707c6)) (q (w 0x3ccc351816b14b2 0x276424687f9090a 0x27fa351c22b00a2 0x3cce32f8a598d52) (w 0x147c3c64f3b8f26 0x2f842fa4f3d8f1e 0x18045678f3f885e 0x3cec7a1c3e31e83)))) (q (q (q (w 0x15ea79dc2e90ff2 0x2b3c501842f14ae 0x211c1f1839d0ed6 0x3cec300883f1092) (w 0x22d252bc15505d2 0x26da79dc7d31ae2 0x176c1228f3b07c6 0x1a8c1228a570ff2)) (q (w 0x276430180090456 0x2c724dbc48500a2 0x1fc43f287b707c6 0x1a8c1228a57136e) (w 0x276424684850456 0x1a8e301800900a2 0x1dfc42283e3181d 0x147c3bc8b6d1092))) (q (q (w 0x17dc28781cd0372 0x18040aa810f05d2 0x10dc77a410f8ff2 0x26de3f687cf1032) (w 0x180c5b6810913e9 0x196c78383088213 0x16d252bc6030d52 0x221452b8755182e)) (q (w 0x41472f817b0302 0x204441f87c707c6 0x1d5630187e5111a 0x7dc0f8825505a9) (w 0x2db44778e9d1e6a 0x3cdc1f18f270bae 0x3b044db4c0f87c6 0xc2448c85b503de))))) (q (q (q (q (w 0x1bfc37c86a911aa 0x303c3db84370932 0x1234153885d07c6 0x3ce43ee49b78ff2) (w 0x43c0b58755136e 0x276424687f9090a 0x1a8c301800900a2 0x1a8e1408178821f)) (q (w 0xf8c4774ec18516 0x24741c98b7c9deb 0x17b42c04393959e 0x2b0621b8ac09e0f) (w 0x2df436e84110791 0x3b02793c91d159e 0x10bc3a74f35839a 0x180470985f70b16))) (q (q (w 0x1f7c1f18da31e6f 0x368e246885d1e6a 0x3b0417381cd1e6d 0x43c6d1884907c6) (w 0x180c004805113b2 0xfcc789405190a6 0x126424d80eb07da 0x28445f8949024e)) (q (w 0x39b434f86a7014a 0x3cb2087c03913fe 0x3c5415b405180a2 0xba407b8bf31b47) (w 0x3c4e300816b08ae 0x23fa78ac1cd1e35 0x2154796c1810636 0x215c53d885b1016)))) (q (q (q (w 0x32863008ca09e73 0x2478a8d291e39 0xdd44264f158c06 0xc1c35287350aaa) (w 0x7340dc46a583fe 0x107c5f98eb09e3b 0xeec2478601056e 0x22fc50e4f3b839a)) (q (w 0x20640238c15143b 0x3cec15c86a510d6 0x1fe42878f1d0a3e 0x3c5402886030012) (w 0x17dc20f82b68d4b 0x8742b34f3b8c02 0x12727a2c60309ea 0xdd40948359078a))) (q (q (w 0x1b044a4884d008e 0xc1c34f86a7117e 0x3bcc40c4f4783fe 0x3d247a281789e93) (w 0xae41738f47109a 0x3c543528d291e76 0x1fe41dd848f1e26 0x20e402886030012)) (q (w 0x21aa352c7df10a6 0x2a523b8c7830ee2 0x2a563c38889007a 0x242c2aa8eb90f9d) (w 0x335c3bc8771152a 0x1fe42878f1d0a3e 0x1efc1bb8eb88ee3 0x242e41d883f0efe))))))) (q (q (q (q (q (q (w 0xac468047718ee2 0x3ae663f849a952b 0x1dc46948a950491 0x7f401e8a348ee3) (w 0x3c4e4318787152b 0x2b4a78acec90f05 0x1e3421b8f45873a 0x3b2676487750f22)) (q (w 0x7bc400836b05ad 0x1dd421b8765134e 0x3c4c78a8ec9152a 0xae449e890b0ff2) (w 0x1443008771056e 0x121c0a086030012 0x1dc635281490262 0x242e4208f330f11))) (q (q (w 0x1fe435281490ee2 0xb9c6f546a59e12 0x10dc78647718c02 0x3ccc3c14a959e16) (w 0xddc60189fe9bd7 0x300e446878707c6 0x300c54ac8f31529 0x300e4ec87f91bd6)) (q (w 0x27646018a95107d 0x7f401e8904952b 0x2104432878913fe 0x123c0a08149152a) (w 0x27643fc83bb00a2 0x380a54ac6a5120b 0x9c2601c60108ae 0x2a41f181050212)))) (q (q (q (w 0x1f84406886f0f86 0x1fc432487d2820b 0x196c77a8649903a 0x2da432b4e038cbe) (w 0x22c432481ff06ea 0x162c77885f496d3 0x121c300841f1c06 0xdd432789189c07)) (q (w 0x1fb2327c60103fe 0x2d92486c64f121a 0x206402381ff1226 0xadc115890d0fb2) (w 0x11c60a490d8c02 0x380c778890c9227 0x2436287848716d2 0x1f7a5b2c4df1705))) (q (q (w 0xc1434f88bf1226 0x2da6300857e9227 0x2e0e292851f0371 0x121c3fc8105121a) (w 0xae4489490d9806 0x217440583e31e6e 0x121c3fc890d020a 0x3bcc40441059806)) (q (w 0x1fe408287dd1076 0x2e0c79d4105890e 0x225434f83050572 0x305411581ff117e) (w 0x11c0548add13d2 0x1f9c42088651026 0x276454a8487020a 0x180c00480510d4a))))) (q (q (q (q (w 0x1a9614781058ff2 0x5e412281cd1c29 0xb9c486c601056e 0x244e145828102f2) (w 0x228a482c6a51209 0x3aa24f4c8b5185a 0x18044868179083e 0xa2c1408f2f152b)) (q (w 0x2408286a5120a 0x3cac3e140098c06 0x41671b87e1101a 0x1a9645984351111) (w 0x24163ca84350f0d 0x259a5c1c483109d 0x27e4168837703fa 0x218444087850f8a))) (q (q (w 0x122c2438875107a 0x3b4c2b4496782d6 0x177475f849a985b 0x2d1c4d089490b16) (w 0x21ac35086a710ce 0x7f479189ff132a 0x203441d8783086a 0x32bc71b88710fc2)) (q (w 0xddc4a689fe968f 0x335c3bc8eb8929b 0x71c5258e038ff2 0x32bc4b08603039a) (w 0x34cc3f94ebf8ff2 0x1b8c19f83149a67 0xecc36383fb06ae 0x273c57786570652)))) (q (q (q (w 0x8821fdc377024e 0x241469983fb01aa 0x123c5a38ebf085e 0x32bc17285ab12c2) (w 0x10bc08c42218ff2 0x88407b8ebf0396 0x2fc0a0890b05ca 0x25843fc800900a2)) (q (w 0x1444b380cf01a2 0x33e4b087f90012 0xdac43d81cd1859 0x1a9c4a4849b1a36) (w 0x22043e2844b15be 0x5dc301883d10c2 0x1f3c16888b28443 0xb940f78c0085cb))) (q (q (w 0xc1448c83090936 0xfee301869f0dea 0x1b8e3e780dd1111 0x8864b083d50441) (w 0x27b4023854f15bd 0x210443287c90906 0x88443a889b0fce 0x32c06781550292)) (q (w 0x1fe4004805101a2 0x15a428785dc8197 0x1bd43ad849b06d6 0x32c78d40cf8c06) (w 0x346194865c8197 0x5041bb8cd9134d 0x2184247878510e6 0x10d4087422190ea)))))) (q (q (q (q (q (w 0x203441d886f0f06 0x122c71b88710fc2 0x259e3588c628a9f 0x3a745b683ed059a) (w 0xdb43c987870d7a 0x1e1a577c37706e2 0x126c37f8a590de6 0x7f475c4aef95de)) (q (w 0x1e525a3c77b06ee 0x22e4447881f021e 0x3ccc3bb410f95de 0x1bca087c10f15df) (w 0x20fc3bf8c2d86ee 0x241275cc84b0fba 0x3ae40878ebf9e66 0x884485848b0a9e))) (q (q (w 0x3ccc3c2410f92c2 0x25840878483107a 0x8861b686ac821f 0x126c06b80d9014a) (w 0x22fc4a481270252 0x1a7c35383ed07e6 0x2b7c2258c4d01af 0x1f8c43f87c5008e)) (q (w 0x20f4430880f1102 0x10c050801a8a9f 0x1a7c45f8127024a 0x21bc3e180dd15be) (w 0x21c43f0880d1076 0x35c56f401b9c6e 0x35e44687c7189a 0x259a485cf2b0fa5)))) (q (q (q (w 0xfb41f98c4d86da 0x2e3c35e86f3059a 0x11c06b890b16da 0x35c3b687ba81af) (w 0xb2c1b68c5681af 0x12640f881f718af 0xc247778b210936 0x31e445f869f0dea)) (q (w 0x35c45c888f0faa 0x1db43db40d7808e 0x35e06b8eb98fe6 0x20fc3df8f2b1011) (w 0x6c06b8ec98fba 0x25842a7848313f2 0x226c3dc87c88037 0x43c0aa81490036))) (q (q (w 0x14405f89610196 0x213a00dc7f90012 0x37ac41d40cb8012 0x1e2a087c7f901af) (w 0x7940f7818115da 0x197c1b5867703c2 0x1fe4701894d134e 0x20e43fc8caf168e)) (q (w 0xcfc1d980d08a9f 0x1bfc1ab8359093a 0x3461bb8a590d96 0xece17486011b45) (w 0x19d44d181270fbd 0x6e428f877903c2 0x17dc1d980d5039a 0xba4087854f085e))))) (q (q (q (q (w 0x122c14a816b195e 0x1fe402886010196 0x13743c5410f8036 0x944136817b0302) (w 0xc140f881f705aa 0x197c354868d0612 0xa9c3018b47129a 0x2c0a1d9c1030bae)) (q (w 0xecc424877f06ee 0x1fe406b8caf0ff2 0x253c24983568767 0x3cf419a891d1e82) (w 0x3ccc3c987870c9e 0x153e300842f0bee 0x196c09384131a45 0x20fc3bf83770cbe))) (q (q (w 0x2bbc3ee454f8a9e 0x300c06b83b30a9e 0x1fe40b58caf05d2 0xddc35a89fe81af) (w 0x20f4430878510fe 0x43c06b848b090e 0x6c3fc800900a2 0x23da06bc8531e06)) (q (w 0x229c0238127086e 0x1f3c3f686e31112 0xece22e8770821f 0x10dc2a7c8f718f1) (w 0x1f74661883f1086 0xecc087864f0f7e 0x1ad62418f1b0362 0x20643f68f2b1111)))) (q (q (q (w 0xb9c75847798f9e 0x213c14a884d0d6a 0x214c781814902aa 0x112422286b68f73) (w 0x212628f8f168893 0x2c8424d8c570931 0x1bd40f881f7060a 0x10dc45f8c910d3e)) (q (w 0x1b8c44488b1024e 0xf524b0c0470f9e 0x2bbe0478aed87b6 0xecc0dc86011091) (w 0x120c32789610906 0xb2c31448498ff2 0xfcc1b683050d6e 0x7c40fb86a907da))) (q (q (w 0x2db432f8f411606 0x1fc43f287b7086e 0x3b243fc84831092 0xb2e3fc848313b2) (w 0xae441c8e9d0fbd 0x2c32165c9d90596 0x1f243f3888301ba 0x213c241884d0596)) (q (w 0x5540a487b913b2 0x1443fc801b01ae 0x10bc24d401b8012 0x1ee605983d481af) (w 0x6c06588498802 0x2c360238c9092c3 0x313a5a3c6011bd1 0x22341bb8a59086a)))))))))) (q (q (q (q (q (w 0x3242627c8b90f26 0x3a7a62bc48b195e 0x18041228aa30cda 0x33fc47480ce8cdb) (w 0x20040fe87950cda 0x32bc0598c5703de 0x120c75f87f90916 0x37ac62787df0ff2)) (q (w 0x214c3fc848b0906 0xcfc218865c819f 0xd5c24d849d0652 0x296436586ff06b2) (w 0x22643c9888d06ee 0x1976059866c867f 0x18a426f85910b5d 0xdac1b686b70ad6))) (q (q (w 0x2c0c3a583ed07e6 0x7dc3c888e9159e 0x32440f781f103fa 0x213432e86031c06) (w 0x19b63fc848b195e 0x32440bc85251001 0x10bc2fb828b0502 0x122c65786010cda)) (q (w 0x122c3ef87f905d2 0x33c426833f10a6 0x25844ec801b017e 0x122c657816b0906) (w 0x243fc80510196 0x23cc576849c8013 0x210441d877f06ee 0x25844ec80510012)))) (q (q (q (w 0x2600d80cb0166 0x33e3e1876d10e1 0x5ae4468d6f0fa5 0xcfe3e3876d111d) (w 0x23a43b4850f07f5 0xfee5c782d11dd6 0xfec3ea8d71116d 0xb443ae433f867e)) (q (w 0x225c44d87c907f7 0x11c0b5865d067e 0x3ae424189f913b2 0x33e24589d9019e) (w 0x7fc44483b31d81 0x340f2416b961a 0x1adc03780eb0c4e 0xfb41f9836d024e))) (q (q (w 0x2c0c4fa86770cb6 0x5ac023865f159e 0x220a0b5c48319da 0x21740b587c91ade) (w 0x5ae3fc8483008e 0x6c432783b3021d 0x120c2458ec105ce 0x33c426816b0fce)) (q (w 0x25844ec87f900a2 0x55400d80cb0916 0x7bc5ca40cf8012 0x78c421836b108a) (w 0x5ec57b849b1a36 0x27144b986f51d82 0x194c32b88bf1546 0x35c463c8437108e))))) (q (q (q (q (w 0x1efc3ee8cc3107e 0x55406788411076 0x122c24180b30012 0x1fe44b089d90196) (w 0x2630180510036 0x290200dc0ed0725 0x3b45be405192ba 0x1ef406e83928197)) (q (w 0x5ae28f8856819f 0x7740f1c9050035 0x1e1a19fc11d0072 0x5ec48441e383c6) (w 0x180c3008e3c8c9f 0x8ac47640098012 0x19b61608b8e8cbb 0x1db643180e30f85))) (q (q (w 0xb0444788d1124d 0x31641f18b18908b 0x49c4468787111e 0x1a9c45f894916c6) (w 0x250418380a70d3e 0x78c19f81fd108a 0x180c300850c83c7 0x3cfc63f8b2e867f)) (q (w 0x22341f186010572 0x4740ee8787146a 0x3bd43ff879283bb 0x1d9415c85f50b16) (w 0x18040ee801b085e 0x30e415d8c6283bb 0x28c4d18b630c6e 0x1e1c0768b7d123a)))) (q (q (q (w 0x2f220eec1dd03fa 0x36c61c4637864e 0x23a426f8a0e8d4f 0x30e2468ce55108b) (w 0x31724a0c0ed0582 0x2532072c12701ca 0x16ac30c80bf01a2 0x34624488250776)) (q (w 0x253624c83311d19 0x1ac24b0cb211696 0x2c844b084330862 0x276624587de92c3) (w 0x2b1251ac0390f01 0x2a44084a418c02 0x18646484a5990e6 0x2c0e0fe8a8c95db))) (q (w 0x1ab2586c6191de1 0x2c0c3c04b1981ce 0x268c63c4b038ff2 0x1dec7958774965f) (w 0x6c47604b958f0e 0x17841a28728989f 0x7340bc47298bba 0x18af))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(4,67708074011062905016098910),(8,693273021171880193123770572810),(13,316941969976585272188394233887),(17,15384917838140782247947),(25,1080987064529297504),(27,100949106390483070995275783),(38,62871780364736984255660168),(39,1080978821279375503),(40,1878064270491967514),(47,47525417897482564647499574857294815246),(54,4612122900030191558685),(61,126033542186047456325828627),(66,67404329706930085462417462),(96,1441222257891876923),(101,4722789871266356781078),(103,30907715274839433682184922111112855583),(104,2776746344815131351975471490815889677297524750),(107,12987503193784427724880),(111,2515177265616131360379811452379142),(112,1085497268340654256),(114,47521807556763524394951790851994533894),(116,1751930493697449994),(120,27202970889757340920266758),(130,303567598474490865308284260840014032257071),(132,67402337233372547853312022),(133,34456525915544701768908806),(135,39881586497184346132182600661898747951),(137,8117288054694580748432),(141,66497856869822420693000336),(149,28411970635962052941889550),(154,113810125021279),(181,139104396091498),(184,222104838832168),(191,1544933618308154760131186392645002783433211291472434307119),(201,15436464295),(208,128108541165735),(238,23112760236267615868711490109075916004964971175967),(241,23021416383934434436323759807031148316236475392031),(259,9150670557827942441133),(268,1544941102567052540277348531102274006250351789876269793367),(272,240185758052304044438235201542),(274,1080969475564880016),(275,2029367054480852697110),(286,8043708210992957235217),(288,139104529866933),(293,1089973376687325334),(300,15385107008019447037972),(302,9335178535359059763379),(354,14020088512500382261301),(357,189339731866661499241285016975155759021894388224344143),(362,37478951172067865624117276),(363,1139543212648169648),(370,9298239962829606625341),(373,106115557032093),(380,864795044787683484),(382,1135011022429847708),(383,7139947984606919054668846657634321),(394,220457719136328),(415,15839617247),(419,12013895848),(430,71939314456293443741540518),(432,13960339598),(433,1085495067505451184),(434,596759038323855082094930026511),(455,139104932995265),(456,5030631860934739919246068710310032),(457,316941969976585272188394004506),(460,34759974995184208725999622),(464,12618090908207934595091),(467,7018550608113173041256745646325834),(471,61479310120983581885907971940762877992),(473,626470505924179968104833851548),(476,130857387286697),(509,37783396492988639789719581),(519,479174399717889779758147727784137298894918),(531,1126021967399051291),(532,999920078253678749),(547,95792390367373804580742670762264921109763730509651996),(548,1837521980522823709),(551,37480131907821365445066780),(559,38690238436157450376405052),(566,1139548157295566941),(587,2332717293200714834256012706766873),(591,1835103),(608,122114716163302961300955206),(611,911162558709718156508953706535),(621,129208187412646),(630,297140370178357800864439525423),(633,1121524415823511724),(635,9298280542513844240600),(639,4650209049288385189583074884517069763633700946),(651,37783396483989687744757812),(652,1085473625619144864),(679,32342160285471891861512206),(686,963870386016215063),(688,130307833077937),(699,35063091988392191936053318),(711,13872528070710057959509),(716,36272091640008665385730100),(723,130857656107195),(749,14966972506),(756,1139548710609158337),(766,28455207006),(781,213856219643910),(782,2941243),(783,216055242899462),(784,1071983717122425000),(785,15680065743320135073803),(786,222652312666118),(787,224851335921670),(788,224853617901608),(789,131404592832607),(790,3449143),(791,14631485535),(792,750253929316245109633720696846),(793,3547451),(794,13872528070710125060121),(795,56831352556529929865878990329846833225),(796,216057524879400),(797,3547409),(798,8892344075504718176401),(800,3186967),(802,3449113),(803,3514649),(804,5801383232308193059878181685354543),(805,119855156830301),(806,3416349),(807,752171512823676975),(808,3023135),(812,576512431430516750),(813,3547423),(814,6604510890821396422682),(815,28992077918),(816,3187043),(817,3187015),(818,106114953126063),(821,8043428987816060264527),(822,576529478088925243),(825,3247018808625449869326),(827,3547439),(828,34456378341592113233592338),(831,207996898847108949220239237138),(832,218258695880776),(833,119855156830296),(835,2698703255055190012539763106725090263109599279),(838,3547447),(839,864791196027125912),(840,134706416238771),(844,1126030764498436270),(845,7896026205551489368087),(846,1288077325875011610),(849,100616858042521),(850,9298239996914467348573),(851,4722789854223926550557),(852,3547457),(853,3318087),(854,3099395317538511470598),(855,3318099),(856,222656742391880),(857,32342160285471893740576790),(858,104090668610506065102389161707506273286906832766680235502343938095),(859,224306009833544),(860,15101255830),(861,179775788908616),(862,68725987041368),(864,3383631),(867,3481935),(868,14362591327),(871,56826809247259901320677718976149127238),(873,38219077798237607465094493431413473327),(875,2810177),(876,2596433184796368979650289248952342),(878,3514711),(880,1085466478122434705),(881,8855419025868774957083),(882,3383643),(883,2842911),(884,3039579),(886,3514715),(889,563003285842821151),(891,14056995498251604688984),(893,4169450606599229603919),(894,316940156329556390618482655263),(896,100949254004974105169363023),(899,36574286196931022469922886),(900,108202661326189092844003375),(901,3449191),(902,3481959),(906,33853797224871843798024232),(907,136902151143596),(908,1860055373164929122),(909,3416427),(911,233653469536330),(916,63140926257732844179407098236942032968),(917,37480832969660159670714408),(918,74962293218733705947119784),(920,37783212016548400826384464),(921,37783396483988588098945072),(922,3481969),(923,76171477306280565729444048),(924,1126034063570198711),(925,13688047119174080364604),(926,71939609239359768370798614),(927,35063092006408789468790858),(928,28412708595820634847961102),(931,8892402627797768069296),(932,63145348290971402350547985950191345693),(935,38690090862204860700000344),(936,1441222253865295901),(938,22655762208476760515384358330550101826445737910319),(939,14056963983500848717912),(940,36573880323514957748928556),(942,4612231017210527318076),(943,75565907353110007013163164),(946,576512433712496688),(947,309521584070648513799190675530),(948,4722929496601989464156),(949,28186771550),(950,8043708243427744768027),(951,38689869442725882091987023),(952,9335137991417541386413),(956,39881261889499004876980503553717813295),(988,118761685704857),(1003,11142617133720371707918),(1018,6715398548333900587023),(1019,100949475365906288218857546),(1021,8818327372738400362545),(1023,3357573160184586690577),(1024,1080959577744744497),(1040,851266649557827642),(1058,1049409090042445912),(1060,136903627563161),(1117,8264925050529462878257),(1118,1360113478899326993),(1119,3383583),(1120,2629919),(1121,1085473625686253728),(1122,2941231),(1123,9150621011627119288416),(1124,9150621011629736509529),(1125,4722929484504475500573),(1126,9150666047626010296409),(1127,2941215),(1128,596749667340625355829764931672),(1129,10551974489564368805902),(1130,3449209),(1131,4464621029226359300143),(1132,1441214009541402641),(1133,157783140196366),(1134,3088671),(1135,34759975017706601956188174),(1136,36574175471427285135523865),(1137,13872496542763753201752),(1138,2892063),(1139,1589822347588845582),(1140,27717009502),(1141,38690090808156164995727385),(1142,4722789854223926706202),(1143,576527280542302296),(1144,15201094468231064436828),(1145,23690477662),(1146,576514084926324816),(1147,86744375574962615928217629),(1148,137451504312474),(1149,1589839391898198045),(1150,8855473062466563088465),(1151,38689869460746878073749542),(1152,100617260703894),(1153,4464634545523806421080),(1154,9298140877039728304144),(1155,136355549921511),(1156,576512432571539494),(1157,41209232242179483131341682585404563487),(1158,5132063715387909427436043535450266),(1159,124524082223690521447620625),(1160,1360143716006101039),(1161,76473708680091388760768665),(1162,37783101309046963883597838),(1163,202863116935206),(1164,1441222257086570543),(1165,8855419025868775497821),(1166,28723642462),(1167,19261292638),(1168,4722830405312002261039),(1169,12987016787982040104977),(1170,316949224343168704206558650393),(1171,1288079525166702606),(1172,38689205292383034577305622),(1173,226507985788976),(1174,16913465589),(1175,13577348635934796931113),(1176,12483739827),(1177,139105000128685),(1178,38688024574646132423393306),(1179,1013416029701980302),(1180,725165861937872960),(1181,1139543212648366288),(1182,139104933011634),(1183,1139548160853393643),(1184,38690238337074958092951583),(1185,529886397260739129007619620918),(1186,106114416181401),(1187,133605361139894),(1188,3514721),(1189,2892097),(1190,551315923040182887185915035763704272085064),(1191,3514703),(1192,9150620988537844391975),(1193,10589007612394208985168),(1194,563013731270271036),(1195,38689205310399632647012378),(1196,86322065391674),(1197,2842939),(1198,3416379),(1199,2580767),(1200,551315927461765519196194790667470200332319),(1201,1008926176184377434),(1202,37783211917454912755327005),(1203,25390246441301327309316143),(1204,162183602864200),(1205,3099395317540793450536),(1206,9335178522163108225184),(1207,12953419929),(1208,131406539489499),(1209,3481903),(1210,8929260061856581927062),(1211,14362984543),(1212,3383607),(1213,38690090862208706373009430),(1214,544999332492353596),(1215,28715198242080483931635737),(1216,567643165294163993467168971009475815628831),(1217,2810167),(1218,157783609884694),(1219,3449175),(1220,2810143),(1221,28413003779752411055472662),(1222,3383639),(1223,1896085819988181080),(1224,10588949044705714552854),(1225,20335034462),(1226,38689426680315922522431502),(1227,139104530317534),(1228,869298093920985248),(1229,1139516820342284448),(1230,9150593984536427307062),(1231,2892119),(1232,3416445),(1233,3514655),(1234,128105185640615),(1235,576514084926357584),(1236,106115557187737),(1237,9335178507319298637978),(1238,9298028306845622304814),(1239,213310893555784),(1240,106114953085081),(1241,9334921794992907550880),(1242,139104194748638),(1243,1551071083360168705376550287812067842043506311409299021889),(1244,102815008776282),(1245,18136064257745605194104854),(1246,139104194642139),(1247,137454457462991),(1248,2892111),(1249,316949223642192429405394509838),(1250,3416411),(1251,1134993976173994014),(1252,104576326571191325424279578),(1253,8929260079443331440723),(1254,2744607),(1255,2951834874649078087697),(1256,9187528005075795230806),(1257,138555109933185),(1258,1117015863494451230),(1259,136354475286641),(1260,14967037982),(1261,1085498367583641769),(1262,1117015865105063990),(1263,1139543209829310624),(1264,1134992872366907451),(1265,8929206021953145167936),(1266,1085498366040080557),(1267,1117005967889727583),(1268,41210976791881932107353390441652936742),(1269,8929278060856559296542),(1270,8265123215508995563547),(1271,1117019166458519654),(1272,28411527860064937010446350),(1273,74962293218737005958398120),(1274,576512431430483982),(1275,136355549806721),(1276,1135030266030686301),(1277,1414199006430732314),(1278,136351657074840),(1279,1441222253865197585),(1280,16309280946),(1281,3449203),(1282,3039547),(1283,9298244511517399384240),(1284,76171219038350535755694252),(1285,106115489964192),(1286,1085498367650144305),(1287,1855553423341846616),(1288,8191322730068637335705),(1289,6715326495140123959319),(1290,3468199575932683599886),(1291,8043744272225300602907),(1292,6862837375892594237487),(1293,10551947485560401289245),(1294,157788509052988),(1295,247725470450499598),(1296,170977212547086),(1297,9224425981983864504474),(1298,136355885326525),(1299,1918659564040838266886),(1300,1693481561586868340),(1301,9298275992726473170974),(1302,3416435),(1303,38690090862199910280085526),(1304,113811198697502),(1305,138555110080629),(1306,79167991570447),(1307,13651153631026661179442),(1308,15704998065),(1309,2213875028714106175502),(1310,8781704123664878059662),(1311,41542168060198725085117776335068192782),(1312,133605629583543),(1313,1360143716006092814),(1314,1004388484850630684),(1315,37783101309053561691414554),(1316,114852675792886373586575389),(1317,72846562344933164710232208),(1318,1589841045326987352),(1319,13872528070709923864664),(1320,1139548159443116093),(1321,166035852754991),(1322,111829918476942290041921591),(1323,1072123476358341165414177103903),(1324,8043744286519219970071),(1325,3481963),(1326,1139548160517701813),(1327,9335178537559559864540),(1328,11585073225236054728730),(1329,16711688364),(1330,62481180355098414519875576839157907504),(1331,1139548159443697773),(1332,576512433376944178),(1333,1085498367650955373),(1334,129207516127419),(1335,1693488158656634968),(1336,8264825944947636494359),(1337,1085491220020134095),(1338,1693481561586868312),(1339,9335178535359059861691),(1340,1080943079768596527),(1341,130857387344046),(1342,170435509936150),(1343,14020088508102268911676),(1344,133605361377434),(1345,13577366650333239574576),(1346,127008023109774),(1347,127008023118031),(1348,9150670558927857172688),(1349,8302034753246813479069),(1350,53332622712880),(1351,1135044561158914283),(1352,1072111388281060945742524710959),(1353,1135044011537268952),(1354,5132063715389053130074412379701416),(1355,1035928531555958934),(1356,13892968607),(1357,1085498367181308111),(1358,132506252460239),(1359,130857723322555),(1360,25995004526041467670028294),(1361,1094477526070509718),(1362,106115020226720),(1363,12081045676),(1364,16443121836),(1365,74962440590001220902715544),(1366,1139548159779520731),(1367,995415377369866427),(1368,14631419999),(1369,74960522106096258303393944),(1370,136904298971351),(1371,1139548159779496031),(1372,137453719216223),(1373,1139544861244612796),(1374,136905573990569),(1375,10589007612394208985176),(1376,316941969976580766935741079574),(1377,1288077324264357913),(1378,137455262458039),(1379,16308986039),(1380,2914918868503522131982),(1381,130857387352239),(1382,563016481593081944),(1383,576514084926357592),(1384,4722789871818260496410),(1385,4722848418613416312911),(1386,563003285842837578),(1387,27506161805062804009533446),(1388,157783945601050),(1389,3210003717240777842713),(1390,3468235611326772330510),(1391,175930249584669),(1392,9224358428539813773471),(1393,8228067599425534058550),(1394,73148498557335158211854495),(1395,1071978771065200655),(1396,16175079631),(1397,9187564047074940551344),(1398,436884901204451342),(1399,14429134871),(1400,1288079525166702614),(1401,27506272503542194532073478),(1402,931027632500577751654766149697),(1403,104576031414278396255133725),(1404,9298244511517399384272),(1405,10589007612394208952400),(1406,2596428233036211820108190247501838),(1407,137455128600798),(1408,10551960980964509982742),(1409,783705506509996097),(1410,133606636503227),(1411,62870636630567371377090700),(1412,14430101654),(1413,12765709902292852490266),(1414,103910359154753),(1415,287236849347507371761057022026),(1416,8191070525190499868814),(1417,986376289995956366),(1418,137455261884467),(1419,391843407506694170),(1420,225330477396380492665574211590),(1421,13577312604388730871887),(1422,4722803383716654284829),(1423,28413003779752412666126362),(1424,106390195037559124554014793),(1425,106390195037559124554121241),(1426,27918336094),(1427,4722929486155689426973),(1428,4722929486155689451608),(1429,576512433309761562),(1430,1589855886921424918),(1431,1932094270001618958),(1432,576512433041326102),(1433,4722789869067065245721),(1434,130856783568977),(1435,123623217016592190786478094),(1436,1950088878576943126),(1437,14899929177),(1438,1121520017039089872),(1439,1842040971433844776),(1440,13208413754460270772294),(1441,130857454854313),(1442,136905171460265),(1443,9298276039462831481015),(1444,1414180314733232159),(1445,12765561280205473407007),(1446,316941969902780279295553617942),(1447,1117015867790123191),(1448,1085498367919128681),(1449,138555244347635),(1450,1396163716932059167),(1451,14497275927),(1452,869289846577012881),(1453,1121528814205984976),(1454,133606502392039),(1455,1288072926217846801),(1456,11208425609),(1457,10551974509357457203214),(1458,1085498363892015185),(1459,104576695564619044209549341),(1460,16376553695),(1461,9298285049412207411378),(1462,70375052943408),(1463,186368428949510),(1464,10551947485558790660121),(1465,1139540462862344379),(1466,16778674290),(1467,38690238422652149052342320),(1468,999917878961954969),(1469,16779206773),(1470,576512431430516758),(1471,106114684551229),(1472,1508769654561849426),(1473,14967070806),(1474,238052857880636),(1475,316950433268988321034756644893),(1476,27203893362069565578756102),(1477,2941275),(1478,2170475350252355925755882562535503),(1479,70375052943420),(1480,67798335972228575048199131009146101847),(1481,1085498366040080493),(1482,36225154669967640449994056924890652688),(1483,4722789869065454436377),(1484,12654889789973900476430),(1485,137454927306861),(1486,122060287959063),(1487,12618009843415447429145),(1488,225331384385924658206408327174),(1489,4464503924087350042638),(1490,103674724210476610006745153),(1491,1013431972687224913),(1492,999887088877944855),(1493,4612194984016132948048),(1494,137454725898447),(1495,138555110088927),(1496,12765709898993713274909),(1497,136345952133207),(1498,1126003273485410331),(1499,66497856865312223794495628),(1500,34457559077345613054541842),(1501,179771359182854),(1502,316941969976567251738812399630),(1503,114852675792886373922201692),(1504,1085473625686147217),(1505,15772483815),(1506,103375480398456633684475911),(1507,1139548160987144370),(1508,6937420966373282454330931436748870),(1509,316950433269001833483577524284),(1510,10551960991960700018710),(1511,114852565094406983399596124),(1512,16711606444),(1513,76473782516607279164670106),(1514,136905506644149),(1515,563001634830377008),(1516,103367400792108542938767439),(1517,4722789869065454428174),(1518,15704924334),(1519,1135039063466533051),(1520,1103452285570891864),(1521,6490997546394393807916254056087617),(1522,2170450587824128617940058913292302),(1523,8892402629995650359441),(1524,999887088878043151),(1525,137454725947614),(1526,137455128633566),(1527,1139548160517701805),(1528,139103993299117),(1529,1139547609687875765),(1530,9187564043226112720977),(1531,9224214310602556022938),(1532,9335178530961013186717),(1533,1139539913106366621),(1534,1121528814340243625),(1535,1139547611097555113),(1536,1085498367919128657),(1537,1139533315969605789),(1538,10551960978765486702617),(1539,9224466514930870706330),(1540,9335178535360469106861),(1541,921139219441970303187357958226),(1542,9335178535360066453677),(1543,23112024220465435741811556845389197484648508547103),(1544,6937391252185562137352696987500616),(1545,619043468453849145890615033916),(1546,1288077325875011598),(1547,130857387212905),(1548,1085498367650955433),(1549,10551947485560669921311),(1550,103916332564659),(1551,869298093987979421),(1552,136905372844263),(1553,1666430276136091730),(1554,58491143595836943550005854831098183767),(1555,13357037046313148792906),(1556,12618090910408166268950),(1557,12618090910408166268998),(1558,4612122917624323760145),(1559,28413151371721600211050522),(1560,1135039063265075407),(1561,27808651491856697866313753),(1562,3468235611326772355086),(1563,9335178534810377748661),(1564,576512433376944154),(1565,238047958712342),(1566,1139548160517439669),(1567,133606636609758),(1568,133606435176655),(1569,8191178615430451503246),(1570,137455262474421),(1571,133606435250398),(1572,104575551798932480008347677),(1573,14497276111),(1574,1967601729964474732063864113209391),(1575,129205167120537),(1576,86441664482188444832096281),(1577,114852675792881974466011165),(1578,34456378341592113233592347),(1579,15906275496),(1580,1842004685268148230),(1581,1441220608355999797),(1582,1747432393037717551),(1583,1824007878944710662),(1584,1441222253865295925),(1585,1819489987075645487),(1586,1126021967331680415),(1587,38689205305894383349112858),(1588,113643749973274493660758104),(1589,1013412731167154318),(1590,4169401058206027431950),(1591,235301998436383),(1592,596758433233548811791408177292),(1593,8892402629995650326701),(1594,133605629583541),(1595,1414199008578461725),(1596,1288079523287638030),(1597,15973802023),(1598,233653469536354),(1600,15704998057),(1601,71939720379227113057017998),(1602,15772377295),(1603,137455262449846),(1604,137455397134517),(1605,1744495223417501312228328409800719),(1606,1121518367435595926),(1607,11806492703664504176669),(1609,86864572850191),(1610,137451437211762),(1611,122060488786013),(1612,1878064824006098994),(1613,139103993315535),(1614,1396179110363324454),(1615,1126032413765877934),(1616,139104933011679),(1617,113643491678320666228744217),(1618,76473782561672416254722225),(1619,137455128527055),(1620,8486511180284925698087),(1621,14630510679),(1622,139103993340111),(1623,927828394320977935),(1624,4722789851473268383758),(1625,111225898279992691517685777),(1626,4722789864668481708054),(1627,12617969311018801094687),(1628,7600896314770914394139),(1629,8855274911783164182555),(1630,3468379729264902397966),(1631,12322934001327489499150),(1632,563001634830377010),(1633,7600923336362504347663),(1634,15705022650),(1635,106114684657824),(1636,102816418226344),(1637,12953264182),(1638,1135044561695826098),(1639,8781474434036165386382),(1640,1076490618774347948),(1641,1139544862184259772),(1642,9335169526511208620205),(1643,1080977169931051089),(1644,1134992874514653275),(1645,9150670557278186635437),(1646,14429708438),(1647,9150287705671201398812),(1648,9150566928848098377817),(1649,122060220588191),(1650,14429905055),(1651,8264979100320718872634),(1652,6715317457704702402614),(1653,14429708342),(1654,123159933321309),(1655,15436529831),(1656,4206317070397085155368),(1657,100949253964441708053258310),(1658,96217938911248),(1659,118210050646106),(1660,38690238350585758518755354),(1661,9224462011331243327642),(1662,1135026963334570077),(1663,9298248963432396005392),(1664,1139547611231781052),(1665,12081045672),(1666,1474737),(1667,9224241334949501993114),(1668,27506272503543844001349638),(1669,626473226745220408669849903276),(1670,9335133471323024957615),(1671,869298644482097320),(1672,869298093920878735),(1673,12550791274),(1674,76473782561672416254722220),(1675,1071957328373555342),(1676,8191327264456268038296),(1677,1585329197751697487),(1678,111225898316026438285582384),(1679,111225640025577860217970735),(1680,1121528814205984944),(1682,4722848418062922276878),(1683,9150670557826466054312),(1684,1139547610761617589),(1685,941322697374941276),(1686,104576031423286146071388186),(1687,9335178535359059763357),(1688,16108036313),(1689,9298140884736309698590),(1690,4722789869067065090074),(1691,264946977058585738129508089873),(1692,137454457438415),(1693,8302034751047790502047),(1694,9150422813659485626426),(1695,136349643120727),(1696,9150404799260976144438),(1697,15101321246),(1698,1008923974476701785),(1699,1117015863091470423),(1700,16309248178),(1701,128453091209501157257248785),(1702,1117015867252736089),(1703,9298212923638247186507),(1704,7896134288640320413774),(1705,14899396694),(1706,123708011454494),(1707,12685050024),(1708,72846562218813131945541800),(1709,1013431976714764369),(1710,139103993315503),(1711,7895918098815776399390),(1712,8892344068353730928655),(1713,118209782210646),(1714,76171514199768713148104873),(1715,842273747646120104),(1716,11745353806),(1717,576512432571539470),(1718,104575662488404120983281690),(1720,316947410253463009658507878429),(1721,14698610903),(1722,139104194642107),(1723,139104396075230),(1724,16980582643),(1725,15503843494),(1726,175928370536508),(1727,544988887534731344),(1728,16712081639),(1729,127007486034094),(1730,436900847076180033),(1731,175929444278319),(1732,16108069098),(1733,100949106403997718168330257),(1734,563013731270271005),(1735,13208386729564038815782),(1736,139104396091578),(1737,9298086833846011830353),(1738,7600761199081552486428),(1739,15906717882),(1740,106115154411688),(1741,12953510060),(1742,1139543212782600378),(1743,8892402628896138674352),(1744,13208337187767973437478),(1746,9298194954321929101383),(1747,74962293209700666021634215),(1748,1139516821281865896),(1749,9298285036216658911388),(1750,9150666055327893749926),(1751,15503581350),(1752,106115154444448),(1753,515040184581728114637553205393),(1754,9298276032309361516649),(1755,869298644012302493),(1756,869293695941542048),(1757,74961702850856957110386840),(1758,8043428987816261165072),(1759,133606636503259),(1760,8191178615430451511449),(1761,8265069165717538734161),(1762,15503646895),(1763,9150675058121249792105),(1764,12953510008),(1765,12282224726),(1766,846824135148410040490903928854),(1767,104576031423285595711594522),(1768,9298249001915302977622),(1769,126451958292585),(1770,1630361895557619791),(1771,139104529850546),(1772,106115422937263),(1773,71938687118358557056286864),(1774,1013431976379162785),(1775,72845492303137862524829848),(1776,106115557187752),(1777,15704957102),(1778,9335115474518849102011),(1779,137455128641771),(1782,137454054768859),(1783,137453853433949),(1784,1071985918629044411),(1785,626473226892803397595906343085),(1786,911162559004888579685101207569),(1787,76171551124784806737887406),(1788,1135043461848195255),(1789,1135040709713682615),(1790,9298249016208954138736),(1791,9150566931049000927325),(1792,76170554586208780323364894),(1794,13872528070710125273191),(1795,137454054662319),(1796,137453652009114),(1797,137454457438383),(1798,1841989291971141638),(1799,15089576277628300705802),(1800,11843372707404541722672),(1801,1139544861982556347),(1802,76473708765686720051503284),(1803,9335065932719830827163),(1804,1139516821147590749),(1805,103367622207080622914215958),(1806,76473561182725831608721580),(1807,5132063722038993922395282962079916),(1808,76473413581743947922235564),(1809,5829819707764255350814),(1810,16175136999),(1811,130857387352233),(1812,7600770183740147687454),(1813,137454927175895),(1814,137454927143119),(1815,138005421367527),(1816,1396179110363324438),(1817,1139513522210095258),(1818,9298285046660072923314),(1819,122609975640142),(1820,8486430115490425069607),(1821,1139543212782157992),(1822,137454926905518),(1823,981870484633411611),(1824,86446239585475346231975950),(1825,284758551638698843234070356047),(1826,139101174472872),(1827,8265123242997524987979),(1828,711654509138894875),(1829,1139544861982597307),(1830,136902151078056),(1831,6862891406993494630427),(1832,1121528813870096557),(1833,7896044219949998620695),(1834,1085495067438088337),(1835,14698602646),(1836,11437499296285878313007),(1837,233104854622302),(1838,826975079550868842794516340767),(1839,1396163716931960863),(1840,86441664356074460052430873),(1841,869298093987979409),(1842,139104529899701),(1843,14899929111),(1844,8781695137355739742304),(1845,1062225701984066208323351543830),(1846,38689094508313807369191441),(1847,6774904233074746505169469876854798),(1848,1630371792169033826),(1849,869298093920878737),(1850,1126021965586620511),(1851,869298093786661009),(1852,100949106390486919353589774),(1853,9335137998013805895825),(1854,6936696433977169379421),(1855,10551960974367440191505),(1856,86441664500191848225300497),(1857,1013416029702013070),(1858,1824026575072108616),(1859,1837537373954220104),(1860,129204697292968),(1861,91284746525816695934017576),(1863,8191142586633432547473),(1864,188591443028348071463815261799880682518246759040999455),(1865,7895909093815544946774),(1866,10551960991960700018714),(1867,7895909072372517560347),(1868,4612203994514123972702),(1869,8892402629996791070865),(1870,576514082979938335),(1872,138551150198940),(1873,68010121003036021777203342),(1874,202868284858462),(1875,871548477747684348347361656905),(1876,1139548159443697837),(1877,720663361889615895),(1878,74961665921305922442829940),(1879,1139547611231649980),(1880,136901278662809),(1881,626471412655433664724085383328),(1882,1139531664621781173),(1883,4722789864667407925265),(1885,1004420375318806606),(1886,1139533316036722861),(1888,12282331289),(1889,199027510304866),(1890,1085495067438227601),(1891,1396146124410445865),(1893,114852675792886372848328764),(1894,136902151209120),(1895,1121528813869989997),(1896,139103120883931),(1898,53332622712892),(1899,139105000063157),(1900,13651108587333000773682),(1901,995365892903387224),(1902,995365892903387216),(1903,4722884455657577889866),(1904,4612194976866689835055),(1905,10551947481162623344671),(1906,1630362445917413455),(1907,2535541389237194631481143540834321),(1908,1288129559590002702),(1909,9298248970029465772060),(1910,1360130522537648145),(1913,38689094607410592968204319),(1914,4722911482202741784663),(1915,846779097754209934174106935323),(1916,9298276025712023183453),(1917,4722803383716452884497),(1918,129205167095976),(1919,41875225679155662878060901535241191511),(1920,316941969976562748142406328334),(1922,4722911471757179977815),(1923,9335178534810444865714),(1924,15033958529),(1927,9187527987483609186358),(1928,4722789864667407892497),(1931,76473782525634822068994204),(1932,626473226007251566529195868316),(1933,16711516313),(1934,15906717870),(1935,14966972446),(1936,25390246441282634067959814),(1938,25390246441295828341678090),(1939,316941969976580766939499192342),(1940,67405658070711260083896476),(1941,316941969976580748794872979485),(1942,2596433187819015579085188584890415),(1943,1139514622124392616),(1944,25993897478173524536410118),(1945,576512433712390161),(1946,15906300057),(1947,42041622567542510209263250855529529432),(1948,40213974665390325183294947385638772783),(1949,76473265958251212253388978),(1950,9335119933581074186256),(1952,626465064429398233669505368152),(1953,626465064429398233669505368151),(1954,38689869460740830558609487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1951303,get4 s1951303 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1951303 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x397a63fcc211149 0x324630c865f0d1a 0x2f7a5c4cb89196d 0x1b8416b4cb78c06) (w 0x348e62b85f68dc3 0x1dac5be89871711 0x35be46d81269713 0x5e26d1c51f153d)) (q (w 0x6046484de98b3e 0x1aa448c4deb9016 0x24663fc86190cbe 0x186432f8a571921) (w 0x2064610881494af 0x37ac301891914ae 0x2e2248cc84f0ff2 0xa9c30c888d07c6))) (q (q (w 0x295e0548103090a 0x2df456789871ded 0x295c5d980a90ed6 0x18643fc8043007e) (w 0x295e30c80a913ea 0x2bcc31380a30791 0x162c2d6832f0d6e 0x10bc21984310bea)) (q (w 0x2b3c47a88d5130e 0x3ac5c4c6010ed6 0x27d432d80a7024e 0x295c4054c918cbe) (w 0x42461d4a579232 0x49a084c6190cbe 0xb3432d8c6318be 0x18645c7865f16da)))) (q (q (q (w 0x295e52b884e96db 0x186424289b70ea9 0x242a4dbc11d0ff2 0x1d5430189b702fe) (w 0x4743fc8619090a 0x2074607817e9217 0x47430187551216 0x121415386190ff2)) (q (w 0x203c79587c482ff 0x246452b817f10e6 0x2c0c30c87f9090a 0x10d41c9417f909a) (w 0x1d56147817e8727 0x2fda485c1cd0055 0x315c79b49198c02 0x25641c9885e936f))) (q (q (w 0xa9c427861901aa 0x295e62b8e148727 0xe4c174828b0502 0x9145b543939482) (w 0x1af2581c9190c02 0x217c4288b6b87c6 0xc225c7c48510ba 0xd143588bf798c6)) (q (w 0x1aa416683f307da 0x117c56789a70ed2 0x22046e884350cbe 0x2c0c5c7887310fe) (w 0x2c0e1c984850c32 0x2c0c174828b1219 0xe4e3fc83931232 0x1f044288d7110b5))))) (q (q (q (q (w 0xe4c30c87f91482 0x21340bf8755090a 0x180451f880a82ff 0x1fe442780470c32) (w 0x4741a4848f01ee 0xf8c566439382fe 0xa9c30c84468eab 0x21741f182690206)) (q (w 0x1fe42068c0310be 0x123c1c9828f109e 0xe4e08e817f0692 0x202a223c6011a45) (w 0x3cba51fc6191de6 0x28fc3fc4b0385c6 0x6e251fc84f02fe 0x118c2154b8f82e6))) (q (q (w 0x303e1478a3e9807 0x8643e98adf1171 0x186408e8603184a 0x49c45f86f50d3e) (w 0xae454a421981aa 0x8641458281060a 0x35409388bf0d3e 0x1fe402383490c32)) (q (w 0x28fc6078c030433 0x5fc1a4848f0726 0x8644898601023a 0x5fc1a4848f181e) (w 0x213c51f8393023a 0x180c610885482ff 0xe4e26e88548433 0x214441180a90195)))) (q (q (q (w 0x186442784851016 0x3ce2489c17f109a 0x180c3008699190e 0x18644898a3f8ff2) (w 0x452489c17f109e 0x244a044c08905ea 0xae47a04913851e 0x20a45b58834952b)) (q (w 0x10d400d4adf906e 0x223a5b5c88d1172 0x22ca336c6190cda 0x7fc33686bd11a2) (w 0x2dac1f18a8d03de 0x121430c8adf03c6 0x19b64748a0e83c7 0x7bc0ff88d11111))) (q (q (w 0x186424281dd151a 0x30e20eec3e30ff2 0xf8c0ee80ed152a 0x1fe40f1882310ba) (w 0x5fc489884f0c32 0x78e30c8d6a83bb 0xedc22748d1808e 0x3c0456788ef06da)) (q (w 0xafc16089c307c6 0x113e023840d0c32 0x113c4e1c6191d39 0x123c411885d109a) (w 0x5fc427891303ba 0x21320bfc7f9023a 0x113e0bf81dd8912 0xc92468c8d10ff1)))))) (q (q (q (q (q (w 0xd6c1ab8181064e 0x3c435f802103ca 0xa9c1dd82d1167e 0x28405281271d3a) (w 0x27d44d1894f0cee 0x11c30c8c6f0cbe 0x22145fa8356864b 0x79407881810042)) (q (w 0xa9c24486b50206 0x2c0a078c4831022 0x223c09380f1053a 0x253c33b80a1014a) (w 0x197c4fa83251346 0x474408888918de 0x11c0bf84830c32 0x137444f40a18ff2))) (q (q (w 0x104c1ab40f18c06 0x8640784325934e 0x3c40c08f3081e3 0x2fc0f2817b001a) (w 0x49c07580e70776 0x197c4fa89a30cee 0x7fc023861918de 0x73470e40f18ff2)) (q (w 0x282193c59d1a02 0x7dc0ff81ef01e2 0x1fe40bf844f11a2 0x3c624188508143) (w 0x1ee4050444f82fe 0x28642e817f0802 0x1ad62b481cd1acd 0x1adc28783b50bb9)))) (q (q (q (w 0xdac1b683710ad2 0x268437a849b0932 0x1afe3018653117e 0x39c0f2800d1e61) (w 0x2bb2468c12701d6 0xb52489c7f9008e 0x18642d7825716da 0x3a43894a0f808e)) (q (w 0x7940c08a0f09d6 0x31e40938b2101d6 0x268c4a486770e96 0x31bc32f88e9014a) (w 0x11c15386190212 0x13ae5b285ae8213 0x7fc0f881f70211 0x5fc0ee844f1226))) (q (q (w 0x2532084c0a10ff2 0x253c4a4835b1642 0x3400781e50cea 0x318c093812918be) (w 0x10d41668b3f0d7e 0x7dc0f780470c32 0x49c2758324801b 0x23a448f894f0e96)) (q (w 0x95c30c860318de 0x207c165810305aa 0x16ac153811d001a 0x7dc0f881ef008e) (w 0x244c08481ff1032 0x2840bf81dd089e 0x264c0f2400d8ff2 0x3600689c28143))))) (q (q (q (q (w 0x32d44d1867711a1 0x186405f8c6f0cbe 0x1fe41dd8269008e 0x113c0bf81dd001a) (w 0x268c05280e4801b 0x18646378cb503c6 0x20a43fc82bb008e 0x186474e84831c6e)) (q (w 0x10043dc84831022 0x1772052c483111a 0x1b82072c2cf0a36 0x39441b829517fe) (w 0xed41d58ad3105e 0x26bc3928431159e 0xdc43be80e91062 0x3ac1b5837506da))) (q (q (w 0x49c192880701a2 0x268c4a7875b1dc6 0x186463788e9196a 0xafc3ba40d1808e) (w 0x29406881dc81cb 0x21743fc817f001a 0x10041ea40a59386 0x294424885c81a3)) (q (w 0x25845fb40a582fe 0x22fc4e2869f0dea 0xaec0ee8ee30ca6 0x29407886191046) (w 0x2963fc817f001a 0x208c0ee8a1d1dc5 0x18643fc80f1014a 0x155a006c17f001a)))) (q (q (q (w 0x18344a040a58a2e 0x1a0436683828213 0x7763018e2682ff 0x78e30181a91685) (w 0x224a165c23511d9 0x3442942cf9c8e 0x121424687e4801b 0x1f84243886285ab)) (q (w 0x343ef432585aa 0xed61c483608707 0x2132227c6191195 0x180c26e44eb891a) (w 0x146e24388508a2f 0x1afe3ec84871021 0x2b4c2178f1d0bed 0x1034300889d1396))) (q (q (w 0x24840bd83928d9b 0x1fe430c86031212 0x1b866c588a28727 0x1c4e70a825f1c25) (w 0x106a1c9c3931015 0x1ee606a80f319d2 0x2202424ca53026d 0x1f42465c7c5089e)) (q (w 0x22e2468ca451392 0x23442278acf07c6 0x3cc67e891d0dda 0x113e243861901aa) (w 0x2bc32f86771091 0x3cc22788ca91a3 0x1f7c5a3861911a2 0x3cd42fb444f851e))))))) (q (q (q (q (q (q (w 0xe743008419085e 0x234619a8d6c9197 0x232c43688a90fa2 0x186448e86ed10a2) (w 0x21e446887c49227 0x3cc489887310c2 0x1bb433b884901aa 0x123430c891d0cbe)) (q (w 0x113c24380af1482 0x2400687f90fbe 0xe4e1c98823189e 0x1062227c3711d4d) (w 0xe4a424c41b0732 0x2b3a1c9c00d13b2 0x162c22f8b3f1722 0x25243ad88af0afe))) (q (q (w 0x2b4c48e88e9073a 0x21ec4358889086a 0x186430088b3114e 0x133a468c1f703fe) (w 0xc6c0bc81cd16a2 0x180c24388850302 0x244e30c85fd0e1a 0x7bc3018d2b0ad5)) (q (w 0x6046d049218c32 0x248426f82191283 0x35945ea8913086a 0x7bc2fe870d0c06) (w 0x21343018c210c32 0x2d943804913891a 0x31fc4a6c6031282 0x180c489888f115a)))) (q (q (q (w 0x21342fe870d129e 0x12342438619123a 0x180c503491383de 0x2b4c21a88a492c3) (w 0x250444e88851396 0x244c610896109be 0x21342fe870d0c06 0x7bc24684870c32)) (q (w 0x5e40e68c009227 0xadc380881b0486 0x2b4c3dc8f0f15c6 0x207c21a83351242) (w 0x213448986bf102e 0x7bc6b281ff0c02 0x2474376894f0c06 0x269a3dcc619091a))) (q (q (w 0x60426781e5069e 0x10d449084df13a2 0x21cc430880f1102 0x17f433b870d0f72) (w 0x23440ff86190cbe 0x14121a7c48d090e 0x2b4c52d842f14ce 0x22bc19a839d0bfa)) (q (w 0x229c43d886b1112 0x3b3c36647b98c02 0x214419a894d0a0a 0x296c386891d129e) (w 0x11b456946cd8bfa 0x206c19a8ae30a0a 0x17f452d86cd0d7e 0x215c42784870c02))))) (q (q (q (q (w 0xd3c65087b9109a 0x121c0ff81ef0c32 0x208c00687f9091a 0x24821a7c3830726) (w 0x11b621a83e314ea 0x2184431887110de 0x1b3630c88e90e96 0x221c456846d1155)) (q (w 0x11b630c88e90e96 0x1abc74283171791 0x165426f8c631242 0xf8c47785b50b2e) (w 0x247436e888f111a 0x1ee630c88e90e96 0x1c142c58b3f08bd 0x180428384bf0afe))) (q (q (w 0x15bc30c85fd14b6 0x12fe1f185b488bf 0xe7456a47058c32 0x223445c88b5066a) (w 0x2ebc4b084df0e0a 0x23a43a581ef08da 0x121c46886cd0c32 0x267435e446d891a)) (q (w 0x117a489c6bf103e 0x8ac6e8826d0302 0x35426f82b70b5e 0xcd421a8b0b1242) (w 0x21cc43c888110fe 0x1d2c366891308da 0x197c47486ed0d1a 0x7dc30c8601123a)))) (q (q (q (w 0x117e246848711a2 0x2174236c6191e85 0x343fc845f109e 0x10d426f892088bf) (w 0x11b43a588370e0a 0x20c4414883511d2 0x18641a7845f109e 0x121c3fc839303fe)) (q (w 0xc6c268434f8706 0x11b621a892088bf 0x1c344a084df10be 0x123442686190bfa) (w 0x202c65b851b0432 0x313424a4219909e 0x25242cb8595089e 0x10d41f1891d11de))) (q (q (w 0x22c443d886b1112 0x13460ff86191166 0x22341f18acd0f71 0x1ee6192888f10e6) (w 0x23464a087051145 0x36941aa83e3081d 0x15ac236836b1172 0x7bc30188d109be)) (q (w 0x24744a486dd129e 0x17f438688e90e96 0x198462e440f8c32 0x5e42be824f097a) (w 0x35415b822b0362 0x22d421a839d0832 0x137c27887051172 0x93e26184fd0c02)))))) (q (q (q (q (q (w 0x1644219831712cd 0x163c47784951856 0xdac45c88b707c6 0x2ebc127856b08da) (w 0x1b740f78603081e 0x1d2c48e89490dda 0x18643b58a0311d2 0x1ac419883a6849f)) (q (w 0x16342ca8c630d5e 0x113c26f85af0b2e 0x220443f843508da 0x1bb44a4874b049e) (w 0x1b34489891d11d2 0x86426886190f72 0x123400687f90726 0x8661a78383090e))) (q (q (w 0x2162127c60314f5 0x86449f833183fe 0xe4c3fc86030c02 0x22ba10cc823069e) (w 0x21ec4538a411e8a 0x121c444848d10d6 0x22cc444843517be 0x7fc30c86031062)) (q (w 0x1d54446434f890e 0x31a21d3c88f1116 0x103e436886f07c6 0x23a43a584bf1169) (w 0x12fc455444f8c32 0x103c227839d15a6 0x1d2c236843509be 0x5e2207c61911d2)))) (q (q (q (w 0x45c48c89db004e 0x10bc4fc80d5114a 0xf8c569841d0ede 0x22dc45c8335073a) (w 0x103c3ca8871115a 0x186448e86ed074e 0x145435b43a78c06 0x1da459f83f307da)) (q (w 0x37444a1875d0d7a 0x21e4440887f10fa 0x290414783a710e6 0x121c24682690c32) (w 0xd3c0fb81fd1046 0x1fe41c982190fbe 0x7921a7c009001a 0x313c41143a7805a))) (q (q (w 0x22d21a7c219069e 0x6e2207c6191e86 0x35415b823f1be6 0xa3c428840f1196) (w 0x121c48e86ed0c02 0x208c520884f0c32 0x8641a787df0662 0x24fc00687f90726)) (q (w 0x180c300834f0662 0x344ec83930ff2 0xc6c3e54219961a 0x33cc1df8ad2847f) (w 0x186451f84ea8663 0x213a1c9c2a7069f 0x8641c182a7069e 0xf841b888f4869f))))) (q (q (q (q (w 0xefc1ee8c4c877f 0x186415d8acf134e 0xc0c160885e881f 0x113e30c865f0d52) (w 0xefc21984310d6d 0x223c4388629081e 0x7c430c82bb0582 0x121c2278ed503ee)) (q (w 0x343fc87df091a 0x216a0f8c219109e 0xdac76e42bb9942 0x180428f82d70bee) (w 0x2bc548865e889f 0x3d0c437446d8c32 0x29bc2f944958c32 0x12f63008ee50a1e))) (q (q (w 0x3b042918edb0bed 0x22241f184bd114e 0x1d2c24386011162 0x18642fe8a5b11d2) (w 0x3b9445544bd83fe 0x17dc2878f43111a 0x1804207844f085e 0x7bc30c85fd14b6)) (q (w 0xe9e0bd83a6881f 0x8ac06a827d026e 0x197c33b8a691872 0x125425e840f089f) (w 0x121c246861908da 0x7c41c1828f015e 0x213c00487f9069e 0x75c50441f18432)))) (q (q (q (w 0x2bc227434f8ace 0xae442786190726 0x8640f883830ff2 0x214c00689d90012) (w 0x16440e280de8013 0x2b5420e8a691d8e 0x1bb41ce823514aa 0x280c32f868d123a)) (q (w 0x20843df400d8ed6 0x260048838815f 0xdc40c183970d59 0x23fc1e383390666) (w 0xf8c72e8e790742 0x261c2fe86c70636 0x19044d740df8ed6 0x2f1418b806f0156))) (q (q (w 0x10cc6148c2b083a 0x261c4e286c70862 0x1dac59285fd15a6 0x2bda055c39d066a) (w 0x75c2b341c5886e 0x86630184d283e3 0xcee075833b0839 0x21ba1c1c1cd16b9)) (q (w 0x2d221c9c95113d2 0x11c5214397846a 0x1fbc40d88a110da 0x113e0c08d8e881f) (w 0x2272236c2170371 0x141224ac86917b2 0x2ac19a882d001a 0x3c592871b17b2)))))))) (q (q (q (q (q (q (q (w 0x261c1f18c2b1852 0x3964433400d8ed6 0x12540068825101a 0xf8c3b589870c5a) (w 0x24240f7894c801b 0x22a46e38181115e 0x3440d88a110da 0x213c1c983e30b6a)) (q (w 0x23a43a5811d0916 0x17f4363876b0e16 0x205c72c889c801b 0x3754412400f905e) (w 0x1dac3168181193a 0x2ae25d8b250e36 0x12ec0558dd51019 0x2052055cb250e36))) (q (q (w 0x2ac41687e9072e 0x18b4006840f001e 0x19dc592895d0ed6 0x3cb4442400d8cbe) (w 0x1afc427888b110e 0x4742458487064a 0xe4e0548b828157 0x327413888290fb6)) (q (w 0x37c42743978302 0x203440e80470906 0x37e1cb87d91022 0x205444283931c61) (w 0x3c06f882d0fd2 0x19dc00680ab081e 0x363b5865f0c5a 0x3962007c2df14ad)))) (q (q (q (w 0x225c448882b0c5a 0x36006876b1026 0x22ac45a84ed1069 0x37e1788df28157) (w 0x27bc055861110a5 0x3c00689dd13ae 0x2fc14d82970522 0x3e3fc80090602)) (q (w 0x3752055c04703c9 0x41425d8b250e36 0xc947968872820b 0xe4e08e848b090e) (w 0x292443d8a0d1329 0x374444084e1008e 0x180c43f87e30f8a 0x2ac3f2439789be))) (q (q (w 0x1d6c79683970906 0x60432f867711d2 0x2f7418940ab8726 0x37521cbc2dd02ae) (w 0x1d54438440f8976 0x1256207886110de 0x1c6c24a848b0209 0x2a43f04105964a)) (q (w 0xe4c0558e3710c2 0x9c42668397020a 0x1dac385862d0302 0xc0400688570976) (w 0x1fe4007829b017e 0x2ae0048ccb0012 0x1da41b58a6b113d 0xcd421a8d25197e))))) (q (q (q (q (w 0x120c3f48885008e 0xf8c26f88770916 0x22942c68acd0b5e 0x215c05588a310ce) (w 0x23a42fe874b0d8e 0x1fe414d800f0c06 0xb6c0bc40ab8012 0xe4e30082b7020b)) (q (w 0x121c43e80a90fdd 0x354696888b0906 0xe5c3e8844b0726 0x271413682710456) (w 0x6043b58b250c5a 0x228443688a9116e 0xa4400680ab1036 0xc0405f829b052e))) (q (q (w 0x3600787f90012 0x120c38d8e470a0d 0x3cb425d8875164a 0x224c40988971122) (w 0x363fc800d10ca 0x3c006829b13a5 0x16942fa400d8012 0x36127800c801f)) (q (w 0x134a055c0470fbd 0x31ec0f2424f9452 0xddc6af8d7e8727 0x1f943bb87f10906) (w 0xa4468144958fc2 0x12fe18984bd852e 0x22aa266c2dd02ae 0x134645688a7071e)))) (q (q (q (w 0x5e228ac60b10bd 0x18046434641842e 0x1e0a356c00d0cc3 0x390235fc7e11d02) (w 0x20a443187e5008e 0x21460a84948d9b 0x213c32483e31afe 0x197c32d86cd0906)) (q (w 0x362c3be4085995e 0x184442e4495905a 0x193e3278dac8e0b 0x21323aac5251e2d) (w 0x254c63c47b98156 0xe3c42e47bf886e 0x12fe16f84be9043 0x11b44b785251495))) (q (q (w 0x38644d348cb8c06 0x388c3f648d199ae 0x24660e68e4a9227 0x57c46588d112dd) (w 0x12fe00486ad097e 0x11b4465815f0625 0xc9c4fb446d85be 0x1ab416f84bf08da)) (q (w 0x3112193c00d0012 0x31dc446446d8c02 0x12fe41a88b90fa6 0x1fc4356c0db13f5) (w 0x232e41a88b90fa6 0x22468cc790d99 0x182c45949218536 0x2ebc00649438c2a)))))) (q (q (q (q (q (w 0x23d2006c3271242 0x249c3f9432799ae 0x26a4189494d906e 0x36006885292a7) (w 0x25860ba81770445 0x1f6a06bc0d70bed 0x20c24b3c825008e 0x8043c149959432)) (q (w 0xa1c006499d90d6 0x304c44b400d8012 0x30e24d4c6010596 0x180464f49c99c92) (w 0x39043db49d1801a 0x268c366843719ce 0x1ef24ebc91d134e 0x276e72088d191a2))) (q (q (w 0xa4414b814b1b71 0x57c6dc49e98012 0x281e0048291052e 0x32bc042840d13ad) (w 0x3ada042c9f719ae 0x1f9c3e4878901b6 0x55c04288651056 0x27a45038d570626)) (q (w 0x27dc14882970ff2 0x12f4004829b13a2 0x8540bc40858012 0xa4428c817893a3) (w 0x6c44b749d7852e 0x360428009001a 0x1dd2042ccb916f9 0x32ec100877d01b6)))) (q (q (q (w 0x281e74b882693d3 0x3600482870019 0x21743e086110d4d 0xe3c42987df1046) (w 0x3562353c2b905e6 0x180c0af8389154a 0x12347488f1e941b 0xa6c1488db71262)) (q (w 0x12343538a0d109e 0x1a9e004800d0912 0x2a401c80ed0255 0x20ac3f387891106) (w 0x213c50686a71026 0x121424687f90572 0xc2c004800d0912 0x18545be412b8012))) (q (q (w 0x1f0405480db10b2 0x214c40588230fbe 0xa446db46a785e6 0x18cc78284be941b) (w 0x28344fc829b0cbe 0x122442786a71286 0x30e2506c485091a 0x220c44d80ed0c12)) (q (w 0x283441587e7112a 0x123415c812b0d4e 0x1214244884f0012 0x18447a1412b801a) (w 0x4ac427838f10ba 0x214c00684890012 0x55c3208312941b 0xf8c5b54a0f8522))))) (q (q (q (q (w 0x274c56f8acf1e3e 0x122442784850536 0x12145078a1993f2 0x340048a0d10a6) (w 0x3d0c324412b8256 0x192614d891d1346 0x28364d383811729 0x34507c48d0c91)) (q (w 0x26a250ec0090ff2 0x123435349a98cba 0x34244884f0012 0x340c18946a78256) (w 0x2414881571453 0x283c4274a3f8d4e 0x1fe414d89f70912 0x3409586a7147e))) (q (q (w 0x27b469a46a78012 0x121435388130fce 0x27dc244884f091a 0x240068a3f0536) (w 0x36dc51446a78256 0x283e004829102ae 0x26a250cc4851431 0x27b43e486090592)) (q (w 0x20ac3f388951136 0x27e42468a191026 0x4ac3538a0f090a 0x275a095c009001a) (w 0x19243fc46a782ae 0x3424686a705be 0x2082324c0090256 0x192600486490c22)))) (q (q (q (w 0x21cc43f86111e55 0x19243e287e3101e 0xe3c3fc848d090a 0x4ac353800d0912) (w 0x21ca324c8530012 0x1f143f1880f1e56 0x12342428a1d0d4f 0xa6c4fb848905be)) (q (w 0x4ac00687f9099a 0x133642986490012 0x55c324c5190371 0x1922407c12b0012) (w 0x2409584cd1dfe 0x12143fc848d0d4e 0x274c0068489101e 0x4aa324c4cd1242))) (q (q (w 0x28321cbc009072e 0xc4c3ef81b9042a 0xe5c4fc8eff0ef2 0x12343fc812b1bc2) (w 0x133400684851286 0xe5c35386490012 0x121424486491286 0x13343fc800d091a)) (q (w 0x2409582911dfa 0x36004829710a6 0x3200dc01b019d 0x27d2004c009050e) (w 0x32c3ce400d8072 0x3b8c3cc40cf8f4e 0x4ae3d187a70f3a 0xe5e1f2809b1e4d))))))) (q (q (q (q (q (q (w 0x2142266c00d0f09 0x3d0443f4649872e 0x353417986490d4f 0x1de624881db0012) (w 0x324401f80431711 0x1de43d287a70f66 0x76c00482891a9a 0xbcc24484850922)) (q (w 0x2b043e9403f8fbe 0x26c3d94779911a 0x248606d8b7c901f 0x33c1cb87c71052) (w 0x1e9c21b801a819f 0x6e067809b0f2e 0x6c3e28b1d10e5 0x1de200dc4911a9a))) (q (q (w 0x3d043d940cf936e 0x26a404d86a69353 0xb7c13f8285019e 0xa242488d4d0036) (w 0xfc24481db0012 0x6e3ef8491090a 0x20e201fc28502f1 0xdd457d401b8036)) (q (w 0x281c74a40cf98a2 0x27d47a0880e8d4f 0x76c004884d008e 0x76c0048d4d0922) (w 0xa241428e450922 0x21fc5f08918901f 0x149443d491982f2 0x127421783750bee)))) (q (q (q (w 0x49c45f86f50932 0x5e40238919140e 0x3534722880f10c2 0x180413f8289050a) (w 0x203e24881db0012 0x38dc6b88ac510d9 0x43a48cc6010f86 0x120c48c804715fa)) (q (w 0x1e8c1fb886e821f 0xdd43df8ce09233 0x337c4668919008e 0x6c406a83b3021e) (w 0x76c004890d02f2 0x9fc248880f0906 0x33b424c410f850a 0x11c4ed88bf0dea))) (q (q (w 0xece2488483109a 0xfdc3d68e7b0ee5 0xdac1bb88cd10ba 0x10dc0e287bf1a36) (w 0x22fc4e286f519c2 0x246402389db0ca6 0x2408783b319be 0x203c241849103b6)) (q (w 0xa2413f82851b52 0x33c42c410f8fbe 0x246a6884f0f42 0x38ec426849103b6) (w 0x124424784570bee 0x348a1d9c2f30c02 0x1bd424c87bf885e 0x21340238127117e))))) (q (q (q (q (w 0xbcc48680d50c02 0x18043df8d1a901f 0x1dc408685188f7f 0x1bd43df88cd02f2) (w 0x24640238127117e 0x2448680d5101e 0x9fc179849103b6 0x39da3dfc2850512)) (q (w 0x3b8c428480f82b6 0xdd424e86ff0cb6 0x2134241882310b2 0x85c52543b38766) (w 0xbcc301880f0a4a 0x12441d98179121b 0x26a61fb88348767 0x338448c812b1dc6))) (q (q (w 0x26de1fb885c8257 0x1efc1d989d78f42 0x2413f8289050a 0x43e087849103b6) (w 0x24340e98cd701ad 0x35e17986010922 0xddc3c983f70ee5 0xece24c849b1232)) (q (w 0x17a087c10f0fbd 0x20e202fc65b0c76 0x398a00dc01b021e 0x18043aa410f838e) (w 0x35c189463b85e2 0xbc4087848d028a 0x18ec66b849c81af 0x35c14484911a9a)))) (q (q (q (w 0x122c24382f1021e 0x244798179091a 0xa1413f849103b6 0x18ee178810e81af) (w 0x6e00d80d71071 0xddc482880f02f1 0x35e206849d0932 0x122478f8e810f09)) (q (w 0x122441247558d7e 0x21c424488808f7f 0x22fc37a8499086a 0x23cc06b47558eaa) (w 0x1efe3df8826921b 0x24340bc880f0eaa 0x3b456187a08eab 0x123c78f891f1046))) (q (q (w 0x76c00487550776 0x22e23aac40d0922 0x275a4edc7b507ee 0x243aa89d78512) (w 0x1d5613f849103b6 0x1bfc32d8ee30fbd 0x1f6c4b388d0941b 0x2344506884c91a3)) (q (w 0x126437f865b081a 0x220447d87c4941f 0xd242448f1f0f7e 0x12444fc8499141e) (w 0x196c46847bf881a 0x283620686ff141a 0x1d8c32d812b0fbd 0x337c20682c90bc6)))))) (q (q (q (q (q (w 0x1d8e4d4879c8257 0x143c1b58be71199 0x4ac1d9849b1a36 0x122448c8603141a) (w 0x76c00487631a9a 0x76c00489db0922 0x4ae206849113f2 0x2b0c3cb89fb0f69)) (q (w 0x2dc43de49a99c92 0x123c78f89a90f3a 0x1bfc1dd865b0c66 0x27e409584990f7e) (w 0x76c004840d0eaa 0x2182095c2890922 0x203c3c247559c6e 0x1efe428848302f2))) (q (q (w 0x1fca407c7551df6 0x32d24d4c7b518a2 0x1f7c3d08a0d8136 0x2413f812b101e) (w 0x176c426849103b6 0x120c67045db8256 0x1f8a407c4911a9a 0x1d5436684830d4e)) (q (w 0x120c74988808d4f 0x21ca507c49113f2 0x196c35384850912 0x1a9e50784990dfe) (w 0x28663d18cb91585 0x112c7008c510f2d 0x12440ed80091352 0x287622587d29353)))) (q (q (q (w 0x21c24d4c91f1351 0x26a451fc7c30896 0x12644fc84851353 0x203c2ed86a711e6) (w 0x12440ed80090256 0xe4094412b8512 0x126421a8d928bb7 0x120c3c246a7893a)) (q (w 0x1d563aa83770f0e 0x121448289230d49 0x1a9624e849919ae 0x4aa05cc4890171) (w 0x10d44ed412b850a 0x180c35a4a418766 0x123c07b82b70c82 0x1a943aa83bb184a))) (q (q (w 0xa2413f86010922 0x2162352c49d06d6 0xc4c42680cf043e 0x56c3d087df0f7e) (w 0x16424881db0012 0x1ad650e88b8819f 0x1a9406789a9141d 0x76c004880f0932)) (q (w 0xa2413f812b0922 0x4ae52086a6819f 0x336421a80d710e1 0x2406789d70932) (w 0x33e13f849103b6 0x10d43da83971101 0x3c7c6a6849910a2 0xa2406784850912))))) (q (q (q (q (w 0x33e24881db0012 0x1dca06bc09b0bb5 0x176e0938ac30072 0x1a963c28e7f0fc5) (w 0x33e14288f3019d 0x3a82353cddf0ad1 0x33c13f810505d6 0x11c63c40cf850a)) (q (w 0x2332082c7d510e2 0x126424d891906ea 0x353456742eb8922 0x5e4177890c8eab) (w 0x76c0048d4d10e2 0x123428d86bd0922 0x12440ed80091a9a 0x33c144827f0916))) (q (q (w 0x27e4567451b850a 0x2414487548f7f 0x146c4fc848b03b6 0x33e06784870922) (w 0x146e431803d0f0d 0x1b863c986e110fd 0x220443f8dd10bc1 0x6c06788388eab)) (q (w 0x33e0cb81868037 0x2bc2088c08b0221 0x335a486c435157e 0x1dda4d4c215042e) (w 0x28343db49d7941a 0xbbc0ad8312941b 0x5e44eb89a9143b 0x9fc4268377141a)))) (q (q (q (w 0x1f5a4d4c44b093a 0x31443ef49d7995e 0x26a437f865b109a 0x109e2138b7c9353) (w 0x2b9c4fa4a0d8136 0x290e298835e9483 0x17fc5064a4586d6 0xdac3ef809b1482)) (q (w 0x2b3c47a89a9085e 0x243443149a990be 0x26a4325490d904a 0x32bc66b8bbc8c97) (w 0x21665a80849483 0xe5c567864b111d 0xf94180801b1352 0x2b3c2178a0c8c97))) (q (q (w 0x28361f285c51353 0x263a4d4c3e51351 0x37a4c7c76b09c2 0x14b449f40df82ee) (w 0xc0400d8a0c9493 0x170c524464b8c96 0x294e59a849c941b 0x169a533c5cd16a5)) (q (w 0x362470a4a6b8a6a 0x1926325864894df 0x1922325c4570851 0x23941754649850a) (w 0x108c06a842f024a 0x11c65c48e5885a 0x2d4a54ac129024a 0xa245a94abf8b96))))))))) (q (q (q (q (q (q (q (q (w 0xdd447a4ad58b96 0x2b8e324884e95bf 0x49445f88f11ae5 0x2a0421180d5085e) (w 0x6c2e583d9011e 0x2452478cae30602 0x2b8e01c83810402 0x21ec573c5c917d9)) (q (w 0x1bd46968d1b10f2 0x3b8c32988bf138a 0x209c43080ed086a 0x1b32576c8731102) (w 0x1bfc32d88d115e2 0x1b3624889f905d6 0x24144478ce105fd 0x12fa095c3b30256))) (q (q (w 0x22fc4ae86f51646 0x234624889f90ca6 0x4aa4a6c94d111d 0x2432473ccaf11ce) (w 0x2342486c8711232 0x8540238129143a 0x2fc473890d02f2 0x19241ec8aec91a3)) (q (w 0x234404783010036 0xa14478827f0512 0x20dc076888e943b 0x22ac571879295db) (w 0x2b8e4ed83f7119a 0x1612543c389150d 0x56c5ac492d925a 0x24b257ec17915f7)))) (q (q (q (w 0x1f12496c28904ee 0x12643c288fb15f6 0x5e46a684351dce 0x12444398881104e) (w 0x6c1ec48fb817e 0xa2447d892d0602 0x23c632488f104fe 0xe43c380ed0ef9)) (q (w 0x6da47dc129024a 0xc0400d81db1882 0x2b1c4788173143a 0x112c06d8a46836f) (w 0x217c42c88570f82 0x1d2445a48f19046 0x276c1fb8ce119be 0x2bf44fc84990ec6))) (q (q (w 0x25744e289a10dea 0x11c0948653117e 0x2fc24888e7121a 0x22fc37a8a5291cf) (w 0x3b12486c08f11f6 0x35ec4db890d09f2 0x2fb429685cf11ce 0x32bc4fa48e7811e)) (q (w 0x1bd46f782ea921b 0x2bec54a80bf117e 0x32d448c42eb82f2 0x2bec366492d817e) (w 0x14dc486817905d6 0x23ea175c0bf0c0a 0x2bec3df46cd923e 0x243624881790f7f))))) (q (q (q (q (w 0x24343b180cb19c1 0x239c17585cf0d9a 0xc0400d827f04f2 0xa2404781b7017e) (w 0x232e4ae88ca85d7 0x1372473c53b120d 0x85c396490d8a5e 0x12741b589710e5b)) (q (w 0x10bc486892d02f2 0x4a445f86f50766 0xc0400d88d1195e 0x9fc144808f017e) (w 0xdac39643b384f2 0x1cb645f86f5093a 0x1e443c98acd0f29 0x1cb4468c1290072))) (q (q (w 0x343c9472d82f2 0x14c46bd872d07ee 0x6dc144808f0766 0x2121d9c27904fe) (w 0x1cb6047817915f6 0x1cb47628d7b09f1 0x9e413f82890766 0x2fc2488ae28767)) (q (w 0x1cb448f88d08e5b 0x2bec478472d811e 0x9fc1d9872d02f2 0xbae14481b705d6) (w 0xece180801b1aa5 0x21f2175c2eb0c92 0x21fc6a6872d959a 0x2b3445748d19102)))) (q (q (q (w 0xdd451f48f19166 0x1ad2486c499093a 0x243624c890d11e2 0x36d2496c04718d9) (w 0x23bc2da8eeb0896 0x1ad4478876b11aa 0x3a6445849718932 0x22e445a88a31156)) (q (w 0xf5e1ed83d6936f 0x6d250ec08f12e9 0xbae0ed82eb02e6 0x5e43df88f30255) (w 0x2bfc71785d304fe 0x2fc17583010036 0x9e46bd47bf8922 0x23cc1ec88d091e7))) (q (q (w 0x6dc71786490f7e 0x2fc180801b15fe 0x2bec3c947bf8922 0x23d456783770d6a) (w 0x7342b648d190de 0x85c4688d7f06d6 0xa2413f817909f2 0x85c1b148d18f7e)) (q (w 0xdac13f817909f2 0x1efc14488d111ea 0x11c1ba8bbc8f7f 0x2432468c87b10c2) (w 0x2bec2ff82b7165a 0x9dc0bc8dad05b6 0x23c520827f04f2 0x6dc17587bf0512)))))) (q (q (q (q (q (w 0x36b2175c6490766 0x23c445843b384f2 0xa2447382ea91e7 0x33fc47142eb8f7e) (w 0x24363c988fd0f1e 0x9fc0bc8afb12e1 0x2906144891d1292 0x2904486892310b1)) (q (w 0x247447489490e96 0x1efc175828911ea 0x354a0dbc285036e 0xa2447342eb811e) (w 0x29061fb8dc88f7f 0x9dc2c441b7836e 0x162c6044a478b82 0xe3c72281791d5a))) (q (q (w 0x1244523882107b2 0xc0400d82410b82 0x37c0bc4241850a 0x21144104a53871e) (w 0x9fc1428a530bd2 0x90605f81b70482 0x6c2488b3b1a99 0x2fc120838f0602)) (q (w 0x3b44314241836e 0x4a4092804712ce 0x79406781e09043 0x1bfc31286770cd2) (w 0xdd4496849d0672 0x21840488097008e 0x33e43d88d110f2 0x311c69c8a4707b2)))) (q (q (q (w 0x90432482690986 0x6dc180801b0b82 0x1f2c56088848cd3 0x234652381b6908b) (w 0x21fa496c2f11819 0xf6443b887b131e 0x192433488d10512 0x19a6180801b0482)) (q (w 0x24640238b9d13e9 0x290433448d19a9a 0x24662e18bea8cd3 0x23c05f85c511c9) (w 0x239448f882091cb 0x6dc180801b0512 0xeca410c08f0482 0x208429d8289050a))) (q (q (w 0x246406783d90482 0x130c180801b036e 0x1efc13486490482 0x24b2067ca410482) (w 0x21621d9c5c30b4a 0x2342324c84d15be 0x192414483db0922 0x90405f83010036)) (q (w 0x208667388288f7f 0x2df44fa804318b1 0xd0435b83d3011e 0x12ec38d85030a0e) (w 0x232445a88ab164a 0x234664d8d4d0ec6 0x17140bc82f1001d 0x29060ad811491cb))))) (q (q (q (q (w 0x1de448d898f1089 0xbcc5204779959e 0x1b3406a807d0ef2 0x24743238b7d018a) (w 0x239450e8acf085e 0x9fc0ed8acf085e 0x234203ec289050a 0xf6c1f783f507ee)) (q (w 0x33c3df828900fa 0xc0400d84910cd2 0x1f612081b7017e 0x29b46f1828914dd) (w 0x76c180801b05be 0x1efc03e82410cd2 0x13c4504407d836e 0x275a067c1730436))) (q (q (w 0x1f7a0dbc1db1226 0x281c352407d80fa 0x191e06e88288483 0x14ac28646698f7a) (w 0x29605285548d9b 0x1e823bcc5c916a5 0x36c32c47bf850e 0x2c0457887c68cb3)) (q (w 0x17341228df6908b 0xe043c048d194d6 0x1f603e87be91cb 0x1efe3d783e510f5) (w 0x275e3ba83810f9d 0x125641384951049 0x28763ce83e5104d 0x29063cb83e50f89)))) (q (q (q (w 0x2142523c44b0eb9 0x9dc66685cb1652 0x3d43414a5390be 0x217c1fb8a530272) (w 0xa2414387a110ba 0x1f4180801b028a 0x1f041fb8b268d07 0xa243d0885d10be)) (q (w 0x1f0a341c2870d06 0x294e3e387cd1dca 0x7c610b81f10625 0x215442e898f10b1) (w 0x2174566885e94df 0xbbc4614ac190b6 0x338c6a68ac09187 0x1f4180801b0922))) (q (q (w 0x1a0e3418289050e 0x2b063c9803d10dd 0x21322d3c52d0b4d 0x7642954ae388fe) (w 0x2623280089607 0x1ce2585c5cb0afd 0x9a450947398b9a 0x24b62e1892c9427)) (q (w 0x39d2586c48506d1 0x172c7154b1d88ca 0x2ca623a8e789647 0x18f2596c47119e5) (w 0x180c68b463d8902 0x2d0e2eb8e00966b 0x37a19dc4730675 0x5dc1d940df871e))))))) (q (q (q (q (q (q (w 0x2d1e23a8e5c8767 0x3472235c46b1641 0x171c5e94b218c1e 0x2d660bb8df296a3) (w 0x31425aec4771979 0x11dc58f4b6588ea 0x27a64f48912963f 0x125a237c46f1cdd)) (q (w 0x11e465a446988d2 0x119e23386d8892f 0x3ada353c5310d4d 0x11dc59b46d988f2) (w 0xcc623a833088ef 0x2c32052c6070149 0x184423544758a6e 0x2c363058eca88d7))) (q (q (w 0x3a0259bc4711a59 0x18245bb4b6b88e6 0x11c6238884896db 0x366a424c60b1301) (w 0x1b8443749818a32 0x2dde1bb83568dc3 0x18d2486c3811219 0x1ebc458887b1bfa)) (q (w 0x2e261f1884e9707 0x36f25c8c2b504f9 0x23d448d89d70702 0xa2452b49d7959e) (w 0x1a0c16f828504fe 0x2e560718c6694af 0x15a25cec4bb10a9 0x5e42928b590bfe)))) (q (q (q (w 0x37ba5dec8f506d6 0x275c5e9cacf0b8a 0x51434183010036 0x12440a58d4d029e) (w 0x1b044874bd580fa 0x2ef224ac495104a 0xa1413f8311061a 0x12440a58d4d17aa)) (q (w 0x2162360c68300fa 0xaba472c8f511ca 0x1c6c28180d50ae2 0x23d42a3813b0c66) (w 0x19b4025865f164a 0x216c42b86491dea 0x213c42c882310ba 0xa1c2488d4d11ca))) (q (q (w 0x295c03e83010036 0xecc0da404b8d82 0x1a0c0ed8a570096 0x9fc4ef81788097) (w 0x1b0402582850a8f 0x2b12025c2890d06 0x12543be45718b82 0xefc18d86ce892b)) (q (w 0xd0c3c2878b0f06 0x247436e8acf11ea 0x8ac783856c877f 0x170415c830f14d2) (w 0x131476185f68c93 0x1b445e4864910d2 0x219c2da831509be 0xefc1bb837f10c2))))) (q (q (q (q (w 0x10bc21b84450dc2 0x1d2c4a786dd0e36 0x2b3c1b583431b2a 0x23d4474891d164a) (w 0x329c24a85c10ade 0x53c0a285c115fe 0x12c180801b0ae2 0x1f40a58d4d0d06)) (q (w 0xc9a18acbd50922 0x353418a8c411aee 0x6c0a5814f0922 0x1f4341804b0602) (w 0xa1c6a643158512 0x111624888e5077f 0xfa24ac3770f01 0x9fc22284c593be))) (q (q (w 0xfa18ac683062a 0x9fc03e83150c76 0x1a0c0258d790d06 0xc5614284f88097) (w 0x12e03e8ce50095 0x214a03ec5111125 0x15c60a984458096 0x13fe4e28a2d09fd)) (q (w 0x1f2226ac53b09a9 0x26c06d87a91272 0x8e616982388c77 0x163401c8bdb0f69) (w 0x1fb2169ca2b19fe 0x35e3d7878f01ae 0x1e5c324c03917b5 0xb4c47746838eea)))) (q (q (q (w 0x1e4432487b085a7 0x2202360c2d30fde 0x21fa360c6c10e5a 0x1fc43c987b30c92) (w 0x35aa360c6c10c93 0x1ebc3b980390402 0x1a92367c3eb0f32 0x196c04b837d1e42)) (q (w 0x80432f84cd00be 0x21ec1f883f90072 0x1e943e287e30f0a 0x17e32486c10d9e) (w 0x26c24b8ae910d9 0x17c16987ef0f62 0xadc15c875c80bf 0x1adc69e844d0ba6))) (q (q (w 0x8ac3d380d501b6 0x15ec5d885db08ee 0xf044d186ed1406 0xf7c4fa891d0ed6) (w 0x1dcc01c858d07ce 0x1e643d887b507d6 0x17e02f83eb0f2e 0x11342bd82390ea9)) (q (w 0x1b5435b867d074a 0x36406d8e0d0c4a 0xfc41fc86a518f2 0x2444d1875b1406) (w 0x23a43b58acd012e 0x1e1401c89f5123a 0x37443e287e310fa 0x9a402f87a51102)))))) (q (q (q (q (q (w 0x5740b281630c92 0xada02fc571088a 0x91439c80d9944a 0x36c2e584271056) (w 0x1f245be80d513da 0xe40ad87888473 0x1ea404d89f50472 0x17c2b887e710ea)) (q (w 0x1fa2169c2870096 0x31dc3f243a59c52 0xf062e685cb0fb6 0x172c213824501b1) (w 0xe43c3877d0e72 0x36648e89a30252 0x9142e6830d056d 0x37406d80d91ca6))) (q (q (w 0x1a0c4d185db01aa 0x5940b187df123a 0x15c402f82d302ba 0xf7e1f587b481b3) (w 0x24744d18dfb0481 0x17c2b887df01b2 0x17e169816502ba 0x1f7a06cc5c51559)) (q (w 0x2dec48142d38ae2 0x109e1428c5687cf 0x378c16f844d9c2a 0x36006877c899b) (w 0x1a0c324c0db1ca6 0x24744d182410bb6 0x27d431d81268cfb 0x109a31dc91d1346)))) (q (q (q (w 0x9fc226442784fe 0x1a9602f844d85be 0x1a0c4d186490bb5 0x1a9433e45db923a) (w 0x11140ae816502c6 0x2242324c2d30ae2 0x2b0a341c8931232 0x35343d485b111ba)) (q (w 0x334c06a858b050e 0x170416f8245056e 0x8e2352c8751132 0x57c0ad87a90136) (w 0x20ac31d80390f12 0x265c16983010d4a 0x12c43a805f0c92 0x353433987a88473))) (q (q (w 0x36c4e746a590ea 0x24e43c48dc30f92 0xc6c41586a502be 0x22544328ac7008e) (w 0x13f45738c9b0d06 0x12c18088750472 0x8e602f864905a6 0x6e40e68e1716e5)) (q (w 0x170416f8245056e 0x19f60ed867d0d07 0x195c27082011a95 0x90443d887710c2) (w 0x2b1c2ed887f0f0a 0x19f45738c47195a 0x8e40ae816502c6 0x17c2b882d30c92))))) (q (q (q (q (w 0x8e604d8b0080bf 0x17a120c42f1ab5 0xfac566405f8512 0x217c42d87a110ba) (w 0x209a169c287109e 0xb6c08745719a7a 0x192607187d48bb7 0x19f672d87350149)) (q (w 0x1a96189827f0c81 0x1b063368acd1b69 0x1f54367c03918f1 0x1b463f98795111e) (w 0x1e4444586cf0fa1 0x115421446d58fde 0x1b861c58dba8853 0x29ba169c28905a5))) (q (q (w 0x2212396c84f1a7e 0x15449b47398636 0x17142298a5e91bb 0x240e22c87c091cb) (w 0x1cb2487c5a51d65 0x169465285ff0c9e 0xa1c0f781790766 0x17c13f82850626)) (q (w 0xb4c1428e4505a6 0x17c169827f098a 0x14ec32742d38512 0x3a2c19e89688767) (w 0xcf62888a830a0a 0x13a4273837d12d5 0x16d45b685970b2a 0x34f43be882f0c6a)))) (q (q (q (w 0x1e7441a88371062 0x193e474874b104e 0x138427385950679 0x19b44778db509d2) (w 0x2c9438d88e90e5e 0x2db249bc5fd12e6 0xfac25c87b506d6 0x39c249cc93707b6)) (q (w 0x22e44518511098e 0x23a439789091272 0x263a263cb250e36 0x22ac3d6889d07d6) (w 0x144459044c7898e 0x21fc43b88791273 0x23a439784c71102 0x24bc1628cf0898f))) (q (q (w 0x19b2497c5111ce2 0x14ec44083eb182e 0x1ed43ca803d10e2 0x23a43ad872f125e) (w 0x7842618b250e36 0x24240bd85fd12e6 0x25a41d98ac092d3 0xece2fe897303c2)) (q (w 0x5c4052837d0d61 0x165c2ca84e909ce 0x1eb41f586350cda 0x22ac45688790f1a) (w 0x1cbc13484c70766 0xc8a052c8e90e96 0xf2c35584c90656 0xf401a819902e2)))))))) (q (q (q (q (q (q (w 0x24243368597011e 0xfac31a8a9103c2 0x21ec3d780d70f1e 0x193c05288b11166) (w 0x1d2c4c389731346 0x1dac2fe891d0cbe 0x37d43d140a591d2 0x2ca206bc7730f56)) (q (w 0x31041c8437d86f2 0x36640df8215014a 0x37ec42981ef0ade 0xa1402f8313050e) (w 0xa14352804b05a6 0xece185839180be 0x193e1698dfb1045 0x224c6a28969126d))) (q (q (w 0x29613480a51132 0x22644498d450e65 0x2c1a263c4c71122 0x165c2ca867d06d6) (w 0x24bc43c87ad0c6a 0x23a43ad874b0e5e 0x12fa2cacb250e36 0x130c2ca467d95aa)) (q (w 0x4ec3f944c7898e 0x78456d80d5005a 0x22043da87d5055a 0x294263867c8b2b) (w 0x6fc2b7804b04d2 0x3664177859503aa 0x25742fe8973050a 0xb4c6fd864f164a)))) (q (q (q (w 0xe4415c83b3050e 0x2fa465d40a580be 0x29415681e101aa 0xa1415c8d9905de) (w 0x17f44b98b2512ba 0xe4402f8dfb0c9e 0xb1462a40a585a6 0x215c2888a69055a)) (q (w 0x2c944ae88e90eb6 0xab412a8c54858b 0x22043da863514d2 0x7ec0fa885d058a) (w 0xa1c15c856f04d2 0x2c944ae88e90e96 0x29442c82d30722 0x231c33640a58c9e))) (q (q (w 0x1de405241f59a8a 0x17fc71a40a585a6 0x14a453489f30456 0xb162ff8b5283f7) (w 0xae40fd81d713e6 0x29414282d315ce 0x7ee1c8830b0c9e 0x146c50b83310ed9)) (q (w 0x1b1c4b981e11872 0xfac3d643318bfa 0x7e43b943b390f2 0x1d450b867907d6) (w 0x29a419882551872 0xf6c25a842f0766 0x12fc26f866d0b5e 0x5e40df88c303e2))))) (q (q (q (q (w 0x1b846dd836b070a 0x2bfc29785cb10a6 0x2c943a5895d03f6 0x15bc025826911d2) (w 0x17c1428df90572 0x193c16980a515ce 0x2961c8828704fe 0x7ee13f82df1451)) (q (w 0x17c05282851046 0xcc6143872c84ab 0x2184128839f0cf1 0x2cdc5958c390832) (w 0x16bc09d819901aa 0xb4560851b195e 0x23a43a581e11212 0x17f44b98b25138a))) (q (q (w 0x22ac1d988ee8333 0x25b421784530332 0x34e40bc81bf042a 0x9a442982550662) (w 0xa1413f856f0096 0x32942c581ef050e 0xb4c2e0805f0626 0x9fc1428da9014a)) (q (w 0x35c3d74199814a 0x1f2c071888481af 0x219c65187a284ab 0xdf2198c86b10de) (w 0x22c445187931582 0xe4431a80d68723 0x381443b40d78662 0x1b1c06b887f10f6)))) (q (q (q (w 0x23a42fe872f0e96 0x76c111892d0b16 0xc4c14389d103de 0x311c620805f04fe) (w 0xa1405282d30332 0x29413f82851b52 0x17c052827f098a 0x29606e8b9880bf)) (q (w 0x23d4478874b1219 0x25c206bcd4d11d2 0x35c0ad88e90dea 0x217442982871a9a) (w 0x63c29e8dac81af 0x1fe414280d70333 0x1b046e340d780be 0xfac3d542238cda))) (q (q (w 0x16343da42d390ee 0x16bc6e883eb0f62 0x2e0c11182d309c2 0x35c0b188e90e96) (w 0x36c56140d790ba 0xcc61ef888085a7 0x1fc43e9809b1241 0xe4643f87b3106a)) (q (w 0x17c06b81990ff1 0xf145a040d7850a 0x1e643d88b010976 0x1f3a1e2c3eb0f2e) (w 0xf7e3d787ed0472 0x1ebc65d8b970fd9 0x37143fc44bf90f6 0x9fc62b89f2898b)))))) (q (q (q (q (w 0x131e14282110a66 0x146e02f80d70ff2 0x16562978acb0ff1 0x35e06b805f0a36) (w 0x34f41f582c90f2d 0x1f1416488268a37 0x7346d3451b8a36 0x369401d86728c9f)) (q (w 0x1fcc3ca87b510e2 0x22043da83eb1102 0x8141048d988cfb 0x1b0610481988d57) (w 0x1aae02f86ab0ff1 0x36c2111c22311e5 0x5e206bc0d70d56 0x1fe410886ab954a))) (q (q (w 0x85c66346e1850a 0x23f40ad87ca8e5b 0x7d46da88f5164e 0x21646a6866d09c2) (w 0x1ad40ad87928edb 0x22644588acf1246 0x353447486f50eda 0x2eac1208a7e8d6b)) (q (w 0x1db629c8c3e8483 0xcc41ed851b0481 0xcc64c784e10766 0x1eac3e582390fd1) (w 0x20c228dc877105a 0x1fc21efc87b07be 0x1ecc41a87d30472 0xf7c198823990fe)))) (q (q (q (w 0x24743ad89a30a36 0x1ad40ae815311d2 0x37e43fc876d050e 0x1df2198c0d700be) (w 0x220235ac82b1246 0xcc2478c89b07c6 0xcc602f87f91b8a 0xae453f8ba70aa1)) (q (w 0x1d4c18989a10e6a 0x1ccc2da81ef0e9a 0x5c2399c4e10a22 0x2b3c7428179037e) (w 0x7d42cb84e909ce 0x9fc1428ead0b6a 0x5c66a688e90e96 0x2234437853f1b7d))) (q (q (w 0x226447a86bd06ea 0x35c02f87f902e2 0x263c45241719a9a 0x5c66a681711172) (w 0x1fb466b80491625 0x172c6df89a90a7e 0x2c9c35e87cf1112 0x21ec3d7889511ea)) (w 0x17c3fc81711166 0x5c66a6833101ae 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(4,123160269013145),(6,460557220666457442036373250070),(7,76473782579687913336307892),(8,693273021171880193123770572810),(13,67404366528360639111888943),(17,15384917838140782247947),(25,1080987064529297504),(27,100949106390483070995275783),(31,106115154477228),(37,7121267441558950232111),(38,62871780364736984255660168),(39,1080978821279375503),(40,1878064270491967514),(47,614085362764612987158837051439),(54,4612122900030191558685),(61,126033542186047456325828627),(62,8634085101539662078048),(66,4178636939805184104236678524428310),(68,76472675473257231524511897),(80,576512432504356878),(82,103668857429684919594041358),(85,86866720579599),(87,7084400972808057208860),(92,1004416526961541271),(96,1441222257891876923),(101,4722789871266356781078),(103,76171219038350535688724649),(104,136903627317398),(107,5111781311527909900381284811669598),(108,139103322226907),(111,9335178534260957520045),(112,1085497268340654256),(114,5756032705081943482384),(116,1751930493697449994),(120,14967038042),(130,708177872398634426966338822175),(132,4612109406824502353951),(133,34456525915544701768908806),(135,869298093786652817),(136,56826155070416369027842188),(137,8117288054694580748432),(141,66497856869822420693000336),(149,58491143595840572172175143684769849438),(154,113810125021279),(181,139104396091498),(184,2810231495004349469209813120190719505315397726),(191,33853465102418673146593296),(201,15436464295),(204,9150666051476381884584),(208,128108541165735),(219,91282754745888277596069918),(226,104576031436796394391986205),(238,127008559784105),(241,15503974569),(248,8892402627795620307104),(250,41210733378203052683801998240185581662),(253,9334921798841735119008),(259,9150670557827942441133),(268,15571149023),(272,240185758052304044438235201542),(273,5111781311528574055189794104524888),(274,1080969475564880016),(275,2029367054480852697110),(284,5801383229588257539697857866432606),(286,8043708210992957235217),(287,8486204883282321530908),(288,63142893891654989637939239541633957948),(293,1089973376687325334),(295,13873023527143080927348),(298,8486484144393913065499),(300,15385107008019447037972),(302,9335178535359059763379),(349,139104932847730),(354,138555110088943),(357,38689869402176441069002778),(359,8634085152673193787467),(361,10551929455767118389273),(362,122609438769182),(363,1139543212648169648),(370,9298239962829606625341),(373,14898872343),(380,864795044787683484),(382,1135011022429847708),(383,7139947984606919054668846657634321),(394,1117020816129138871),(402,122601586933790),(403,72543149884024840413495384),(408,41875712499084877746781964079815721054),(413,12765628834200420605963),(414,33618574504573571881578407503506113319570084585512),(415,15839617247),(419,12013895848),(423,76171219038350535755800752),(430,71939314456293443741540518),(432,13960339598),(433,1085495067505451184),(434,596759038323855082094930026511),(446,100949475365900790123339790),(449,133606435250349),(455,139104932995265),(456,5030567476263308893749237330673758),(457,1360217944852127758),(459,38689205319406831834226713),(460,34759974995184208725999622),(464,12618090908207934595091),(466,8486430102296889712670),(467,166037464145967),(471,61479310120983581885907971940762877992),(473,8634040080387332194393),(474,132505043869838),(476,130857387286697),(479,9150593984537166274649),(480,94909938199734971667824669),(482,267913531156577724585854082879939564734150456843624507),(491,122060220317785),(495,5801363422547628973613459480379486),(499,75566829388531830493003864),(509,37783396492988639789719581),(519,13355960682153648021583),(531,15906382007),(532,1013431976647418013),(546,8265010640363866275887),(547,9335056924972833734824),(548,1837521980522823709),(550,9335169527058481504439),(551,108203104088588605979025455),(559,13208332681419566997542),(563,316947410253454002462005059606),(564,284755528881373902947058376729),(565,1585333595798102089),(566,133605629599925),(567,827014676888993628745944915982),(568,856689267197407851383156326406),(570,129207314800782),(571,15090724729618677604366),(586,79171347423311),(587,576504186167091222),(591,1835103),(606,12953460889),(607,4868308199434095530357659320320094),(608,122114716163302961300955206),(610,15503646766),(611,9150670554526924595375),(614,626472622208496606211439255726),(616,8633945489401927565418),(618,127558852665510),(621,129208187412646),(629,14966579278),(630,297140370178357800864439525423),(633,1121524415823511724),(635,9298280542513844240600),(639,69288605738238080202272175032671887442),(650,16912490593),(651,15503974566),(652,1085473625619144864),(653,5801338663746843266007961497813086),(675,9335137974922383786144),(679,32342160285471891861512206),(686,963870386016215063),(688,130307833077937),(696,9150548933144977547322),(699,35063091988392191936053318),(711,13872528070710057959509),(714,132506654793774),(716,36272091640008665385730100),(723,132506923548859),(749,869297544030838929),(756,1139548710609158337),(766,28455207006),(781,213856219643910),(782,2941243),(783,216055242899462),(784,1071983717122425000),(785,15680065743320135073803),(786,222652312666118),(787,224851335921670),(788,224853617901608),(789,131404592832607),(790,3449143),(791,14631485535),(792,750253929316245109633720696846),(793,3547451),(794,13872528070710125060121),(795,56831352556529929865878990329846833225),(796,216057524879400),(797,37221649666865500105352688882984149006),(798,1085491220019667089),(800,1085473625149415592),(802,3449113),(803,8043618117555973234715),(804,9297861642867312123931),(805,1139532766213791901),(806,3416349),(807,74962292971006037413175463),(808,3023135),(812,4722789853672291672078),(813,3547423),(814,6604510890821396422682),(815,28992077918),(816,133605629575350),(817,3187015),(818,106114953126063),(820,8043618171433854951451),(821,8043428987816060264527),(822,576527279736995928),(825,3247018808625449869326),(827,3547439),(828,34456378341592113233592338),(830,5111736737223424341354503776206969),(831,207996898847108949220239237138),(832,218258695880776),(833,42041764571655599420692695206493143196),(835,2698703255055190012539763106725090263109599279),(838,3547447),(839,864791196027125912),(840,134706416238771),(844,1126030764498436270),(845,7896026205551489368087),(846,1288077325875011610),(849,100616858042521),(850,8892199941622461694112),(851,596758433196655324194147631256),(852,3547457),(853,869291496649851040),(854,1414199006430748701),(855,3318099),(856,222656742391880),(857,32342160285471893740576790),(858,871577494365643508657777475642),(859,224306009833544),(860,15101255830),(861,179775788908616),(862,68725987041368),(863,5801279225698446278381651045605423),(864,74962256293700018493595823),(867,3481935),(868,14362591327),(870,9298285045013825806508),(871,10551947463568558104593),(872,708177872841365309530366246959),(873,38219077798237607465094493431413473327),(874,708174850526816272957429399599),(875,2810177),(876,576504185093308433),(878,3514711),(880,8892199938872944361518),(881,8855419025868774957083),(882,3383643),(883,2842911),(884,3039579),(886,3514715),(889,563003285842821151),(891,14056995498251604688984),(893,4169450606599229603919),(894,316940156329556390618482655263),(896,100949254004974105169363023),(898,16644055137),(899,36574286196931022469922886),(900,108202661326189092844003375),(901,3449191),(902,3481959),(905,76473708765686720051503283),(906,33853797224871843798024232),(907,136902151143596),(908,1860055373164929122),(909,3416427),(911,233653469536330),(916,63140926257732844179407098236942032968),(917,37480832969660159670714408),(918,132504104575136),(920,37783212016548400826384464),(921,306291020220628881540092399528546866618456),(922,3481969),(923,76171477306280565729444048),(924,8486484108109022879815),(925,13688047119174080364604),(926,71939609239359768370798614),(927,35063092006408789468790858),(928,28412708595820634847961102),(931,8892402627797768069296),(932,63145348290971402350547985950191345693),(935,38690090862204860700000344),(936,1441222253865295901),(938,7707939646129764596837884078243900),(939,14056963983500848717912),(940,36573880323514957748928556),(942,4612231017210527318076),(943,75565907353110007013163164),(945,9150422813660022513722),(946,576512433712496688),(947,309521584070648513799190675530),(948,4722929496601989464156),(949,28186771550),(950,133606435176623),(951,38689869442725882091987023),(952,9335137991417541386413),(956,138555110088939),(988,113260301246479),(991,8855401009271242760281),(1003,11142617133720371707918),(1018,6715398548333900587023),(1019,100949475365906288218857546),(1021,8818327372738400362545),(1023,3357573160184586690577),(1024,1080959577744744497),(1031,9150589446846235230297),(1040,8265123232005697019962),(1058,86446239585475346231975958),(1060,69292378575947752997978706248991203359),(1117,8264925050529462878257),(1118,1360113478899326993),(1119,3383583),(1120,2629919),(1121,1085473624679514269),(1122,2941231),(1123,9150621011627119288416),(1124,9150621011629736509529),(1125,126039814970833213850878072),(1126,9150666047626010296409),(1127,2941215),(1128,623996742166805838953096601774),(1129,10551974489564368805902),(1130,3449209),(1131,4464621029226359300143),(1132,1441214009541402641),(1133,157783140196366),(1134,68009678281171655678148752),(1135,34759975017706601956188174),(1136,36574175471427285135523865),(1137,13872496542763753201752),(1138,9335169527061367496923),(1139,136355549864143),(1140,27717009502),(1141,38690090808156164995727385),(1142,4722789854223926706202),(1143,576527280542302296),(1144,9298167937122211668057),(1146,576514084926324816),(1147,86744375574962615928217629),(1148,137451504312474),(1149,708167595791243879978815971350),(1151,38689869460746878073749542),(1152,100617260703894),(1153,139103322218524),(1154,9298140877039728304144),(1155,136355549921511),(1156,576512432571539494),(1157,15906078861),(1159,42041866003510659377670677153174659232),(1160,1360143716006101039),(1161,8855148803289835233310),(1162,37783101309046963883597838),(1163,202863116935206),(1164,139103993389278),(1165,8855419025868775497821),(1166,28723642462),(1167,19261292638),(1169,12987016787982040104977),(1170,316949224343168704206558650393),(1171,1288079525166702606),(1172,38689205292383034577305622),(1173,226507985788976),(1175,4237642543515028428393852329292736487647207468),(1176,12483739827),(1177,139105000128685),(1178,38688024574646132423393306),(1179,2810231493340745413650500539255742415770091567),(1180,111225787635561995961163824),(1181,1139543212648366288),(1182,139104933011634),(1183,1139548160853393643),(1184,108202698242195238399959087),(1185,138554572284001),(1186,106114416181401),(1187,133605361139894),(1188,3514721),(1189,2892097),(1190,86447494243346119557873678),(1191,3514703),(1192,9150620988537844391975),(1193,869297544232173721),(1194,563013731270271036),(1195,38689205310399632647012378),(1196,86322065391674),(1197,2842939),(1198,3416379),(1199,2580767),(1200,1080963428250927248),(1201,1008926176184377434),(1202,37783211917454912755327005),(1203,7600896314764337471503),(1205,3099395317540793450536),(1206,9335178522163108225184),(1207,12953419929),(1209,3481903),(1210,8929260061856581927062),(1211,14362984543),(1212,3383607),(1213,38690090862208706373009430),(1214,544999332492353596),(1215,28715198242080483931635737),(1216,1085473625619226784),(1217,2810167),(1218,157783609884694),(1219,3449175),(1220,2810143),(1221,28413003779752411055472662),(1222,3383639),(1223,4722911480553876996184),(1224,10588949044705714552854),(1225,20335034462),(1226,8855274904080005603375),(1227,139104530317534),(1228,869298093920985248),(1229,1139516820342284448),(1230,8855364976073895190575),(1231,2892119),(1232,3416445),(1233,3514655),(1234,128105185640615),(1235,576514084926357584),(1237,9335178507319298637978),(1238,9298028306845622304814),(1239,213310893555784),(1240,106114953085081),(1241,9334921794992907550880),(1242,139104194748638),(1243,623996742129952889802278764638),(1244,102815008776282),(1245,18136064257745605194104854),(1246,139104194642139),(1247,137454457462991),(1248,2892111),(1249,53330676514847),(1250,3416411),(1251,1134993976173994014),(1252,47758325835441285238325307),(1253,8929260079443331440723),(1254,2744607),(1255,2951834874649078087697),(1257,138555109933185),(1258,1117015863494451230),(1259,594277111070184268960577077336),(1260,14967037982),(1261,9298275989428407902297),(1262,1117015865105063990),(1263,1139543209829310624),(1264,1134992872366907451),(1265,8929206021953145167936),(1266,1085498366040080557),(1267,1117005967889727583),(1268,594267439737468380210417491995),(1269,8929278060856559296542),(1270,8265123215508995563547),(1271,1117019166458519654),(1272,28411527860064937010446350),(1273,74962293218737005958398120),(1274,576512431430483982),(1275,136355549806721),(1276,1135030266030686301),(1277,1414199006430732314),(1278,136351657074840),(1279,1441222253865197585),(1280,16309280946),(1281,3449203),(1282,3039547),(1283,7896044218846057586715),(1284,76171219038350535755694252),(1285,106115489964192),(1286,16980517099),(1287,9298163401634934923350),(1288,8191322730068637335705),(1289,711652309847171095),(1290,3468199575932683599886),(1292,5801279234161443803774831741747231),(1293,10551947485560401289245),(1294,7896044216647773003834),(1295,247725470450499598),(1296,170977212547086),(1297,9224425981983864504474),(1299,1918659564040838266886),(1302,3416435),(1303,38690090862199910280085526),(1304,113811198697502),(1305,138555110080629),(1306,79167991570447),(1307,13651153631026661179442),(1308,15704998065),(1309,2213875028714106175502),(1310,8781704123664878059662),(1311,9298086840441269624910),(1312,7895909108658951888924),(1313,132506051018959),(1314,132506051010641),(1315,37783396492990289191338013),(1316,139105000104171),(1317,72846562344933164710232208),(1318,1589841045326987352),(1319,13872528070709923864664),(1320,1139548159443116093),(1321,109416420733248415315361820),(1322,111829918476942290041921591),(1324,8043744286519219970071),(1325,3481963),(1326,1139548160517701813),(1327,9335178537559559864540),(1328,11585073225236054728730),(1329,16711688364),(1330,62481180355098414519875576839157907504),(1331,138555110088891),(1332,576512433376944178),(1333,129208120230075),(1334,129207516127419),(1335,9150666050922934419544),(1336,8264825944947636494359),(1337,1085491220020134095),(1338,1693481561586868312),(1339,9335178535359059861691),(1340,1080943079768596527),(1341,130857387344046),(1342,170435509936150),(1343,14020088508102268911676),(1344,133605361377434),(1345,13577366650333239574576),(1346,127008023109774),(1347,1085494518219399313),(1348,9150670558927857172688),(1349,8302034753246813479069),(1350,53332622712880),(1351,1135044561158914283),(1352,1072111388281060945742524710959),(1353,1135044011537268952),(1354,5801279234161443803742943219802134),(1355,1035928531555958934),(1356,13892968607),(1357,1085498367181308111),(1358,132506252460239),(1359,130857723322555),(1360,25995004526041467670028294),(1361,1094477526070509718),(1362,106115020226720),(1363,12081045676),(1364,16443121836),(1365,74962440590001220902715544),(1366,1139548159779520731),(1367,995415377369866427),(1368,14631419999),(1369,74960522106096258303393944),(1370,136904298971351),(1371,1139548159779496031),(1372,137453719216223),(1373,1139544861244612796),(1374,136905573990569),(1375,138555110088923),(1376,9150512881256066572303),(1377,1288077324264357913),(1379,16308986039),(1380,2914918868503522131982),(1381,130857387352239),(1382,563016481593081944),(1383,576514084926357592),(1384,4722789871818260496410),(1385,4722848418613416312911),(1387,27506161805062804009533446),(1388,157783945601050),(1390,3468235611326772330510),(1391,4722875442960160981071),(1392,9224358428539813773471),(1393,15101321294),(1394,73148498557335158211854495),(1395,133606837936350),(1396,16175079631),(1397,9187564047074940551344),(1398,9298140900131283918875),(1399,14429134871),(1400,1288079525166702614),(1401,27506272503542194532073478),(1402,931027632500577751654766149697),(1403,104576031414278396255133725),(1404,9298244511517399384272),(1405,106114483200145),(1406,869293695404581009),(1407,137455128600798),(1408,10551960980964509982742),(1409,138554573168781),(1410,133606636503227),(1411,62870636630567371377090700),(1412,14430101654),(1413,16376553691),(1414,14020088509750865256508),(1415,287236849347507371761057022026),(1416,8191070525190499868814),(1418,137455261884467),(1419,391843407506694170),(1420,225330477396380492665574211590),(1421,13577312604388730871887),(1422,137451906785375),(1423,3247018808627060531226),(1424,13577348635934797389872),(1425,133606636478679),(1426,27918336094),(1428,12322888959833724805134),(1429,576512433309761562),(1430,12322906976431257542726),(1431,1932094270001618958),(1432,576512433041326102),(1433,4722789869067065245721),(1434,1004403333962997902),(1435,12765628834750780792858),(1436,1950088878576943126),(1437,14899929177),(1438,1121520017039089872),(1439,1842040971433844776),(1440,13208413754460270772294),(1441,8227950487142316875806),(1442,136905171460265),(1443,100949106358957323512569887),(1444,1414180314733232159),(1445,12765561280205473407007),(1446,316941969902780279295553617942),(1447,1117015867790123191),(1448,9335106446426121814170),(1449,138555244347635),(1450,1396163716932059167),(1451,14497275927),(1452,76473782579687914745594029),(1453,1121528814205984976),(1454,391843407506694158),(1455,1288072926217846801),(1456,11208425609),(1457,10551974509357457203214),(1458,10551929466763308425241),(1459,104576695564619044209549341),(1460,16376553695),(1461,10551947470166701629457),(1463,186368428949510),(1464,10551947485558790660121),(1465,1139540462862344379),(1466,16778674290),(1467,100948885029553636389298190),(1468,999917878961954969),(1469,16779206773),(1470,576512431430516758),(1471,106114684551229),(1472,1508769654561849426),(1474,238052857880636),(1475,316950433268988321034756644893),(1476,117655865139289),(1477,2941275),(1478,2170475350252355925755882562535503),(1479,15704899753),(1480,842273746773565590),(1481,1085498366040080493),(1482,38689205305894383349358621),(1485,137454927306861),(1486,126451555590243),(1487,12618009843415447429145),(1488,225331384385924658206408327174),(1489,4464503924087350042638),(1490,103674724210476610006745153),(1492,999887088877944855),(1493,4612194984016132948048),(1494,137454725898447),(1495,138555110088927),(1496,12765709898993713274909),(1497,136345952133207),(1498,1126003273485410331),(1499,66497856865312223794495628),(1500,34457559077345613054541842),(1501,179771359182854),(1503,114852675792886373922201692),(1504,1085473625686147217),(1505,15772483815),(1506,103375480398456633684475911),(1507,1139548160987144370),(1509,316950433269001833483577524284),(1510,10551960991960700018710),(1511,114852565094406983399596124),(1512,16711606444),(1513,76472749431352715989729368),(1515,563001634830377008),(1516,103367400792108542938767439),(1518,15704924334),(1519,1135039063466533051),(1521,6490997546394393807916254056087617),(1522,2170450587824128617940058913292302),(1527,1139548160517701805),(1528,139103993299117),(1529,1139547609687875765),(1532,9335178530961013186717),(1533,1139539913106366621),(1534,1121528814340243625),(1535,1139547611097555113),(1536,1085498367919128657),(1538,10551960978765486702617),(1539,9224466514930870706330),(1540,9335178535360469106861),(1541,921139219441970303187357958226),(1544,6937391252185562137352696987500616),(1545,619043468453849145890615033916),(1546,1288077325875011598),(1548,1085498367650955433),(1549,10551947485560669921311),(1550,103916332564659),(1551,869298093987979421),(1552,136905372844263),(1553,1666430276136091730),(1555,13357037046313148792906),(1556,12618090910408166268950),(1557,12618090910408166268998),(1558,4612122917624323760145),(1559,28413151371721600211050522),(1560,1135039063265075407),(1561,27808651491856697866313753),(1562,3468235611326772355086),(1563,9335178534810377748661),(1564,576512433376944154),(1565,238047958712342),(1566,1139548160517439669),(1567,133606636609758),(1569,8191178615430451503246),(1572,104575551798932480008347677),(1573,14497276111),(1577,114852675792881974466011165),(1579,15906275496),(1581,1441220608355999797),(1584,1441222253865295925),(1585,1819489987075645487),(1586,1126021967331680415),(1589,1013412731167154318),(1592,596758433233548811791408177292),(1593,8892402629995650326701),(1594,133605629583541),(1595,1414199008578461725),(1596,1288079523287638030),(1597,15973802023),(1598,233653469536354),(1600,15704998057),(1601,71939720379227113057017998),(1602,15772377295),(1603,137455262449846),(1604,137455397134517),(1605,1744495223417501312228328409800719),(1606,1121518367435595926),(1607,11806492703664504176669),(1609,86864572850191),(1610,137451437211762),(1611,122060488786013),(1612,1878064824006098994),(1613,139103993315535),(1614,1396179110363324454),(1615,1126032413765877934),(1618,76473782561672416254722225),(1620,8486511180284925698087),(1621,14630510679),(1622,139103993340111),(1623,927828394320977935),(1624,4722789851473268383758),(1625,111225898279992691517685777),(1627,1135039063265108155),(1631,12322934001327489499150),(1632,563001634830377010),(1633,7600923336362504347663),(1634,15705022650),(1635,106114684657824),(1636,102816418226344),(1638,1135044561695826098),(1639,8781474434036165386382),(1640,1076490618774347948),(1642,9335169526511208620205),(1643,1080977169931051089),(1645,9150670557278186635437),(1646,14429708438),(1647,9150287705671201398812),(1649,122060220588191),(1650,14429905055),(1653,14429708342),(1654,123159933321309),(1655,15436529831),(1658,96217938911248),(1659,118210050646106),(1660,38690238350585758518755354),(1661,9224462011331243327642),(1662,1135026963334570077),(1665,12081045672),(1666,1474737),(1667,9224241334949501993114),(1668,27506272503543844001349638),(1669,626473226745220408669849903276),(1670,9335133471323024957615),(1671,869298644482097320),(1672,869298093920878735),(1673,12550791274),(1674,76473782561672416254722220),(1676,8191327264456268038296),(1677,1585329197751697487),(1679,111225640025577860217970735),(1680,1121528814205984944),(1681,9335178522162772738216),(1683,9150670557826466054312),(1684,1139547610761617589),(1687,9335178535359059763357),(1688,16108036313),(1689,9298140884736309698590),(1691,264946977058585738129508089873),(1693,8302034751047790502047),(1694,9150422813659485626426),(1695,136349643120727),(1696,9150404799260976144438),(1697,15101321246),(1698,1008923974476701785),(1699,1117015863091470423),(1700,16309248178),(1702,1117015867252736089),(1703,9298212923638247186507),(1704,7896134288640320413774),(1705,14899396694),(1706,123708011454494),(1710,139103993315503),(1712,8892344068353730928655),(1713,118209782210646),(1714,76171514199768713148104873),(1715,842273747646120104),(1716,11745353806),(1719,3468204084480113328142),(1721,14698610903),(1722,139104194642107),(1723,139104396075230),(1724,16980582643),(1725,15503843494),(1726,175928370536508),(1728,16712081639),(1729,127007486034094),(1730,436900847076180033),(1731,175929444278319),(1732,16108069098),(1734,563013731270271005),(1735,13208386729564038815782),(1736,139104396091578),(1738,7600761199081552486428),(1739,15906717882),(1740,106115154411688),(1741,12953510060),(1742,1139543212782600378),(1743,8892402628896138674352),(1745,1139543212849717435),(1746,9298194954321929101383),(1747,74962293209700666021634215),(1748,1139516821281865896),(1749,9298285036216658911388),(1751,15503581350),(1753,515040184581728114637553205393),(1754,9298276032309361516649),(1759,133606636503259),(1760,8191178615430451511449),(1761,8265069165717538734161),(1762,15503646895),(1765,12282224726),(1766,846824135148410040490903928854),(1767,104576031423285595711594522),(1768,9298249001915302977622),(1769,126451958292585),(1770,1630361895557619791),(1771,139104529850546),(1772,106115422937263),(1773,71938687118358557056286864),(1774,1013431976379162785),(1775,72845492303137862524829848),(1776,106115557187752),(1777,15704957102),(1778,9335115474518849102011),(1779,137455128641771),(1780,1121531013698519208),(1782,137454054768859),(1783,137453853433949),(1784,1071985918629044411),(1788,1135043461848195255),(1791,9150566931049000927325),(1795,137454054662319),(1796,137453652009114),(1797,137454457438383),(1798,1841989291971141638),(1799,15089576277628300705802),(1800,11843372707404541722672),(1802,76473708765686720051503284),(1803,9335065932719830827163),(1805,103367622207080622914215958),(1806,76473561182725831608721580),(1807,5132063722038993922395282962079916),(1808,76473413581743947922235564),(1810,16175136999),(1811,130857387352233),(1813,137454927175895),(1814,137454927143119),(1815,138005421367527),(1816,1396179110363324438),(1817,1139513522210095258),(1820,8486430115490425069607),(1822,137454926905518),(1823,981870484633411611),(1824,86446239585475346231975950),(1825,284758551638698843234070356047),(1826,139101174472872),(1827,8265123242997524987979),(1828,711654509138894875),(1829,1139544861982597307),(1830,136902151078056),(1831,6862891406993494630427),(1832,1121528813870096557),(1833,7896044219949998620695),(1834,1085495067438088337),(1835,14698602646),(1837,233104854622302),(1839,1396163716931960863),(1840,86441664356074460052430873),(1841,869298093987979409),(1842,139104529899701),(1843,14899929111),(1844,8781695137355739742304),(1845,1062225701984066208323351543830),(1846,38689094508313807369191441),(1849,869298093920878737),(1851,869298093786661009),(1854,6936696433977169379421),(1857,1013416029702013070),(1858,1824026575072108616),(1859,1837537373954220104),(1860,129204697292968),(1863,8191142586633432547473),(1869,8892402629996791070865),(1873,68010121003036021777203342),(1874,202868284858462),(1876,1139548159443697837),(1877,720663361889615895),(1878,74961665921305922442829940),(1879,1139547611231649980),(1880,136901278662809),(1882,1139531664621781173),(1885,1004420375318806606),(1886,1139533316036722861),(1888,12282331289),(1890,1085495067438227601),(1894,136902151209120),(1896,139103120883931),(1899,139105000063157),(1900,13651108587333000773682),(1903,4722884455657577889866),(1904,4612194976866689835055),(1905,10551947481162623344671),(1908,1288129559590002702),(1910,1360130522537648145),(1914,4722911482202741784663),(1916,9298276025712023183453),(1924,15033958529),(1928,4722789864667407892497),(1932,626473226007251566529195868316),(1933,16711516313),(1938,25390246441295828341678090),(1940,67405658070711260083896476),(1945,576512433712390161),(1949,76473265958251212253388978),(1950,9335119933581074186256),(1954,38689869460740830558609487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1951303 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xecc25c836b1755 0x2154270898f07b6 0x36d41f5866c89cf 0x217427388810f6a) (w 0x35c02f87f90eda 0x26620b8c1710662 0x139e0bc82ef85de 0xc4a0b8c17110b1)) (q (w 0x5c2274c6c1198a 0x1db419884e9050e 0x35c02f8df90ff2 0x6ec0e6820682e3) (w 0x2b9c02f8df90ff2 0x17c2ca80d702e2 0x88c42e40d782e2 0x5c606b83cf07b6))) (q (q (w 0x53c0a988bb1129 0xcc673389f4840f 0x338c06b4595995e 0x227c100878a8b2f) (w 0x5c653381708b6b 0x2162360c0dd17c9 0x7bc42a88571272 0x28cc6e985ae8e9b)) (q (w 0x1d4e474874b10b2 0x26b442c8ea50e99 0x12ec63e474d83b6 0xf6c1e780d68edb) (w 0x335a479c9b70446 0x1f444d48fd8a7e 0x155c1ed836b0972 0x1cbc270898f1642)))) (q (q (q (w 0x5bc19e490d91d2 0x24dc49783f907e2 0x2294416889d0f56 0x1cbc3ad871b121a) (w 0x197c4748b250cee 0x9a43a687f90096 0x9fc479856f02e2 0x5be18881ef050e)) (q (w 0x1f220b8c1711045 0xe043b9433d99be 0x16c493438187ee 0x220c3c487e700b7) (w 0xe060ad81450702 0xe044fc8c530679 0x1dd402d87b6867b 0x5940ae82c90f8e))) (q (q (w 0x144419e81530482 0x214a02dc3db1756 0x12e415c8a7f0926 0x162c585805b0626) (w 0xf6c1b585530b5e 0x1cd432d874b0eb6 0x197c474898f1756 0x23cc28881711cb6)) (q (w 0x215c270816f050e 0x217442c885510be 0x5be0d787f880b7 0x217402d87790ea5) (w 0x5c606d86d880b7 0x906582853d11a1 0xcf616480db0555 0x13ec1ec827909b1))))) (q (q (q (q (w 0x2dfc61c4381850a 0x35c1c0805a8e9b 0xe061ff8b7880b7 0x1f9a3a9c3d711dd) (w 0x226a3bcc7f90096 0x59a468c8050096 0xd8a479c597050e 0x2b32486cddf09f2)) (q (w 0x24342ca492187ae 0x58c3ef82850622 0x35c47981530ff2 0x23c490459580b6) (w 0x1e2444b803913ea 0x23443fc87790096 0x35c2ca815d028a 0xf4c04784968b2b))) (q (q (w 0x2b3448683db10ca 0x1de40258897050a 0x53c0af88d10ff2 0x16540b2821f02b6) (w 0x26042cac05b01ae 0x2dac3c4477980b6 0x208c35687c091e7 0x2b943ef865f0c66)) (q (w 0x21c2356c77901ae 0x11c18a87951d8a 0x1f5406d81270072 0x268c3ef86ad106e) (w 0x1fe4572805b123a 0x366218ac0d70ef2 0xa1418a86ad9186 0xc5642e805b0b2a)))) (q (q (q (w 0x234444b858d0ea5 0x165602580b502a6 0x1f9c4f68e6716f9 0xd9629783648ea7) (w 0x1b54368858d049d 0x23a448e874b1346 0x16543a981650a5e 0xc540258aff0ba6)) (q (w 0xcc2127c0d700b6 0x5143f387890072 0x12c127815d02b6 0x20aa127c0d70ff2) (w 0x1f2416480db1872 0x12c41588d10fce 0x14bc1c945958ff2 0x5941b2865f0cee))) (q (q (w 0x16c18a85970b2a 0x214a127c24f0ff2 0x1fe4025824f02ba 0x2d9c574886e849f) (w 0x223463c8653138a 0x1f4c2d385d31156 0x49c46586528727 0xd941c9883501b6)) (q (w 0x54c0b287d30fe2 0x200c025889902ba 0xc5457f824f1172 0xd94198424f80b6) (w 0x76417e43318fbe 0x87c1c58b070ad2 0xcc40ecc52f1782 0xa144c085950702)))))) (q (q (q (q (q (w 0x35c18a824f19c6 0x93c14286ad00b6 0x220a127c7f900b6 0x30e411580e31a92) (w 0x23443e482c914d2 0xc563fc804b1056 0x1fcc3f282c91391 0x1df2198c7db0f6e)) (q (w 0xe4e41487bd0d9e 0x3584657831106c5 0x268c27c83931c82 0xa140a98165123a) (w 0x2afc0a9833100b6 0x93c6fc87f9062a 0x2dac72b888286c7 0x24744fa89a3011e))) (q (q (w 0x20ac3f387890072 0xd8c0ae815b028a 0x93c6fc87f90096 0x27ec3ba436381ae) (w 0xe4c7208039023e 0x268c31986d111f6 0xcc6198891d0cbe 0xe2c69381d705f9)) (q (w 0xc541988bc1043e 0xa146728abf0ff2 0x93c02d8df906c6 0x7bc3a6431581ae) (w 0x2d409c8a9101aa 0x1ab418a43318cbe 0xc5602d8363050a 0x38c6178b091c8d)))) (q (q (q (w 0x224c44189f90592 0x51441588d10f92 0x1fe402580b502a6 0x268c54388f286c7) (w 0x31dc61786971c8e 0x220c4fc89ed0592 0x23443f387c91126 0x16563fc804b1056)) (q (w 0x2ba435f459786c6 0x1a5c61789a3066a 0xb241e08e490882 0x1edc3f987eb0fca) (w 0x2ba441243c18fb6 0xe4c32989c516ce 0x20dc41487bd105e 0x199c00081868b4f))) (q (q (w 0x9440cb86390cf2 0x2d2415681e50382 0x27ec3e3400183c2 0x25cc71f8001111e) (w 0x3904329865712ba 0x61e1b283c10b4e 0x15bc134859702ca 0x2b9c1b187f90986)) (q (w 0x25744b98000832f 0x2dac1b2c6530cae 0x220c3c480ed0072 0x5740ad882b0fce) (w 0x15bc1348363032e 0x1fe402584c315ce 0xe040ec8186832f 0x130c2b782690b2a))))) (q (q (q (q (w 0x65c3fc8ae7019e 0x61e57f852f1b7e 0x61a0ecc0ed06c9 0x36fc0cb8ce30d5a) (w 0x14bc57f8241019e 0x35c1278ae7062a 0x16c26380d780b6 0x65e2858d96830f)) (q (w 0x35c2998acb030d 0x2b1c226805b80b6 0x378c2968da281af 0x90627086fa830f) (w 0x93e1428cd51b31 0x2d2420c85730b5d 0x1f7c4288e3f09c2 0x216442a885d10b6))) (q (q (w 0x10bc22984591046 0x18cc46a8853121e 0x247432f876b0dda 0xc4413f8ae50616) (w 0x1fe402f804b00b6 0x322c5a0430b81ae 0x32cc289832d07e2 0x263c25d81e10aae)) (q (w 0x224c3c488c71642 0x225c44888990f52 0x54c0a78207112a 0xd4c55042078ff2) (w 0xfe409380970a26 0x140c5a0850707e2 0x12ec4c780db1602 0x1e8442d87df0f82)))) (q (q (q (w 0x216442b885510ba 0x1c6c48e89a31046 0xc563b5870b164a 0x1cd4103885302ba) (w 0x1dac2fe86770e16 0xeec02582870cbe 0x81e06b87f900be 0x2b9417982870629)) (q (w 0x16c18582070626 0x35c3fc805f0776 0x57404287de840f 0xf64429808f016a) (w 0x17c1038c9b0096 0x21602d80d70ff2 0x1384397874b14c9 0x216442a885d11d2))) (q (q (w 0x170c042831303de 0x1962042c05b040e 0x21343ef87c1008e 0xbcc57288230617) (w 0x16c1038c9b010a 0x21606b87f900be 0x2ab2103c27707b1 0x338c02f42778b82)) (q (w 0xd8e2f7857e862b 0x17c2e082070b11 0x21602d80850ff2 0x275c47a88fd1379) (w 0x22540fa889886cb 0x35340a2805b06ca 0x2140a98287029e 0x16c13f82851366))))))) (q (q (q (q (q (q (w 0x263c28d4365810a 0x1e2a1c0c3df0472 0x25240fa898f1246 0x25aa0facd4d123a) (w 0x163c2c888f506f6 0x22543c784e309ca 0x19b40fa889f115e 0x35343b588d51d5a)) (q (w 0x226449187928783 0x56c1e088b107e3 0x35340bc81bf0702 0xf0648e89491346) (w 0x2440178bbb0641 0xfe45a086d9012e 0x12ec5038b011c82 0x1f143c287a51576))) (q (q (w 0xf142c5887d0fc6 0x13842b883b30b5e 0xf7c11c851b0702 0xc341e0815d02ca) (w 0x1c2c13f8287050a 0x24743b589a311aa 0xbe1b280d700b6 0xba04bca190fc1)) (q (w 0xbe02d80851aba 0x146a052c0a51c35 0xfc211cc39107ce 0x170411c815b03ea) (w 0x7d648e89491346 0x1e24432803b0c75 0x57c35a83270fce 0x24744a4830103ea)))) (q (q (q (w 0x21fc4c7887683eb 0x57c1ef41f583ea 0x247466b89a302b6 0xefc0fa889511ea) (w 0x24744d1823883eb 0x1e1450386d88473 0x12fa190c7e310c2 0x58c0ae85c10472)) (q (w 0xbc4cb853f03ea 0x16c06b808506ca 0x1dcc0b887968473 0x268c1f580970f32) (w 0xc842b8891d0722 0x5740b181650472 0xbc4cb853f03ea 0xd9404280d700b6))) (q (q (w 0x16c4cd8d98805f 0xbe042802f050a 0x21742708b3b0cd9 0xbe42c802f10aa) (w 0x219444185311379 0x2d43f3849715e2 0x11143fc4085811e 0x3600687da812f)) (q (w 0x8c4161808104b1 0x141c1a0872b0b22 0x27ac0f981f90a06 0x1fbc3f587990eee) (w 0x32bc54a87d70f6e 0x1fe42a185d7153a 0x5940b1815d02a6 0x1f2a040c71b1aee))))) (q (q (q (q (w 0x1f4a0b8c7e91602 0x5c404087f11602 0x23c4d18677001a 0xf6448e865f164a) (w 0x5940ae87f900be 0xe4c3ed400d82a6 0x20472087de8103 0x32bc0ae891d1346)) (q (w 0x9dc298815302ca 0xbc02d800d132e 0x3604b80d70ff2 0xcd40b8cae91099) (w 0x141c28788e510a2 0x215442d84bb0a06 0x38fa0f9cd7710ae 0xae417982ad04ee))) (q (q (w 0x11c0f081ef0626 0x7cc4cb8531109a 0x19dc319871b0fbe 0x208c32f8b250662) (w 0x1fe402f8097001a 0x93c01780d700b6 0x7ea006c05b005e 0x1a0c266402f850a)) (q (w 0x54c02d800d1232 0x6da06bc09702ba 0x27a40f041b79326 0x197c4d18677024e) (w 0x1fe465781b7123a 0x5940ae800d11ce 0x35e06b809702a6 0xc4a0dbc3150ff1)))) (q (q (q (w 0x7ce22c82f3121e 0xc2a0fac2f11ced 0x239c0db882303e6 0xbc3fc827f012e) (w 0x6de02d800d01ae 0x12dc18985610bed 0x39020f9c45905e6 0x1f7c428804703b2)) (q (w 0x208c0f98277109a 0x15bc2e089bf19c6 0xbc3fc805f036e 0x130c134809701ae) (w 0xbe02d800d1232 0x3401782850331 0x196c04283d8805f 0x17c025882b0cbe))) (q (q (w 0xbc2978d750ff2 0x20202fc05b001a 0x14bc54d4081923e 0x2141858080810b) (w 0x17c0a9815d02ca 0x14bc6ba87f9137a 0x151c02d800d005e 0x2b2c017805b050a)) (q (w 0x36006802f0a5e 0x215441c88d710b1 0x16e0c98aa2805f 0x1d9202fcb791079) (w 0x3a1c7428b3f18c6 0xf6c02f4081959e 0x1bdc586405f87c6 0x10dc2334085886a)))))) (q (q (q (q (q (w 0x35e059884e812f 0xf8c0c9cb4f109d 0xf8c1e9884e836f 0x35c3d041d987b6) (w 0x7661f183f703b2 0x263a0fdc53f06d1 0x8c642a8491036e 0x210c41f8dcf1075)) (q (w 0x8c611888588473 0x318433682bd0eb1 0x93e474869f1afa 0x3702118c23110b9) (w 0xc6c43642598282 0xe8c1a2867e84ef 0xb3427f87690af2 0x2c943aa88f11ba2))) (q (q (w 0x23a43ad876b1406 0x17c3cf42bd90fa 0x27e41fd405f87ee 0x1af2166c88f0f8e) (w 0x217a02fc84b00be 0xaf44d3430b8d7a 0x21f443c84350976 0xfcc47882bd90ee)) (q (w 0x17c18583e307da 0x17e248800d04d2 0x215418ac39d1db1 0x213c42b885b0456) (w 0x2d3c153805f16a2 0x17e3b58a030922 0x374421a8729134d 0xf8c1f683f311e2)))) (q (q (q (w 0x23a43ad84910616 0x17c27e852d1b46 0x12445a782310a86 0x23c415e883c80bf) (w 0xc2c1f183ed07e6 0x6cc6ba82bd8922 0x14cc134800d054e 0x12445a7823100be)) (q (w 0xc862998b0480bf 0xc840dc8d7714cd 0x173412282b70392 0x17e428823100be) (w 0x30a41e582771141 0xc861af884c84ef 0x10cc218824f1071 0x215447486f50932))) (q (q (w 0x6dc006805f1046 0xb04042405f8922 0x33540dd40858b1a 0x216c042885e849f) (w 0x24fa042c8391046 0x70c3ac43278b86 0x2f5c62d85ad0bbe 0x1a7c221858d0582)) (q (w 0xd0c474875b0e96 0x2142198c8f5159e 0x1abc31b405f80be 0x316c0fb8c630102) (w 0x23d45678bd70886 0x1b74474869f07c6 0x162c77a4081923a 0x2f8a1a1c2b90bea))))) (q (q (q (q (w 0x2f2a1b2c8e90d3e 0x325c56743818b1a 0x17e24881b700be 0x26f212ec25f04b9) (w 0x256416643918a66 0x124415e883f1116 0x341348b4f054e 0x214215ec05f0922)) (q (w 0x76415e800d010a 0x20e41688a46810b 0x3dc3e0885b10be 0x20e4198885483b3) (w 0x764411885b10be 0x12440068085036e 0xe7467c408580be 0x214442d885f109e))) (q (q (w 0x12445a78b8901aa 0xf8c1c041d980be 0x20e442782d10896 0x1f045a7885b10be) (w 0x124400681d901ee 0x37bc5e542bd80be 0x217c41c82c10b1a 0x6dc2e7882310b6)) (q (w 0x3404282bd03b2 0x12440c940858922 0x291442641d987c6 0x21540c9876f11ea) (w 0x8c4248885110b6 0x8f43c3419383b2 0x208c1a18c3883b3 0x2145e98192847b)))) (q (q (q (w 0x2b1c042c491036e 0x217c2e0823c8327 0x2b3c21780d50d7a 0x17c42783e310a2) (w 0x12445a78193010a 0x208c0408838836f 0x8f2040c40d10be 0x172c06a8acf085e)) (q (w 0x1fe4427808107c6 0x2142b781b70326 0x12445a7800d00be 0x17c1c88abe80bf) (w 0x17e11881b7010a 0x8a2040c5fb1269 0x5740f940858346 0xef41e185768327))) (q (q (w 0x1fa423c8866836f 0x1fb423c886a83e7 0x7b40d18cc88453 0xaf623289bc847b) (w 0x215a040c9e10101 0x17ec42c885f177e 0xcc609a86c8859b 0x35407a84530101)) (q (w 0x21640ff842d0846 0x127c23287f91046 0x20e402d8a970456 0x1b2454c85cb163a) (w 0x3ea02dc9770662 0x2a04040c42308aa 0x172c24f8465016a 0xcc623283d9158e)))))))) (q (q (q (q (q (q (q (w 0xd0e3ef84791099 0xe063f9847910e1 0x214202dc33100b5 0x2d4198c7df08e6) (w 0x11941ec805b0c5e 0x1df202dc05b0c5e 0x2adc24f40e581ca 0x2cec2d643918662)) (q (w 0x17ec232876111aa 0x10bc55c439389c2 0x217c2c68393059a 0xff427b42cd90b2) (w 0x216c42a82cd10ba 0xe44364805b093e 0x114c29542cd8662 0x14dc28681cd0846))) (q (q (w 0xb3424f84650686 0x11e443642cd8662 0x1fac23c88688723 0xe461c887ee8727) (w 0x17fc1d1c46506bd 0x4843288550877b 0x23c288802d01aa 0x1f7c42f8369084a)) (q (w 0xef41b583d910ae 0x17fc2fd846509c2 0x48642e85c50b9e 0x119409084ab06bd) (w 0x215442c849f0bfe 0x11941e786c9059a 0xd4442641218d92 0x12ec1ed87070ece)))) (q (q (q (w 0xe044f383cf0b1a 0x7cc11483930722 0x16c23286c90242 0x48616685c50b9e) (w 0x127c2328ab50d91 0x2ada090c3310242 0x8a624f81f38b8a 0x138425d81b70ead)) (q (w 0x216c2c685110bba 0x213c42e885710aa 0x6de2fd885f10b2 0x174c09a8d6912e9) (w 0x4841a4805b1572 0xcc638c875a859b 0x2c7441c82d114fe 0x314a1a8cc8510ae))) (q (q (w 0xd442e988230662 0x216c3e085110976 0x217c42c885710aa 0x11542178c850bf6) (w 0x16c1668331893e 0x338c4bb82290242 0x18bc02dc12108ca 0x16c65581211ac6)) (q (w 0x396072830480b7 0x16e02d8ae9093d 0x16c1a1412192ee 0x16e09083bb1b96) (w 0x48602d853b0745 0x4841a1422992ee 0x48611483bb1b96 0x1f843e1833d1049))))) (q (q (q (q (w 0x127c1c283428453 0xff462542cd8242 0x16c166849f11ce 0x245c54142cd8686) (w 0xb3616686c8867b 0xd464bb834399ca 0x1e040bd82010679 0x217c42c87f910ae)) (q (w 0xe141b584dd1532 0xaf4090849f070e 0x16c1a8853b059a 0xd4424f89bf0b9e) (w 0x16e1a1862f00b6 0xd7a090ca0514c1 0x2dc35c42bd8bfe 0x127c1ff849f00b6))) (q (q (w 0x1b2423283cf0d92 0xcf6509869a859b 0xf3a1a1c3fd10b9 0x4b4212435188ca) (w 0x12dc166846507b2 0x4b6558849f08ca 0x21521c0c05b1015 0x216442b885f0e66)) (q (w 0x4e4047873d0e6e 0x11943158b1d0842 0x12b41ed82cd0bf6 0xe4624f834308a6) (w 0x1f042c682d112f9 0x114c1ed885b10be 0x2afa1c9c49f08aa 0x173c1c843bd88a6)))) (q (q (q (w 0xef41c98839163a 0x2ac424f8343059a 0x34ea096c12d0702 0xe06166849f08ca) (w 0x4b64bb812d06a1 0xb34232813507b1 0xe46703849e826b 0x18bc1c9c1350259)) (q (w 0x34fc29d802e877b 0x21741af87f915d2 0x127c232884f1532 0x5341c9812d059a) (w 0x127c23283810972 0xe8c096402f859a 0x1022162c2c50703 0xefe166849f029a))) (q (q (w 0xefc25b842f036d 0x14c429d8537058a 0x4b424f84650702 0x119406c802f0726) (w 0x321a017c3bd093e 0x744015412d81f2 0x6de1688a7e8057 0x25dc24f84ad06a1)) (q (w 0x2ac42e5842303a3 0xd4609a82c588ca 0xb944d08bbf0f99 0xc244aa86a105a2) (w 0x54c41c81470bf6 0x213a172c49f059a 0xb121a8ccab06a2 0x1a3c2c043818746)))))) (q (q (q (q (q (w 0x6044bf4393957a 0x207c44088a5100a 0x1fec1c9858b05ca 0x4d41c085310a76) (w 0x16c21784ad0f42 0x54c41c8151029a 0xe441668c850692 0xbc24f83510b96)) (q (w 0xd442e58423058a 0x2cf44bb414d88ca 0xbc6bc814c858b 0xbc0e882c4829b) (w 0x213c09a81d1893e 0xd7c0e842c59956 0x14ec27b42e588ca 0x119416284531486))) (q (q (w 0xb940a6802f095a 0x108a0a6c49f03a2 0x11940a681d1057a 0xff4317414d858a) (w 0x127c232814d0972 0xff44bb41d1805e 0xbc232814d0972 0x4b4198402f893e)) (q (w 0x2ba42ff853b085a 0x114c166805b06be 0x127c232814d096e 0x2362017c1d1005e) (w 0xbc1b582031c22 0x5360bd8c9c825b 0x2ac20e8c22f144d 0x8be655884f026a)))) (q (q (q (w 0x127c017838510b1 0xb1655f822e857b 0x23c2c68235145d 0x216c411880b07b6) (w 0x11941e7885d07b2 0x8bc2e9805b0bf6 0xf3c255842285cb 0xbc24f846505ca)) (q (w 0xb1642f82c5045e 0xb9618989fd05f9 0x127c23280d90589 0x2ad424f42c5845e) (w 0x2ad416242fd88ca 0xb164bb849f08ca 0x215c42c812d0f01 0xb141c2838710be))) (q (q (w 0x2452096c49f005e 0xda43c08201005a 0x2a6442f88570ff2 0xe1c1b582cd08ca) (w 0xb1415e849f005e 0xb3409688390c56 0x4b6117849f03e6 0x36320f9c05b128d)) (q (w 0x217c42d87c10b1a 0x115421781f310ba 0x2a3a0f9c49f1562 0x18ac17286990422) (w 0x173c22a81f31072 0x4b4166805b1562 0x16e24f802f095e 0x16e02d82fd12ed))))) (q (q (q (q (w 0x2ac409685cf0845 0x2ac202dc05b08ca 0x1744166846518ca 0x32aa02dc12d00b6) (w 0x4d402d41f39862 0x4b46188cab109e 0xbc24f805b070a 0xffc05883d080b7)) (q (w 0x16c166849f08ca 0x236131808c80b7 0x16c4bb413581a6 0x7cc02d884e845f) (w 0xbc24f822f070a 0x32b4096402f825a 0xbe24f802f058a 0x16e30786071165))) (q (q (w 0x22b44388b37111d 0x7ce324888e825b 0x215c42686b310a1 0x22c2117c08f0fbe) (w 0x1062131c6070c12 0x2bc4373802f01da 0x391c61987e6857b 0xb1640988930f52)) (q (w 0xbc19a8e49185d 0x38c1648c2e859b 0x396a172c335005e 0xbf601785110e3e) (w 0x8ba198c03b11a5 0x1cdc53740b5816a 0x181c05a880b0e7a 0xf6c04784ab07fa)))) (q (q (q (w 0xf64411845b0686 0x17242e6885f079e 0x10bc30085ff0b82 0x197460940b5805e) (w 0x14cc302422f805e 0xd463738b368687 0x28601781810141 0x178217ec33505f9)) (q (w 0x8ba155c2ab162a 0x2122117c2c901c6 0xe06329835f92ba 0x225202dc05b1171) (w 0xf43c0407d80fa 0x218c1ba88888723 0xe8e10981ec8727 0xef601789850249))) (q (q (w 0xefe3f083750fd9 0x22221e0c95f055d 0x21ba1e1c88d0c1e 0x214a1e2c8650c22) (w 0x183c3f643d18e0a 0x183c44f43df8fe2 0xde43c943e79146 0x56c73943f18c1e)) (q (w 0x117423e820687e7 0xfe623e8ab4840f 0xaba1fdcb5308b6 0x215c59b86ef0c66) (w 0x11645a786030a1a 0x81c1fd85eb0b3a 0x372c11587df01da 0x213464385890afe))))))) (q (q (q (q (q (q (w 0x10bc1dd82a710a2 0x37469b4207816a 0x1ef43ed877d0813 0x412210c825105e) (w 0x1f5445687f311ee 0x98c02d410590e2 0x207406e8c0480b7 0xbc3d987d30fe2)) (q (w 0x1f0c5d887e08887 0x1f345d887ea888b 0xbc20b8445066a 0x1e2c0c0877a889b) (w 0xbc1a8812688cb 0x11ce2458a1086a3 0x1f844068cb10f45 0x182c4384479805e))) (q (q (w 0x1f444d449f90ca 0x12de23e860480fb 0x12fe44f81811031 0xce4a180331135) (w 0x26401789851799 0x2c60588b10898f 0x1eb4266c181098d 0x1d7a272c7eb113a)) (q (w 0xbc568451385be 0x151e10d86408a57 0x23ba2a8c40b07a9 0x155e0178b3115de) (w 0x2b1c40588390c26 0x15fc2c585890456 0x12b4559456190ba 0x334205457187fe)))) (q (q (q (w 0x3361e783d90ae2 0x11f442986110aad 0x167442e8561019a 0x202c115858b0bde) (w 0x399456385890afe 0x2d4103882307f6 0x336017874e816b 0x4a2092c02f0249)) (q (w 0xbc1e34129805e 0xf1e017849c840f 0x49a1fdc02f0931 0xbc0914127805e) (w 0x106e017841a8247 0x105a20cc02f0831 0xbc24d4417805e 0xf2e01783ca8933))) (q (q (w 0xf221e6c02f0799 0xbc20e43c9805e 0xd5e0178356883b 0xd521acc02f06b1) (w 0xbc1ad4355805e 0x126e017863086b7 0x27c224ec02f13e9 0xbc56e4561805e)) (q (w 0x15e60178ace8ae3 0x2c022c0c02f1245 0xbc4704591805e 0x165e0178b308b2b) (w 0x23a22d3c02f1665 0xbc5c345df805e 0x17ee01788ee8bdf 0x1daa315c02f0cbd))))) (q (q (q (q (w 0xbc592462f805e 0x18de017891c8c63 0x2c3a2fec02f0bf9 0xbc4924639805e) (w 0x19060178b2a8c77 0x1d22324c02f16f9 0xbc01b4651805e 0x19660178c10806f)) (q (w 0x330232ec02f11e9 0xbc624465f805e 0x19e60178baa8ccf 0x361233fc02f11fd) (w 0xbc5464683805e 0x1a6e01789a68d1f 0x1d02350c02f1809 0xbc3b446ad805e))) (q (q (w 0x1ad60178e408d5f 0x1d7235cc02f0da5 0xbc47646bf805e 0x1b3e0178c2e8d93) (w 0x396a368c02f1cc1 0xbc34346d3805e 0x1b560178ee08d0f 0x3b7a37bc02f0ec9)) (q (w 0xbc48446fb805e 0xbfe01782fe8e0b 0x39b2383c02f1871 0xbc7884719805e) (w 0x42601781088e53 0x30d21cbc02f072d 0xbc00d4733805e 0xb2e01782ca8037)))) (q (q (q (w 0x12a39bc02f1add 0xbc111404b805e 0x1cf6017898e8447 0x2852360c02f0d81) (w 0xbc5bb4741805e 0x1d360178a6e8e93 0x146a3a7c02f1089 0xbc095451b805e)) (q (w 0x19b6017866c8257 0x3227fc02f09fd 0xbc02f400d805e 0x1d4e0178f3280bf) (w 0x9da11cc02f0471 0xbc1184277805e 0x29601780a48463 0x262a3aac02f15bd))) (q (q (w 0xbc0654757805e 0x1d660178bcc8197 0x18da017c02f06c9 0x26c3ab4365965e) (w 0x8f611e87f88ebb 0xf2a3b0cb390e21 0x1d9e38787658dba 0xcf62ae833d0fb1)) (q (w 0x201a2aec47b1539 0x24c42c246b98d72 0x1da62bf85cd0512 0x1dae42f860d1071) (w 0x1da62dd8d790ed2 0x14342bf85211bd1 0x1de614c852d0b92 0x2be23ebcde90afd)))))) (q (q (q (q (q (w 0x7c23fdc38f0b72 0x1fec30284a90b72 0xa642bf859f02f2 0x1e044e787de83e3) (w 0x54c1b58e490636 0x2154427816502ba 0x12d425988511046 0x172c2e68e2f079e)) (q (w 0x29cc42681f10c02 0x1b020f8c7690ef2 0x1e843e087df0136 0x54c1b58d61109e) (w 0xf3c428816302ba 0x12cc3fc8857109a 0x17fc2998423096a 0x29cc3bc81f10c06))) (q (q (w 0x35e43b541f18ed2 0x11408541f183e2 0x7c60f8885a8217 0x1e6a2cfc9890799) (w 0x1b7a3b4c79916ba 0xf340c087799876 0x1fee3f483a50fb2 0x200e6bc815d08c1)) (q (w 0x5e440188c308c1 0x35e43b582930532 0x1812401c85b03e2 0x216c40185cb08f6) (w 0x1f7c6578b5c9007 0xa2407c880b02ca 0xa2464348058a32 0x5e42c4822b100a)))) (q (q (q (w 0xa6421683cf109e 0x57446148058526 0x1fac16687da908b 0x1ef2166c7e10fca) (w 0x20a4412882f0a9e 0x1f5c42284609093 0x14c429987f9100a 0xa6440186030bfe)) (q (w 0x216c0f88d790ed6 0x216c2dd857e9007 0x16f457c48059006 0x35e440285ff0b92) (w 0x7c440184ab10b6 0x16f40eb856c9007 0x12ac72682170626 0x2d92255c299095a))) (q (q (w 0x12ec3ef84cb119e 0x12e442a81530636 0x213c42688570f42 0x2a4c26f855b079e) (w 0x14bc29685310956 0x15bc23d838f0536 0x37b429987f91006 0x3ee07d842c8957)) (q (w 0x12b623d842308aa 0x195c71c86c706ad 0x18122adc1290e82 0x4a2255c47b0956) (w 0x1d84384480591b6 0x12ec11a8181109a 0x21544058ae9013e 0x213c3d0882310ae))))) (q (q (q (q (w 0x1c223b0c47b079e 0x27c25d831b0ece 0x215c42688551016 0xff42ae884f0f42) (w 0x174c6c0876107b6 0x200c25585cf0536 0x2a6a2aec2890ff2 0xb4594470988f6)) (q (w 0x1d866cf81ed06d6 0x253c3b082890329 0xc6c26f84cb0e1e 0x213442a8a930976) (w 0xe3c1e7884f10ae 0xa642e785d308f6 0x84438488030ade 0x1c2625585ff0aba))) (q (q (w 0x8446cb85bd0acd 0x173c2e985ff0e12 0x17fc610855d0956 0x12a430244ab8956) (w 0x6b418985690baa 0x39341c781c9039a 0x10622aec38f1aca 0x298a2eac653138a)) (q (w 0x200c2b7855d035e 0xe74222455d8956 0x1116430887110c6 0x11be19a846f10f1) (w 0x221443989411021 0x1f145b388788e13 0x416082844d073a 0x11363f2839d0ff5)))) (q (q (q (w 0x18cc53082890fb1 0x110416486670dde 0x1fcc3ed839d1c92 0x1c3e1c787e50f6e) (w 0x393a3b0c4ab10a1 0x1f2a3b3c12515e2 0x11146d2831b1762 0x2ba4222c39d0776)) (q (w 0x19544e28987079a 0xe746c087670ca6 0x200c255870f071e 0xcf2387c15302ba) (w 0xeec3b0870f0512 0x38e2387c16302a6 0x25cc36381e506b2 0x213c23e83ce8ec3))) (q (q (w 0xff442747fb8e1e 0x205a387c70f0ff6 0x156c71c833509ca 0x41438444e58e82) (w 0x194c32a89c50e16 0x111444241058252 0x271436387611652 0x1d0432986571c72)) (q (w 0x126c0f2455b8252 0x1f643f483a50302 0x6043a0449b8ab6 0x21cc27287e28ab7) (w 0x218224dc33d0936 0x38e2272c7e3020a 0x13942268741020a 0x137c2de84b3085e))))))))) (q (q (q (q (q (q (q (q (w 0xdac2b4856d0c06 0x34843538caf0936 0x200c0bc8c570362 0xa641498311067a) (w 0xe3c0b2815d0ff2 0x1c3c1fc82890956 0x1572082c15302c6 0x41608282110a66)) (q (w 0x4a2226c1ad14c5 0xfd435b449b8076 0x99414f43f587de 0x12ae4a583c6853f) (w 0x36c64788c1024d 0x194013816889cb 0xdb4219849880cb 0x15764e6835882d3))) (q (q (w 0x189a2dec0db024d 0x12641ab8e870042 0x1a9e01c88048043 0xdd445f86f5078d) (w 0x14bc57547098eb2 0x1d662e986048e1f 0x1a23b0c52518e5 0x74c387406580ca)) (q (w 0x12ac4ff41d396b6 0x3cc0a181388957 0x1fee0048c8c8fc7 0x18c2425c65b0c55) (w 0x18541cb48699342 0x22f610088bc90ef 0x23063a5898d0795 0x18d200dc01b1081)))) (q (q (q (w 0xe7429548c38b1a 0x167e2cf81228a57 0x180c3168c7b04e5 0x232e3018bfc918f) (w 0x180c01680470479 0x180c18d8e68847b 0x180c27a8c18919f 0x8d406d8b1691a3)) (q (w 0x3b406e80ae91a7 0x235e1ce841c815f 0x168c46cc2610be9 0x180476b48db8c02) (w 0x239632d8b7091c3 0x111e7848459088d 0x239e41c861710b1 0xcd439f84d31739))) (q (q (w 0x21444268857073a 0x180c27a81f1109e 0x217423f847b08fa 0x17dc28786130a3e) (w 0x216430085f50b16 0x116441c8617088e 0x48452a41f19e12 0x23442538abc8243)) (q (w 0x184c473885d02f2 0x2142223cf091072 0x232c0bc44a788f6 0x111c42e85ed05ee) (w 0x184c0f882f711ce 0x168c42e41f19072 0x11640f882f50bea 0x20e43098f090c02))))) (q (q (q (q (w 0x37456c8b5e83e3 0x111e309885c85eb 0xe7420e871f0dd5 0x1b9c20e45ed866a) (w 0x129c2f688568dd7 0x143c28f884f15c6 0x20e4223880308fa 0x23840bc48d19e12)) (q (w 0x208c17a878091d3 0xe2c3ef8851109a 0x232c474876105ce 0x11fc23d84810c06) (w 0xae47848839088e 0x1f7c06e84a685eb 0x3c2424082f511a2 0x2e3217ac1f10f82))) (q (q (w 0x390c42b47618976 0x2144426833f10aa 0x2d6c2b284df109e 0x180c2fb842f0946) (w 0x180423f847b08fa 0x1d863b08856867f 0x1f0442b80dd0bd9 0xcfc3ef851f0a1e)) (q (w 0xcfe24084471006 0x2142223c47d109d 0xbd42238ae3067e 0x7c441c8f0908f6) (w 0x1dac41c861710b2 0x1b2c32d812683e3 0xec2ae849a85eb 0x239c1c28f08867f)))) (q (q (q (w 0x157452188e68abb 0xafc367455d83e2 0x224c30c88428bdb 0x204c30c88088c2f) (w 0x3743758a1a8d9f 0x225c30c88468dd7 0x210e06c8f088c33 0x184c41c48cb83e2)) (q (w 0xedc39f48d190ba 0x1c7450184111816 0x157442643b78a02 0x15bc40188d08823) (w 0x1e7c04f88088e7f 0x1b6c52d8dd491d3 0x214442a8bd90976 0x104442b884f1b02))) (q (q (w 0x23441fe885b07b6 0x7c455684119e12 0x1dac5248f090ed6 0x170c2e284108db7) (w 0x3c2439f876b0db6 0x34241ab441191ce 0xc5c4c386c70792 0xcfc32a8657063a)) (q (w 0x2e0236dc03b0252 0x1cfe1ce87010976 0x1ab219fc09b067d 0x12ec31c46ad807a) (w 0x51c25a4639866a 0xf3c42748ed88b2 0x23c620881f111df 0x35e430c48f3873a)))))) (q (q (q (q (q (w 0x23cc468876b1006 0x114c6f6461991ce 0x214247ac5c511e7 0x18643b581f101b2) (w 0x7430d46199e12 0xdac5968357063e 0xedc21787430966 0x15f420e841700ea)) (q (w 0x1c84501894f0dda 0x16ac25d85010e3a 0x15643024075866a 0x10bc41684b30b8e) (w 0x1bb420e841704aa 0x141212ac8ed066a 0xcd403a82550e42 0x200c6c0850f0bae))) (q (q (w 0x104447386191e12 0x215c42881f10ed6 0x3643b588e70a3e 0x36678481f10ed6) (w 0x95642b85c31bcd 0x23bc47a88510e7e 0xdac2df858b10aa 0x23ba1dbc8030966)) (q (w 0x215c42a88510e7e 0x14062b2893f06d6 0x2154428863910ad 0x200c30c85010a5a) (w 0x17942c58453085e 0x239c78480d9076e 0x16fc3b581f10822 0xede4738e250822)))) (q (q (q (w 0xc6c2bb84bb04a9 0x137c2c5885511de 0x2e2c20e450189de 0x38c25d83350996) (w 0x1714411885710a2 0xc6c30285c70b86 0x23b442a88ef0f82 0x200c1db84ef09be)) (q (w 0x104447386191e12 0x23ba265c1f10ed6 0x114c42888550ec2 0x17fc29685f1085e) (w 0x137c27785010996 0x7c440180d9076e 0x186447384110ed6 0x2d7a06cc8d11e12))) (q (q (w 0xd5a1dbc357139a 0x2dc43d042f585ea 0x196c3c087c102c2 0xe7419a84170dde) (w 0x10bc47388d11006 0xec428876b08b2 0xf32265c0d90fbe 0x27144c3841d023e)) (q (w 0xc6c38086c30d8a 0x30843c54501866a 0xec3c3839d0a02 0x35843fc85330fbe) (w 0x132c259836b0716 0x200c06c841103e2 0x1432265c8e711a2 0x14063c68f3d0b86))))) (q (q (q (q (w 0x1fe429987df0076 0x150c259838b1ac2 0x14062a185008ab3 0x140410982d710ad) (w 0x11c01d87f90a66 0x132c2ac87df095e 0x364208876b03e2 0xec3c044cb91ce)) (q (w 0xe2c2acc7df0a03 0x10440f884cb0972 0x23bc78480d911ce 0x7c4421841103e2) (w 0xc6c19f44cb8ed6 0x15962928bf8867f 0x1eea2bbc8cb0ed5 0x1b3c06e84b502b2))) (q (q (w 0x30540938a59067a 0x15dc26581f10252 0x3643ef8411051a 0xcd430b44b591a2) (w 0xdac259893b12c6 0x195c3638b2906b6 0x1dac0f8831b096a 0x13d42bb84cb0822)) (q (w 0x2d1225ac8d111ce 0x12d442a45e58a5e 0x239c46885e511e2 0x12d620881f1079e) (w 0x1b1c1ab846f10a1 0xcf41b581290cae 0x17ac0d1829d0ada 0x13d42658bff157a)))) (q (q (q (w 0x179406c87df051a 0x23442bb84b5079e 0x7c43b5841111ce 0x1f7c2a787c088df) (w 0x3b421044b588b2 0xe2c3ef82e706a2 0x12d425985f70aca 0x364208855d03e2)) (q (w 0x1dac2928f090996 0x2152210c4fd11ce 0x39442c588ef0e7e 0x12cc2fb85f106d6) (w 0x10440f88421085e 0x14944688f091006 0x208a210c8e70ed6 0x1b2c32d87df124e))) (q (q (w 0x7c4259836b06ae 0x3c2426580d90822 0x1dac21085c7066a 0x108421784b48843) (w 0x3c2426580d90ed6 0x239c3b5852504aa 0x5ae0b582548843 0x23bc42a839d00e9)) (q (w 0x5ac2eb850f1b02 0x239c4688f091006 0x1d60f8876b0822 0x34a456480ed1045) (w 0x23bc42a81790636 0x5ac19a80751b02 0x1dac0f884210fbe 0x11bc26580d90822))))))) (q (q (q (q (q (q (w 0x15dc42888e711a2 0x24aa03ac55d109a 0xe7420c40d98bbe 0x7c60168a3c82d7) (w 0x20a2208c39d0799 0x1262210c74f0ece 0x26c1e4446f885e 0x80c2aa44b387d6)) (q (w 0x8be220822e896b 0x21c2265c18f0a2d 0x19940f6454f8c12 0x1b741e6455d8c06) (w 0x11640ae896c8aef 0xb9c75e45f18c02 0x215c57b87c08c2f 0x18e664c86308c33))) (q (q (w 0x10e420e833b1631 0xc7418b89c5087a 0xcd437e863115a6 0x11c091433b873a) (w 0x1e5c04d849a8873 0x10f60b281630eea 0x107409183530799 0x1b0e06e86a08937)) (q (w 0x1b161c485310ad1 0x18aa365c5cd180d 0xacc09d46cf970a 0x1c7e38f85fc8e3b) (w 0x17da390c43507f5 0x14bc2b5473f8b8e 0x2084424474389e2 0xa7e14f85be8e9f)))) (q (q (q (w 0x22f22dfca5b0bf9 0x1204004476192e6 0x20861ba83c68ed7 0x3452421c50f1c95) (w 0x38522d1c1770b46 0x1c52465c5c71dae 0x253c31b47158336 0x211408d8ab291a3)) (q (w 0x1c7a08dc2dd02ba 0x17342c442dd866a 0x21164e387f08e3f 0x107211cc9e30471) (w 0x23c61ce88e7866a 0x206c408880d102e 0x1fac47887ee91ef 0x38c247dc7e10fca))) (q (q (w 0x23f6377868d0152 0x178a12ac51f04a9 0xf8435b486990d2 0xec1db48ff87ba) (w 0x183c5278814876f 0x11f44cb4909903a 0x1c064688700921b 0x234634f874b15e9)) (q (w 0xc4a38ac1c10e29 0x267c614490f9a0a 0x1bda48ac3e5078e 0x1bde18082bf00ea) (w 0x245e18981c914c5 0x18da2f7c58d0bdd 0x21a23b2c31b0eca 0x2bcc10348698582))))) (q (q (q (q (w 0x189419784c0840f 0xe7c19a83371a12 0xcde0128622865f 0x41a0c1c183099d) (w 0x30a083c083075a 0x20c08383ab00ba 0x180c29e823080bb 0x30e03a86308107)) (q (w 0x1902083c5bf0a0d 0x7fc0ef43ad846a 0x784094891283bf 0xf22260c6770cb6) (w 0x23544c385b10ae6 0x26458b86a10caa 0x260c71844cf87d6 0x16fe1f5809f0796))) (q (q (w 0x181c45788031169 0x26406546238c12 0xb5c0d2893a8c4b 0xba40a28d06834b) (w 0xe439b491d81e6 0x248623f8008923f 0x214a491c8f902f1 0xf943b9492587ca)) (q (w 0x24b618d84109257 0x2252497c0750c6d 0x10dc34d49358f7e 0x24e669987e6926f) (w 0x24ee66b8dc31129 0x6a05cc0090171 0x20f603a883d08fa 0x21d249fc3e50af1)))) (q (q (q (w 0x225e44b88830a56 0x2506429804b0ff1 0x1fe442e86110095 0xa246ec804b90a6) (w 0x2c8c71680b49287 0x3324a3c6030c02 0x35342c580cd8c22 0x23842d28287128e)) (q (w 0x18042f985f7085e 0x180428681ba91c3 0x250c47082f10c06 0x3aea213c85d084e) (w 0x250c41148e18916 0x157413a8ccc9297 0x331a13ac1770c02 0x33f42bc4955840a))) (q (q (w 0xa1c6a28955028a 0x109c42e89d30916 0x1ec45e787ac92bf 0xfdc466875b086a) (w 0x369c11185df13b6 0x7340d7828704ea 0x21744e9855d031e 0x63e1028177084e)) (q (w 0x268c49382870f31 0x274c2bc863707ee 0x10344af842710ba 0x216a466c18f005a) (w 0x29d42b5496396a6 0x16041e388b306d6 0x24144ed88d50dea 0x2bec0ab8655117e)))))) (q (q (q (q (q (w 0x233421a89f9129a 0x109c4e989430c06 0x10344af820510ba 0x252c663818f005a) (w 0x63e3fc8d9b040a 0x274c2bc8287101d 0x121c0294581884e 0x109c4e98636919b)) (q (w 0x21c41ba88b29297 0xdd46a8494d8932 0xa244a5495f926a 0x16f43f949699346) (w 0x4a22dec8370faa 0xb5443987a70136 0x4aa16ac4850912 0x25ae4e989f915f6))) (q (q (w 0x233466b864f0ab9 0x203c1e3820502ee 0x25244e9828712d6 0x76c0c785811296) (w 0x1e5a327c289084e 0xc6c2258b430ce6 0x283c28d85bd147e 0x121c241864f15f6)) (q (w 0x252c4a482d512d6 0x16042658287101e 0x63c4a18969084e 0x88a16ac28903b6) (w 0x157413a81cd1b4e 0xa1c40782d5005a 0x21740c789d30996 0x5dc0ed8289084e)))) (q (q (q (w 0x212c493418f840a 0x63e0c788528447 0x366a13ac48910e9 0x26c13a418f831e) (w 0x9d67718af110ca 0x12e144818f0095 0x127a13ac84b04e9 0x1fca16ac3c5071e)) (q (w 0xde41ac44278c16 0x146e0ce89228897 0xf2a2c0cd8110b1 0x322dec3e5013e) (w 0x1674652464f8512 0x183c42e48cd8b82 0x153c435492390b2 0x2164304885e8a9f))) (q (q (w 0x252e491864e9287 0x36c48f49698512 0xe161c28320923f 0x25a4298828913a6) (w 0x39440bc464f8c9e 0x188e31188b692d7 0xf4245bc9d30019 0x25de0068971871e)) (q (w 0xe144b4864f071e 0x21ba1c2c9690a62 0xe14426464f8c0e 0xe14571804a870b) (w 0x214c30a8858870b 0x25fe06f8d9a92d3 0x3624c0c5311099 0x216441c898583fe))))) (q (q (q (q (w 0x213429887f900ea 0x12c03a4989870a 0x26362e38a769317 0x1d2082c10500e9) (w 0x174c57042d585aa 0x33e29780ce931f 0x302058c48b0161 0x298c03a40c18c1a)) (q (w 0x1d1e29887469327 0x24724ccc4591515 0x182c390491d8b8e 0x267e2438c648e43) (w 0x208200dc98b0035 0x184402f48218c2a 0xb9622082e480bf 0x213a461c6071185))) (q (q (w 0x181c2f740b18162 0x20e29980828bdf 0xbfa05cc47f0171 0x171c28942ff8c16) (w 0x29604d80a48a27 0x220a384c6150e11 0x11141d242c5858a 0xbe309802e888b)) (q (w 0x82197c34b065d 0x1d418340218c16 0x120447643078602 0x184e4c9805a8697) (w 0x267a476c4811331 0x16ac02f498b8ba6 0x2e624680b880bf 0x1cf24c9cd0f00e9)))) (q (q (q (w 0x183443449998c1e 0x1d5630a87548c1b 0x2222c40d0889 0x2e941e4400181da) (w 0x267e27088ea90d3 0xf8c06649a78302 0x26324d6c8531353 0x38c3e449b78b16)) (q (w 0x12c4bb88b6938f 0x340c789408097 0x63c02589f6831f 0x63e352805a8097) (w 0x217a33ec6070cf9 0x3422986a58c0e 0x22de42e804b08f6 0x58c0a981650cf9))) (q (q (w 0x2506352885c8cfb 0x25de025847b001a 0x1e3a1f8c3f110b1 0x25da4e4c7930c1e) (w 0x12c23d88b71da2 0x25de6aa804a916f 0x11f40ae843d0f89 0x1dd4472862a887b)) (q (w 0x1ca2472c7730f0a 0x21cc3d387870136 0x10f663c843c939b 0x239401d884b9096) (w 0x58c45b8385139a 0x11f44bb816502ba 0x2172472c04b001a 0x11f41c283490cfa)))))))) (q (q (q (q (q (q (q (w 0x27366e288e50096 0x36624e8c08f0e81 0x12c254805b0e86 0x60c19749d791ca) (w 0x167c564870b073a 0x37419f831b0caa 0x21fc446809b16ca 0x1ecc3e987931146)) (q (w 0x15ac4eb84df0cfa 0x58c45b83490622 0x180c02d816502ba 0x11c02584a908fa) (w 0xe1447289cd0ff2 0x85c4f2418392ee 0x12c30184a90306 0x22aa0c1c8e500b6))) (q (q (w 0x1e4c4468dff0812 0xe1435288b90fa6 0x12c0b2815d116e 0x2202188c8e512ee) (w 0x22e43da87d5014a 0x26c1ce82bc814b 0x1ecc43f8dff106a 0x223a052c0a50c0e)) (q (w 0x5ba197c88d0c0e 0xf3c052416f808e 0x38453584b102de 0x30fc2908cdb0c46) (w 0xe1410b83110a5a 0x25dc025815d02c6 0x2394197818300b6 0x1e4a052cd9b116e)))) (q (q (q (w 0x8a070c7950c0e 0x20b2011caf3004a 0x25cc329895d0002 0xecc3ae40018cae) (w 0x2d1c18d83350f5a 0x5be5a48826804b 0x1fe41158001004a 0x14cc2978589158e)) (q (w 0xe1413489970b82 0x1b1c329895d01ba 0x8a000cc790cae 0xedc5e2843f06e6) (w 0x1ec419a835107d6 0x43c888a910fa 0x261c32980dd070a 0x31e432b86c70caa))) (q (q (w 0x21e45d187ac8003 0x2714000841d066a 0xe1406e8c790ca6 0x19cc297823e8003) (w 0x1e5c3e883eb132e 0x1ce2011c3850f8a 0xfac4cb86730a5e 0x443987a71116)) (q (w 0x309a000c3850046 0xdbc02e86b10e06 0xccc0084023876e 0xfac04d80230672) (w 0x20a416f86ca8023 0x191400880d51c7e 0x194c32a864d0e36 0x19cc09483170636))))) (q (q (q (q (w 0x222c1f5809b1746 0x1e9c3e38787110e 0x58c45b838510e6 0x25dc025816502ba) (w 0x8c0bf4011814a 0xcd457b86c1087e 0x194c38d89c50c9a 0x8e06e86550c8a)) (q (w 0xdbc012c33715e5 0x8c3c68d090db6 0xe5418b831b063a 0xfac04d84b30ce6) (w 0x261c32b860f070a 0x92011c0dd0caa 0x107421f8373063a 0xcd457b83b71592))) (q (q (w 0x195c01187ad0ee6 0xe1406e8653138a 0x1e4563816e8047 0x10fc21d83731772) (w 0xcd457b83b7083a 0x8c3c2887d10f2 0x27144ae849101ba 0x4008843d0ca6)) (q (w 0x58c0ae8165014a 0xe140258977116e 0x1bc422883508047 0xdbc579868101d6) (w 0x19cc36d8bc5062e 0xfac04d8335072a 0x1dd43cb87cd1746 0x261c36380230f8a)))) (q (q (q (w 0x421e86550cae 0x58c45b8491070a 0x25dc025816502ba 0x216400880a50bae) (w 0x26c36d40018c1e 0x183c4e487af07d6 0x58c1c28a490023 0x170c4bb804b02ca)) (q (w 0x29241f84023814a 0x170c0258165070a 0x8e0118025814a 0x9fc2fb81a51b51) (w 0x147c6bb84a50952 0xb5a02ec5c310f6 0x265c254827f0a8e 0x8c444888b0a5a))) (q (q (w 0x12c45b800100ba 0x2142000c60f014a 0xa14693405d916e 0x22dc05a85f7061e) (w 0xe141a485ff014a 0x1fe20b7c85b0002 0x20cc0f782110ffe 0x24346ba85690f22)) (q (w 0x2944bb816502de 0x402e804b08fa 0x5be486885a80bb 0x29402e85251b35) (w 0x4025847d1bba 0x20c2000c60f10b2 0x1ec11582370a26 0x10ec56b809100fe)))))) (q (q (q (q (q (w 0xdc18c839908e2 0x24644e286c707ce 0x21ec329865708fa 0x8c5af82f5139e) (w 0x272437187af0f9e 0x58c45b83850786 0x12c0b2815d02a6 0x430780a512ee)) (q (w 0x2942e18a49004a 0x9616f8c808047 0x42b7897f0149 0x171c01181bc8003) (w 0x93a01bc0a50002 0x171c01180371b8a 0x183c42c80a50002 0x180c286400190ba))) (q (q (w 0x4425800c8047 0x21441c2804b12ee 0x25dc1c28501116e 0x5e2000c04b02ca) (w 0x2f040338aa503aa 0x248c142838b043e 0x1b8201bc0010096 0xb401b83850722)) (q (w 0x7240c740378002 0x4142803713be 0x12042ac40379246 0x12c01b800d070a) (w 0x1ee1f5899880bb 0x1fe10789550d55 0x176000805d050a 0xe1402e80ab0ff1)))) (q (q (q (w 0x12c01b800d0902 0xde10a8cc6801b 0x1760ea81d718e1 0x29641a8607106d) (w 0x2ae6cd80010e59 0x413f82db121d 0x39f201fc27f007e 0x5fe20e841701aa)) (q (w 0x60e04d82630939 0x1dcc3d787610da5 0xdf444241838306 0x213c1438182831f) (w 0x2ac025847d001a 0x60e02584810fbe 0x4142827f09cd 0x1f6c11787b6834b))) (q (q (w 0x6620eac2630fca 0x22220ccc2850156 0x63e4398787031e 0x18dc36389a318f2) (w 0xdf43e5422f8bfa 0x1f1411fc7cf0eea 0x6642fe822f0d8e 0x1804006838503aa)) (q (w 0x2ac131848108fa 0x1fe40d288b7007e 0x22820eac04b0306 0xd241be844b088a) (w 0x8bc1b287ec845f 0x1df43288790845f 0x63c427823f045e 0x25744e289a10d8e))))) (q (q (q (q (w 0x63e2eb86310bfa 0x63c274827f1d11 0x1fe414281a503aa 0x445b83850306) (w 0x120423e803f001a 0x60e05582630096 0xa1413f803702f1 0x60e0008183006f)) (q (w 0x63e14281f502f1 0x6963e9860f0f9d 0x1cda0c7c001031d 0x38fc32341d58402) (w 0xfc41438010845f 0x22c4444887b0c6e 0x8bc09381d51346 0x11f401f80ab001a))) (q (q (w 0x7561c288b70096 0x1f3c30787610bf9 0x75605581d50fa6 0x1f7a117caed0db1) (w 0x756025848103aa 0x1df431b89a30d69 0x22dc0ea87771392 0x120401f80ab001a)) (q (w 0x401b400d8096 0x1ec3da400d801a 0x229445c88b31102 0x11f40558199031e) (w 0x2a9402582870306 0x343fc8001041e 0x1fcc1178794806f 0x9fc4d9807b80b6)))) (q (q (q (w 0x343fc8285006e 0x2ac00088b7070a 0x60c0258481007e 0x17c45538312801b) (w 0x22dc1c2807b05e6 0x120401f80ab0002 0x12c006827f0306 0x41428afc8003)) (q (w 0x2ac4a5800d04fe 0x20c430788348003 0xde30a8852801b 0xfe3e487550f9d) (w 0x1362000c2890001 0xe742ea404b82f6 0x2ae56c812680f7 0x1f6a0c1c3e50d79))) (q (q (w 0x38fc055418f9092 0x27e40c789e1059a 0xeec41e848308fa 0x122424580010ff2) (w 0x17dc2878a528157 0x1c6c15682b9057e 0x38fc35a865312ba 0x120c24486010e9e)) (q (w 0xeec41e847d128e 0x10dc2f641998002 0x1edc3ed8e49066a 0x1f843f287e70fd6) (w 0x7540cc80aa83ab 0x43fc83bb107a 0x1224241848b08fa 0x2684155812c8157))))))) (q (w 0x1ad4329895d138a 0x1d40c789e11c7e 0x16642f041998602 0xfbc03682c9045a) (w 0x1f1c408836d07ee 0xcb430588630f4e 0xdb 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,220453289410566),(4,123160269013145),(6,1117024661466521658),(7,76473782579687913336307892),(8,337599987908727328710545023256304430997535),(13,8265145753304180457519),(16,479173070429046761799636650105680575971334),(17,137454793089247),(18,1139539361538744489),(21,11879547021),(23,9335178522158275690561),(25,138554573062273),(27,15033442417),(31,8855446047464928960540),(37,15571148839),(38,62871780364736984255660168),(39,1080978821279375503),(40,1878064270491967514),(45,138555110064257),(46,596749970051835241733584781457),(47,1035949972367810657),(50,37222603098597378193688949778312970376),(54,2329556367901766551574701888502075099323489266125280600095),(58,1572993),(61,10588949062850072731674),(62,9298240005718076661856),(63,869290946625536145),(64,75566165760667019000397979),(65,9150661521487938191457),(66,1080969475564863632),(68,76472675473257231524511897),(70,1278101),(75,316947410253449497213042663446),(80,576517380843626510),(82,1135043458022514746),(85,4929204957031288852225254132776974),(87,58035412769258448464633883),(88,716156463123382358),(90,1094496220117393614),(92,122609439457431),(96,175930249584699),(97,3408064),(101,576510784042164246),(102,544999333096554584),(103,9298244509318174482601),(104,136903627317398),(107,100615582834774),(108,8590467120),(111,9335178534260957520045),(112,1135043455203942416),(114,96720928460606469227159568),(116,1751930493697449994),(120,14967038042),(125,9224371956381058842780),(130,1121528813467213953),(131,70375925629002),(132,562999985562935327),(133,2312390306873840593909834773028874),(135,869298093786652817),(136,56826155070416369027842188),(137,8117288054694580748432),(141,41210956487186387832375604113766023312),(144,287236849089221411937397956634),(145,1288046537603203086),(146,157232243359766),(147,157232243359758),(148,157232243326990),(149,7140032177226632345236223594332257),(150,856730678146176996341057290266),(154,7969714101555081429128),(166,1396207701423775799),(180,12987084341976249262157),(181,12765664863547799822362),(183,1139541562709696626),(184,16175079502),(191,856711332602670283501880361034),(193,563003285842878489),(195,1139543209426722990),(199,4746623651378161915606844475654158),(201,76473782516628172838543517),(203,16846266554),(204,23021438711904882277705004468878308298392915402766),(208,128108541165735),(210,1117024659453255708),(219,114852565058373786924490781),(226,104576031436796394391986205),(232,284742833647423240271369945094),(233,1121528813870252205),(236,8043708236831950323793),(238,127008559784105),(239,1360149214235320358),(241,15503974569),(248,8781704123664878059535),(249,9298140883638609731611),(250,1139516820207960209),(253,122059683651726),(259,6936809416135599331503817682403334),(268,15571149023),(272,240185758052304044438235201542),(273,576510784042164238),(274,1080969475564880016),(275,2029367054480852697110),(276,777488611213829415970521333810),(280,74962256289212361784426593),(284,7018312956572696246457826399485978),(286,67404514336538341555822607),(288,36574175493948582008651855),(293,1089973376687325334),(298,139104396075114),(300,8191178614880561479833),(302,1139548159443640499),(314,4543811911164663866957079960084505),(315,846824135369716858559388114966),(335,75264192533143952200892568),(349,139104932847730),(350,3394610782212584628246),(354,38884462676264130780073769096731918395),(357,4722884429816101527578),(358,4746623651378161915606844475670558),(359,8634085152673193787467),(361,10551929455767118389273),(362,1085490669324083278),(366,576520133112717391),(370,4612167953620597694493),(373,14898872343),(375,869290946961080477),(380,864795044787683484),(382,563012083009675343),(383,106393515834313753963986961),(387,175926223011888),(389,138544975405144),(394,111829881547431942942285874),(400,130856783577166),(402,122601586933790),(403,139104396099819),(408,86441775126610894857117713),(413,316950433232153379682829066271),(414,963870386419859479),(417,137455128527023),(419,12013895848),(421,1139534415279677597),(423,76171219038350535755800752),(424,32342160285471891861487630),(426,1504246261309063238),(427,1504246261309063182),(428,1504246261309030414),(429,1504245711217672206),(430,71939314456293443741540518),(431,8458383848189244921429798760701983),(432,13960339598),(433,1139548160987472061),(434,576510782163099662),(446,100949475365900790123339790),(448,5821670599714527766316656093519903),(449,133606435250349),(455,139104932995265),(456,79170139185167),(457,8855419053355559501905),(459,4722803382067117940761),(464,12618090908207934595091),(465,8892402596457726746766),(466,8486430102296889712670),(467,166037464145967),(470,576523978181894170),(471,61479310120983581885907971940762877992),(474,132505043869838),(476,130857387286697),(478,247718872306892822),(479,8855364983771751915550),(480,157783878418458),(481,1117024663614005338),(482,1117015866715676750),(483,1585337444088873040),(484,1540279456911474710),(485,1540279456911376406),(486,1540278906820018198),(488,16644833409),(491,122060220317785),(495,1117024659587473438),(504,9150666003644001427535),(505,869298093920854161),(506,1837521980254421017),(508,16711950551),(509,1585337444088905816),(519,13355960682153648021583),(520,12618090910408099020822),(523,1558296054712647754),(524,1558296054712647706),(525,1558296054712582170),(526,1558295504352788506),(528,10552519497145680912406),(531,1134993976173797406),(532,1013431976647418013),(540,10551893420373029634070),(545,708176662587380121594640662619),(547,15101321302),(548,1837521980522823709),(550,136902151200943),(551,108203104088588605979025455),(559,13208332681419566997542),(562,8486322008206566809616),(563,316947410253454002462005059606),(564,284755528881373902947058376729),(565,1585333595798102089),(566,133605629599925),(567,1585388573460013136),(569,968361341596418201),(570,129207314800782),(571,15090724729618677604366),(572,62266395036648545372979214),(586,79171347423311),(587,576504186167091222),(588,1585337444088905808),(589,57496048109911269118111202800784588822),(590,70370824732686),(591,1135030265225158734),(595,15101321306),(597,38689205292379185279787025),(598,1126023616599113886),(602,111225898279994890608189457),(603,137454927225047),(606,12953460889),(607,8855473083357954695207),(608,130875075122086897862754318),(610,15503646766),(611,2914833287466688176153),(613,127008559784111),(614,3800385093794454036505),(615,316949224306243673266139119641),(616,8633945489401927565418),(618,127558852665510),(621,129208187412646),(626,38688024570136484206845966),(629,14966579278),(630,297140370178357800864439525423),(633,1121524415823511724),(635,9298280542513844240600),(639,8458081755156015649691427482067026),(649,76472601740338977031045276),(650,16912490593),(651,15503974566),(652,1085473625619144864),(653,1126002722723913882),(661,4722884447410435317786),(679,1135039061318180942),(680,1117015867319845014),(683,7932676478975649177650),(685,3800277003004276817934),(686,8228117150570334437518),(688,1771099121151404851214),(690,9335178533709792256157),(696,247725469376626702),(699,1932092074401251350),(700,70375254491224),(704,16711999600),(711,13872528070710057959509),(712,1288061931101593622),(714,4464621029226963402777),(715,70372435574806),(721,76473782584190414391574709),(723,576508584750628889),(730,8855473062466562695215),(734,12618009843414642122777),(735,36574249186331140179812377),(749,869297544030838929),(751,3383424),(754,136905372786857),(756,1139548710609158337),(759,37783396492986989851140125),(760,9335065933821691404445),(765,70376865300568),(766,3473536),(774,563009333223759931),(777,138554572636289),(779,1139533316036714669),(780,104580717175504045194469407),(781,213856219643910),(782,2941243),(783,216055242899462),(784,1071983717122425000),(786,4722776342875020189721),(787,224851335921670),(788,224853617901608),(789,3539072),(790,3449143),(791,3440768),(792,3408000),(793,3547451),(794,13872528070710125060121),(795,3506304),(796,576524531696025650),(797,38690090862199362336251929),(798,1085491220019667089),(800,70372704010266),(802,3449113),(804,70370824765462),(805,1139532766213791901),(807,1117005965943611470),(812,846849518089030855946956030024),(813,3547423),(814,70375254458448),(815,68723839295538),(816,133605629575350),(817,3187015),(818,106114953126063),(819,12765561280206010277917),(820,8043618171433854951451),(821,8043428987816060264527),(822,70376865202264),(825,3247018808625449869326),(827,3547439),(828,563012083009781840),(831,4722884455657577693222),(832,218258695880776),(833,53332488683585),(835,329431549689354249577607787585511283359791),(838,3547447),(839,6510092336),(840,134706416238771),(844,1126030764498436270),(845,70375254491216),(846,1288077325875011610),(848,1288059732078313497),(849,100616858042521),(851,216198622717591569),(852,3547457),(854,2951834876849242365969),(855,576529479565672540),(856,222656742391880),(857,32342160285471893740576790),(858,10552519480646496935950),(859,224306009833544),(860,4665414777546453007189362027659311),(861,179775788908616),(862,68725987041368),(863,563016481593065532),(865,10551947467966604615705),(866,1085497266461343889),(867,3481935),(868,576493741612089370),(870,9298285045013825806508),(871,8590467132),(872,10551803352778528759833),(874,563012080190840879),(875,2810177),(878,3514711),(882,3383643),(883,2842911),(884,3039579),(885,27506272499037494252396573),(886,3514715),(889,563003285842821151),(891,35738087718941),(893,576523981403512906),(894,316940156329556390618482655263),(896,38689574294820702671994959),(898,70371965788198),(899,70372771192858),(900,34155733468823774910734358),(902,3481959),(903,1121528813870252208),(905,76473708765686720051503283),(906,33853797224871844402069553),(907,136902151143596),(908,4722659242686028103697),(909,3416427),(910,8191205651871689859214),(911,16308986034),(912,1585335794821455960),(916,576504185093275665),(917,37480832969660159670714408),(920,37783212016548400826384464),(921,247725469376651278),(922,3481969),(923,216198622717624334),(925,13688047119174080364604),(926,576527280341049432),(927,1139540462862303419),(928,211690075287896078),(929,1085494517749383337),(931,1085495068646301872),(932,12322861933837510909966),(934,1117024664419303512),(936,1441222253865295901),(937,70373106638865),(938,62128917250127),(939,3247018808625449877526),(940,130856783667387),(943,75565907353110007013163164),(945,9150422813660022513722),(946,4722830402015615115286),(947,10552375365460568563734),(948,55011954648187895139205134),(949,122607224742041),(950,1914093070799691879),(951,38689869442725882091987023),(952,9335137991417541386413),(956,188569935462422),(988,113260301246479),(991,8855401009271242760281),(1003,1126036812349145256),(1009,8191196629279070929041),(1018,6715398548333900587023),(1019,100949475365906288218857546),(1021,9187487473233065877654),(1024,1080959577744744497),(1025,1121528813466951794),(1026,216198622717591566),(1031,9150589446846235230297),(1040,1585329197751664719),(1057,1139544859096866925),(1058,1135043456143466526),(1076,5132068666238899894631147925676054),(1083,4169401059855831392281),(1099,599230686903766729117768843290),(1117,8264925050529462878257),(1118,1360149213027229713),(1119,3383583),(1120,1697905443869343766),(1121,13872514559911175839769),(1122,2941231),(1123,15533198964176602939414),(1124,9150621011629736509529),(1125,9335169527061367193787),(1126,76473745663680669208248497),(1127,574471886302310373981977960519),(1128,124528251822921401642975297),(1129,4243142982560062365725),(1130,3449209),(1131,12765664862997775466522),(1132,1139548161054572725),(1133,1139547609889472693),(1134,68009678281171655678148752),(1135,34759975017706601956188174),(1136,122606217510990),(1137,13872496542763753201752),(1139,12765628834200420999194),(1140,7084369463005371957271),(1141,38690090808156164995727385),(1142,1139534414742806685),(1143,14899937366),(1144,104576326629737570555781146),(1145,139104999973083),(1146,16980386011),(1147,7018312956572696246452328841265178),(1148,137451504312474),(1149,7018312956572696246439134701535258),(1150,12802558348944292110367),(1151,1837521980254511180),(1152,100617260703894),(1153,139103322218524),(1154,9298140877039728304144),(1155,136355549921511),(1156,113648177664763679797346358),(1157,15906078861),(1159,106115490021536),(1160,1360143716006101039),(1161,8855148803289835233310),(1162,316947410253449496662817054742),(1163,136902151110816),(1165,8855419025868775497821),(1166,1139516821147476125),(1167,2176931999320444739601),(1168,122609439457433),(1169,16644964481),(1170,123151275712537),(1171,1288079525166702606),(1172,38689205292383034577305622),(1173,5608458770086332391440),(1174,103367400792108542871592982),(1175,3506368),(1176,12483739827),(1177,139105000128685),(1178,8855446079355061403737),(1179,576514084724932637),(1180,9298167939323516395550),(1181,1080987069696835665),(1182,139104933011634),(1183,576514084792098841),(1184,16913465473),(1185,16913399937),(1186,106114416181401),(1187,133605629862103),(1188,3514721),(1190,871585958838908402447879512156),(1191,3514703),(1192,9150620988537844391975),(1193,869297544232173721),(1195,38689205310399632647012378),(1196,86322065391674),(1197,2842939),(1198,3416379),(1199,594278926599015239825683587153),(1200,1080963428250927248),(1201,138555244347506),(1202,37783211917454912755327005),(1203,7600896314764337471503),(1204,16107962497),(1205,9187564043223831052456),(1206,9335178522163108225184),(1207,12953419929),(1208,1139543211909849217),(1209,3481903),(1210,8929260061856581927062),(1212,3383607),(1213,38690090862208706373009430),(1214,544999332492353596),(1216,16175194190),(1217,2810167),(1218,70376328011823),(1219,3449175),(1220,131403921866830),(1221,14698373279),(1222,1139544860908855483),(1223,986391685037965471),(1224,10588949044705714552854),(1225,851283145454321793),(1226,8855274904080005603375),(1227,139104530317534),(1228,66528037625944),(1229,1139516820342284448),(1230,8855364976073895190575),(1231,316949224232528772159135596569),(1232,3416445),(1233,3514655),(1234,128105185640615),(1235,316949224232528772159135670297),(1236,544999333096554583),(1237,9335178507319298637978),(1238,1008872844769853527),(1239,213310893555784),(1240,106114953085081),(1242,139104194748638),(1243,1139531664957333621),(1244,102815008776282),(1245,18136064257745605194104854),(1246,139104194642139),(1247,137454457462991),(1248,2892111),(1249,53330676514847),(1250,3416411),(1251,8264843959346414444571),(1252,1117024658647949328),(1253,8929260079443331440723),(1256,680069384806588430),(1257,138555109933185),(1258,1117015863494451230),(1260,14967037982),(1262,1117015865105063990),(1271,1117019166458519654),(1273,74962293218737005958398120),(1275,136355549806721),(1276,1135030266030686301),(1278,136351657074840),(1279,1441222253865197585),(1280,16309280946),(1281,3449203),(1284,76171219038350535755694252),(1285,106115489964192),(1286,16980517099),(1289,711652309847171095),(1293,10551947485560401289245),(1294,7896044216647773003834),(1295,247725470450499598),(1296,170977212547086),(1297,9224425981983864504474),(1302,3416435),(1304,113811198697502),(1306,79167991570447),(1307,13651153631026661179442),(1308,15704998065),(1309,2213875028714106175502),(1310,8781704123664878059662),(1312,7895909108658951888924),(1317,72846562344933164710232208),(1318,1589841045326987352),(1320,1139548159443116093),(1322,111829918476942290041921591),(1325,3481963),(1326,1139548160517701813),(1327,9335178537559559864540),(1328,11585073225236054728730),(1329,16711688364),(1334,129207516127419),(1336,8264825944947636494359),(1340,1080943079768596527),(1341,130857387344046),(1342,170435509936150),(1346,127008023109774),(1348,9150670558927857172688),(1356,13892968607),(1357,1085498367181308111),(1359,130857723322555),(1362,106115020226720),(1364,16443121836),(1365,74962440590001220902715544),(1367,995415377369866427),(1369,74960522106096258303393944),(1370,136904298971351),(1374,136905573990569),(1376,9150512881256066572303),(1377,1288077324264357913),(1379,16308986039),(1380,2914918868503522131982),(1385,4722848418613416312911),(1387,27506161805062804009533446),(1388,157783945601050),(1393,15101321294),(1396,16175079631),(1398,9298140900131283918875),(1401,27506272503542194532073478),(1403,104576031414278396255133725),(1407,137455128600798),(1409,138554573168781),(1412,14430101654),(1421,13577312604388730871887),(1423,3247018808627060531226),(1428,12322888959833724805134),(1434,1004403333962997902),(1442,136905171460265),(1445,12765561280205473407007),(1446,316941969902780279295553617942),(1449,138555244347635),(1450,1396163716932059167),(1451,14497275927),(1452,76473782579687914745594029),(1454,391843407506694158),(1455,1288072926217846801),(1456,11208425609),(1457,10551974509357457203214),(1458,10551929466763308425241),(1460,16376553695),(1463,186368428949510),(1464,10551947485558790660121),(1465,1139540462862344379),(1466,16778674290),(1469,16779206773),(1471,106114684551229),(1479,15704899753),(1480,842273746773565590),(1481,1085498366040080493),(1482,38689205305894383349358621),(1485,137454927306861),(1487,12618009843415447429145),(1488,225331384385924658206408327174),(1489,4464503924087350042638),(1492,999887088877944855),(1494,137454725898447),(1495,138555110088927),(1497,136345952133207),(1498,1126003273485410331),(1499,66497856865312223794495628),(1504,1085473625686147217),(1505,15772483815),(1507,1139548160987144370),(1512,16711606444),(1518,15704924334),(1519,1135039063466533051),(1527,1139548160517701805),(1528,139103993299117),(1529,1139547609687875765),(1533,1139539913106366621),(1536,1085498367919128657),(1540,9335178535360469106861),(1541,921139219441970303187357958226),(1546,1288077325875011598),(1549,10551947485560669921311),(1550,103916332564659),(1551,869298093987979421),(1552,136905372844263),(1553,1666430276136091730),(1556,12618090910408166268950),(1557,12618090910408166268998),(1558,4612122917624323760145),(1563,9335178534810377748661),(1566,1139548160517439669),(1569,8191178615430451503246),(1577,114852675792881974466011165),(1579,15906275496),(1586,1126021967331680415),(1589,1013412731167154318),(1594,133605629583541),(1596,1288079523287638030),(1597,15973802023),(1600,15704998057),(1601,71939720379227113057017998),(1603,137455262449846),(1604,137455397134517),(1609,86864572850191),(1610,137451437211762),(1613,139103993315535),(1614,1396179110363324454),(1615,1126032413765877934),(1618,76473782561672416254722225),(1620,8486511180284925698087),(1623,927828394320977935),(1627,1135039063265108155),(1631,12322934001327489499150),(1633,7600923336362504347663),(1636,102816418226344),(1638,1135044561695826098),(1639,8781474434036165386382),(1640,1076490618774347948),(1643,1080977169931051089),(1646,14429708438),(1650,14429905055),(1653,14429708342),(1654,123159933321309),(1655,15436529831),(1658,96217938911248),(1659,118210050646106),(1661,9224462011331243327642),(1665,12081045672),(1668,27506272503543844001349638),(1669,626473226745220408669849903276),(1670,9335133471323024957615),(1672,869298093920878735),(1673,12550791274),(1674,76473782561672416254722220),(1676,8191327264456268038296),(1677,1585329197751697487),(1679,111225640025577860217970735),(1681,9335178522162772738216),(1687,9335178535359059763357),(1688,16108036313),(1694,9150422813659485626426),(1695,136349643120727),(1696,9150404799260976144438),(1697,15101321246),(1698,1008923974476701785),(1699,1117015863091470423),(1700,16309248178),(1702,1117015867252736089),(1703,9298212923638247186507),(1704,7896134288640320413774),(1705,14899396694),(1706,123708011454494),(1712,8892344068353730928655),(1714,76171514199768713148104873),(1715,842273747646120104),(1721,14698610903),(1722,139104194642107),(1724,16980582643),(1725,15503843494),(1728,16712081639),(1729,127007486034094),(1731,175929444278319),(1732,16108069098),(1735,13208386729564038815782),(1736,139104396091578),(1738,7600761199081552486428),(1742,1139543212782600378),(1749,9298285036216658911388),(1751,15503581350),(1753,515040184581728114637553205393),(1762,15503646895),(1765,12282224726),(1766,846824135148410040490903928854),(1771,139104529850546),(1773,71938687118358557056286864),(1775,72845492303137862524829848),(1776,106115557187752),(1777,15704957102),(1778,9335115474518849102011),(1784,1071985918629044411),(1788,1135043461848195255),(1795,137454054662319),(1796,137453652009114),(1797,137454457438383),(1798,1841989291971141638),(1799,15089576277628300705802),(1802,76473708765686720051503284),(1803,9335065932719830827163),(1805,103367622207080622914215958),(1806,76473561182725831608721580),(1807,5132063722038993922395282962079916),(1808,76473413581743947922235564),(1811,130857387352233),(1813,137454927175895),(1816,1396179110363324438),(1817,1139513522210095258),(1820,8486430115490425069607),(1822,137454926905518),(1823,981870484633411611),(1826,139101174472872),(1827,8265123242997524987979),(1828,711654509138894875),(1830,136902151078056),(1833,7896044219949998620695),(1834,1085495067438088337),(1839,1396163716931960863),(1841,869298093987979409),(1845,1062225701984066208323351543830),(1857,1013416029702013070),(1860,129204697292968),(1863,8191142586633432547473),(1869,8892402629996791070865),(1873,68010121003036021777203342),(1876,1139548159443697837),(1877,720663361889615895),(1879,1139547611231649980),(1880,136901278662809),(1882,1139531664621781173),(1888,12282331289),(1890,1085495067438227601),(1894,136902151209120),(1899,139105000063157),(1908,1288129559590002702),(1910,1360130522537648145),(1916,9298276025712023183453),(1932,626473226007251566529195868316),(1933,16711516313),(1938,25390246441295828341678090),(1940,67405658070711260083896476),(1949,76473265958251212253388978),(1954,38689869460740830558609487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1951303 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb243e683510f85 0x12641fd806d06be 0x268437a812d0c16 0x194c45f82c5138a) (w 0x15bc41c86b50002 0x6640c78e3f13f2 0xb24166406d93f2 0x1b43f987b70fb6)) (q (w 0x9740bc406d93f2 0x6665268720831f 0x756160838116c5 0x8be3d380991021) (w 0x4b63f98aed0259 0x27643fc80470155 0x55e0ab82ee8157 0x91405b847d0aa1))) (q (q (w 0x16dc1ea423f8916 0x1804127c4d30afe 0x122c05b823f0c06 0x10d4398423f848a) (w 0x217c42c851106ea 0x137c42b8851109a 0x15fc6bc858b0432 0x36040d984830912)) (q (w 0x180423e823f0012 0x2d4c3b889068433 0x251c301860102f2 0x8fc00483b90432) (w 0x11f4429847d0c06 0x239a10cc6010b12 0x1494483423f81da 0x18042ce8bef0c06)))) (q (q (q (w 0x9ec1274245928e 0x93e30086030a2e 0x16a41228e2702f1 0x15fc5008603049e) (w 0x180410c8c870c02 0x916581850c8433 0x93e245848908f1 0x1b32131c1b3190d)) (q (w 0x9fe301860102e6 0x93c65f89c11a35 0x18040d88c86849f 0x1a6213fc27f02f2) (w 0xa163008cb70c06 0x1bd42ee894d1135 0xcc32988bf1342 0x1ad43348126850f))) (q (q (w 0x18045cd82868513 0xa1e244847d0c06 0xa240168b351d11 0x6cc13f89d9050e) (w 0x120c4fc8483050a 0x6bc17d428788fa 0xa1c12281188557 0x122c08089470116)) (q (w 0x6cc15586010c06 0x9fc00082850906 0x9141458e88848b 0x18045bd827f050a) (w 0x1f7c26687a0848b 0x9fe4058855109a 0x148410c81b5158e 0x122430186010a1a))))) (q (q (q (q (w 0x9143fc847d0012 0x180413182858916 0x217c0ea883884c7 0x208c42887df10a6) (w 0x40c481ed005a 0xa1410681b304c6 0x914286852102f2 0x122c24186030c02)) (q (w 0x37e40dd418988fa 0x7560c48173051a 0x15fc5a985bb07a9 0x40408c42458c02) (w 0x5b408081128233 0x72408c4113804e 0x251c23e81138226 0x2b1c24580010906))) (q (q (w 0x2cc0ea81790116 0x18040364119848a 0x11f424584830912 0x4b411480ab03e2) (w 0x1084329895d138a 0x8ac08c89f913b2 0x91404780b30b12 0x12243018601158e)) (q (w 0x122c241818908fa 0x180413d858880db 0x215c17288228157 0x1f0442f8851109a) (w 0x2ce24181890912 0x2ac5b480d10b51 0x4089406d80da 0x11f44a3848302f2)))) (q (q (q (w 0x22c05981d50916 0xef2036cac700da 0x1b4330408b8132 0x6b413f87f88157) (w 0x122c03682190912 0x24e434d40b38156 0x44e6a7888e81a3 0xb54089860b059d)) (q (w 0x109c3f341198066 0x2cc0d68008825b 0x212055c47d0156 0x2160558baf0536) (w 0x2194449807d05b9 0x218a03ec0331106 0x376a059c7e10de6 0x122c2448603010a))) (q (q (w 0x82042c47d0012 0x1bc1948885063e 0x1ca417f86f306b2 0x253c4d1803b16be) (w 0x8630586371292 0x182c01089050d35 0x17f2010c60b01a2 0x1d246b286c713a6)) (q (w 0x44c3ca803b041a 0x82037c7f302f2 0x3c92037c06f092a 0x49c09483ed01d6) (w 0x35944d1802d10de 0xdfc1bd86bd03da 0x1e0c10680b30c6e 0x20340bc8871093e)))))) (q (q (q (q (q (w 0x180c03787e110c6 0x1224042885300df 0x1b424181890432 0x11f400480ab0916) (w 0x12742008b56810b 0x1f7c03a802d16a6 0x1804105829703da 0x11f4004848b0c06)) (q (w 0x216055808502f2 0x202c30580990939 0x1f7c016885f0f42 0x282089c20b03da) (w 0x264138416d8c16 0x5b44ec80470f46 0x1224305862b0d1a 0x264094416d8302))) (q (q (w 0x1eac4d181d5808e 0x5b431b87e910ce 0x122c244885f0c16 0x2d4c10e8d6482db) (w 0x10d4305824f1032 0x205c40f8047066a 0x5b440687d91022 0x120c24486030c02)) (q (w 0x5e408987f90916 0x62403680ab010a 0x44e301848b0432 0x204440f8c2d0ef5) (w 0x1ed20f8c80d0fb2 0x860f880210662 0x241401080b310e1 0x18dc34d80d11346)))) (q (q (q (w 0x1fe4037803319ae 0x122408981f102da 0x120c0c4821908fa 0x214055848b00da) (w 0x5e2010c47d10a6 0x860558021033a 0x5e430081c91a45 0x1b60108c81128e)) (q (w 0x88c3fc802d1669 0x220c41587a904ea 0x347c435406f8fce 0x2cd43fc801b008e) (w 0x88c2ef802d0e5e 0x203c12040858002 0x1cf2055c8631112 0x2ac04288310ec6))) (q (q (w 0x23243aa408593ee 0x1e62055c867113e 0x2143f683bf0b2a 0x21744fb806f0156) (w 0x143c29181790516 0x12242418a0d0a1a 0x122c23e86010c06 0x8403682190cc2)) (q (w 0x82036c0211af2 0x8f42b8406f9af2 0x122c3ef884d1016 0x18042c4822b0912) (w 0xf54047806d158e 0x155c4054085833a 0x1b4563806f10ba 0x15fc2c585890456))))) (q (q (q (q (w 0x25ba055c0750c02 0x268c09340b382e6 0x102c05980aa81a3 0x1be042806f08fa) (w 0x1b4037861702f1 0x15aa010c9470042 0x3ac085406d8352 0x18943248597093a)) (q (w 0x32245b4406f8132 0x34ba010c0210c02 0x234445940858b42 0x42e62b850c8157) (w 0xf32011c0230971 0x2982089c2731306 0x2dc20b6c66712b6 0x234c3f241898dce))) (q (q (w 0xcd41ab41f19022 0x18040b1896c841b 0x18c01580688433 0x18e15f82ac8057) (w 0x39243de88f91a05 0x68c30080d501ba 0x340c14080bc843b 0x116423e81a3026a)) (q (w 0x2f624084a1094a 0x143406e835110ad 0x1ac571890b0f82 0x180c300802d017a) (w 0x12942518459085e 0x11640158d43094e 0x892015c4a50946 0x208c42b81b3141a)))) (q (q (q (w 0x1e0401d84e506a2 0x7bc03a8839109a 0x10bc23f806b81ba 0x11643e0802b094e) (w 0x23205ec4810fbe 0x1d44403408d88b2 0x9e472f87bb1012 0x39209ac07502f6)) (q (w 0x7b43fc88390e32 0x22fc316869f026a 0x34c04787670caa 0x11f4301884f011a) (w 0x129c03a84a1094a 0x350c05e84590056 0x61c0d48178811b 0x15a42b5852501a7))) (q (q (w 0x1d4301830914f2 0x177c34f40e58ff2 0x1d4251883901ca 0x4d607e851a81cb) (w 0x3940f681ad0c02 0x11ec30180bd011a 0x14c22c84810056 0xae240847f0056)) (q (w 0x1ef2029c69f0ea1 0x2022046c0dd1c92 0x1bbc05486a90ea2 0x2f603a8667057a) (w 0xe7442385df00a5 0x321c03a842f017a 0x18043ef87c11046 0x213c25384590902))))))) (q (q (q (q (q (q (w 0x42c30c405388fa 0x1a7c372884d017b 0x11fc30186010ea2 0x12043ef8459085e) (w 0x1d441c88231206 0x129c0d380530502 0x1ac2b540538056 0x128c217847f0c06)) (q (w 0x1ae48184810fbe 0xa82072c52b10b5 0x3945638d7918ea 0x10bc23e8015109e) (w 0x374015805300ea 0x12043ef84a71206 0x2164363837c802b 0x134c035865710aa))) (q (q (w 0x1e040d58b5f0076 0x180c427884d002e 0x240c06e847d08fe 0x129c00a84810fbe) (w 0x23441440158056 0x271405e40179c7e 0x37434e8653052e 0x21443e0884d1016)) (q (w 0x11ec23f86030c02 0x213c1488459085e 0x1f7c23e80150002 0xbc450540158902) (w 0x1bbc32d81248057 0xcf421780538832 0x11f400a87df0002 0xc5c684406b8902)))) (q (q (q (w 0x2c7c4e2831d0836 0x1ec434e83eb0ca6 0x1ac1ce886d1036 0x1f7c000884f085e) (w 0x120423f847d002a 0x22d403d844280d7 0x4427842f00d6 0x543ef821d0526)) (q (w 0x11642528aa508fa 0xaf441a407b8902 0x18042c1807a817b 0x61a03dc26504b6) (w 0x35426783c30422 0x222c0f88829056e 0x204444687a70b06 0x96c132807b0f8e))) (q (q (w 0x180455282ed0526 0x543ef8001109e 0x11f423d8459094a 0xd8c559407b8902) (w 0x1ec00081790532 0x180425280150056 0x22d41ce80bc81cb 0x2acc557808d00d6)) (q (w 0xcf4427842f0532 0x1f7c03d88510002 0x11ec22c84a5002a 0x5e4072848108fa) (w 0x1ae252802b00f6 0x14c03dc0dd0f81 0x11f4427885b073a 0x1e82029c459085e))))) (q (q (q (q (w 0x5402984470136 0x11ec42884810fbe 0x26c115859680a7 0x1e84563871f1016) (w 0x1d443cb408d80ea 0x26c72986a90f3e 0x213c03a86490c56 0x1e5c57b87ac817b)) (q (w 0x18dc04d86ed0f4e 0x11f44278ae30c92 0x10bc23d8481002e 0x350c00a806b00ea) (w 0x167455e40dd88b2 0x42e5b4805281cb 0x11f406e808d109d 0x14c6a1806b002a))) (q (q (w 0x42c2f58022802b 0x5425084a50c02 0x1bc3d840158946 0x23ea011c81b1116) (w 0x14e31b86ed0c92 0x11f4427809b0c91 0x5c23e80bc80d7 0x1a8a037c48108f6)) (q (w 0xb44b387f9166a 0x1ef450d8c79100e 0x1d431b89a31052 0x18ac3198062811b) (w 0x1d43e0883900c7 0x213c037808d002e 0x120423f847b08fa 0x1f341ce823e811b)))) (q (q (q (w 0x1bb403187c70fa2 0x23c4417409b8c6e 0x8e404d88291066 0x148c57186370dda) (w 0x11fc30085f7011a 0x120400b8075002a 0x23623e884f08f6 0x5c03a87071045)) (q (w 0x23415c847b0902 0x23423682f8811b 0x214411188228137 0x1dea05ec47b00ea) (w 0x213c32480a90516 0x3746678c8681bb 0x5c03a847d0c06 0x11c3fc803b08f6))) (q (q (w 0x2f4016848115c6 0x315c037808d0c02 0x26c2fb85f50b42 0x1f7c0468601002a) (w 0x4643406f8902 0x26e300806f011b 0x2f632a862d1c61 0x2f44088e1b1039)) (q (w 0x37632a89870002 0x9dc72f84f10095 0x222c40d88b507d6 0x1954316898701ba) (w 0x48a085c0010b22 0x23f42df841d06a6 0x1f4c3dd839d01ba 0x408587c70fa2)))))) (q (q (q (q (q (w 0x69e05e84208217 0x11fc085879b0f62 0x26c6a18017109e 0x1204000833d08f6) (w 0xe3c14b8ae308fa 0xd4c375410b80de 0x201c1ce88df163e 0x20a441987bd1a7a)) (q (w 0x213c1c7810b0f3a 0x350c00b800108fa 0x2b8c23d809b0902 0x32085c06f052e) (w 0x5c3ce806b0532 0xa5c240847b1a86 0x169a035c10b00de 0xb4c0d287bb046a))) (q (q (w 0x11ec427829901ba 0x12040008297067a 0xa6445a40dd88fa 0xcf445786490c1e) (w 0x11f42408001052e 0x3740d3879a8357 0xcf4085806b0356 0x5c0378001052e)) (q (w 0x26c23d84811a86 0x1ba411f406b88fa 0x5e206ec39d062a 0x1bc00a82910432) (w 0x374428410b80d6 0x11f4427847b1a86 0x8fa06ec23515c6 0x272c44286a10dce)))) (q (q (q (w 0x11457941a78f56 0x1bac21f83e90082 0xcd435987571592 0x3743d8888b0fa2) (w 0x11ec6a180170636 0x419e884f0136 0x2b8c23e848100de 0x13740d340dd8216)) (q (w 0x5c427860301ba 0x11f4240847b1a86 0x37604d810b15c6 0x231c1e6831b1139) (w 0x8d41ce8655130e 0x1eb445488870d42 0x11ec6a1801701ba 0x1bc000833d109e))) (q (q (w 0x42c571847d0902 0x62447b40dd8136 0x3743cd88110f76 0x423e884f08fe) (w 0x11ec6a1801700de 0x376085809b0902 0x35045f888db02f1 0xe7432a89870792)) (q (w 0x206c40887bb16e2 0x294452a41898f36 0x69e516895d14c2 0x6ae300865310b6) (w 0x6240d58e311115 0x5c427801501ba 0x1954316806b0136 0x11f4000833d0842))))) (q (q (q (q (w 0x11ec0378d430216 0x9ca06ec8230902 0x69e11a81a70d0a 0x69c3e881ab0b21) (w 0x350c00b8601002a 0xcf4427809b08f6 0x11f4240806f0002 0x208c06e817b0216)) (q (w 0x222c4c88590834f 0x350c23d81a70f8e 0x4085833d0136 0x5ec23e848100de) (w 0x23da06ec82301ba 0x1eec0c485910dce 0x42c19e882301ba 0x350c00b809b00d6))) (q (q (w 0x11ec23f806f0002 0x120423e884f002a 0x1be000892e80d7 0x213c23d847f11ee) (w 0x194c4e289a308fa 0x17d455483128137 0x18dc03a82f302ba 0x54300809b17f6)) (q (w 0x204204dc9a300d6 0x268c04d80ed00de 0x3b4428406f88f6 0x202a06ec47b0137) (w 0x374561410b8002 0x11f4427806f01bb 0x1be24087df0f42 0x62600082f31565)))) (q (q (q (w 0x350c23e80dd109d 0x37631b89a30f42 0xbcc0ae8eaf0311 0x21600a8601010a) (w 0x1bc042807501b9 0x9a4330406f80d6 0x8c43640dd80de 0x165c11a822d0fde)) (q (w 0x11ec23f807504d2 0x11f4427806f1426 0x17d2011c0dd0902 0x8c179815d1556) (w 0x9a403580150c02 0x68c726406f80de 0x17c4179815d0626 0x208c037806b0046))) (q (q (w 0x8c2f8896e8047 0x8ac320406f80d6 0x1f7c411858901da 0x180423d848110a2) (w 0x17d42d2806f00ea 0x1c1a06ec601002a 0x21443ef882301da 0xae403780750902)) (q (w 0x297a037c47b01ba 0x240447b40dd8a4e 0x2220d3c08f0152 0x5423d84810202) (w 0x226035802302b2 0x2240378eb10045 0x5430085f7039a 0x39607281788203)))))))) (q (q (q (q (q (q (q (w 0x3b42c581211015 0x216c4118abd051a 0xbdc07287df02f2 0x100c42881010572) (w 0x1ac011808900de 0x11ec23e8481109e 0x1fbc1d284108047 0x8f424e406b8fca)) (q (w 0x1bc5a2806a80df 0x1d430186370dba 0x11ec23f8ae3033a 0xcf423e884f0902) (w 0x5e414e847d051a 0x8c5f980e50902 0x30a43f7406b802a 0x18dc03786dd0fca))) (q (q (w 0x213c19e8ae31af2 0x11ec23e828d033a 0xa6403a801517e6 0x100c1ed84810046) (w 0x2fcc0bc829900d6 0x3a035c023002a 0x3e03580150c02 0x22243e7804706c9)) (q (w 0xc0a037c0750fda 0x49a044c07503fe 0x1f7441f8cc3015e 0xae4174806f0112) (w 0x1fe434f89a3001e 0x175c03a85df0c6e 0x11ec0118ae30366 0x22c2007c48108fe)))) (q (q (q (w 0xfc440280110402 0x18ac1ef89c90786 0x59419e8caf0982 0x243c42787f902c6) (w 0x6cc007800105be 0x11ec011847f0902 0x3e571847d00d6 0x3c17182650be9)) (q (w 0x3e0118601002a 0x4602981a711f5 0x54035800f01b9 0x1204794400f8c02) (w 0x12a4036405388f6 0x63c12e821b121e 0x1b630080150c06 0x402983f30235))) (q (q (w 0x8c036896f0372 0x14e00a806b001e 0x214442682dd10ad 0x542fb850f08fe) (w 0x11ec02980750c02 0x223431a87a680a7 0x42035c07510e6 0x271403a82b100f6)) (q (w 0x120423f847b0186 0x11f442784810fbe 0xb7c174817910a2 0x11ec011805305c6) (w 0x165a007c00f141a 0x1624405822b0152 0x1d442787df158e 0x3c300847d0023))))) (q (q (q (q (w 0x14e240802305be 0x11c3fc819d0ab9 0x8ac3af406d805a 0x5e405980850ae2) (w 0x180402985f50b42 0x11ec00a8023001e 0x11f442780a90902 0x17d42d0817900da)) (q (w 0x54007860100a6 0x202c57184810fbe 0xde425a40538002 0x3c029801080db) (w 0x8c300847d0902 0x3e00a80230c2e 0x5617385c71d51 0x381c30283491311))) (q (q (w 0x1502011c00f0b8e 0x171c0078605035a 0x18e2029c0230362 0x1be1ce852b176a) (w 0x215c42d8f45109d 0x2134229842f10a2 0x1d400a80230362 0x125c3ef407b8002)) (q (w 0xf643fc8dcb011e 0x1ec1dd800100ea 0x14c302853d109a 0x8e2e3800f0046) (w 0xf3c42d806f109d 0x30242c585bb10a2 0x10bc229802316b2 0x403a800f002a)))) (q (q (q (w 0x5656382e70b8e 0x21c19186630c7d 0x31c1d882530026 0x195403c8645018a) (w 0x4e1f581291746 0x19540028645018d 0x26439981290026 0x99446c400587d6)) (q (w 0x38c03140138c02 0x14e3b582588047 0x19746ca843703b1 0x844cb40638af2) (w 0x1e630586ae80df 0xd6a03dc3e30cb9 0xddc32e4085929e 0x2260008838810f))) (q (q (w 0x2be3c780390fd9 0x2ce31b865d1cd5 0x1ddc3b983970f11 0x359a061c7850f0e) (w 0x25f2062c27d0352 0x182c26840c79a8a 0x4ea06ec0750c22 0x213a072c1470902)) (q (w 0x27c09f81018916 0x10d4429411b811e 0x5661fb81988243 0x204c3d488eb1131) (w 0x6662e389aa831f 0x1a9a0d3c47b0011 0xdc435b41ab8402 0xfd42bc865d0862)))))) (q (q (q (q (q (w 0x76631b894902d2 0x12aa0f8c1f701b1 0x1cc20e41f787ee 0x18dc37680e70c92) (w 0xc6c1f183ca80e7 0x1bd423784228433 0x10b406a8127117e 0x8a629983a2843b)) (q (w 0x8b61cf80a30935 0xd0a11cc42f0af1 0xdac387423d8b8e 0xbe1f5802e847f) (w 0x2082120c0ed0245 0xe6c2be424587ca 0x1c9c30d86810466 0x152428e872b0e4a))) (q (q (w 0x7c00581c30336 0x363c0f287050656 0x17f4386862b0cee 0x41c1a08631145a) (w 0xb2435f400b8976 0x66e16f8ecc803f 0x70e1ed829f1a8d 0x8ce2188433135d)) (q (w 0x216a127c2350cbd 0xe3c3d742539a92 0x96630886150f66 0x387212ec60b0f6a) (w 0x6402642639c3e 0x1365e381788033 0x171c28d819d056a 0x132446a85b284eb)))) (q (q (q (w 0x48c58f83bd0caa 0x4bc42a858b0fbe 0x7b46d78587005a 0xc4c2e38275056a) (w 0x27c6bc8d3f10ba 0x213c16f896f0f42 0x4be06a80011016 0xc6c30883771699)) (q (w 0x262c426885319da 0x28c40a9891d19ea 0x215411587330fbe 0x7b46d78199005a) (w 0x34fc04f8275025e 0xb7c189896f0f42 0x2174000884f1016 0x2304471412f9af2))) (q (q (w 0x213442c858b0636 0x14cc04f857f10aa 0x1e8469f853d0a7e 0x21740d6896f025e) (w 0x4427880b1af2 0x1684685412f8b8e 0x844104820502f2 0x4be16f85c7025e)) (q (w 0x343213ac0f908b9 0x82610481790422 0x6a40ce835d0ad5 0x377c00c42778a66) (w 0x4c086890b02ce 0x123413b817911f2 0xb7c4b783130b8e 0x98c29988cb0c0a))))) (q (q (q (q (w 0x82422685c70366 0x2a6a00cc2df025e 0x98c2998019001e 0xb7c097844d0366) (w 0x4c420f848e8033 0x3c2e388f90026 0x59c07b8cfa84ef 0x7b40998061091e)) (q (w 0x5e40d4819d0ad6 0x641a1800f04ee 0x25bc0d982630a66 0x41048313089a) (w 0x6b409782df0b8e 0x206430a88128033 0x4be12e87a880c3 0x171c00082df19f5))) (q (q (w 0x3cec098848e8267 0x35434d88968263 0x391c35642099276 0x1e2444a88651176) (w 0x9763fc893b1126 0x96430a84691111 0x24ec104806104ba 0x6442785db01f2)) (q (w 0x6c42e380df10b6 0x4cc70a829b085e 0x7345b9817705be 0x12c26340f98002) (w 0x96430a87ed10d6 0x1a6a104c00100c2 0x214c1048649077e 0x150407c833d0ff2)))) (q (q (q (w 0x6406f81310c0a 0x2dcc217890f0362 0xa6c2e389330b72 0xb7c0bb81cd1c2a) (w 0x409982b501aa 0x1e6449f87e681f3 0x136425f41318c92 0x18543f683bd02f6)) (q (w 0x135465442098002 0x8243f383bd02f6 0x213c19e813100c2 0x3e43fc82750002) (w 0x37c09980d5021a 0x2dcc217890f0032 0xa6c2e389330b72 0xb7c0bb81cd1c2a))) (q (q (w 0x22240d5878680c3 0x385c67d40df8fca 0x2dcc030815d02a6 0x171c00081cd121e) (w 0x27f2030c17705be 0x171c00089330b3a 0x43616f8a0a81f3 0x243a098c0f900c1)) (q (w 0x4c40bb82df02c6 0xb7c0a5890e8263 0x10bc4d6413382ee 0x4c442781cd16e6) (w 0x8242c589328413 0x2bfc45842098b8e 0x25cc72f8951117a 0x4a432a86570c5a))))))) (q (q (q (q (q (q (w 0x1fc43c980a90072 0x213c14d8209103a 0x1fe409880090b8e 0x57c09980190002) (w 0x169c3d4410d821a 0x3e2098c5791026 0x298c030c061021a 0xc4c4b08ab281f3)) (q (w 0x267c3c5410d8002 0x1dcc3c989c908ca 0x2014057c0af0072 0xf7c4d387e88267) (w 0x1e643ec87ed0fe2 0x8263168e5e82bf 0x4a42da86550302 0x40af80af0266))) (q (q (w 0x154c2c58842815f 0x195c46a87350b5a 0x138430782010caa 0x1dec40c88150252) (w 0x2bc6a087f5103a 0x54c3fc833d02be 0x6416f884f021a 0x2032057c00101f2)) (q (w 0x2054339831b15d2 0x213c6a087f50f36 0x400c80af01f2 0x32bc2988366821b) (w 0x21542ad802d1ac2 0x1fe4057800f021a 0x40a9833d0032 0x2aca086c1530fbe)))) (q (q (q (w 0x4057810d030e 0x2be07c801905be 0x3b5c68a85091ae9 0x5945e08ab304ca) (w 0x171c000800f015e 0x2be07c806105be 0x221444489991119 0x216c2958605083e)) (q (w 0x14242c380d5085e 0x23e44fb898d1a2a 0x61c1328ed704b6 0x171c000884f1566) (w 0x3534030801905be 0x1922086c0f9015e 0x267a094c2b701aa 0x219c43787a31c72))) (q (q (w 0x63a099c86b101a 0x32a4448889509c2 0x4c212ec9f71132 0x10bc71041318002) (w 0x2bc4fb8d4d0262 0x184115884f01f2 0x15c41cb88108263 0x4cc21180470ed2)) (q (w 0x9744fb85c71936 0x1fe40af833d015e 0x442780f90032 0x2062098c1310456) (w 0x1a3446a8b551212 0x10bc1fd86ff0df2 0x9744fb8d4d0262 0x643fc815f015e))))) (q (q (q (q (w 0x8ac000884f01f2 0x4cc24288108263 0x20643cd870910ee 0x353411581310b2e) (w 0xcf4057825d13ee 0x3e400c87f902be 0x57c0948001109e 0x27dc16f85c7067a)) (q (w 0x3e405780190ff2 0x149a094c001109e 0x12340308b7314da 0x9744fb8d4d0472) (w 0x3e405780190ff2 0x4c60948001109e 0x1972099c48d18c9 0x4a40a781311276))) (q (q (w 0x442787f904ba 0x3e44fb810d1a9a 0x1972094c019015e 0x2bc07c8d4d04b2) (w 0x57e21b85788263 0xddc3d181330f4e 0x1dcc3cb82590262 0x2bc07c8d4d0b8e)) (q (w 0x419e814f123a 0x57c4084131821a 0x171c1bb880d0266 0x1974000891d0f76) (w 0x4c404f89dd0ef6 0x213c05780f91a9a 0x434000833d029e 0x4c453888128263)))) (q (q (q (w 0x4c60578001109e 0x18400c83270371 0xc6c43281338a62 0x9c434586dd0796) (w 0x1fe465488911026 0x2bc07c8d4d0252 0x4c400c8001109e 0x30c24289bc82bf)) (q (w 0x184447584df1d8a 0x1fe40c0853102be 0x6442780af0252 0x34e0698ec48187) (w 0x34c3c980c30f15 0x4a407c80610032 0x252422483fa8187 0x9c41de868b1c1a))) (q (q (w 0x23ac02187c309c6 0x219c437855b02b6 0x1f8471c8783078a 0x353408687f90186) (w 0x442780af01f2 0x10e0af81310032 0x30e649855b0fbd 0x228c01c80050ce5)) (q (w 0x59c08180c30fd2 0x4343fc804300b2 0x213c05780f91a9a 0x125a002c1310032) (w 0x10e3fc87e913de 0x1b7c32d81d50fbd 0x14021831b0796 0x2bc07c8d4d0ff2)))))) (q (q (q (q (q (w 0x160988019109e 0x60418d87790795 0x16c421789b68087 0x4cc1e2886f07f6) (w 0x1a2c4bc89490e96 0x1fe40c0804304e2 0x2bc07c8d4d0252 0x57c0988019109e)) (q (w 0x4cc043886680b3 0x53c02c89ef0f16 0x35340868129000a 0x160af80af01f2) (w 0x4c402181330f45 0x4a43fc80050f56 0x213c05780f91a9a 0x192c0b340058032))) (q (q (w 0x204403080d3090a 0x27743cd87d9072e 0x213c057810d0252 0x407c815f0032) (w 0x1d944064043800a 0x4c44278d4d0086 0x205407c80af13ba 0x24a2021c001000a)) (q (w 0x203202cc31b06ee 0x53c3bd80590266 0x144ee88150086 0x434094813102be) (w 0x3e442780af1a9a 0x136c0dc40058002 0x13ec021c19d0352 0x1400c806101f2)))) (q (q (q (w 0x1845e181b880b3 0x61c02c80050032 0x18400c804302f2 0x27c6e64005800a) (w 0x64426b40198f52 0x25bc002404389f6 0x247c403400580c2 0x1663fc87bb0ef6)) (q (w 0x21c2030c61501b9 0x18243c740af8c9e 0x182440c40c38f2a 0x34e03a8001103e) (w 0x37603a851914c5 0x1fb207cc5cd10b5 0x1e82081c7f30c12 0x183c40e410d8132))) (q (q (w 0x4a603a80011032 0x4c6448860b1149 0x58c3da86070f65 0x1e22099c07513a6) (w 0x182c3c4415b8c22 0x1fec3da415f8f2a 0x1fec3d4416793a6 0x59e4e981670c16)) (q (w 0x1d20c3cde100e9 0x184449412f825e 0x2444462844e80c3 0x204c305881e83ab) (w 0xd1a11cc0750002 0x96603a821b042e 0x97640f86071039 0x19c4316810d04dd))))) (q (q (q (q (w 0x24c2131c03903c2 0x9644a142758002 0x9e613a807484ef 0x1d400084bd1565) (w 0x43435389c884f7 0x4a413d816302ca 0x9f60f7807507be 0xa6c13fc3fd1a31)) (q (w 0x14652825f04fa 0x1d400082790b8e 0x9e613b800f04b2 0x96c13a819b04f5) (w 0x9dc03a827902a6 0x171c3488ca48337 0x93446680750002 0x40cd89f7119a))) (q (q (w 0x66e13b825900ea 0x93600b83c10511 0x96c03a80010491 0x53c0ad8ac084b3) (w 0x794023803d13aa 0x604136868912e6 0x14bc29889ef05aa 0x56e03a800113ba)) (q (w 0x56c03780051261 0x8ac000838f04b2 0x56e0cd80750626 0x56c1248d7913ed) (w 0x56e03a825b0002 0xe410087330f5d 0x4a44e4826384c6 0x54c0b18d7907be)))) (q (q (q (w 0x287a13ac07502ca 0x202c39987e90302 0x6a43a38caf0f42 0x9d44018aff0546) (w 0x59412c856f0b82 0x56c007816302a6 0x1d4000831304b6 0x9720adc19b0456)) (q (w 0x38409980390e66 0x5940a98001108a 0x98c061413380ea 0x4cc08280d30206) (w 0x1d40b1815302ca 0x127c1da815e8267 0x1ccc01680470072 0xda212cc2390066))) (q (q (w 0x127c0198531091a 0x4b40a7815f007a 0x274c14d812f04b2 0x1d40cd83130266) (w 0x966016815b0456 0x60412dcd810261 0x274c11c8259143e 0x1d418981330066)) (q (w 0x56e0ad819b0456 0x66e4528609113d 0x972124c56f0491 0x20da12cc0750002) (w 0x213a12ec82b0c16 0x33c4b5416782ce 0x3072067c9d300ea 0x56c15880750002))))))))) (q (q (q (q (q (q (q (q (w 0x1d414c89d282b7 0x9d60ad858884c7 0xb401e8369093d 0x7cc305885284ef) (w 0x794337895d055a 0x8e40c082b904ee 0x172c300818704ba 0x51413182750bfe)) (q (w 0x7ce03a814f02be 0x113c29884df069d 0x1a5401e870d093e 0x216c11a82a91476) (w 0xc3c0a7815f03e6 0x60415c806100ea 0x98c0c3825d0472 0x1a4c3168c9c83e7))) (q (q (w 0x9d60c082350552 0x27c09e8021109d 0x794138802d011e 0x1a5434989730c5a) (w 0x2da42dc834e84f3 0x2884138427b8c06 0x4e409d808f005a 0x9e415680d504f6)) (q (w 0x216c097818113a6 0x61c12e81f304ea 0x4e611c82b904c6 0x73c0bc82670b09) (w 0x56c13a885b0272 0x61c12e82b90472 0x1d44e9829b04c6 0x4c413080ce8273)))) (q (q (q (w 0x76c6f140cf8272 0x4ee0ad85848273 0xd4018809303a1 0x794138826d0063) (w 0x7e438886770d1a 0x4ec42d81d5089e 0x57c0a585b9025e 0x6fc10b810f0626)) (q (w 0x13d409881790302 0x274c03084df09de 0x4e406780750472 0x143c2988566806b) (w 0x18428385030232 0x9b40fc80308127 0x1a3448881e504e2 0x263c04987230cee))) (q (q (w 0x52c09784ed04ba 0x60425d831302be 0x4c40df8217021e 0x56c14c8d8102f2) (w 0x16ac11c80610a86 0x4e4067807513a6 0x841e94031806a 0x8e4047809f109e)) (q (w 0x14c42468276806b 0x25cc0f2803d093e 0x16ec01a82710d12 0x57c0a5812f0276) (w 0x5e410b810f0626 0x8e44e9818104c6 0x216c09c80cf00ea 0xc64e9825b0062))))) (q (q (q (q (w 0xe40af8c570d89 0x2642638741093e 0x4b4149829b025e 0xa6411c81810062) (w 0x59a01ac07513a6 0x158460a808f0132 0x57c01c823903b6 0x19d44d18031025a)) (q (w 0xd40f7821f1222 0x4c411c80750302 0x3332018c9d31b02 0x27cc42d80358bfe) (w 0x5e405281d704ea 0xa5c14d8aa504b2 0xc40ad807502c6 0x2822030c4c30572))) (q (q (w 0x9d40d4885b006a 0x412c82a313fa 0x202a01ac15b00ea 0x401a880304ea) (w 0x98403a82b90062 0x1c5a01ac0611046 0x1d401a82d905b6 0x24e46e807480c3)) (q (w 0x23c049810d1089 0x794338862d04e2 0x6a43a380af007a 0x264c0708181052e) (w 0xd416d806104b2 0xd601881db00ea 0x250401a8d8110a9 0x1d40b28aa4806b)))) (q (q (q (w 0x14bc14d84f8807b 0x75c02e8e9b0ada 0xe2c03a816502f2 0xd60188035007a) (w 0xd403a82991281 0x4144fe81b8806b 0x1d4000831302c6 0xc601a803103b6)) (q (w 0x1d201ac0990f39 0xa4c03a403d8216 0xc410b821b02f2 0xaa2018c94100ea) (w 0x17611a8d8f0c3a 0xc41c7817107a1 0x1bc002406180ea 0x170461b406f80ea))) (q (q (w 0x1d44b880308127 0xc4c0b182a2814b 0xe3c057c0750002 0x1f7a049c09300ea) (w 0x15407f891f1d06 0x87c3c087c11046 0x2d4002809303de 0x1d42fb845308b2)) (q (w 0x132049c5c103b6 0x24c29285c102b6 0xc40308349014a 0x1860ed81b8809b) (w 0x24e03a81530625 0x186018852500c1 0x33e2f98c3d0b49 0x2bc25782650bf1)))))) (q (q (q (q (q (w 0x33c2f485630626 0x1340188075071e 0x33a052c0a500c2 0x33e03a8031071e) (w 0xe3c00086211511 0x1d40ed80cf0bfe 0x18401880a5009a 0xc603a80311c8a)) (q (w 0xc4026c1db171d 0x265411a824c8063 0x18601880170e6e 0x18439b854b1031) (w 0x35e442d8513002e 0x17dc76b8453015e 0xc40ad80010a1e 0x180c2ff8193009a))) (q (q (w 0x1d418981650126 0x16406a8198809b 0x20643bd82010e6e 0x56c0ed80750002) (w 0x379428940598062 0x17fc0c981b9039a 0x37a052c60300ea 0x7944ce833504d6)) (q (w 0x25cc4df824d0a0a 0x195c4ca85b50e36 0x5c14487370ca6 0x3ea067c5ff0062) (w 0x180c03a85ff0326 0x22f43c640df8126 0x60406740e1914e 0x195c4b980e103ca)))) (q (q (q (w 0x64c02680590512 0x37c0b286030bfe 0x1d40498313014a 0x1360ed803102b6) (w 0x35e4337805110b5 0x244c3db80e303c2 0x1f6c3f287d907be 0x59405280df009a)) (q (w 0x76c00081930126 0x17fc301803102b6 0xde01b80750626 0xde01b803110b1) (w 0xda026c93d10b5 0xd201bc1db17ba 0x3440387db0536 0x248a006c0750002))) (q (q (w 0xc430940358062 0x1d02028c037038e 0xc408180d3021a 0x2014100885880b3) (w 0x4cc061805904d6 0xc4c04981650206 0x34c019829b00a2 0xc403a803700b6)) (q (w 0xde01889428067 0xf2025c04b03c9 0x208c42d82a9046a 0x24f4025866f12ba) (w 0xdc16f82b902b6 0x28ea025c0750066 0x202c42a82350302 0x14649e885b1046))))) (q (q (q (q (w 0xae40ad80010096 0x1d4019803705be 0x56c00080508097 0xcc01b82df0572) (w 0xbc402584f300ea 0x1d4019803705da 0x1f7a019c0311246 0xe40814037946a)) (q (w 0xa6403a404b8186 0xbb42d14051806a 0x1d4028894302f2 0x14601a85ff0062) (w 0x54c4a1802b00e9 0xae028803100ea 0xc4c14d83871b65 0x11c0b282150a9e))) (q (q (w 0x5cc03a81030096 0x1d40fa803680b3 0x1dcc232808a806f 0x43fa8039002e) (w 0x1f9200bc1db00ea 0x1f6448987db0d0e 0x405280df002e 0xa6c2ff819303b6)) (q (w 0x32bc29d893d05e2 0x56c03a803702ca 0xd4028802b00b2 0x71c01886030066) (w 0x5e018896900a2 0x1c6c281854509d9 0x244425d81d50cde 0x76c5ee402b8b56)))) (q (q (q (w 0x1846c18cae8067 0x1f7c03a800103b6 0xd60078017137a 0xc43f489130055) (w 0x1e844d186d0806f 0xe606d82af0d2e 0x1f2c3ba82010055 0xd401b80390f9e)) (q (w 0x24c14d8031046a 0xcc189815d02ca 0x34353403580ea 0xc43be87db132a) (w 0xde0078996801b 0x59404980350019 0x216c03a80330626 0x12006c017006e))) (q (q (w 0x1d400685c7096e 0x360188969002e 0xce42783fd11dd 0x215a01ac4d310a9) (w 0x1d4000880b001a 0xac2a6805c801b 0x215c41188550302 0xb7c15c803110b2)) (q (w 0x29ec01e8075001a 0x5c0ed80750002 0xc4491815b009a 0x44a006c0311286) (w 0x5e04f831b073a 0x8d40c088510066 0x216c42a884d11e6 0x180c29a85371286))))))) (q (q (q (q (q (q (w 0x24c434c8c9f0b12 0x202c00681db1046 0x12015c0750002 0x3744a1800f156a) (w 0x213a015c0750056 0x8d40c083f9002e 0x250c42d885502e2 0x172453d882310a2)) (q (w 0x17fc2e885cf0b86 0x440587a10056 0x5e00681db00ea 0xae07182c902d9) (w 0x5f43498a03075d 0xb1c1618227055e 0x175c26185ab09fa 0x35e442d82350402))) (q (q (w 0x6ac3db4031801a 0xce03a8001067a 0x14d40188c7b1375 0x346bc885b046a) (w 0xc406d87de8063 0x54c19e815d0066 0x208c03a8001002e 0x1fb446988308063)) (q (w 0xc43c040338f9e 0x5740b2884f0066 0x35e442d810502a6 0x35d41fc801700ea) (w 0x4144a1800d0a6a 0x2642ad4031802e 0xce02581030336 0x54c000827f0009)))) (q (q (q (w 0x1ae201bc01700ea 0xe603a8001132a 0xfe44278b5d0fbd 0x170c046885b046a) (w 0x1e8401980370072 0x14dc65781050062 0x5c0a98165001a 0x26d4019403780ea)) (q (w 0x54c0b2800d020a 0xc43d0803700ea 0x1d4000880b002e 0x41400789428063) (w 0x1eba00bc0170062 0x95442c40318c1e 0x13f442e89410c1e 0xc601887b28067))) (q (q (w 0x5e00680170065 0x5c14d80330019 0x1454429400d80ea 0x3403a838f002f) (w 0xe60238240806f 0xde006803712d1 0xf42025cd7910b5 0x1692006c00d006e)) (q (w 0x1d44c6826500de 0xdc29c8cd0806f 0xc4c0b189fd16e6 0x343fc800107a2) (w 0xcc640403780ea 0x3ad401b83d1015e 0x382c27c4037806e 0x179c00687f90352))))) (q (q (q (q (w 0x3c299856b0ad2 0x343fc8313095e 0x1361e8803700ea 0x44fe80330375) (w 0xf4403a831302c6 0x18b4137822b0a26 0xf0c04c86c30caa 0x4a401883df034a)) (q (w 0x57401b8453009a 0x1d4189809302c6 0x844491403187a2 0x1d400687f90062) (w 0xc41028a628063 0xde03a800d0ff2 0x1d4018838f12d1 0x1466bc8030809b))) (q (q (w 0x4343b380bd1045 0x144226885b0536 0xc4c026815d0062 0x1d400687f9006e) (w 0x2f43684037807a 0x1f1c11788290f4e 0x23cc03a80011022 0xdc028844d10b6)) (q (w 0x1fe40c980310536 0xf60078075001a 0xf42e2803710a1 0x1d4018838f12d2) (w 0x1d46aa899a806f 0x13401b800d0ff2 0x1d401882991c9a 0x1d45318030806f)))) (q (q (q (w 0x343fc8037035e 0xbc453180328063 0xc2019c0750062 0xc201bc0751c8a) (w 0x1d401b8033004a 0xc656c8124804b 0x250a019c0251281 0x245c0194037804a)) (q (w 0x343fc80750422 0x4140128016801b 0x360198037001a 0x3402380d10c6d) (w 0x963328952802f 0xce0bc81c91d99 0x165a01bc0e70459 0xeb411a80d51d56))) (q (q (w 0xe44426403d801a 0x14600683ac809b 0x1dac470809f0f45 0x16e2e5885a80b3) (w 0x216a02ec24310b5 0x161c42d40618afe 0x1d62c2885a80df 0xf1a045c5c910b5)) (q (w 0x341fd408d801a 0x2662e0885a8127 0x1552052c00d0b5d 0x342f140af801a) (w 0x30e0068498817b 0x1272067c00d0609 0x342c740d1801a 0x36e006857881a7)))))) (q (q (q (q (q (w 0x165a06ecac710b5 0x344ab40df801a 0x39e00686fc81c3 0x17ea07fc00d0bbd) (w 0x343154103801a 0x42e006862e820b 0x18da089c00d0c61 0x342fe4119801a)) (q (w 0x4a60068ad2824b 0x1902096c00d0c75 0x34324412f801a 0x4ce006876e8263) (w 0x92a09cc56f12e9 0x3432e413b8ade 0x5762b784f682b7 0x1a6a0afc00d0cfd))) (q (q (w 0x375c42d4163801a 0x59e2b78e1482cb 0x1bea0b6c00d0d91 0x34382417d801a) (w 0x64e00689fe830f 0x1c1a0ccc00d092d 0x34233419b801a 0x6a60068396834b)) (q (w 0x216a0d5c56f0e25 0x3416541bf8706 0x73e006874c838f 0x4aa0e8c00d1729) (w 0x34336412b801a 0x75e0068c5283ab 0x1d4a0f9c00d09fd 0x3411841f5801a)))) (q (q (q (w 0x32e00680ca83f3 0x216a04bc00d012d 0x3405040b5816a 0x5a600681688143) (w 0x362100c00d0a55 0x1f5c42d40d9801a 0x84663a885a840b 0x1d9210ac00d1229)) (q (w 0x3419d4217801a 0x89e00683648437 0x41a116c00d12f5 0x3416e4107801a) (w 0x20e0068082845f 0x18a118c00d0e01 0x340114063801a 0x8e600686ce8047))) (q (q (w 0x88a036c00d00d9 0x4442d4223801a 0x86010885a8023 0x7da0f8c00d03e1) (w 0x340c741f7801a 0x9060068984831f 0x5620ecc00d03b1 0x340434159801a)) (q (w 0x342b780b2810f 0x876006821c8167 0x24da039c00d00e5 0x3403d4243801a) (w 0x2e006800a80f7 0x42a006c56f0031 0x58c42940198c5a 0x58a126c9f90497))))) (q (q (q (q (w 0x29f426e4255886a 0x12ec04788550a7a 0x122c19a810707b2 0x2a64426810b0c5a) (w 0x23c06f425999ee 0x2dd4245822b07b2 0x33ac689825901f2 0x96e1bb816284b3)) (q (w 0x49212ec0991929 0x171c29442618eda 0x65e0e6850b032e 0x36a131c1eb09b9) (w 0x1d544124265885e 0x802133c8311056 0x261c085426b81c6 0x1240f6426d9852))) (q (q (w 0x82e0c5853d0416 0x1fe004829700fd 0x214a13ac5d902c5 0x9de21784530186) (w 0x71a070c39d01c1 0x271c44141c7857e 0x9b411a882884f3 0x5c442c427b81be)) (q (w 0x9fe1ce865884fb 0x15ec0b682570b35 0xca0b6c23701de 0xa6478c40338526) (w 0x121c3008293061a 0x204a142c1450902 0x42c0318987001a 0x1234000800d909e)))) (q (q (q (w 0x35340a28487029e 0x52c2458481050a 0x24ec243824c850b 0x5146108481091a) (w 0x9361428603029e 0x934006cd4d0019 0x121c0a2814f0296 0x122c0008481091a)) (q (w 0x4246800c8297 0x3624384810916 0x52c00682990065 0xce2c6812c801b) (w 0x4b60b1895f01b5 0x52c552829912d5 0x9346a680da849b 0x12340968bc1043e))) (q (q (w 0x12044fc814b0916 0x298a10fc00d090e 0xac415424d8bb6 0xe740198899049a) (w 0x204c3e4889b0f52 0x213c006821f1106 0x12044fc848b0002 0xa44012400d890e)) (q (w 0x21c40158824804b 0xe7409487c3101a 0x220c12d87868067 0xac417421f864a) (w 0xcc45687cd102e 0x47403f821f073a 0x27e40068009004a 0x4427814b0902)))))))) (q (q (q (q (q (q (w 0x96243848d0916 0x120400481af1289 0x360068297004a 0x2414881571361) (w 0x121c1368850804b 0x27c492848b109e 0x122c42784811016 0x3401287a10002)) (q (w 0xa6c3d0400d8902 0x208c676826a804b 0x5e2015c7c110a2 0xce0c4800902ae) (w 0x1ea46a6842f0125 0x68c01982910026 0x9401582f3183e 0x121c24080ff0dea))) (q (q (w 0x34002814b109e 0x27c13d40258916 0x27c718402b9016 0xaa019c8131056) (w 0x14240803307ca 0x42c3168025001a 0x122c000884f090e 0x965d980da801b)) (q (w 0x8d4160873b146d 0x9440988411132 0x342408281052a 0x94429402b873a) (w 0x3a2442b40258902 0x122c427839d0252 0x240158025053a 0x484245884f0902)))) (q (q (q (w 0x20fa015c85f0902 0x20fc44782c10472 0x213400684870056 0xae41187a1091a) (w 0x180c405814d09b9 0x1e84147810b0c5a 0x78c15040339046 0x1204004800d0996)) (q (w 0x180c27d803480ff 0x36440ba84c3006b 0x1e84300807f1dae 0x27e2015c02b0066) (w 0x3cc012842f0026 0x180414a88f9109e 0x332424084870916 0x1e84240800903c6))) (q (q (w 0x79c28b40258056 0xce02888228057 0x1f2203fc0bf0049 0x21044158813038e) (w 0x2fa090c279017f 0x1f0a05fc0e303a2 0x101201fc0bf007e 0x10dc09640bf9b02)) (q (w 0xe7401f81211482 0x2874133403f909e 0xf9413d414b9056 0xfc40887a7013e) (w 0xfe427814b0242 0x353427785e50385 0x19ac1924121909e 0x21420a5cd95012e))))) (q (q (q (q (w 0x27c0a5814d842a 0x52e42788531016 0x1e240abc20301b1 0x4841f289351082) (w 0x47442787a10296 0x34243848d0916 0x21920a5c48100fe 0x24ac3c441899aa2)) (q (w 0x308449a8157038f 0x74604486031a9a 0x3820eec1dd0295 0x3544dc885319da) (w 0xa9447c84870902 0x386006807f0c02 0x1f2441581fd0ded 0x77407080630f12))) (q (q (w 0x7440448dc50ff2 0x1204243807f0296 0x2252070c48b091a 0x3084031878902ae) (w 0x122c30181d101c2 0x22403f8487091a 0x1ff2031c4810296 0x308443d84cb1b0e)) (q (w 0x7dc3fe40e18c06 0x1aa40708dc510fe 0x10dc1bb80c30dfe 0x21d43d2878510c2) (w 0x22403187c510e6 0x123424584870296 0x1e22031c48100fe 0x15940bc40e183ea)))) (q (q (q (w 0x24ec217812b0e86 0x56c06d86f506d6 0x224070860101fe 0x77640080d88297) (w 0x4c09541e383b6 0x3fc06d86f5085e 0x78c610814b01c2 0x13140e880890c06)) (q (w 0x121c246848b0202 0x4e031848100fe 0xa7c277893b02b5 0x1fc24685170316) (w 0x18e00680130902 0xf943df81570f3d 0x4864278121038e 0x1e540d2842f10d1))) (q (q (w 0x1dfc1ce86bd013e 0x21c3c387930ef6 0x13ac42786010f42 0x1fc243812100c6) (w 0x34009848b0902 0x2102031c48110a6 0xbc3bf408781c2 0x241438787730f26)) (q (w 0xdac49d8377085e 0x64a070c15b01b6 0x1e0c02c8c290dae 0x384431883b101a) (w 0x18c3fc80870242 0x122c3008013109e 0x3403f8487091a 0x1c3c49d40138902)))))) (q (w 0x27c0a6405986d6 0x213c40588530f42 0x4c2038059090e 0x1234240807f0916) (w 0xb3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581239),(1,220453289410566),(2,139102583791803),(4,123160269013145),(5,307043890381960378622180450342),(6,1040454122422394995),(7,16980386015),(8,9224335912740700012658),(9,69823694303475996506062963),(10,1139534413333717165),(11,43433863667738),(12,311),(13,8265145753304180457519),(15,4612231017210392829981),(16,14967038066),(17,50032141623325),(18,1040454120140333080),(21,127008559734959),(23,76473782453520594389966873),(24,270248415315836950),(25,102262299353114),(26,1117024663949869158),(27,856757880895007686586643243027),(28,86441553765684210439544854),(30,5903674254000852000823),(31,326708295050078096768923322557646622621811),(33,74962256325246106538983592),(37,16980582514),(38,113259361722383),(39,1080978821279375503),(40,63225878470682),(41,6752292044734570119321),(44,69823694150353609175466099),(45,16846119026),(46,102816485367922),(47,1035949972367810657),(48,16779214962),(50,37222603098597378193688949778312970376),(53,931005870987166365753912754266),(54,13577312604387052888081),(55,137455329493106),(57,50032745373715),(58,16376021106),(60,563013732344275036),(61,66526963753040),(62,76171182126842491329691744),(63,1040454120140644467),(64,75566165760667019000397979),(65,1117024111509758049),(66,1932087675817869326),(68,1499200),(69,16846250098),(70,193520556769360),(73,193520556802136),(75,34760196392146838866862102),(76,16980598898),(77,119850727104539),(80,56628540203022),(82,206716307144808),(85,8356976750423048717442797521272897),(87,1657386792527724592),(88,716156463123382358),(89,67707889642668919230169110),(90,995415378846400626),(92,122609439457431),(94,1711436585126035516),(95,1085494518823461078),(96,175930249584699),(97,193520556802128),(98,8597025012095827361942),(99,67707741789496453070594108),(101,50031738740758),(102,544999333096554584),(103,21475369020),(104,2080555022),(105,1693419988063027285),(107,100615582834774),(108,532528),(109,6510313560),(110,12550856818),(111,3691397142),(114,1013397337870123150),(115,27506272499040244306853919),(116,1751930493697449994),(120,14967038042),(124,16845856882),(125,9224371956381058842780),(127,413),(128,14966579286),(129,8121122904),(130,432),(131,7181451338),(132,562999985562935327),(133,420),(134,83566574952471),(135,869298093786652817),(136,56826155070416369027842188),(137,416),(140,428),(141,5866758247851269234711),(145,1288046537603203086),(146,424),(147,157232243359758),(148,481935743771099215),(150,72543814282106352517783644),(151,3959832602),(152,2080587798),(153,4243215057748501389391),(154,75565907348598160310386844),(156,8486340044054076768371),(157,837770147146154099),(172,4612231011163414683673),(173,6510280784),(174,9298280541413661409395),(175,517972787932479526),(177,6510313552),(178,139100369076338),(179,76473708738638733941047411),(180,1585320401255915597),(181,12765664863547799822362),(182,61816606602597340968607646540515205139),(183,1139541562709696626),(184,16175079502),(190,63229100089418),(191,856711332602670283501880361034),(193,563003285842878489),(195,3221610534),(196,8265105228602035347534),(199,614085966046746482738434072614),(203,2056429),(204,43433863667734),(205,4027015194),(208,128108541165735),(211,122610244763801),(212,436899197472727065),(213,76473708738638733941039219),(219,114852565058373786924490781),(223,129208119828594),(225,574471885158684338592804446295),(226,104576031436796394391986205),(227,8264825971336050040848),(231,136355549855832),(233,1121528813870252205),(234,8121024600),(235,14020088505352482938909),(236,1837521980388663321),(238,131953073455169),(239,1360149214235320358),(248,4362461225),(249,1032479775976032704315389599826),(250,4362461201),(252,9150666050929243381857),(253,122059683651726),(256,517964540790104090),(258,1126036807584383090),(259,6936809416135599331503817682403334),(260,1896063275570085919),(261,1040427732532715665),(262,12322906976431257542670),(264,122608097337458),(266,34760196392146288641253398),(267,463919145969901590),(268,103367622153040725921095702),(269,37783175096029308653264927),(270,75566055066624700537102350),(272,240185758052304044438235201542),(273,50031738740750),(274,1080969475564880016),(275,50029859676174),(276,1085463728604979342),(278,4464634540572782411798),(279,59380809293903),(280,3948067152569081397327),(281,1747449987975569480),(284,532540),(286,1139543211775582383),(287,1121528813869989969),(288,7583834159),(289,53332421509149),(290,12987016787981570269209),(292,100067639189619),(293,15033139280),(295,563013179702468663),(297,14698299506),(298,68725987041360),(300,118210050777247),(302,139100704653426),(304,63229167231079),(305,130857387286671),(306,14831853656),(310,517963990832963606),(314,563014282167197776),(315,1585406171888181328),(318,15100411982),(319,6937391256114866212516770131591240),(335,75264192533143952200892568),(349,139104932847730),(373,14898872343),(375,869290946961080477),(382,563012083009675343),(387,175926223011888),(389,138544975405144),(400,130856783577166),(402,122601586933790),(403,139104396099819),(414,963870386419859479),(417,137455128527023),(421,1139534415279677597),(426,1504246261309063238),(432,13960339598),(457,8855419053355559501905),(464,12618090908207934595091),(467,166037464145967),(486,1540278906820018198),(491,122060220317785),(505,869298093920854161),(508,16711950551),(519,13355960682153648021583),(523,1558296054712647754),(525,1558296054712582170),(532,1013431976647418013),(540,10551893420373029634070),(559,13208332681419566997542),(565,1585333595798102089),(569,968361341596418201),(570,129207314800782),(571,15090724729618677604366),(586,79171347423311),(598,1126023616599113886),(613,127008559784111),(629,14966579278),(699,1932092074401251350),(704,16711999600),(721,76473782584190414391574709),(734,12618009843414642122777),(759,37783396492986989851140125),(774,563009333223759931),(783,216055242899462),(787,224851335921670),(788,224853617901608),(790,3449143),(793,3547451),(798,1085491220019667089),(815,68723839295538),(825,3247018808625449869326),(827,3547439),(828,563012083009781840),(833,53332488683585),(839,6510092336),(844,1126030764498436270),(846,1288077325875011610),(852,3547457),(856,222656742391880),(861,179775788908616),(866,1085497266461343889),(874,563012080190840879),(878,3514711),(886,3514715),(902,3481959),(906,33853797224871844402069553),(910,8191205651871689859214),(927,1139540462862303419),(928,211690075287896078),(932,12322861933837510909966),(940,130856783667387),(949,122607224742041),(988,113260301246479),(1009,8191196629279070929041),(1019,100949475365906288218857546),(1121,13872514559911175839769),(1127,574471886302310373981977960519),(1130,3449209),(1131,12765664862997775466522),(1140,7084369463005371957271),(1142,1139534414742806685),(1143,14899937366),(1146,16980386011),(1151,1837521980254511180),(1153,139103322218524),(1155,136355549921511),(1165,8855419025868775497821),(1168,122609439457433),(1171,1288079525166702606),(1174,103367400792108542871592982),(1175,3506368),(1177,139105000128685),(1178,8855446079355061403737),(1188,3514721),(1191,3514703),(1196,86322065391674),(1197,2842939),(1201,138555244347506),(1202,37783211917454912755327005),(1209,3481903),(1216,16175194190),(1221,14698373279),(1233,3514655),(1234,128105185640615),(1236,544999333096554583),(1242,139104194748638),(1244,102815008776282),(1249,53330676514847),(1250,3416411),(1256,680069384806588430),(1276,1135030266030686301),(1281,3449203),(1286,16980517099),(1297,9224425981983864504474),(1307,13651153631026661179442),(1308,15704998065),(1310,8781704123664878059662),(1317,72846562344933164710232208),(1325,3481963),(1326,1139548160517701813),(1334,129207516127419),(1341,130857387344046),(1346,127008023109774),(1356,13892968607),(1359,130857723322555),(1377,1288077324264357913),(1387,27506161805062804009533446),(1396,16175079631),(1401,27506272503542194532073478),(1412,14430101654),(1421,13577312604388730871887),(1428,12322888959833724805134),(1445,12765561280205473407007),(1451,14497275927),(1456,11208425609),(1457,10551974509357457203214),(1458,10551929466763308425241),(1463,186368428949510),(1464,10551947485558790660121),(1466,16778674290),(1471,106114684551229),(1480,842273746773565590),(1481,1085498366040080493),(1487,12618009843415447429145),(1488,225331384385924658206408327174),(1492,999887088877944855),(1494,137454725898447),(1499,66497856865312223794495628),(1512,16711606444),(1518,15704924334),(1519,1135039063466533051),(1536,1085498367919128657),(1541,921139219441970303187357958226),(1549,10551947485560669921311),(1552,136905372844263),(1553,1666430276136091730),(1557,12618090910408166268998),(1569,8191178615430451503246),(1579,15906275496),(1589,1013412731167154318),(1596,1288079523287638030),(1601,71939720379227113057017998),(1610,137451437211762),(1615,1126032413765877934),(1639,8781474434036165386382),(1646,14429708438),(1650,14429905055),(1653,14429708342),(1654,123159933321309),(1655,15436529831),(1658,96217938911248),(1665,12081045672),(1672,869298093920878735),(1677,1585329197751697487),(1688,16108036313),(1695,136349643120727),(1702,1117015867252736089),(1705,14899396694),(1715,842273747646120104),(1721,14698610903),(1725,15503843494),(1728,16712081639),(1731,175929444278319),(1732,16108069098),(1735,13208386729564038815782),(1742,1139543212782600378),(1749,9298285036216658911388),(1751,15503581350),(1762,15503646895),(1765,12282224726),(1784,1071985918629044411),(1796,137453652009114),(1799,15089576277628300705802),(1813,137454927175895),(1817,1139513522210095258),(1822,137454926905518),(1834,1085495067438088337),(1841,869298093987979409),(1857,1013416029702013070),(1863,8191142586633432547473),(1869,8892402629996791070865),(1873,68010121003036021777203342),(1888,12282331289),(1894,136902151209120),(1908,1288129559590002702),(1910,1360130522537648145),(1916,9298276025712023183453),(1933,16711516313),(1949,76473265958251212253388978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1951303 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x22405f8dc503b9 0x1204245801300b2 0x10c435d827e8027 0x1b741bb837f06f6) (w 0x166497815b01b6 0x20fa031c0d90111 0x2e7c3bd40878d1e 0x24bc02c86dd0ee6)) (q (w 0x214c0318087073a 0x6c14f40638986 0x71c27781a303ea 0x40403183db1a9a) (w 0x121c24581db044a 0x7bc240800d00fe 0xddc10a401b8026 0x20fc3cf877f11d2))) (q (q (w 0x13ac265885301b2 0x1204006807f090e 0x4c00d87f903de 0xd2009c48b109e) (w 0x4b403e401b8b46 0xb8c00d403593f2 0x6b40d98179006a 0x122c2438601007e)) (q (w 0x202a00dc481091a 0x4dc06a80f30066 0x25a019c0490286 0x1f044058851013e) (w 0x1e8426984df031e 0xcc00d8d811a9a 0x130c01581ed02f6 0x180c00684870902)))) (q (q (q (w 0x124245884f00fe 0x122c05d80130416 0x2e7c420401b80fe 0x24d2015c83f073a) (w 0x414354826d1b0e 0xce427880b013e 0xc9444182451111 0x202c3d0802b0066)) (q (w 0x47449786dd1292 0x213c03f84870902 0x3400d87f90916 0x7bc11f80b28037) (w 0x213c441808707ca 0xf340ce88ce8057 0x1b740c483e50386 0x213c1ce892f04da))) (q (q (w 0x13bc427809f0056 0x121c240848d004a 0x6c006848b00fe 0x994017401b9016) (w 0x1ac2b98b9e8057 0x37c36e88d51106 0x3534497810b04da 0x94427880b013e)) (q (w 0x121c240848b0036 0x21ba00dc07f001a 0x2172012c8650056 0x34c5d0402b805e) (w 0x10bc06d84171132 0x30ac04e80950056 0x42c46a839d04da 0x1a0c217802a805f))))) (q (q (q (q (w 0x1bb436e802f1106 0x966a68025125e 0x56a015cef91131 0x3fc12080ab06d6) (w 0x42c46a88c31136 0x22640158682805f 0x213c6a68025005e 0xdac0e98392804b)) (q (w 0xae44183e502b6 0x137444a817b03bd 0x6c04486031842 0xbe24081050cee) (w 0x50c0138ad702fd 0xdc404e80950572 0x8e437684311236 0x24bc06d815b04da))) (q (q (w 0x9041f2839d10d6 0x404015802f1842 0x122c03f8013004a 0x6c04486010c06) (w 0x121c2468481001a 0x1fc044802517a2 0x18042438481001a 0x180c245848d0036)) (q (w 0x4e265801a801b 0x1fc3fc800d0f41 0xcd4426400d8026 0x3544dc88d710ae) (w 0x4c4e281128027 0x98a009c00d027e 0x64138401b8a7a 0x4c047817b1016)))) (q (q (q (w 0x2a646d781b3109e 0x1fe46e280138036 0x6e28882608033 0x462012c47b0851) (w 0x5dc12440278aee 0x57a015ca230372 0x202c42a88570302 0x1dc5b783a8805f)) (q (w 0xc6c10b80270756 0x344098801d008a 0xd607c86048067 0x49a01fc53514f5) (w 0x383a024c04101d6 0x8424740638122 0x9bc1158b7480d7 0x1804146833d1016))) (q (q (w 0x84240810b0c5a 0x3b40184077853a 0x214c0c1885e8063 0x2144010884f0f42) (w 0x1de15d8077053a 0x1f60ec81f10c51 0xd52043c31b0b79 0x232048c4170926)) (q (w 0x3a4119408d87ca 0x36c4d183710092 0x33a024c11902b6 0x50c74740958d52) (w 0x4e12c8012812f 0x66a008c0f90021 0x7f4183409d8592 0x1c52055c8390f02)))))) (q (q (q (q (q (w 0x270c06c837104ae 0x2ce03d810303aa 0x2ee6c7870d0249 0x160205fc1b3007d) (w 0x213403a85a905fa 0x7ac0bb8369048e 0x13740dd885710a2 0x22c02d885f14f6)) (q (w 0x325412e86010bfe 0x1f7c03f813e80eb 0x23c04f80a90f42 0x1f7c241809a80ff) (w 0x1fc4278cdd07b2 0x3543168273011e 0x208c11a80510216 0x14f426e81eb02f6))) (q (q (w 0x1fc01f81bc80ff 0x23c018403f84d2 0xc66e58d530fbe 0x18f46218ae900a9) (w 0x214c5db828f09f6 0x10bc22084350f82 0xab44ad816a80ab 0x14e029811080ff)) (q (w 0x35402980e30f81 0x20e4160805500fe 0x51c06340558002 0x16342f787c10282) (w 0x15436a858110ba 0xeec1ce81090fbe 0x214442f82c10062 0x134c30085cf0b86)))) (q (q (q (w 0x5dc0b981cb0392 0x6f40da85350d32 0x46e288390ff2 0xc6411803f1016) (w 0x37140de81bf0369 0x162018c03100ea 0x1e84429878107ca 0x21440a081470286)) (q (w 0x217c16880aa807f 0x441c801502a2 0x213429d832080ab 0x33b4121812906d6) (w 0x1f0402a805990a6 0x3400084c3007e 0x1a7c4c58851073a 0x37143fc8dcb01fe))) (q (q (w 0x1f0402c8850807f 0x6dc094827c80ab 0x15400a885f0882 0x214400088390f82) (w 0x154079805280ab 0xe7407f875b007e 0x262c0068dcb10a2 0x137201fc1771b8a)) (q (w 0x1fe429d8369074e 0x5543c040539b8a 0x2d94776817f0f42 0x6a44294059866a) (w 0x14c490847f0f42 0x1bb44b98059109a 0xe7408c81251346 0x37143fc80011072))))) (q (q (q (q (w 0x5ec01689d080b3 0x1fe46bd8a851612 0x19dc08240759b8a 0x34c4477407f83ca) (w 0x137426c86030a5e 0x26c0bd807e8137 0x16442780750f72 0x1f7c6e288570ff2)) (q (w 0x1e841f2868280b3 0x214c217884f00ff 0x11ec2158483034e 0x21444ac85d3085a) (w 0x441c82a700b2 0x35470440599b8a 0x27e5b28ac3109a 0x2134055c0d5002d))) (q (q (w 0x1e840d38053085a 0x37143fc85d3013e 0x4944b981191346 0x15449087a080a7) (w 0x89c1ce8b710f72 0x1d6c4d1805310a2 0x37143fc80ff0232 0x3c202ac7df0f82)) (q (w 0x23c4d183d918f2 0x1ee40f287410cea 0x213c04d807502f6 0x1f7c02c87c100aa) (w 0x72c0e48857007e 0x1fe401880dd0362 0x14d46f8403f9b8a 0x17444278dcb026a)))) (q (q (q (w 0x6e429a84dd0062 0x1f7a02ac03f1b8a 0x18142c6800d12ca 0x3604193885d10be) (w 0x7fc0c3400d8a6a 0x361ce800d10b2 0x21444c580530fbd 0x3743e08055001a)) (q (w 0x17443fc80011072 0x14d426e803102f6 0x3601f8dc50372 0x5c0ac817110a5) (w 0x217442f82810f42 0x37143fc8d81064e 0x1f7c29a84d309be 0x14c141890680a7))) (q (q (w 0xadc06a80f312b2 0x359c0bc800d05c2 0x14d42e884dd031a 0xa9c6e2803f0372) (w 0x2fc2d1400d8062 0xfe17185c71b02 0x6cc29a83270085 0x14e1b0884c8087)) (q (w 0x156287855f045e 0x15a4217836b02c5 0x79c429805514ba 0x134c26e800f03d6) (w 0x215c2e389070686 0xfc02181b90a7a 0xc40bb800d02ea 0xc471982a712b2))))))) (q (q (q (q (q (q (w 0xf8c059883880b3 0x12144278005109a 0x241c11e85430906 0x214c42e853d0986) (w 0x16407e807591ea 0x38cc0b280130fbe 0xfc02181770372 0x166018800d02ea)) (q (w 0x241c0f580550355 0x214429e84d309ba 0x17400987df00ea 0x10c42b81b900b2) (w 0x5d40bb82e3007e 0x1362009c031001a 0x6e40b9819109f6 0x269201fc53d0a5e))) (q (q (w 0x29ec26984dd035a 0x4c00680310087 0x15429a803e80ab 0x10bc20d403f801a) (w 0xcd40e480d50e7e 0x21340dc8a230dda 0x362429d853d0232 0x92405f804310ae)) (q (w 0x214401f8d810096 0x4c01885c7001a 0x11c1ba821c807f 0x14bc42687f910b2) (w 0x171c301853b0a7a 0x10c429898b0fbe 0xc4009803f11ea 0x1d640184013801a)))) (q (q (q (w 0x5ec104810a807f 0xfc24184dd109e 0x202c018898b0fbe 0x2d5c427403f801a) (w 0x3344d4822d07b6 0x14a023c85d0b1a 0x144433c822f06d6 0x10d410880470b02)) (q (w 0x2dd2023c85710a6 0x9ca029c0f900ba 0x18b42ba83d9011e 0x4a40858107109e) (w 0x213419a80530436 0x5ec0f5804706d2 0x134c26e885709be 0xc405f804314f6))) (q (q (w 0x214c21a800d1016 0x4c42f803f10a2 0x15623f81fa808f 0x2da021c0530085) (w 0x14e1ec83cf07fe 0x213410d884f08fa 0x137442b81eb00aa 0x4c42f80bf14f6)) (q (w 0x34021803f10a2 0xfe023811d0062 0x29ec0ed82590031 0xc4021803f0fbe) (w 0x5840334019801a 0x10e46d58781021a 0xdac1bc87df00ae 0x26e44ac89a310a2))))) (q (q (q (q (w 0x464117867901aa 0x213440582a70056 0x217c42b85110ff2 0x10b411788508057) (w 0x137c0158b75056a 0x72c288819109b2 0x6e45ee885902e6 0x14f4297884d10ae)) (q (w 0x180c2ff853b0a6a 0x34009885f0032 0x2a43ef400d8062 0x23c1ec813f109e) (w 0x2840c0802d04e6 0x4e085862d0c06 0x215c42682fd10b1 0x1fe40d9853f0a66))) (q (q (w 0x180c21688510026 0x1d2c05240198bfe 0x8f442c80ff09c2 0x217430180610b16) (w 0xad400c885f0096 0x202c2ff8b750456 0x66006885501ba 0xad400c80130ff1)) (q (w 0x3745ba880b0456 0x662ff800d10aa 0x7fc41c82df1cc5 0x1ee402688590057) (w 0x7bc3018a6d0a5a 0xbc00582608063 0x9a42eb803110ae 0x1fe40c081870142)))) (q (q (q (w 0xd4c4c0400b90aa 0x12ec00d850710b2 0x49452d8857005e 0x53c38e402f90aa) (w 0x21640ff88391cc6 0x29b429687b9009a 0x7bc005885f005e 0x6040508187005a)) (q (w 0x3442a860304d2 0x34fa005c0190ff2 0x23c0ae813d0292 0x2144099892d07b6) (w 0xb43dc898b1b96 0x3bb40ff878103c2 0x29b4296884d10b2 0x441c860310aa))) (q (q (w 0x10b405587de805f 0x213419a88511316 0x6c28388590a62 0x217c01788570976) (w 0x46436e85ff0c06 0x21540928a5b12e6 0xa3c03f88ee805f 0x1cfc429842f0b76)) (q (w 0x72400a893302ce 0x17fc3018177039a 0x202c01780011072 0x3400c87f90016) (w 0x23c5c8813e802b 0x262c6e58851125a 0x7840bd802d0f72 0x213442c81ff03be)))))) (q (q (q (q (q (w 0x540dc8a6d0a5a 0x2c40580011072 0x46409286dd12e6 0x215400c86030ff2) (w 0x346c429400b801a 0x108c00ac8f5085e 0x252442f833510a2 0x12ec08c801b020e)) (q (w 0x14cc42b884d10b2 0x6400581b30a7e 0x17fc301800d10aa 0x17dc00a88508017) (w 0x1bd4083885f066a 0x215407f84bb0036 0x14fc42685ff001a 0x14cc6c4885910ae))) (q (q (w 0x2c29c81bb0392 0x20c4818852802b 0xaa402585f7057e 0x41432f863310be) (w 0x2242ff8b750456 0x36240e48015192a 0x17fc29c85330376 0x214200ac00b1046)) (q (w 0x214c47a89030046 0x217c02585f703f2 0x411588390cbe 0x664118c9516ea) (w 0xbe0008d871071 0x8d402880d50025 0x3fc34f802f1016 0x14240e488590032)))) (q (q (q (w 0x1fe40de81b5193e 0x17fc0058823002a 0x2e00688550c06 0x137c2a4856710b1) (w 0x98405d81cd030e 0x2c42b81b917ba 0x3442a880b0302 0x6a442740138ff2)) (q (w 0x214442987a10fbe 0x2eb4490848d0912 0xf94099401588ea 0x214c42780198f42) (w 0x1204245876b10a2 0x5442687b91316 0x20e200ac02d0ff2 0xae40e08e6300fa))) (q (q (w 0x10d403c80bd0b26 0x1e840f780ff0eb6 0x31ac230863c805f 0x2ea449640319316) (w 0x214c01780b10292 0x1344c588510062 0x541b4884d0f72 0x2840c386dd005a)) (q (w 0x604193885f0232 0xbe54f850f0ff2 0x1340c381ef0055 0x60405087f90f72) (w 0xbc5ef88590ff2 0xb400a83688057 0x202c009802b0142 0x38f43fc800d10aa))))) (q (q (q (q (w 0x23442740138016 0x12241b587a110a6 0xda41b0892108fe 0x39540e680c4802b) (w 0xe2419080b90ad2 0x7fc0fe88590f02 0x7940f0817b03de 0x25244b98015005a)) (q (w 0x1fe41a48119024a 0x214a00ac0011072 0x1dac6e588510032 0x19ca00cc98b0902) (w 0x18a015c31b07ca 0x66400b81d901d6 0xac427848310a2 0x1fe442980090f42))) (q (q (w 0x3b043d040098fbe 0x215c4d181b116ca 0x2144427821b0232 0x3c23d847d10be) (w 0x213400c87df0012 0x1fe471e8013002a 0x1814005800d10aa 0x33b410040098016)) (q (w 0x1f8c09e80d502a2 0xe74013808f027e 0x64428884f0636 0x1ee4026898b19d6) (w 0x544268009005a 0x2c71e801304d2 0x2600688550ff2 0x174c42b840f10a1)))) (q (q (q (w 0x23c49640138ba2 0x20e200acdcb0272 0x54087880b049e 0x21543fc87b9009a) (w 0x1e0200bc8230692 0x7fc0fe88590d8a 0x202c0f780011072 0xda401680a103c2)) (q (w 0x23c01c87de8033 0x2844058139002a 0x72442f8851002e 0x6f40da85c30b9e) (w 0x6442680131046 0x268c36e897314b6 0x18040cb8119024a 0x21543fc800b0012))) (q (q (w 0x3e40de4009801a 0x28440540138116 0x2c0098e3d01ba 0x1fe400688550012) (w 0x214c04387a0802b 0x84240876b109e 0x1ee408c86dd0c0a 0x37440587f9002a)) (q (w 0x2400580131c7a 0x561a4800d10aa 0x2c6a00bc02100a5 0x6a43ef401989c2) (w 0x123442787a110a2 0xae0108921090a 0x202c1b4802d0141 0x2c0098e3d01ba)))))))) (q (q (q (q (q (q (q (w 0x1fe400688550012 0x214a009c015109a 0x2134009847f0056 0x42004c009002a) (w 0x5e403b8963000a 0x160108601035a 0x1441180ed025d 0x184428822b04be)) (q (w 0x1f7c300848516ea 0x92a002c0091532 0x38242118081085e 0x2a643ef822310a2) (w 0x2c0028369005a 0x2142008c8230012 0x208c008805b0446 0xda40168a990fbe))) (q (q (w 0x46004800b000a 0x268c0688ee905d5 0x4e06e87df0232 0xda41b5802d0022) (w 0x2a6400580050642 0x3ba2002c009109a 0xf642e9884f0276 0x49c04780d5085a)) (q (w 0x4644d187df01a2 0x2a6400ac4850023 0x14004884d03d6 0x214c60082748057) (w 0x10542098ae903e6 0x98400d810710b2 0x215c29481270976 0x88c41181b3035a)))) (q (q (q (w 0x44c4d1802b10a2 0x1f7c005885f0232 0x3442a80051532 0xae004884d03d2) (w 0x41c15b84151845 0x1f0425d80d505d2 0x171c63c8857024e 0x208c4d18a030366)) (q (w 0x214411181190216 0x21540028a990fbe 0xac004884d001a 0x213454c81eb002a) (w 0x189a00ac0050012 0x23fc05380a301d6 0x56c06881270866 0x213c08c89a302c6))) (q (q (w 0x12241b5885310a2 0x7ec1b0847f090a 0x213454c87df002a 0x6bc78d40158012) (w 0x1d1460584bb10ae 0x10cc1f0885d0d62 0x9540ad807b0862 0x6a450187a102c6)) (q (w 0x2144427810b073a 0x1214244836b10a6 0xb40fd836108fe 0x2a643ef8005002a) (w 0x240068855109a 0xf841ee8ad6800b 0x4cc1ce803701ce 0x1bb436e89a30636))))) (q (q (q (q (w 0x76405640158232 0x3c4da4015802a 0x54160885310be 0x189c00086431072) (w 0x66c11b880b0c3e 0x3b40658051025e 0x103c42b81b31046 0x24005812514b6)) (q (w 0x21440068855000a 0x2a400b884e801f 0x9a00ac11d04d2 0x85c1a2832d15e6) (w 0x213c11782310636 0x3740d9801710ae 0x2408f80ed1046 0x11408e800d10aa))) (q (q (w 0x217a013c0050082 0x8ac1608b750132 0x20e4411812f0336 0x54405800101ba) (w 0x3c42880270262 0x9e00280450082 0xad415880c90229 0x2d45ba83cf07b2)) (q (w 0x23fc10b402b81f2 0x554015884f0152 0x1f0431381d90f42 0x215c19a81c500e6) (w 0xd2406e81b31016 0x4644a481690dda 0x1400688550012 0xf5c427402b90a2)))) (q (q (q (w 0x19ec11d8c1b0092 0x23c03882510006 0x3b4065812f0336 0x4644d1802b1046) (w 0x214c0358851000a 0x1043c0800f004e 0xd2408e803b008a 0xf6c1854003800a)) (q (w 0x8467283cf04ba 0x320c0458c94801f 0x2400582690043 0xb0404a4027801a) (w 0x20e442e804b10be 0x9c405800100be 0x9e00681051046 0xf8c2358007040d))) (q (q (w 0x217c025885d0432 0xaa441c801d0582 0x32541158001025e 0x5a4013860116ea) (w 0x41436e89490c66 0x3c427831b0232 0x3442a80051046 0xc3ef8851005a)) (q (w 0x8a40d0856c801f 0xddc42c87810426 0x253c3fb850f06d6 0x46419a822f0462) (w 0x6cc12c8857109e 0x2154002800f01ba 0x1f7c428802d001a 0xd2007c0090006)))))) (q (q (q (q (q (w 0x82013c4810016 0x9c00680090016 0xf6c1a5885e8043 0x23c0cd82170582) (w 0x51c072813d01aa 0x20e46e580230f82 0x9c41180210002 0x1400788530902)) (q (w 0x2144016800d10aa 0x4f2007c0030fbe 0x5b2010c481028e 0xd3456b874504aa) (w 0xf841ee80910d62 0x84429816907c6 0x24b43e0808f000e 0x8c18d8133073a))) (q (q (w 0x46728839109e 0x1bb436e894f005a 0x1e0858a030232 0x46c09b81410f41) (w 0x7643d04021811e 0x213c0c284730c4e 0x214c010892d04e6 0x3bc07187c101ca)) (q (w 0x14411a80d5003a 0x6cc41180071016 0x296c316840f10ae 0x49408586f50dba) (w 0x1f7c00780ff0232 0x3442a80050006 0xe0048851005a 0x41078cef03d9)))) (q (q (q (w 0xb4434f80ce800f 0x217c3e0800f81fe 0x98200ec8f5004a 0x174c79d8b750a1e) (w 0x108c21582b3056a 0x84c5c940218ba6 0xdac1a688590a0a 0x8421782771a36)) (q (w 0x252452d800f10be 0x215c3e08119024a 0x1e040d9801d10a6 0x1f7c00580090076) (w 0x3400288550006 0xf741f08220801f 0x213c04981630146 0x10b42158483085e))) (q (q (w 0x4c44a4800f12b2 0x174c153840d0232 0x10441c801d10a6 0x1400187df008a) (w 0xcc1a6817c801f 0x120c217884f02c6 0x35408f842d0856 0x20e400e8853001e)) (q (w 0x215c00287df081a 0x2400185d30366 0xb4003800d10aa 0x143ef803b0f02) (w 0x1e006800b0012 0xcc115811f025d 0x159c0e7400f96ea 0x217427c8c5707c6))))) (q (q (q (q (w 0x333c14782811a06 0x1a74561880b0f42 0x4644d180090016 0xdb40b1401d801a) (w 0x10ac10b842f11fe 0x189c00e80d5023e 0x1034016800f0742 0xec3c08041008a)) (q (w 0x1c41180030fbe 0x1418d81190dba 0x57a007c00d10aa 0x173c42b8a3d02f6) (w 0x215418d800f00b6 0x14004800b001a 0x3e0038003005a 0x56c5b0836b00c9))) (q (q (w 0x320c1ed80d70002 0xf640dd8a39147a 0x120c24885cf1ae6 0x36c04783d6803b) (w 0x108c06a842f0262 0x213c241801d085a 0xec3c0802d001e 0x2400280030fbe)) (q (w 0x3e003800d0016 0x28e400d8e9b10b1 0x16c0cb85cf10ae 0x214c47a885f095a) (w 0xec3c08855001e 0xc00380050fbe 0x1ba003c00d0016 0x320c028850d0bd6)))) (q (q (q (w 0x8ac41c80011016 0x118c0cd812f057e 0x108c06a80f50f82 0x208c243802d085a) (w 0x2400180071316 0x3e248800d0016 0x12ec0bd845f1b95 0x215c51e8c830e1a)) (q (w 0x1402d85cf024a 0x1c4c5802d10aa 0x3400580090006 0x23d404e885e803b) (w 0x35407a88530f82 0x208c00e842d001e 0xc003898b090e 0x66c16487c08007))) (q (q (w 0x213a003c0d501ea 0x15a41fc836b1652 0x6c00f885910ba 0x115442b8a390f82) (w 0x16c0cb85cf085e 0x253c003842d084a 0x1447a885f0232 0x208c243800310aa)) (q (w 0x3e006800b1316 0x1094525809708c5 0x217c00d800710b2 0x173c2e288571472) (w 0x141a4805b032e 0x262c411848710aa 0x3c006800b0012 0x202c0288252800f))))))) (q (q (q (q (q (q (w 0xafc11588390002 0x3d43e0819b025e 0x208c003842d01aa 0x3ea003c98b090e) (w 0x15a2007c42308ae 0x1e0419382131b3a 0xdac1ba837710b2 0x3c241884f1652)) (q (w 0x24005800d10aa 0x12b44298003000a 0xae41f9400f800e 0x1d6c30680bd1072) (w 0x354093401d81fe 0x96217842b003f 0x940eb801d0f81 0x1e0410985690a1e))) (q (q (w 0xdac1ba837710b2 0x268c241884f1652 0x3fc3ad8119129e 0x7e00f842c803b) (w 0x253c007885f003a 0x215400281191346 0x2441187df0006 0x12b4429800d0016)) (q (w 0x5ec008400f800e 0x21642b384df0176 0x215c51c885f0036 0x16c0cb85cf0b8a) (w 0x2154005800f0c02 0x3e0038003001a 0xddc2b482130f01 0x38ac4278b2906d6)))) (q (q (q (w 0x10b407b8daa8023 0x4442c401b8ba6 0x120c4278b2906ea 0x6cc42a85290036) (w 0x23fa008c4910ba6 0xf6c1ea884f08ee 0x30c06d808f06da 0x10bc22b87c101a2)) (q (w 0x1f7c00180110042 0x6cc42b81ad000e 0x4644a4894f1346 0x140058009001e) (w 0x7a008c00d10aa 0x268c008885308f6 0x1c3ef80030232 0x462003c00f0ba6))) (q (q (w 0x4a007c31b010a 0xd2408384bb00d6 0x3c42782590922 0x140068855066a) (w 0x240d988570006 0x258a008c00710a2 0x22c5068ccf040a 0x21643c08cf5035e)) (q (w 0xcd41ba837710ae 0x1f7c6e5800f1652 0x268c001800b16c6 0x444118119129e) (w 0x14004800710a2 0x1f7a009c00d10aa 0xcd45a5874919ea 0x217c42b8c83086a))))) (q (q (q (q (w 0x4c64a825d0116 0x1bb44a780030016 0x214400888230232 0x340028009000e) (w 0x6e49387de8027 0xa4427848b012d 0x116c51b8117073a 0x6200ec85110be)) (q (w 0xc9c28688590a1e 0x3b3442e801d0b86 0xaa43e082b9028a 0x14411a80d501c6) (w 0x124400580011016 0x42c50180ff0e5e 0x215c0d781050c66 0x6c0928a5b081e))) (q (q (w 0x208c08c89a30026 0x1c42880090022 0x3442a80050006 0x1a40cf81948033) (w 0x213c0a181ed19ca 0x2ca43c08cf503de 0x143c1ba806d015e 0xc9c2868859071a)) (q (w 0x124442a83490b86 0x2ca404b8494803b 0x33ac286884f0c02 0x66c11a850f01aa) (w 0x10d4160865f0c1a 0x8c3e0801d10be 0x215c00d80191072 0x1cbc52d8013081e)))) (q (q (q (w 0x3fc09289a3129e 0x2c00888230232 0xc0068855000a 0x46004800710a2) (w 0x4e07f869f0181 0x3744278259002d 0x215c19a840f001e 0x296c42880030366)) (q (w 0x1c0088853024a 0x3442a80050012 0x4644d1801a801f 0x13c01e40179046) (w 0x215c0b78ceb064e 0xdac594820d109e 0x217c00b814711da 0x20e401187c10026))) (q (q (w 0x208c42a8119129e 0x7a45bf819a8027 0x208c3e08ea301c6 0x214c007801302a6) (w 0xc00388510022 0x340058009000a 0x3a0c15c8d10802f 0x14411a80d50552)) (q (w 0x22c302401982a6 0x5c17781bb0032 0x414319848102a6 0x4c000880b1046) (w 0x21440088853001e 0x240028003000e 0x5200bc00d0016 0x1f7c076812300a2)))))) (q (w 0x4c000880b002e 0x4644d1800f1046 0x1c428801110a6 0x2c00480050006) (w 0x1a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  intro h16 h31 h55 h59 h61 h67 h69 h73 h85 h92 h95 h123 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u21 := (R u85 Z1023 85)
  have u28 := (R u92 Z1394 92)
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
  have good : Claims4 f s1951303 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4030,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1192,Z2259,(R u127 Z3255 127)⟩,⟨⟨Z471,Z4123,Z471,Z471⟩,(R u92 Z1423 92),(R u127 Z2418 127),Z3564⟩,⟨(R (R Z670 u69 69) u73 73),Z1606,(R (R Z2721 u55 55) u61 61),Z3765⟩,⟨Z935,Z2031,(R (R Z2960 u113 113) u123 123),(R u97 Z3905 97)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4050,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1229,Z2312,Z3321⟩,⟨⟨Z524,Z4155,Z524,Z524⟩,(R u92 Z1442 92),Z2462,Z3615⟩,⟨(R (R Z745 u16 16) u31 31),(R Z1768 u33 33),Z2783,Z3808⟩,⟨(R u82 Z1000 82),Z2080,Z2998,(R u97 Z3927 97)⟩⟩,⟨⟨⟨Z315,Z4070,Z315,Z315⟩,Z1265,Z2339,Z3422⟩,⟨Z574,Z1504,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3680⟩,⟨Z804,(R u34 Z1911 34),Z2855,Z3840⟩,⟨(R u18 Z1087 18),Z2174,(R u127 Z3151 127),(R u97 Z3948 97)⟩⟩,⟨⟨⟨Z388,Z4103,Z388,Z388⟩,(R u92 (R u82 Z1325 82) 92),(R (R Z2380 u102 102) u106 106),Z3493⟩,⟨Z626,Z1532,Z2652,Z3726⟩,⟨Z821,(R (R Z2006 u99 99) u101 101),Z2901,Z3876⟩,⟨(R (R (R Z1153 u21 21) u31 31) u55 55),Z2228,(R Z3200 u61 61),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4035,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1213,(R (R Z2273 u100 100) u106 106),(R u63 Z3266 63)⟩,⟨⟨Z497,Z4129,Z497,Z497⟩,(R u92 Z1427 92),(R u127 Z2425 127),Z3577⟩,⟨(R Z694 u16 16),(R (R (R Z1631 u16 16) u28 28) u31 31),(R u85 Z2730 85),Z3786⟩,⟨Z948,Z2047,(R (R (R Z2964 u105 105) u113 113) u123 123),Z3909⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z4055,(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z296 u66 66) u69 69) u102 102)⟩,Z1234,(R Z2326 u101 101),Z3328⟩,⟨⟨Z531,Z4159,Z531,Z531⟩,(R (R (R Z1469 u21 21) u31 31) u61 61),Z2470,Z3619⟩,⟨(R (R Z749 u16 16) u31 31),(R u34 Z1801 34),(R (R Z2804 u102 102) u114 114),Z3816⟩,⟨(R u92 (R u82 Z1011 82) 92),(R Z2089 u33 33),(R (R Z3017 u106 106) u114 114),Z3931⟩⟩,⟨⟨⟨Z334,Z4077,Z334,Z334⟩,(R (R Z1285 u73 73) u81 81),Z2344,Z3445⟩,⟨Z595,Z1510,Z2604,Z3686⟩,⟨Z808,Z1958,Z2872,Z3854⟩,⟨(R u85 (R u82 Z1107 82) 85),(R Z2193 u59 59),(R u127 Z3161 127),Z3952⟩⟩,⟨⟨⟨Z404,Z4109,Z404,Z404⟩,Z1341,(R u63 Z2388 63),Z3505⟩,⟨Z632,Z1536,Z2665,Z3737⟩,⟨Z826,(R (R Z2010 u99 99) u101 101),(R Z2909 u128 128),Z3882⟩,⟨(R u85 Z1158 85),Z2232,Z3212,Z3975⟩⟩⟩,⟨⟨⟨⟨Z146,Z4040,Z146,Z146⟩,Z1217,Z2283,(R u63 Z3270 63)⟩,⟨⟨Z513,Z4135,Z513,Z513⟩,(R u92 Z1432 92),Z2435,Z3591⟩,⟨Z718,(R u92 Z1649 92),Z2755,Z3792⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2060 u100 100) u102 102),Z2969,Z3915⟩⟩,⟨⟨⟨Z303,Z4061,Z303,Z303⟩,Z1242,Z2330,Z3337⟩,⟨⟨Z545,Z4163,Z545,Z545⟩,(R u85 Z1478 85),Z2479,Z3635⟩,⟨Z754,Z1854,(R u127 Z2840 127),Z3827⟩,⟨(R u85 Z1058 85),(R u34 Z2126 34),(R (R Z3094 u28 28) u59 59),Z3937⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R u97 Z4084 97),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u18 Z1293 18),Z2355,Z3460⟩,⟨(R u92 Z610 92),Z1516,(R (R Z2620 u55 55) u59 59),Z3703⟩,⟨Z812,Z1969,(R Z2880 u55 55),Z3861⟩,⟨(R u82 Z1114 82),(R (R Z2218 u99 99) u105 105),(R u127 Z3165 127),Z3958⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4113,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u63 Z2396 63),Z3539⟩,⟨Z643,Z1541,Z2680,Z3745⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2016,Z2921,Z3886⟩,⟨Z1184,Z2239,(R Z3224 u128 128),Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z4046,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,Z1224,(R Z2299 u61 61),(R u63 Z3274 63)⟩,⟨⟨Z518,Z4139,Z518,Z518⟩,(R u92 Z1438 92),(R Z2458 u16 16),Z3596⟩,⟨Z722,Z1752,Z2768,Z3801⟩,⟨(R u18 Z974 18),Z2070,(R Z2989 u50 50),Z3919⟩⟩,⟨⟨⟨Z308,(R u97 Z4066 97),Z308,Z308⟩,(R Z1256 u17 17),Z2335,Z3366⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4167,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1500,(R Z2486 u128 128),Z3642⟩,⟨(R Z773 u95 95),Z1868,(R u127 Z2847 127),Z3831⟩,⟨(R u85 (R (R Z1072 u69 69) u81 81) 85),(R u34 Z2137 34),(R u92 Z3112 92),Z3943⟩⟩,⟨⟨⟨Z353,(R u97 Z4096 97),Z353,Z353⟩,(R Z1311 u28 28),Z2371,Z3465⟩,⟨Z620,Z1527,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3719⟩,⟨Z816,(R Z1983 u55 55),Z2888,Z3868⟩,⟨(R u82 Z1121 82),(R (R (R Z2222 u99 99) u105 105) u123 123),Z3194,Z3964⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4119,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u92 Z1375 92),(R u63 Z2402 63),Z3553⟩,⟨Z660,Z1547,(R (R Z2697 u100 100) u114 114),Z3760⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2021,(R (R Z2934 u59 59) u61 61),Z3900⟩,⟨Z1188,Z2243,(R Z3229 u128 128),(R u97 Z4021 97)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4032,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1202,Z2268,(R u127 Z3260 127)⟩,⟨⟨Z472,Z4124,Z472,Z472⟩,(R u92 Z1424 92),(R u127 Z2420 127),Z3572⟩,⟨Z671,(R (R Z1628 u28 28) u31 31),(R (R (R Z2722 u21 21) u55 55) u61 61),Z3773⟩,⟨Z936,Z2037,(R (R Z2961 u105 105) u123 123),Z3906⟩⟩,⟨⟨⟨(R Z218 u21 21),(R u97 Z4052 97),(R Z218 u21 21),(R Z218 u21 21)⟩,Z1231,(R (R Z2323 u101 101) u105 105),Z3323⟩,⟨⟨Z525,Z4156,Z525,Z525⟩,(R u92 Z1444 92),Z2463,Z3616⟩,⟨(R Z746 u16 16),(R Z1769 u33 33),Z2788,Z3809⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2083,Z3004,Z3928⟩⟩,⟨⟨⟨Z317,Z4074,Z317,Z317⟩,Z1268,Z2341,Z3424⟩,⟨(R Z587 u16 16),Z1506,Z2594,Z3682⟩,⟨Z805,(R u34 Z1916 34),Z2859,Z3842⟩,⟨(R u18 Z1089 18),Z2175,(R u127 Z3152 127),Z3949⟩⟩,⟨⟨⟨Z401,Z4104,Z401,Z401⟩,(R u92 (R u82 Z1328 82) 92),(R (R Z2381 u102 102) u106 106),Z3495⟩,⟨Z628,Z1533,Z2655,Z3729⟩,⟨Z822,(R (R Z2007 u99 99) u101 101),Z2904,Z3879⟩,⟨(R (R Z1154 u31 31) u55 55),Z2229,(R Z3201 u61 61),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u97 Z4037 97),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1214,(R (R Z2275 u100 100) u106 106),(R u63 Z3267 63)⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),Z4130,(R (R (R Z509 u66 66) u73 73) u106 106),(R (R (R Z509 u66 66) u73 73) u106 106)⟩,(R u92 Z1428 92),(R u127 Z2427 127),Z3578⟩,⟨(R Z695 u16 16),(R u92 Z1643 92),(R u85 Z2735 85),Z3787⟩,⟨Z950,Z2057,Z2965,Z3912⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z4056,(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,Z1235,(R (R Z2327 u101 101) u105 105),Z3331⟩,⟨⟨Z533,Z4160,Z533,Z533⟩,(R (R Z1470 u31 31) u61 61),Z2472,Z3620⟩,⟨(R Z750 u31 31),(R u34 Z1802 34),(R (R Z2805 u102 102) u114 114),Z3817⟩,⟨(R u82 Z1012 82),(R u34 Z2119 34),Z3071,Z3934⟩⟩,⟨⟨⟨Z335,Z4078,Z335,Z335⟩,(R (R Z1286 u73 73) u81 81),Z2345,Z3449⟩,⟨(R u92 Z597 92),Z1512,(R (R Z2615 u55 55) u59 59),Z3688⟩,⟨Z809,Z1959,Z2874,Z3858⟩,⟨(R u85 (R u82 Z1108 82) 85),(R Z2195 u59 59),(R u127 Z3162 127),Z3955⟩⟩,⟨⟨⟨Z405,Z4110,Z405,Z405⟩,Z1355,(R u63 Z2390 63),Z3506⟩,⟨Z633,Z1538,(R Z2670 u50 50),Z3738⟩,⟨Z827,Z2011,(R Z2910 u128 128),Z3883⟩,⟨(R u85 Z1167 85),Z2233,Z3220,Z3976⟩⟩⟩,⟨⟨⟨⟨Z159,Z4041,Z159,Z159⟩,Z1218,Z2285,(R u63 Z3271 63)⟩,⟨⟨Z515,Z4136,Z515,Z515⟩,(R u92 Z1433 92),Z2446,Z3593⟩,⟨Z719,(R (R Z1656 u95 95) u128 128),Z2756,Z3793⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2063 u100 100) u102 102),Z2972,Z3916⟩⟩,⟨⟨⟨Z305,Z4062,Z305,Z305⟩,Z1245,Z2331,Z3339⟩,⟨⟨Z548,Z4164,Z548,Z548⟩,(R u85 Z1481 85),(R Z2482 u128 128),Z3637⟩,⟨Z759,Z1855,(R u127 Z2841 127),Z3828⟩,⟨(R u85 Z1064 85),(R u34 Z2128 34),(R (R Z3095 u28 28) u59 59),Z3938⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R u97 Z4086 97),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u18 Z1296 18),Z2358,Z3462⟩,⟨Z613,Z1519,(R (R (R Z2641 u99 99) u113 113) u123 123),Z3704⟩,⟨Z813,Z1971,(R Z2881 u55 55),Z3862⟩,⟨(R u82 Z1115 82),(R (R Z2219 u105 105) u123 123),(R u127 Z3166 127),Z3959⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4114,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1367 u31 31) u59 59),(R u63 Z2398 63),Z3540⟩,⟨Z647,Z1542,Z2682,Z3756⟩,⟨(R u82 Z906 82),Z2018,Z2922,Z3895⟩,⟨Z1185,Z2240,(R Z3225 u128 128),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4047,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1226,(R Z2300 u61 61),Z3317⟩,⟨⟨Z519,Z4140,Z519,Z519⟩,(R u92 Z1439 92),(R Z2459 u16 16),Z3602⟩,⟨Z723,Z1763,(R Z2776 u50 50),Z3803⟩,⟨(R u18 Z983 18),Z2074,(R Z2991 u50 50),Z3923⟩⟩,⟨⟨⟨Z309,Z4067,Z309,Z309⟩,(R Z1259 u17 17),Z2336,Z3399⟩,⟨(R (R Z562 u67 67) u73 73),Z1501,Z2499,Z3644⟩,⟨(R Z774 u95 95),Z1872,(R u127 Z2849 127),Z3833⟩,⟨(R u85 (R (R Z1074 u69 69) u81 81) 85),Z2170,(R u92 Z3113 92),Z3944⟩⟩,⟨⟨⟨Z363,(R u97 Z4098 97),Z363,Z363⟩,(R u92 (R u82 Z1316 82) 92),(R (R Z2376 u102 102) u106 106),Z3467⟩,⟨Z621,Z1528,(R (R Z2645 u99 99) u123 123),Z3721⟩,⟨Z817,(R Z1984 u55 55),Z2891,Z3873⟩,⟨Z1129,Z2223,Z3196,Z3965⟩⟩,⟨⟨⟨Z429,Z4120,Z429,Z429⟩,Z1381,(R u127 Z2411 127),Z3559⟩,⟨(R (R Z665 u69 69) u73 73),Z1548,(R (R Z2699 u100 100) u114 114),Z3762⟩,⟨Z917,Z2026,(R (R Z2935 u59 59) u61 61),Z3901⟩,⟨Z1189,Z2247,(R u63 Z3235 63),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z92 1),Z4033,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1210,(R (R Z2270 u100 100) u106 106),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128)⟩,⟨⟨(R Z483 u2 2),Z4127,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u92 Z1425 92),(R u127 Z2422 127),Z3574⟩,⟨Z681,(R (R (R Z1629 u16 16) u28 28) u31 31),(R (R (R Z2724 u21 21) u55 55) u61 61),Z3774⟩,⟨Z937,Z2045,(R (R (R Z2962 u105 105) u113 113) u123 123),Z3907⟩⟩,⟨⟨⟨Z249,Z4053,Z249,Z249⟩,Z1232,(R (R Z2324 u101 101) u105 105),Z3325⟩,⟨⟨Z529,Z4157,Z529,Z529⟩,(R u92 Z1446 92),Z2465,Z3617⟩,⟨(R (R Z747 u16 16) u31 31),(R Z1770 u33 33),Z2794,Z3810⟩,⟨(R u82 Z1009 82),(R Z2086 u33 33),(R (R Z3015 u106 106) u114 114),Z3929⟩⟩,⟨⟨⟨Z318,Z4075,Z318,Z318⟩,Z1274,Z2342,Z3434⟩,⟨(R (R Z588 u16 16) u28 28),Z1507,Z2597,Z3683⟩,⟨Z806,(R u34 Z1917 34),Z2870,Z3848⟩,⟨(R u18 Z1094 18),Z2179,(R u127 Z3153 127),Z3950⟩⟩,⟨⟨⟨Z402,Z4105,Z402,Z402⟩,(R u92 (R u82 Z1329 82) 92),Z2382,Z3496⟩,⟨Z630,Z1534,Z2656,Z3733⟩,⟨Z823,(R Z2008 u101 101),(R Z2906 u128 128),Z3880⟩,⟨(R (R (R Z1155 u21 21) u31 31) u55 55),Z2230,Z3209,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4038,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1215,Z2276,(R u63 Z3268 63)⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z4131,(R (R (R Z510 u66 66) u73 73) u106 106),(R (R (R Z510 u66 66) u73 73) u106 106)⟩,(R u92 Z1429 92),(R u127 Z2428 127),Z3579⟩,⟨Z701,(R u92 Z1644 92),(R (R Z2747 u101 101) u113 113),Z3789⟩,⟨Z952,(R (R Z2058 u100 100) u102 102),Z2966,Z3913⟩⟩,⟨⟨⟨Z300,Z4059,Z300,Z300⟩,Z1236,(R (R Z2328 u101 101) u105 105),Z3333⟩,⟨⟨Z536,Z4161,Z536,Z536⟩,(R (R (R Z1471 u21 21) u31 31) u61 61),Z2474,Z3632⟩,⟨Z751,(R u34 Z1810 34),(R u127 Z2834 127),Z3823⟩,⟨(R u85 Z1051 85),(R u34 Z2122 34),(R Z3092 u59 59),Z3935⟩⟩,⟨⟨⟨Z336,(R u97 Z4080 97),Z336,Z336⟩,(R (R Z1287 u73 73) u81 81),Z2349,Z3452⟩,⟨(R u92 Z601 92),Z1513,(R (R Z2616 u55 55) u59 59),Z3691⟩,⟨Z810,Z1962,Z2877,Z3859⟩,⟨(R u85 (R u82 Z1109 82) 85),(R Z2196 u59 59),(R u127 Z3163 127),Z3956⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4111,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u63 Z2392 63),Z3536⟩,⟨Z634,Z1539,(R Z2673 u50 50),Z3739⟩,⟨Z828,Z2013,(R Z2911 u128 128),Z3884⟩,⟨(R Z1180 u95 95),Z2235,Z3221,Z3977⟩⟩⟩,⟨⟨⟨⟨Z184,Z4044,Z184,Z184⟩,Z1222,Z2294,(R u63 Z3272 63)⟩,⟨⟨Z516,Z4137,Z516,Z516⟩,(R u92 Z1436 92),Z2456,Z3594⟩,⟨Z720,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2761,Z3794⟩,⟨(R (R Z967 u67 67) u81 81),Z2065,Z2977,Z3917⟩⟩,⟨⟨⟨Z306,Z4063,Z306,Z306⟩,Z1248,Z2332,Z3341⟩,⟨⟨Z557,Z4165,Z557,Z557⟩,(R u85 Z1490 85),(R Z2484 u128 128),Z3639⟩,⟨Z761,Z1866,(R u127 Z2843 127),Z3829⟩,⟨(R u85 (R (R Z1070 u69 69) u81 81) 85),(R u34 Z2131 34),(R (R Z3096 u28 28) u59 59),Z3939⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R u97 Z4092 97),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u18 Z1297 18),Z2359,Z3463⟩,⟨Z618,Z1525,(R (R Z2642 u113 113) u123 123),Z3706⟩,⟨Z814,(R Z1979 u55 55),(R Z2883 u55 55),Z3864⟩,⟨(R u82 Z1119 82),(R (R (R Z2220 u99 99) u105 105) u123 123),Z3175,Z3960⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4115,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u92 Z1369 92),(R u63 Z2399 63),Z3542⟩,⟨Z648,Z1545,Z2691,Z3758⟩,⟨(R u82 Z907 82),Z2019,Z2932,Z3896⟩,⟨Z1186,Z2241,(R Z3226 u128 128),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4048,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1227,(R Z2302 u61 61),Z3318⟩,⟨⟨Z521,Z4153,Z521,Z521⟩,(R u92 Z1440 92),(R Z2460 u16 16),Z3613⟩,⟨Z724,Z1764,(R Z2779 u50 50),Z3805⟩,⟨(R u92 (R u82 Z998 82) 92),Z2076,Z2992,Z3924⟩⟩,⟨⟨⟨Z310,Z4068,Z310,Z310⟩,(R Z1260 u17 17),Z2337,Z3403⟩,⟨(R (R Z564 u67 67) u73 73),Z1502,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3649⟩,⟨(R Z775 u95 95),(R u34 Z1906 34),(R u127 Z2850 127),Z3835⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2171,(R u92 Z3117 92),Z3945⟩⟩,⟨⟨⟨Z366,(R u97 Z4100 97),Z366,Z366⟩,(R u82 Z1319 82),(R (R Z2377 u102 102) u106 106),Z3488⟩,⟨Z622,Z1529,(R (R (R Z2646 u99 99) u113 113) u123 123),Z3722⟩,⟨Z819,Z1993,Z2895,Z3874⟩,⟨Z1135,Z2224,(R Z3198 u61 61),Z3966⟩⟩,⟨⟨⟨Z459,Z4121,Z459,Z459⟩,(R (R Z1393 u95 95) u123 123),(R u127 Z2414 127),Z3560⟩,⟨(R (R Z666 u69 69) u73 73),Z1551,Z2700,Z3763⟩,⟨Z922,Z2027,(R (R Z2938 u59 59) u61 61),Z3902⟩,⟨Z1190,Z2255,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4034,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1212,(R Z2272 u106 106),(R u63 Z3265 63)⟩,⟨⟨(R Z484 u2 2),Z4128,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u92 Z1426 92),(R u127 Z2424 127),Z3575⟩,⟨(R Z693 u16 16),(R (R Z1630 u16 16) u31 31),(R (R (R Z2726 u21 21) u55 55) u61 61),Z3784⟩,⟨(R Z941 u17 17),Z2046,(R (R Z2963 u105 105) u113 113),Z3908⟩⟩,⟨⟨⟨Z287,Z4054,Z287,Z287⟩,Z1233,(R Z2325 u105 105),Z3327⟩,⟨⟨Z530,Z4158,Z530,Z530⟩,Z1447,Z2466,Z3618⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 Z1800 34),(R (R Z2802 u102 102) u114 114),Z3813⟩,⟨(R u92 (R u82 Z1010 82) 92),(R Z2088 u33 33),(R (R Z3016 u106 106) u114 114),Z3930⟩⟩,⟨⟨⟨Z320,Z4076,Z320,Z320⟩,(R (R Z1282 u73 73) u81 81),Z2343,Z3437⟩,⟨(R (R Z590 u16 16) u28 28),Z1508,Z2598,Z3684⟩,⟨Z807,(R u34 Z1918 34),Z2871,Z3849⟩,⟨(R u85 (R u82 Z1103 82) 85),(R Z2191 u59 59),(R u127 Z3154 127),Z3951⟩⟩,⟨⟨⟨Z403,Z4108,Z403,Z403⟩,(R u82 Z1332 82),(R u63 Z2385 63),Z3500⟩,⟨Z631,Z1535,Z2664,Z3735⟩,⟨Z825,(R Z2009 u99 99),(R Z2907 u128 128),Z3881⟩,⟨(R u85 Z1156 85),Z2231,Z3211,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4039,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1216,Z2281,(R u63 Z3269 63)⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,(R u92 Z1430 92),Z2430,Z3589⟩,⟨Z713,Z1646,Z2753,Z3791⟩,⟨Z961,(R (R Z2059 u100 100) u102 102),Z2968,Z3914⟩⟩,⟨⟨⟨Z302,Z4060,Z302,Z302⟩,Z1239,Z2329,Z3335⟩,⟨⟨Z544,Z4162,Z544,Z544⟩,(R (R (R Z1473 u21 21) u31 31) u61 61),Z2476,Z3633⟩,⟨Z752,(R u34 Z1811 34),(R u127 Z2837 127),Z3826⟩,⟨(R u85 Z1053 85),(R u34 Z2125 34),(R (R Z3093 u28 28) u59 59),Z3936⟩⟩,⟨⟨⟨Z346,(R u97 Z4082 97),Z346,Z346⟩,Z1288,Z2354,Z3456⟩,⟨(R u92 Z603 92),Z1515,(R (R Z2619 u55 55) u59 59),Z3697⟩,⟨Z811,Z1965,Z2878,Z3860⟩,⟨(R u82 Z1113 82),(R (R (R Z2217 u99 99) u105 105) u123 123),(R u127 Z3164 127),Z3957⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4112,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u63 Z2394 63),Z3538⟩,⟨Z637,Z1540,Z2678,Z3741⟩,⟨(R u18 Z890 18),Z2015,Z2912,Z3885⟩,⟨Z1182,Z2236,Z3222,Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z4045,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,Z1223,(R Z2297 u61 61),(R u63 Z3273 63)⟩,⟨⟨Z517,Z4138,Z517,Z517⟩,(R u92 Z1437 92),(R Z2457 u16 16),Z3595⟩,⟨Z721,Z1751,Z2767,Z3799⟩,⟨(R u18 Z971 18),Z2067,Z2978,Z3918⟩⟩,⟨⟨⟨Z307,Z4064,Z307,Z307⟩,Z1254,Z2333,Z3363⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4166,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,(R Z1496 u95 95),(R Z2485 u128 128),Z3641⟩,⟨(R Z771 u95 95),Z1867,(R u127 Z2846 127),Z3830⟩,⟨(R u85 (R Z1071 u81 81) 85),(R u34 Z2134 34),Z3111,Z3940⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R u97 Z4094 97),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u18 Z1306 18),Z2365,Z3464⟩,⟨Z619,Z1526,(R (R Z2643 u99 99) u113 113),Z3716⟩,⟨Z815,(R Z1982 u55 55),(R Z2884 u55 55),Z3866⟩,⟨(R u82 Z1120 82),(R (R Z2221 u99 99) u123 123),Z3177,Z3963⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4118,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u92 Z1370 92),(R u63 Z2401 63),Z3543⟩,⟨Z654,Z1546,(R (R Z2696 u100 100) u114 114),Z3759⟩,⟨(R u82 Z910 82),Z2020,(R (R Z2933 u59 59) u61 61),Z3897⟩,⟨Z1187,Z2242,(R Z3227 u128 128),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z4049,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1228,Z2306,Z3319⟩,⟨⟨Z522,Z4154,Z522,Z522⟩,(R u92 Z1441 92),(R Z2461 u16 16),Z3614⟩,⟨Z735,Z1765,Z2781,Z3806⟩,⟨(R u82 Z999 82),Z2077,Z2995,Z3925⟩⟩,⟨⟨⟨Z314,Z4069,Z314,Z314⟩,Z1262,Z2338,Z3412⟩,⟨Z565,Z1503,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3651⟩,⟨(R Z776 u95 95),(R u34 Z1910 34),(R u127 Z2852 127),Z3837⟩,⟨Z1076,Z2172,(R (R Z3118 u123 123) u128 128),Z3946⟩⟩,⟨⟨⟨(R Z378 u16 16),(R u97 Z4102 97),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u82 Z1323 82),(R Z2378 u106 106),Z3489⟩,⟨Z624,Z1530,Z2647,Z3724⟩,⟨Z820,(R (R Z2005 u99 99) u101 101),Z2897,Z3875⟩,⟨(R (R (R Z1151 u21 21) u31 31) u55 55),Z2226,(R Z3199 u61 61),(R u97 Z3968 97)⟩⟩,⟨⟨⟨Z460,Z4122,Z460,Z460⟩,(R u92 Z1421 92),(R u127 Z2416 127),Z3561⟩,⟨(R (R Z669 u69 69) u73 73),Z1552,Z2706,Z3764⟩,⟨Z934,Z2029,(R (R (R Z2959 u105 105) u113 113) u123 123),Z3903⟩,⟨Z1191,Z2256,(R u127 Z3254 127),Z4025⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
