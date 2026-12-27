import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2404417 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133051108442136) (lf 90119) (lf 90119)) (lf 7315234859) (lf 1008921229322158224) (lf 64329148424243)) (node (node (lf 43433863553039) (lf 128655343566906) (lf 43433863553039) (lf 43433863553039)) (lf 1548469) (lf 66526426882073) (lf 1139544861982818492)) (node (node (lf 10268893319) (lf 136355683172466) (lf 10268893319) (lf 10268893319)) (lf 696393) (lf 15101305051) (lf 3359035)) (node (lf 352291) (lf 129207314800843) (lf 15504007335) (lf 3244397))) (node (node (node (lf 79187223900077411688054791) (lf 15033720928) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 25841409253391) (lf 133605361377491) (lf 68727597867123)) (node (node (lf 7600842263877932630150) (lf 13825253454) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 2039991) (lf 136903762043081) (lf 3416479)) (node (lf 10330573015638421454856) (lf 56630151012359) (lf 6510338127) (lf 3342663)) (node (lf 1482925) (lf 15906480331) (lf 1925227) (lf 3408249))) (node (node (node (lf 900812294115631238) (lf 113261375242286) (lf 900812294115631238) (lf 900812294115631238)) (lf 3288670225) (lf 14832804051) (lf 139104933028021)) (node (node (lf 1812127763) (lf 123159932829786) (lf 1812127763) (lf 1812127763)) (lf 1414162721943142426) (lf 1794139) (lf 3293461)) (node (lf 14698111115) (lf 7047028807) (lf 15101296848) (lf 3473751)) (node (lf 8486285992611741450374) (lf 12322848423038629232654) (lf 7315742797) (lf 3473791))) (node (node (node (lf 11476885643) (lf 123157516910646) (lf 11476885643) (lf 11476885643)) (lf 102816619602099) (lf 119311441748119) (lf 2072701)) (node (node (lf 10268876947) (lf 15436914790) (lf 10268876947) (lf 10268876947)) (lf 139100906021037) (lf 120960977617050) (lf 3195179)) (node (lf 120958896783508) (lf 8560262142083443769480) (lf 1876195) (lf 3490145)) (node (lf 32438747488267) (lf 5436465169) (lf 1892559) (lf 128652524994576)))) (node (node (node (node (lf 1335431) (lf 11678277678) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 63227757764691) (lf 1666395641519685682)) (node (node (lf 9731956875) (lf 13825065027) (lf 9731956875) (lf 9731956875)) (lf 16443220149) (lf 66526963769417) (lf 1056893)) (node (lf 12282159251) (lf 1876169) (lf 14832853197) (lf 3522875)) (node (lf 1400995) (lf 981897982156300426) (lf 8121032807) (lf 3441009))) (node (node (node (lf 10134610055) (lf 15435874339) (lf 10134610055) (lf 10134610055)) (lf 1360113478899384334) (lf 981902380739747986) (lf 68727329415221)) (node (node (lf 44532435656719) (lf 133054732320846) (lf 44532435656719) (lf 44532435656719)) (lf 2039977) (lf 123709622493337) (lf 3383707)) (node (lf 14563877013) (lf 118211393167559) (lf 1843297) (lf 3359055)) (node (lf 1368103) (lf 14027432077) (lf 1630362445917470794) (lf 3506553))) (node (node (node (lf 2885804043) (lf 11677769774) (lf 2885804043) (lf 2885804043)) (lf 11879686289) (lf 16443449557) (lf 9298262528114529304756)) (node (node (lf 5570256915) (lf 128657491050586) (lf 5570256915) (lf 5570256915)) (lf 846779546229620890) (lf 52232909905947) (lf 3375385)) (node (lf 12550627467) (lf 7047159881) (lf 106993846205060452603936802) (lf 3359067)) (node (lf 7046766631) (lf 14027448463) (lf 8389501005) (lf 10939924496))) (node (node (node (lf 9731940491) (lf 128655075131446) (lf 9731940491) (lf 9731940491)) (lf 133602945163411) (lf 972895731106496662) (lf 14020102025498824900700)) (node (node (lf 1237015) (lf 16242221170) (lf 1237015) (lf 1237015)) (lf 1548461) (lf 53332555817045) (lf 3359023)) (node (lf 10335993998) (lf 58829979623499) (lf 1892455) (lf 3309923)) (node (lf 90067113590792198824411146) (lf 53331750363153) (lf 8657936489) (lf 10200834072)))) (node (node (node (node (lf 89070240874630) (lf 12483584058) (lf 89070240874630) (lf 89070240874630)) (lf 15906218155) (lf 63227757748243) (lf 134706483585203)) (node (node (lf 113809185431687) (lf 1876035) (lf 113809185431687) (lf 113809185431687)) (lf 170427993604118) (lf 103972048106303450790821912) (lf 1056865)) (node (lf 14429642887) (lf 125358554317000) (lf 139103322218701) (lf 3195205)) (node (lf 368681) (lf 5436448843) (lf 8121032777) (lf 3391859))) (node (node (node (lf 13355901063) (lf 16241279011) (lf 13355901063) (lf 13355901063)) (lf 792729753094504590) (lf 1744981) (lf 112434676543674628493180980)) (node (node (lf 97316511015053) (lf 123159664394326) (lf 97316511015053) (lf 97316511015053)) (lf 1531963) (lf 136904298930329) (lf 3490059)) (node (lf 50031738707979) (lf 127008023109831) (lf 53332287299617) (lf 3490127)) (node (lf 30239724199943) (lf 8707854109071898132620) (lf 15906726115) (lf 3375485))) (node (node (node (lf 5033517067) (lf 133052584837166) (lf 5033517067) (lf 5033517067)) (lf 32439284441139) (lf 1761367) (lf 13872528070710125199448)) (node (node (lf 14161191059) (lf 15033213024) (lf 14161191059) (lf 14161191059)) (lf 102816283967642) (lf 12765570287955624935450) (lf 3178789)) (node (lf 12684845205) (lf 15638012103) (lf 1053968771944571042) (lf 3490139)) (node (lf 1450153) (lf 936862535504150670) (lf 139104127639725) (lf 9664225296))) (node (node (node (lf 13758505101) (lf 12482797626) (lf 13758505101) (lf 13758505101)) (lf 8929061900174174208146) (lf 118211594469526) (lf 139104664527037)) (node (node (lf 47830433718279) (lf 16913309820) (lf 47830433718279) (lf 47830433718279)) (lf 16980091053) (lf 68725718605901) (lf 3506479)) (node (lf 1228942) (lf 58829979607051) (lf 56631493189671) (lf 3457383)) (node (lf 129205167055019) (lf 114912858316945) (lf 8657936433) (lf 102264782405656)))) (node (node (node (node (lf 2617368583) (lf 14362632278) (lf 2617368583) (lf 2617368583)) (lf 12684992653) (lf 102158438020455122562727954) (lf 134156727763122)) (node (node (lf 13892706443) (lf 16912449603) (lf 13892706443) (lf 13892706443)) (lf 100617260679318) (lf 119311441764505) (lf 3260675)) (node (lf 1253401) (lf 56630687899719) (lf 16980353229) (lf 3342661)) (node (lf 1482915) (lf 7315628109) (lf 136904835915945) (lf 3309941))) (node (node (node (lf 40134926082057) (lf 16912769148) (lf 40134926082057) (lf 40134926082057)) (lf 26941189333009) (lf 6241853525) (lf 136905641320629)) (node (node (lf 936828446616682632) (lf 128657222615126) (lf 936828446616682632) (lf 936828446616682632)) (lf 32439015923739) (lf 9150593986187843240088) (lf 3490065)) (node (lf 1794203) (lf 1035945575462789254) (lf 106390194929471083827036192) (lf 3342675)) (node (lf 88858040197222780681601030) (lf 43435743043599) (lf 15772442795) (lf 3359103))) (node (node (node (lf 11476770955) (lf 12214362166) (lf 11476770955) (lf 11476770955)) (lf 63225878470707) (lf 12617996333166656897094) (lf 16712114409)) (node (node (lf 12013756563) (lf 133055940280416) (lf 12013756563) (lf 12013756563)) (lf 12685107381) (lf 121510733373595) (lf 3326245)) (node (lf 14832607387) (lf 14027399305) (lf 827491) (lf 3375457)) (node (lf 1400875) (lf 53331750412361) (lf 1135037413527748780) (lf 123154966773776))) (node (node (node (lf 25839664226315) (lf 123157785346106) (lf 25839664226315) (lf 25839664226315)) (lf 7852236853) (lf 53332287348809) (lf 139104597409980)) (node (node (lf 10256632912558071889926) (lf 138553901154406) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 614467) (lf 12839492372788973043788) (lf 3408183)) (node (lf 158336117121048) (lf 120410416455883) (lf 1612345298024710182) (lf 3391851)) (node (lf 8633913990596238000266) (lf 123709085556881) (lf 1657395038864932912) (lf 123155503644696))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136349643374616) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094042157) (lf 1008921229187940496) (lf 63228563054643)) (node (node (lf 43433863536651) (lf 133053390143546) (lf 43433863536651) (lf 43433863536651)) (lf 1482901) (lf 66526963769429) (lf 1056863)) (node (node (lf 12282175639) (lf 138554706460786) (lf 12282175639) (lf 12282175639)) (lf 11953940565911115726914) (lf 139103053766869) (lf 3391803)) (node (lf 417827) (lf 120410416439435) (lf 15503777959) (lf 3285391))) (node (node (node (lf 9597689991) (lf 1876003) (lf 9597689991) (lf 9597689991)) (lf 11142049619144025096206) (lf 120410953375891) (lf 66528306159701)) (node (node (lf 1187857) (lf 15369617486) (lf 1187857) (lf 1187857)) (lf 1482905) (lf 119311441666201) (lf 3449251)) (node (lf 10268893333) (lf 56630687883271) (lf 6376087639) (lf 3162443)) (node (lf 1876141) (lf 13758980237) (lf 59930565173323) (lf 3424633))) (node (node (node (lf 900812294652502150) (lf 117659421818926) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879702701) (lf 16443416787) (lf 9298276040563618513108)) (node (node (lf 3422740499) (lf 14630559834) (lf 3422740499) (lf 3422740499)) (lf 103916399648939) (lf 51133398278219) (lf 3162391)) (node (lf 14698373275) (lf 5973352521) (lf 15101264080) (lf 3490135)) (node (lf 8486322021408760414342) (lf 14027448523) (lf 7315742765) (lf 3506559))) (node (node (node (lf 13624369291) (lf 12214640694) (lf 13624369291) (lf 13624369291)) (lf 133602945179827) (lf 119311441649815) (lf 68727329366109)) (node (node (lf 12147925139) (lf 15704342629) (lf 12147925139) (lf 12147925139)) (lf 16980091067) (lf 120960977551514) (lf 3244331)) (node (lf 120958896783500) (lf 1663051) (lf 1908965) (lf 3514795)) (node (lf 58827831894059) (lf 6510223437) (lf 1892527) (lf 133050571571216)))) (node (node (node (node (lf 1204363) (lf 12214255651) (lf 1204363) (lf 1204363)) (lf 90673421238059478307651596) (lf 63228026200147) (lf 1666395090623021106)) (node (node (lf 96216999387275) (lf 14362001475) (lf 96216999387275) (lf 96216999387275)) (lf 1499191) (lf 53332287234073) (lf 8658067553)) (node (lf 14429642899) (lf 1745101) (lf 16980353243) (lf 3350935)) (node (lf 1466531) (lf 1053955576194228362) (lf 7047274569) (lf 3457393))) (node (node (node (lf 11208351879) (lf 15436374118) (lf 11208351879) (lf 11208351879)) (lf 1360112928808026126) (lf 1089988771796639890) (lf 68727597867093)) (node (node (lf 44533509529617) (lf 136353267253326) (lf 44533509529617) (lf 44533509529617)) (lf 2039961) (lf 136903762026649) (lf 3490055)) (node (lf 972861642219094152) (lf 113812943986823) (lf 53332555800657) (lf 3408207)) (node (lf 30239724216359) (lf 15906611405) (lf 1630362445917470762) (lf 3539321))) (node (node (node (lf 5033287691) (lf 15369355310) (lf 5033287691) (lf 5033287691)) (lf 11879653521) (lf 14564368533) (lf 9298276040562678857908)) (node (node (lf 5570453523) (lf 133055537627226) (lf 5570453523) (lf 5570453523)) (lf 103366643826858) (lf 50033349713947) (lf 3490073)) (node (lf 14698111115) (lf 7047028745) (lf 106994141352965631956762658) (lf 3391835)) (node (lf 7046832169) (lf 13893198023) (lf 8389500973) (lf 95667175669776))) (node (node (node (lf 11610988683) (lf 133053121708086) (lf 11610988683) (lf 11610988683)) (lf 133603213598867) (lf 118761685926038) (lf 14020102025498824900668)) (node (node (lf 30238247673875) (lf 16643981413) (lf 30238247673875) (lf 30238247673875)) (lf 16980091053) (lf 53332555817037) (lf 3408175)) (node (lf 10335993998) (lf 58829979639883) (lf 57731273482311) (lf 3342691)) (node (lf 102816082665643) (lf 5436416017) (lf 7315726417) (lf 10939990040)))) (node (node (node (node (lf 1105927) (lf 13825064995) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 63228026183699) (lf 133605898215603)) (node (node (lf 11745239183) (lf 15435874371) (lf 11745239183) (lf 11745239183)) (lf 1396146124410372118) (lf 103972048137830297449857048) (lf 3162371)) (node (lf 14429905047) (lf 1630279) (lf 15101305037) (lf 3227973)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 8121032745) (lf 3424627))) (node (node (node (lf 13356032135) (lf 16241680498) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 5973385299) (lf 112434676557187076642734132)) (node (node (lf 114908697059469) (lf 14362124374) (lf 114908697059469) (lf 114908697059469)) (lf 33539064487979) (lf 136903761928345) (lf 3244301)) (node (lf 1269907) (lf 118211393151111) (lf 106390194929471084095537232) (lf 3162451)) (node (lf 56628540203047) (lf 1695823) (lf 15906726091) (lf 3391869))) (node (node (node (lf 80396297311661228071944203) (lf 136351119769646) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 63225610018867) (lf 48934106587207) (lf 1693423836756607080)) (node (node (lf 10403111059) (lf 15369764960) (lf 10403111059) (lf 10403111059)) (lf 1548349) (lf 12765570287405265141786) (lf 3227941)) (node (lf 14832328853) (lf 13490512009) (lf 1089997568963535010) (lf 3244381)) (node (lf 11879653513) (lf 1712209) (lf 130307900154029) (lf 113259361976336))) (node (node (node (lf 13758734477) (lf 113262180548666) (lf 13758734477) (lf 13758734477)) (lf 1482805) (lf 1777753) (lf 139104664395965)) (node (node (lf 47832447000599) (lf 128658296356966) (lf 47832447000599) (lf 47832447000599)) (lf 1548465) (lf 68725987057749) (lf 3522863)) (node (lf 10335993998) (lf 99739700883462732043010058) (lf 1612345848116297798) (lf 3506535)) (node (lf 129205167022219) (lf 123709085573321) (lf 7047094321) (lf 113259898847256)))) (node (node (node (node (lf 4764852231) (lf 14630469667) (lf 4764852231) (lf 4764852231)) (lf 15906349229) (lf 120410953392339) (lf 1099011914909499570)) (node (node (lf 11745222791) (lf 117661569302606) (lf 11745222791) (lf 11745222791)) (lf 1499317) (lf 123709622509769) (lf 3293443)) (node (lf 48930482233367) (lf 56629748359175) (lf 9298167940976811344076) (lf 3162439)) (node (lf 1417385) (lf 7315496973) (lf 136904835670185) (lf 3342709))) (node (node (node (lf 9740205152083120300038) (lf 100067235512366) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3288719401) (lf 7852466261) (lf 139104664576213)) (node (node (lf 936845489248256140) (lf 133055269191766) (lf 936845489248256140) (lf 936845489248256140)) (lf 1414163272303001642) (lf 9150562459341049888920) (lf 3178773)) (node (lf 12550627475) (lf 1646665) (lf 123709890961617) (lf 3359063)) (node (lf 88859811120682653817520134) (lf 12322848423588720623686) (lf 1062978719843958954) (lf 3383707))) (node (node (node (lf 10403045515) (lf 113261912113206) (lf 10403045515) (lf 10403045515)) (lf 63225610002451) (lf 12617996333166656897046) (lf 16712114393)) (node (node (lf 14161240211) (lf 136354475212896) (lf 14161240211) (lf 14161240211)) (lf 12685107373) (lf 120410684874907) (lf 3162407)) (node (lf 14832607373) (lf 15638143177) (lf 860261) (lf 3408225)) (node (lf 32438747504683) (lf 5436465225) (lf 1925351) (lf 9664503824))) (node (node (node (lf 43431850270731) (lf 12483076154) (lf 43431850270731) (lf 43431850270731)) (lf 1482931) (lf 66526963769431) (lf 139104597278908)) (node (node (lf 10256777027746147745798) (lf 133056611369066) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 680003) (lf 123709890978005) (lf 3424567)) (node (lf 158336117121040) (lf 129206509478091) (lf 15638257891) (lf 3457387)) (node (lf 1417261) (lf 123709085524113) (lf 1657395038596497456) (lf 15369175064))))) (node (node (node (node (node (lf 1138823) (lf 138548666662936) (lf 1138823) (lf 1138823)) (lf 7315267629) (lf 1728595) (lf 1666395641519816786)) (node (node (lf 43433863536647) (lf 136351925076026) (lf 43433863536647) (lf 43433863536647)) (lf 2007221) (lf 53332287332377) (lf 25636634718)) (node (node (lf 14429659287) (lf 138555109113976) (lf 14429659287) (lf 14429659287)) (lf 1679561) (lf 14832853205) (lf 3440955)) (node (lf 811043) (lf 129206509461643) (lf 1044962122311188646) (lf 3375473))) (node (node (node (lf 10134560903) (lf 1335397) (lf 10134560903) (lf 10134560903)) (lf 1360113478899417126) (lf 133605092909203) (lf 66528306159669)) (node (node (lf 44531361898509) (lf 126457662455886) (lf 44531361898509) (lf 44531361898509)) (lf 2039989) (lf 136903762043033) (lf 3482023)) (node (lf 10268893321) (lf 98530627489893313900199942) (lf 6376087631) (lf 3244363)) (node (lf 1876149) (lf 14832771277) (lf 59930565173291) (lf 3449251))) (node (node (node (lf 1138699) (lf 119858445107246) (lf 1138699) (lf 1138699)) (lf 11879702697) (lf 14295916693) (lf 9298276040563618513076)) (node (node (lf 5570224147) (lf 15369715802) (lf 5570224147) (lf 5570224147)) (lf 103916399648923) (lf 51133398278171) (lf 3277079)) (node (lf 12550627475) (lf 7047094345) (lf 1859683) (lf 3178841)) (node (lf 1384489) (lf 114912858300559) (lf 68726792478797) (lf 3539327))) (node (node (node (lf 1207006484530044938) (lf 15369420854) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 133603213615283) (lf 118211661586583) (lf 68727329235005)) (node (node (lf 14295441557) (lf 15705350250) (lf 14295441557) (lf 14295441557)) (lf 1548469) (lf 120410617757850) (lf 3309867)) (node (lf 120958896734348) (lf 50033081294923) (lf 1941733) (lf 3162467)) (node (lf 58827026554891) (lf 5436448785) (lf 1695919) (lf 136349106503696)))) (node (node (node (node (lf 1335435) (lf 12215148598) (lf 1335435) (lf 1335435)) (lf 11879686315) (lf 63228026216531) (lf 134706483716307)) (node (node (lf 113809185431691) (lf 14630469699) (lf 113809185431691) (lf 113809185431691)) (lf 170427993702438) (lf 66526963769369) (lf 1056889)) (node (lf 118209782145171) (lf 1876173) (lf 139103322218709) (lf 3547567)) (node (lf 1859747) (lf 1053962173263995018) (lf 7047274537) (lf 3482023))) (node (node (node (lf 13355835527) (lf 15704342563) (lf 13355835527) (lf 13355835527)) (lf 11879702671) (lf 1089990970819895442) (lf 68727597867061)) (node (node (lf 82209907429036952849072140) (lf 138552290541646) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16711491737) (lf 136904298930377) (lf 3211529)) (node (lf 1269787) (lf 127008023060679) (lf 53332555800609) (lf 3440975)) (node (lf 56628003282983) (lf 14832738445) (lf 1630362445917274154) (lf 3187075))) (node (node (node (lf 2885902347) (lf 126455514972206) (lf 2885902347) (lf 2885902347)) (lf 797232803100295312) (lf 16443482325) (lf 2039929)) (node (node (lf 10134659219) (lf 136354072559706) (lf 10134659219) (lf 10134659219)) (lf 103366643826842) (lf 12765570287955625001034) (lf 3178785)) (node (lf 14698373275) (lf 14027399367) (lf 106994141370980030466244642) (lf 3440987)) (node (lf 7046766601) (lf 13893197967) (lf 110016824868412175078228012) (lf 100065222246416))) (node (node (node (lf 13758472331) (lf 136351656640566) (lf 13758472331) (lf 13758472331)) (lf 6863008549520194945170) (lf 972895731106496662) (lf 14020102025498824769596)) (node (node (lf 47830433718291) (lf 16644874360) (lf 47830433718291) (lf 47830433718291)) (lf 2072765) (lf 68725987057755) (lf 3440943)) (node (lf 1261718) (lf 50033081278475) (lf 57731273482279) (lf 3359079)) (node (lf 102815948431499) (lf 6510223377) (lf 7315726385) (lf 95667712540696)))) (node (node (node (node (lf 2617319431) (lf 13825761358) (lf 2617319431) (lf 2617319431)) (lf 11879686285) (lf 102157552558725185994768402) (lf 134156727894226)) (node (node (lf 13892722831) (lf 15704342595) (lf 13892722831) (lf 13892722831)) (lf 12282388631) (lf 123709622509781) (lf 3187075)) (node (lf 118209782145159) (lf 47834058006599) (lf 16980386013) (lf 3260741)) (node (lf 1384611) (lf 7315497035) (lf 108807751456828358694338600) (lf 3506547))) (node (node (node (lf 13745036271623) (lf 16643981347) (lf 13745036271623) (lf 13745036271623)) (lf 26941189365777) (lf 6241820755) (lf 139104933028083)) (node (node (lf 114908697059465) (lf 15369683030) (lf 114908697059465) (lf 114908697059465)) (lf 33539064487963) (lf 9150593986187843240136) (lf 3326221)) (node (lf 1269899) (lf 127008023044231) (lf 106390194929471084095537184) (lf 3277139)) (node (lf 56628003266567) (lf 44535523139655) (lf 15906726059) (lf 3416479))) (node (node (node (lf 9597722763) (lf 138550143057966) (lf 9597722763) (lf 9597722763)) (lf 63225878454323) (lf 48934106488855) (lf 1693423836756607064)) (node (node (lf 12013723795) (lf 126458870415456) (lf 12013723795) (lf 12013723795)) (lf 68723570860085) (lf 121510733439179) (lf 3260709)) (node (lf 12684845197) (lf 14564335817) (lf 1089999767986790562) (lf 3342685)) (node (lf 1384585) (lf 53331750412365) (lf 139104127393965) (lf 117657408552976))) (node (node (node (lf 918828891648401546) (lf 117660227125306) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094074931) (lf 53332287348821) (lf 139104127525053)) (node (node (lf 47832446984211) (lf 133056342933606) (lf 47832446984211) (lf 47832446984211)) (lf 1540272) (lf 68725987057741) (lf 3162419)) (node (lf 53328528744465) (lf 99740291179273090748661770) (lf 1612345848116297766) (lf 3309929)) (node (lf 6862972516324592599178) (lf 114912858284177) (lf 1657395038865129552) (lf 117657945423896)))) (node (node (node (node (lf 4764917767) (lf 14631067738) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 133605092925651) (lf 133605831098546)) (node (node (lf 13892706439) (lf 119860592590926) (lf 13892706439) (lf 13892706439)) (lf 1499305) (lf 136904298930391) (lf 3326211)) (node (lf 10330573015638421454868) (lf 56630687948871) (lf 6510338139) (lf 3211591)) (node (lf 1482921) (lf 14027432139) (lf 1049465172316979368) (lf 3252619))) (node (node (node (lf 9740205152083657170950) (lf 102266258800686) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3288719377) (lf 7852499029) (lf 139104664576181)) (node (node (lf 936845489248239752) (lf 136353804124246) (lf 936845489248239752) (lf 936845489248239752)) (lf 1414163272303001626) (lf 9150593986187843141784) (lf 3227925)) (node (lf 14698111123) (lf 5436416071) (lf 123709823844560) (lf 3408215)) (node (lf 127005875298439) (lf 12322848423588720623630) (lf 1941613) (lf 3408255))) (node (node (node (lf 11476787339) (lf 117659958689846) (lf 11476787339) (lf 11476787339)) (lf 63225878437907) (lf 12617996333166656798742) (lf 16712016089)) (node (node (lf 14161436819) (lf 138553498501216) (lf 14161436819) (lf 14161436819)) (lf 1548475) (lf 120960977617098) (lf 3227943)) (node (lf 103364428988556) (lf 14564270217) (lf 893029) (lf 3440993)) (node (lf 58827026571307) (lf 6510223439) (lf 1925327) (lf 15369109520))) (node (node (node (lf 25839664226311) (lf 15369453626) (lf 25839664226311) (lf 25839664226311)) (lf 12685058227) (lf 53332287348761) (lf 139104060407996)) (node (node (lf 10268893331) (lf 136355146301546) (lf 10268893331) (lf 10268893331)) (lf 811075) (lf 123709890977997) (lf 3473719)) (node (lf 1335331) (lf 129207314784459) (lf 128108608643271) (lf 3506539)) (node (lf 3288703019) (lf 941365585509941392) (lf 1990771) (lf 126454038577176))))) (node (node (node (node (node (lf 1204359) (lf 11677319203) (lf 1204359) (lf 1204359)) (lf 4094009357) (lf 50033618231379) (lf 1666395641519816754)) (node (node (lf 9961593089371192508422) (lf 138550948364346) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 12685058197) (lf 66526426865689) (lf 8658067577)) (node (lf 118207768879239) (lf 1745097) (lf 139103053766861) (lf 3473723)) (node (lf 1368227) (lf 129207314768011) (lf 1908841) (lf 3408241))) (node (node (node (lf 13355786375) (lf 1876131) (lf 13355786375) (lf 13355786375)) (lf 1360113478899417102) (lf 133605361344659) (lf 68727329415253)) (node (node (lf 26940249612303) (lf 128656685744206) (lf 26940249612303) (lf 26940249612303)) (lf 1384601) (lf 136904298930389) (lf 3547567)) (node (lf 14563877015) (lf 98531217821732469624815622) (lf 6376054863) (lf 3342667)) (node (lf 1026919682631073954) (lf 15906513101) (lf 58830516477995) (lf 3473785))) (node (node (node (lf 1812062219) (lf 123156980039726) (lf 1812062219) (lf 1812062219)) (lf 11879702673) (lf 14832836821) (lf 9150688575524852891828)) (node (node (lf 3422773267) (lf 126458467762266) (lf 3422773267) (lf 3422773267)) (lf 102816351084699) (lf 51133398212635) (lf 3293463)) (node (lf 14698111123) (lf 5436416009) (lf 63229100089443) (lf 3211609)) (node (lf 3288670247) (lf 14027448519) (lf 68726792478765) (lf 83572547584016))) (node (node (node (lf 1207006484530069517) (lf 126456051843126) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 133603213631667) (lf 118761685926086) (lf 68726792364093)) (node (node (lf 954862087250813074) (lf 16241279077) (lf 954862087250813074) (lf 954862087250813074)) (lf 16980091061) (lf 1810525) (lf 3457325)) (node (lf 10403111055) (lf 58829174317131) (lf 2007269) (lf 3228003)) (node (lf 58827831861259) (lf 6510223433) (lf 128658297176238) (lf 138548129792016)))) (node (node (node (node (lf 1335443) (lf 12482723875) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 50033618214931) (lf 134706483716275)) (node (node (lf 9731956871) (lf 15033172035) (lf 9731956871) (lf 9731956871)) (lf 170427993702422) (lf 66526426767385) (lf 8658034785)) (node (lf 12282159239) (lf 1876181) (lf 15101305045) (lf 3178821)) (node (lf 335907) (lf 1679437) (lf 66527500754985) (lf 3506545))) (node (node (node (lf 11208417415) (lf 15704809578) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 1089990970954113170) (lf 112434528969722038816768052)) (node (node (lf 82209907429036952849072136) (lf 119861129461846) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1116992775226982552) (lf 123709622395033) (lf 3227913)) (node (lf 50031738707987) (lf 118210990497927) (lf 53332555735073) (lf 3457359)) (node (lf 56628540153895) (lf 15906480269) (lf 1630361895557480490) (lf 3219847))) (node (node (node (lf 5033385995) (lf 128654538260526) (lf 5033385995) (lf 5033385995)) (lf 1466419) (lf 14832803989) (lf 66528306077785)) (node (node (lf 10403094675) (lf 138553095848026) (lf 10403094675) (lf 10403094675)) (lf 103366643761306) (lf 12765570287955625000986) (lf 3244321)) (node (lf 120409073868939) (lf 14564270279) (lf 133606435250403) (lf 3473755)) (node (lf 1384615) (lf 13893165199) (lf 139104127639757) (lf 102264245534736))) (node (node (node (lf 11611021453) (lf 138550679928886) (lf 11611021453) (lf 11611021453)) (lf 8929043885775664726162) (lf 118761685827734) (lf 14020102025498287898684)) (node (node (lf 30238247673863) (lf 16912449637) (lf 30238247673863) (lf 30238247673863)) (lf 16980091061) (lf 68725718605909) (lf 3457327)) (node (lf 1261710) (lf 58829174300683) (lf 57731273252903) (lf 3424615)) (node (lf 129205167038635) (lf 123709085573325) (lf 8657936465) (lf 100065759117336)))) (node (node (node (node (lf 1543626759) (lf 14362001443) (lf 1543626759) (lf 1543626759)) (lf 15906250925) (lf 102158438002440724053245970) (lf 134156727894194)) (node (node (lf 11745222795) (lf 16241279043) (lf 11745222795) (lf 11745222795)) (lf 12282290327) (lf 136903762043093) (lf 3195139)) (node (lf 7896026202252887867526) (lf 56630151028807) (lf 16980353237) (lf 3293509)) (node (lf 1417379) (lf 6241787981) (lf 136904835915977) (lf 3277173))) (node (node (node (lf 22541666230281) (lf 16644333688) (lf 22541666230281) (lf 22541666230281)) (lf 3288719405) (lf 7852433491) (lf 136905641320661)) (node (node (lf 792713258540826760) (lf 126458199326806) (lf 792713258540826760) (lf 792713258540826760)) (lf 33539064422427) (lf 8265118743802991411352) (lf 3211535)) (node (lf 1532059) (lf 1035941177416278150) (lf 106390194929471084095471648) (lf 3293523)) (node (lf 56628540137479) (lf 44535523106831) (lf 15772442827) (lf 3506557))) (node (node (node (lf 10403029131) (lf 102266795671606) (lf 10403029131) (lf 10403029131)) (lf 32439284424723) (lf 52232641470535) (lf 1693423836756508760)) (node (node (lf 14161207443) (lf 128657893703776) (lf 14161207443) (lf 14161207443)) (lf 68723570860077) (lf 121510733439131) (lf 3309861)) (node (lf 14832328845) (lf 15638077641) (lf 1876069) (lf 3318163)) (node (lf 1908905) (lf 5436465229) (lf 1067481769849749676) (lf 119856431841296))) (node (node (node (lf 1171471) (lf 119859250413626) (lf 1171471) (lf 1171471)) (lf 7852171315) (lf 66526426882133) (lf 139104597410012)) (node (node (lf 47832446984199) (lf 136354877866086) (lf 47832446984199) (lf 47832446984199)) (lf 581699) (lf 12839366271999406669900) (lf 3359031)) (node (lf 158331889188880) (lf 99740291233316286277107722) (lf 1612345848116068390) (lf 3359083)) (node (lf 8633859947400709554314) (lf 123709085573265) (lf 1657395038865129520) (lf 119856968712216)))) (node (node (node (node (lf 4765048839) (lf 15033172003) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 133605361361107) (lf 2007157)) (node (node (lf 13892968591) (lf 123159127523406) (lf 13892968591) (lf 13892968591)) (lf 1499289) (lf 123709622509721) (lf 3350935)) (node (lf 10330573011789929414664) (lf 47834057990151) (lf 6510338135) (lf 3293511)) (node (lf 1876137) (lf 14832738507) (lf 1117020815994978472) (lf 3375481))) (node (node (node (lf 110511187435657) (lf 11677491246) (lf 110511187435657) (lf 110511187435657)) (lf 3288702993) (lf 14564368595) (lf 139104933028053)) (node (node (lf 1204243) (lf 138552827412566) (lf 1204243) (lf 1204243)) (lf 1414163272302936090) (lf 9150593986187708924056) (lf 3277077)) (node (lf 12550627467) (lf 5973286983) (lf 15101296856) (lf 3424599)) (node (lf 6715398561535624495238) (lf 12322848423588720590862) (lf 8389501035) (lf 3441023))) (node (node (node (lf 13624270987) (lf 119858981978166) (lf 13624270987) (lf 13624270987)) (lf 92487031301390908245950482) (lf 12617996332616565440534) (lf 136905574121688)) (node (node (lf 1243039680132456466) (lf 15435874405) (lf 1243039680132456466) (lf 1243039680132456466)) (lf 16980091067) (lf 990912328639266970) (lf 3326247)) (node (lf 120956615032972) (lf 15638012041) (lf 958565) (lf 3473761)) (node (lf 58827831877675) (lf 53331750412305) (lf 1925295) (lf 126453501706256))) (node (node (node (lf 43431850270727) (lf 126456320278586) (lf 43431850270727) (lf 43431850270727)) (lf 16443154611) (lf 66526426882121) (lf 1139544861982818492)) (node (node (lf 118207768879251) (lf 138554169589866) (lf 118207768879251) (lf 118207768879251)) (lf 630857) (lf 139103322218715) (lf 3522871)) (node (lf 319523) (lf 120410282221707) (lf 15504007367) (lf 3178861)) (node (lf 4094009387) (lf 1008921229322190992) (lf 64329148555347) (lf 128653061865496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211a483c42108cd 0x1732484c7d9047a 0x14841dd490b8aba 0xbf42b9490d87ba) (w 0x6142ba490f85ee 0xd54188491182fe 0x24563dd876c9227 0x1dbc48bc7a50dd9)) (q (w 0x23542c488da9233 0x235424687fc9237 0x4b4166491d91ee 0x24863d287a2923f) (w 0x248e3d187a50f11 0x1ba2492c4a30621 0x162442649278f76 0x1e8c3d2875c9253))) (q (q (w 0x1942496c5391257 0x1ee4342492f8b12 0x1eec3cf49318d52 0x24d63dd87b89267) (w 0x14e449bc6850eb2 0x245648a879e9273 0x24ee2c4892f0ae6 0x1f7a380c7bb0e01)) (q (w 0x1a943b8493d87da 0x1e7a4a0c579127f 0x250e3428935926a 0x244a4a2c9330ded) (w 0x1eec3c24947873a 0xc424a5c7b91293 0x1e021f8c3f107ea 0xc0c2e687130f3a)))) (q (q (q (w 0x1ae63b186b8929b 0x1e124a7c1b30449 0x1f0c3424951924e 0x5c4069816e92a7) (w 0x255e080817092ab 0x25661f681750a71 0x22ba4adc10708dd 0x13824aec51d0a3e)) (q (w 0x148c460495f828e 0x89a4aec95d1162 0x9ac008496183c6 0x1eb437a49638316) (w 0x64c12f86d10deb 0x259e089817292cb 0x19aa4b4c2850c95 0x25ae343862d05aa))) (q (q (w 0x25b611d85930bed 0x25be1a6835508dd 0x17da4b8c9490ed9 0x16fc2c486571246) (w 0xb4c48f49738d0e 0x25d613d826c923f 0x25de10782110cf1 0x58a35ec79d0d79)) (q (w 0x10fc4a3497985da 0x138c270853f0a82 0x1d4c3ce871292f7 0x186227bc4f70606) (w 0xb74443497d8c6a 0x260615181a692ff 0x25fa4c1c4af0a85 0x4140b6497f85da))))) (q (q (q (q (w 0x261e0828170930b 0x21724c4c9851085 0x262e0b68103020a 0x216a4c6c8190021) (w 0x424c7c83b013e 0x20ec4068991812e 0x20e44c888549327 0x265e3b18760932b)) (q (w 0x1f044ccc78d0e5d 0xa4a4cdc685077e 0xaac476499d8572 0x26862568542933f) (w 0x1bc4398c7630e61 0x269635186fa9347 0x269e09e81410021 0x26a609d813f0021))) (q (q (w 0x1c0a3a4c7bb0e91 0x207400849ab8f6a 0x26b63a487b0903b 0x424d7c8390021) (w 0x204400849b19042 0x26ce09981351023 0x4d400849b5826e 0x26e634f8718936f)) (q (w 0xc424ddc6d90606 0x150c288850d07e6 0x1efc34249bd8a7e 0x27061f78540937f) (w 0x12bc25483110a22 0x143418849c3937a 0x85c17a49c58a22 0x2726175867d138f)))) (q (q (q (w 0x24924c0c2a71301 0x149c45749258932 0x26444e49cb8a4a 0x1a9437749cd903a) (w 0x26c404c889e939f 0x226c04c801093a3 0x274e4e8851f1032 0x275629085271161)) (q (w 0x27c42349d393a6 0x27c42149d7913e 0x275e4eb851f1136 0x217a4ecc3ef0621) (w 0x23124edc85d0a46 0x424eec8b50a46 0x278618889df904e 0x19da4f1c7bb0ded))) (q (q (w 0x1cfa4f2c5650ace 0x1eec39d49e78f4a 0x27ae406801093d3 0x1bbc4f6c78d0f81) (w 0x27be11486ef8d0a 0x8a4379c6a70de5 0x27ce4f3872c93e3 0xbac4fac24305e9)) (q (w 0x141e283831093ef 0x218442e847b10d9 0x27ee4f4875893f3 0x5ba4fec7b50f65) (w 0x28060a489ff8132 0xb7c47888391301 0x90c0d34a0385b6 0x23c441c8855140b)))))) (q (q (q (q (q (w 0x216c5008010940f 0x91442a4a01901a 0x20640d34a07940e 0x1c3c1814a09916a) (w 0x6240c582ca9417 0x15942b38678941b 0x26065068981141f 0x20e64788839034d)) (q (w 0x260615182a71302 0x1b62506c2eb05e9 0x5ba34fc1930d3e 0x3f40b646d9812e) (w 0x2812509c1451423 0x159c30b4a05848a 0x25c4204a158ac2 0x62c14c4a178132))) (q (q (w 0x25c0b94a19830e 0x28764d586f89437 0x264250fc6350c2d 0x26460b6816f0216) (w 0x14da510c14702d9 0x1eec3944a238a3e 0x1d2a513c759144b 0x133c39e8a298f6a)) (q (w 0x28ae3b785768e7b 0x28aa516c6350cbd 0x1a1c46d4a2b8d46 0x1a4446d4a2f8d16) (w 0x28145064a318d1a 0x234c46e8847034e 0x245c37d48219042 0x1502502c229122f)))) (q (q (q (w 0xe0c26e4a0d873e 0x28d620688c69467 0x16242bb4a3791ea 0x25c64b885fa9473) (w 0x4251dc8090021 0x20540084a199432 0x28f62a388d6902b 0x28fe2b085670c29)) (q (w 0x1f0a0e0c1870381 0x98416547c38ec6 0x1a943c54a4185b2 0x210c23d88529487) (w 0x15941d385d8948b 0x1dde3dd8776948f 0x29260cd81a1055d 0x1e4a525c13902dd))) (q (q (w 0x17405b47938f4a 0xe7c1c5405980b2 0x42526c4e109ca 0x6cc4634a4f813a) (w 0x1ed437c4a5190be 0x4cc0b64a538f22 0x195a52bc10b14ab 0x42c0084a598f3e)) (q (w 0xa041664a5b8222 0x42c5104a5d84f6 0x245e48b828c9443 0x297e12c81e30456) (w 0x115e30584570af1 0x298644f85251181 0x1b44531c7ad0d25 0x794532c1930006))))) (q (q (q (q (w 0x123432a41e583ba 0x29a606a816c94cf 0x5b2535c7b50f21 0x294c1474a6d8216) (w 0x3a40b64a6f8c0e 0x29ce0f1822a94e3 0xa4a53ac10902d9 0x5b2529c60714a6)) (q (w 0x1a4c0014a778052 0x27f43c346938d2a 0x29e631086088d2b 0x195a53dc1471361) (w 0x1baa4a2c291128a 0x1c0e3818a7d8f6a 0x29fe44281e310a5 0x2a0646c85211151))) (q (q (w 0x2a0e430852110b5 0x2272542c14d09c1 0x2986530851d0a42 0x8aa543c2590581) (w 0x1a9c3844a898366 0x1c26310866c8d4f 0x5b2545c11102e1 0x3a40b94a8d81ae)) (q (w 0x2a460d98578951f 0x154e0c685610aa5 0x21e2549c09d02e1 0x2a56127825905a2) (w 0x2a5e44f851f1135 0x195a54cc58914b1 0x187c3034a9b8b12 0x25264a48728953b)))) (q (q (q (w 0x298254fc61f0ced 0x28741464aa18272 0x2a9612c860a9547 0x2a9e030805d02dd) (w 0x1374281c5030a0d 0x2aa64d384e48a0f 0x191a54bc9d5152d 0x16f454f4aab8892)) (q (w 0x135c1674a9f8c0a 0x2abe30f867a955b 0x1dea558c3290a05 0x2ace383877b8f1a) (w 0x2ad633e82890ced 0x19f433b82890c8d 0x2ae612c82bc956f 0x1de255dc1e30b59))) (q (q (w 0x148440a4abd8f6a 0x2acc2d54abf9362 0x4e40b94ab3857e 0x2b0e12580b69583) (w 0x19f2562c13909c1 0x1a9c15d4ac78b7a 0x25464a882269593 0x1de2565c50b09c5)) (q (w 0x264527477994fa 0x2732406c80d1506 0xecc04e89d10a3a 0x6cc14649cd94c2) (w 0x29f6226867c949f 0x2b3646a85211149 0x1c3c399c7ad0e65 0x1e443b78456959f))))))) (q (q (q (q (q (q (w 0x1bac37686a10d46 0x1eb439144578456 0xc0c1b9870f0d43 0x1e4631088ac8e47) (w 0x2b4604e809f1475 0x2f24abc09d12ad 0xb7c33d4ad386ba 0x2b5e11985f895ab)) (q (w 0x19ba56cc6831535 0x27a43c24adb8b7e 0x2b76325861693d3 0x17e256fc42109c9) (w 0x1e943b74ae18b7e 0x2b9627e831095c7 0x1ca2573c4470621 0x16942fb49339266))) (q (q (w 0xc422d2c2250aea 0x126c1884ae98892 0xccc2384aeb892a 0x2bbe256831095db) (w 0xc42578caeb08dd 0xa143244af38882 0x13ec57246498cbe 0x1eae4f887aa95eb)) (q (w 0xa3a4f8c4810ca9 0x2a7c2d44a1d943a 0x2bde30f865e953f 0x1e1437687710b49) (w 0x1bf435486a30d4a 0x162414886f70df6 0x16722d2c1b30d06 0x1692352c65f03ae)))) (q (q (q (w 0x1dec2d645a5847a 0x2be62b685f68def 0x276257dc50109b9 0x4e40b649d987e6) (w 0xfdc04a83d095fb 0x291c10d89c695ff 0x6cc3d58ad8938f 0x2074291898c8f57)) (q (w 0x2c060e781c0948f 0x5b406c8b038532 0x1fac0084b058212 0x6540cc82ae8fd7) (w 0x11042334b078c9a 0x14fc1e389d91613 0x2c1c41b849d0a86 0x149440a8011104e))) (q (q (w 0x42c0828113103a 0x159c1368616960f 0xc4421681a50ac2 0x14fc1f983ef0882) (w 0x2c2e232846107a2 0xf1e2a183c708cd 0x219447085a511d9 0x27643ee88e51096)) (q (w 0x118c24a8aff07a2 0x26a458583c7093a 0x177404c816f00c6 0x44c07485e10bca) (w 0x2312585c00d0216 0x2872586c8a30a4a 0xbd2587ca8704b2 0x6841268b118502))))) (q (q (q (q (w 0x1e242fd4b13833a 0x2c4c073815e962b 0xfe409a83a91322 0x3408581050a76) (w 0x12545858b0d0622 0x2e258bc49b160e 0x2ec1258b198086 0xc531870e9637)) (q (w 0x144c2a0470f8606 0x125424d8311162e 0x298e5838b0b161a 0x21cc58bc1e3161d) (w 0x216c45388411152 0x232c58b8876963b 0x149442f88c9108a 0x5bc09689a9163a))) (q (q (w 0x11341fe86150112 0xc442ed85e30afe 0x119c1a683a5066e 0x3a453185430a7e) (w 0x2c2c586800d0226 0x177c2a84a63960e 0x95c5324b178bc6 0x170c0d88b1d84a2)) (q (w 0x17e4148828f0392 0x1a8c3c286fb0bf6 0x89c37486ed0d52 0x15d2354c68303c6) (w 0x1ba62c481b312e2 0x1aa446485db118e 0x2c5c4228081047a 0x21dc4ba86170a8a)))) (q (q (q (w 0x206c461888d0d06 0x192a4b8c52510be 0x69a58fc6730512 0xbd4524828503a2) (w 0x19344b88b21963e 0x1ac174815c92e3 0xaa407381a7026a 0x2c8e006865f0c72)) (q (w 0x2c9645585251199 0x93413d8b170c2d 0xbd40e88a49055e 0x26a44ba8616964f) (w 0x1ba24c8c991162e 0x4d40b746e98d06 0x229c35480771353 0x21cc37488a50bb6))) (q (q (w 0x216c3e98841047a 0x11440988891142 0x14944b887d68dd3 0x25d430b85450dd2) (w 0x2c84593899105ba 0xfec1ab8b23164a 0x11041d2842d0622 0x11842a1853f07a6)) (q (w 0x1145858b0d14c6 0x4140858b07001a 0x14fa374c0e90226 0xc4423589718882) (w 0x654008499195d6 0xa0415780db032b 0x8b419b82f508e2 0x14fc050849f0bc6)))))) (q (q (q (q (q (w 0x2c344c883a507f2 0x298e02d83c912de 0x2c1e40e85251029 0x150458685131321) (w 0x5b453185430936 0x1eaa4c8c6e902e2 0x20dc3e4882b047a 0x36c00889eb1476)) (q (w 0x179404a83cf08e2 0x150c23989910bc2 0x5b402d807714c6 0x7024c8c6e902e2) (w 0x11c414c8583045e 0x286406d80d9053a 0x8be0b8816d00b6 0x11ac1e780db160d))) (q (q (w 0x8bc4c8849d08de 0x1ba40b8816d00b6 0xbd40e882ae8dd3 0x197c2b386489323) (w 0x1184280853e94c7 0x2c1e374813902da 0x1ba2585c08902dd 0x12544f04b218a02)) (q (w 0xe74031814706aa 0x137427085410a7e 0x1ba63748b071642 0x69c583c2e902c9) (w 0x149442d4b21853a 0x78c5594b2390be 0x176c4648ab38b7e 0x233c11e87ab118e)))) (q (q (q (w 0x2c9e42287d710ee 0x22942ed8ab3114d 0x21cc456823d0f56 0x2c9c29287d31082) (w 0x1eac2a286168f57 0x4dc17689750c96 0x2c4c5928b0d025a 0x2c844c88b2305a6)) (q (w 0x15041d48b1301ce 0x1274239807702da 0x2c34575843f085a 0x26c047847115fa) (w 0x11bc24f80070012 0x4440b8809d005a 0x99c14c47ab8dd2 0x2bac28987aa9567))) (q (q (w 0xb42378afd161a 0x1ba40888171013a 0x150c1d2853e8dd3 0xc1418584bb0f57) (w 0x2274291889a961b 0x2745234b219396 0xf42523cb210132 0x2c8e1f98543069e)) (q (w 0xc4422485d70ced 0x291c4db816e964b 0x22f240cc6e91032 0x1f544ec85a5094e) (w 0x2c844ee8aff07a2 0xe341e18a0c936f 0x2c8c2ce43c38bba 0x113445e865f03ae))))) (q (q (q (q (w 0x1f544ec853f0b4a 0xf0c57f83d1136e 0x14018810f13b6 0x22e442188b71032) (w 0x17742f285e113ba 0x291c0b880e91642 0x143c4ec45a58dd2 0x26de2a1853f1033)) (q (w 0x283637489dd1642 0x1e2435187a315b1 0x233411e85890bf6 0x27641fb84a70fae) (w 0x1794422868307a6 0x17842d28523118e 0x11cc37489dd1642 0xce41e84789941a))) (q (q (w 0x283640e80631646 0xc41e1c3c307a1 0x148c3c48a0d000a 0x291c0b781710b4a) (w 0x16963748b210bc2 0x232c2a3825908ad 0x21dc30e807703c6 0x36c0a280d902e2)) (q (w 0x2774007855101a6 0x6cc2ee88c9115e 0x2c144ed8845118e 0x17942d285e1000e) (w 0xa4222bc6e91642 0x1bb4351c6a30df6 0x1f5c37dc23d0452 0x5bc0748077012a)))) (q (q (q (w 0x231c0d9845702da 0x1c58289db108a 0x2c842f285a50bc2 0x1bec3ea44578dd2) (w 0x5bc0748077012a 0x210c45b81b302da 0x2c144ed84570a46 0x17942d285e1000e)) (q (w 0x2a1a37dc6e91642 0x78c45d822b0e06 0x5c443a861d00ee 0x34c06d814501b2) (w 0x22dc0d986fb025a 0x115c29188b91086 0x27742ee800f0aa2 0x17840038b0513b6))) (q (q (w 0x1ba459085e50b4a 0x22d429388a288af 0x35c28084e08b4b 0x1bee22b814702da) (w 0x1e262a089470a7d 0x25ea4ddc9bb0325 0x169422b89db8a02 0x169622b81390dd2)) (q (w 0x27762a083550a7d 0x2b72506c4490ced 0x62c0c68827095a 0x13fc27e801113c2) (w 0x15042a1843f0856 0x26404e8b1315f6 0x179404a83cd0792 0x1bec22b86e90b4a)))))))) (q (q (q (q (q (q (q (w 0x210429388428b4b 0x1bee1ab85428dd3 0x115e22b85a51495 0x169642185231089) (w 0x235a2a8c5610aa1 0x211a413c8a70a42 0x14e2523c8410a42 0x2640b84a8787da)) (q (w 0x1e3e3b1878e95b3 0x256a56ec42108d5 0x113430a4afb924a 0x2c1620f84e115ff) (w 0x197a591c4ff0cf5 0x197a593c59b0942 0x19ec42a4b2983ae 0x13941cf84e09657))) (q (q (w 0x2cbe1fc8540965b 0x24d634289350ca9 0x24dc29a4b318c42 0x2cd651487bc9667) (w 0x13b459bc685099a 0x48259cc51d0d16 0xdb43874037806e 0x12742354b3b86ca)) (q (w 0x2cfe10d8676967b 0x138426e80630715 0x16bc15c860a9683 0xef451385329687) (w 0x16fc2d44b4587ba 0x9c1a98042968f 0x11744fd8538804f 0x103c203870e93f7)))) (q (q (q (w 0x12bc25483109693 0x2bbe2538aee9697 0x1624246892d0cad 0x2ec0118042925b) (w 0x94c4dd4b4d817a 0xcc42384b4f8812 0x2d4e27684d096a3 0xdd434e870b0e4d)) (q (w 0x2540b84b558006 0x1e3e3c7876096af 0x17d25acc2670c2d 0x5a25adc58b07ce) (w 0x289c1dd4b5d8112 0x1dc0b44b5f8a72 0x2d8e15481a696c3 0x14e25b2c3dd0be9))) (q (q (w 0x15342b94b6787b2 0x1f0c3a14b698ed2 0x1ef434247c38d0a 0x2db619b846c96d7) (w 0x2dbe27682e310a9 0x2cca595c4ed1656 0x139c5954b7189da 0x1ecc3da87bc9657)) (q (w 0x19a45bac68516e7 0x1c6638c830296ef 0x1ecc3da87a10ca9 0x18ec42a84ed0cd2) (w 0x1ec433547b38c3e 0x2dee089817096f3 0x15cc34289ed0ee1 0xf4c29e49ed8b12))))) (q (q (q (q (w 0x15cc48a865696fb 0x185248ac84d0b12 0x2e062248b7f8b62 0x18dc5bf4b8388ce) (w 0x1d0e3b18742970b 0x2e1e3428b730cdd 0x2e262de87b316fd 0x14fa5c5c853148a)) (q (w 0x2e3e2248b8d889a 0x2e145c5884716fe 0x21142ee83371706 0x2e161e985429707) (w 0x2e2e2398b8d16fd 0x1f125c6c3d30775 0x1a141608b918d4e 0x269e40489a69727))) (q (q (w 0x16cc4048aa91705 0x24bc49185f49553 0x211a491c84d0b12 0x3645344b838a7e) (w 0x1bfe38686fe94d3 0x1c36342828f0f8a 0x271429f4b9581e6 0x119c018846a972f)) (q (w 0x21025c0cb811733 0x2e244294b9b8bba 0x112429f4b898c6e 0x2e245c78846973b) (w 0x1a925bfc84516fe 0x2e0452286371096 0x211a554c4731552 0x2aa65bf8aa91716)))) (q (q (q (w 0x2dce3428b730cd5 0x2aa6554850509b9 0x2aa2491c3dd1245 0x1e3c2994aa98b66) (w 0xb4c17a4b7f8bea 0x2e2609b82ce9703 0x14fa5c5c2cb1079 0x176c5544b9f88e6)) (q (w 0x2e8637f82929553 0x1a943488aef108d 0x18542a78ba39096 0x2aa434688530c6e) (w 0xcdc2334aa98616 0x2ec3e54ba59732 0x29e03b80a70466 0x187413f8b630c95))) (q (q (w 0x2e9e42588090c2a 0x2e9a5d4c11308e1 0xc442e785d30b62 0x2d8a554c84b1552) (w 0x2e9e425880904f6 0x14f25d5c49d0d49 0x250c4974bad893a 0x29141ee8b7e975f)) (q (w 0x2d8a5d8c68909da 0x2d8e42588090c72 0x2d8c2d88ba70c2d 0x110c3524b638ba6) (w 0x212c5b18311087e 0x4b44c44b639552 0x1e343f6874f099e 0x2dfc228878b091a)))))) (q (q (q (q (q (w 0x21041ee8bb10bea 0x214c348851d0bba 0x16f42e7885509da 0x214c2c48aa9080a) (w 0x1d3e426884716c6 0xc742fa89e908b1 0x1e2e5cd869107ba 0xc4420e8843148a)) (q (w 0x2d8c42985890e9e 0x2aa420285bd1096 0x1d3e423851d109a 0x14e42fc80a7077d) (w 0x1e943ac87850e5a 0x116439d873f0f76 0x69a053c3dd0a3e 0x1a943f68639055a))) (q (q (w 0xc74053847308fa 0x212c40485dd1082 0x213455484050b7a 0x173c42a868b0ba6) (w 0x108442183a7075e 0x211420f8311108e 0x29e4258aa90e9e 0x214c52285890f15)) (q (w 0x1084421851f014e 0x16f4423874f108a 0x29e4268aa9080a 0x15022e9c3a70a81) (w 0x1a123a7c3a70756 0x1d3c053478b9296 0x252e21f89708e9f 0x2aa4425874f0622)))) (q (q (q (w 0x1d5c3cc40a7814e 0x18c618186310e2e 0x1d3e2c4869114b1 0x29a4b8c5890ae5) (w 0x1c4c18140a78bb6 0x27a615587ec8e27 0x1a543344aa988fa 0xb741674b638bea)) (q (w 0x2e9e49b853296ff 0x9b25d8c51d09da 0x2ea413e880905be 0x215431a86190cf2) (w 0x11cc05383371762 0x177442083dd174a 0x2ec601681709753 0x144048a5b08e2))) (q (q (w 0x42c2384ba99752 0x17745d48007066e 0x2ece31a86769753 0x137252dc80914b5) (w 0x2ed6422837d0a12 0x2ea642583111752 0x12745dbc5dd1749 0x2eca5d4cba9108e)) (q (w 0x1a4442a8847138a 0x5c25dcc84b0d12 0x2ef603b8bbb81d2 0x2d2459d80f508bd) (w 0x1da42a68579036e 0xdb418187170eae 0x14cc486847908ea 0x1d6439f876f0e5e))))) (q (q (q (q (w 0x1f043dd87a50f1a 0xc7428f87b90f7e 0x2efe420868507ba 0x2124403883f0bba) (w 0x212c188838f0b42 0x210c28f883b109a 0x212c1888bb509da 0x5b409684d0976b)) (q (w 0x101c07480f71676 0x20fc22c845d081e 0x1ed43a58849100e 0x1efc3d2873f0f7a) (w 0x1ed623985428e97 0xf4c426831d0e96 0x1c41d843db87b6 0xf843e583db09ce))) (q (q (w 0x2eec22e474b87a6 0x2f0623987aa8f7b 0xc741df80770f7a 0x1cbc3df87a50e7e) (w 0x213434287c10f1a 0x1d2c27387888e5f 0xc44342872f07b6 0x4dc0b743db9096)) (q (w 0x20ec1ed88428e5f 0x211c2ee86e91082 0x2ee45d485fd176a 0x13f426e43db814e) (w 0x1d2e422873f86fa 0x17f45da884707b6 0x2ee45d4884b0622 0x2efc42343db814e)))) (q (q (q (w 0x14442ee88450b4a 0x21545d984e70a06 0x201c41f883b07b6 0xe3c2d085fd1092) (w 0x2ea4421884b0622 0xf6e42680a71772 0x1a6c2c5875716d1 0x103c00b80031692)) (q (w 0xefc22c845d06da 0x1dcc394873b121a 0x1d843ac87630f76 0xf7418e851f0a66) (w 0x2da61e985408f7b 0xf6a5d4cb9f08b1 0x1c5c18143db8542 0x1d8c3d486568e2f))) (q (q (w 0x162434685330ec2 0xdf426e476187ba 0x1d8427384ed108a 0x21045238ba508e6) (w 0xc4442688470bba 0x1ea61ed88531096 0x187c5dac5450c29 0x1e7c3b7892f0ae6)) (q (w 0x1ee43df87bb0f4a 0x192a3b7c5890d1a 0x1ee630a861d04fe 0x1b7e18189b90dbd) (w 0x14943dfc9430cad 0x213442985890d1a 0x21045d284730e96 0x212c18887a90bba))))))) (q (q (q (q (q (q (w 0x1d845cd474b87b6 0x21344298a4509da 0x24523d4c8430a46 0x1eac429868d08e6) (w 0x211c2ee8841063a 0x151442683110f52 0x212c1ed86610f72 0x1d823d4c74b1086)) (q (w 0x211c42086e9148a 0x137427384fd0bba 0x1d2c3d4884506fa 0x214c4258311109a) (w 0x81458a474b87b6 0x1dfc3d185cd0f4a 0x187c3d686511246 0x15142a686150eca))) (q (q (w 0x17f44248807107e 0x21342c4868d0b42 0x139c33b45cd87ba 0x187c3dd87590a66) (w 0x1a342b9893b0eda 0xf7428e884d0b12 0xc4c08284708edb 0x11cc25f85cd0eda)) (q (w 0x211c2ee8841174a 0x212c188838f014e 0x1d2c42a83db10a6 0x1e8e5d883368eff) (w 0x149423989430ca1 0x187c2ee8841174a 0x29c3bf89c50cee 0x214c2c4868d1096)))) (q (q (q (w 0x1d2c42a884d07b6 0x141e1be85068eff 0x210418e85cd0ed9 0x21340538a450bba) (w 0x210c4228853071e 0x173642588550a0e 0x214c346876f0d09 0x2714420831d173e)) (q (w 0x16942e688470bba 0x141c422877f1086 0xc44426874b10aa 0x25321edc3db1096) (w 0xbb433e4507840a 0x1d2e56783028b9b 0x24323b6c497176d 0x1d641b287bb0e52))) (q (q (w 0x215427685330f7a 0xf7423984471766 0x21045d186a5063a 0x2124403883f0bba) (w 0x29c2d085fd1096 0x1ca631b830b109a 0x1ca23a8c7630ea1 0x211c42184c10b4a)) (q (w 0x1ca457786a48e53 0x18dc185884b0eda 0x111c26e472987b6 0x13923b6c5b70d4a) (w 0x2e44342414f829e 0x1ca43b688448edf 0xf6c31b86151096 0x1db617482f48e53))))) (q (q (q (q (w 0x1ecc27685c90f79 0x210c52285dd1082 0x2124403883f176e 0x1ca442985a10bfa) (w 0x18ec42a8449109a 0x27b4426477f87b6 0x1ea65d7884c8f4b 0xc744868933125d)) (q (w 0x21045d28843148a 0x211426e83630702 0x213439488530efe 0xf6c22684490c3e) (w 0xf6c22684491706 0x211427687608eff 0x177442085b709ba 0x1ca44298495108e))) (q (q (w 0x21542398615109a 0x1dfc1ed84470cee 0xc7448a45b7814e 0x151442685dd1082) (w 0x16dc42184730c2a 0x16de3bf872910a6 0x27b23b0c7c10d09 0x214c4268843063a)) (q (w 0x177442086150a8a 0x1dfc39485dd174a 0x12545d245b78b6e 0x16dc2ee8a470dd2) (w 0x3640b645b787b6 0x1dbe3b782bc8eff 0x19da3d9c9711099 0x211c31d87bd8a1a)))) (q (q (q (w 0x1f06343868f10aa 0x139c276867710a9 0x214c3e085b6922b 0xf6e05383db0e52) (w 0x133a2dbc12d099d 0xbd2394c685166a 0x111c2a147c185ba 0xb7416649238a82)) (q (w 0x19da49dc1371267 0xc743d249b9938a 0x291e18e83ba93db 0x7d2567c31d1219) (w 0xf6a58ac2c3041e 0x2cd64a583db8bb6 0x35c5c1c0db02d9 0x16c0b84b918852))) (q (q (w 0x144c1884ba382da 0x2ede4258b351763 0x162429f84730f7d 0x21042928bb7109a) (w 0x215434488450bba 0x212c053860d1372 0x1d045d44bbf87b6 0xc743d987710f1a)) (q (w 0x2efc21088430dd2 0x21044268405176e 0x1dc61ed85450bba 0x11623d9c2a11075) (w 0x1ba418e8ba98f86 0x1a945d584731086 0x2154344877110a6 0x29c425860d1372)))))) (q (q (q (q (q (w 0x210442683db080a 0xe7c3c447718bba 0xf6c59a8b90976f 0x29c5db85ba966b) (w 0x2cd420e83110ee2 0x2ec25c8c84b07b6 0xf6c59a884b083a 0xea458a81649763)) (q (w 0x2c4c2a08ba301ce 0x118424f8809165e 0x107418884250a7e 0xc4c1df4bb79096) (w 0x2f0e16f867c977f 0x12745e2c7a910a5 0x185c30f853f08e6 0x2cd45c88bb1176e))) (q (q (w 0x21041ed88450a4a 0xbd259ac7710bba 0xb1c58a81f5041a 0x14fa163c0611012) (w 0x196c429480989fa 0x1cec3dd879f125e 0xc74404847308b2 0x138c16386170c3e)) (q (w 0xc441be84fd0b76 0x108420f88430dd2 0x1014053884b166a 0x1774420884d07b6) (w 0x1a3442942c78ee2 0x29c163873b9772 0x15460c68550858f 0x6fa138c18b04e1)))) (q (q (q (w 0x159c32141bf830e 0x191e2b386468c87 0x9ba2aac18d0aa9 0x6240fa426f8316) (w 0x7e60c481f883eb 0x70a0fbc18903ed 0x159c32241c3830e 0x9b60c5826c8c8b)) (q (w 0x192a3b8c56712d1 0x15942eb464b8ace 0x16762b1859c8baf 0x17622cfc5630b3d) (w 0x62c4ba45d98aca 0x202604c8ad08f77 0x2c5a4b4c5671555 0x113458f4975831a))) (q (q (w 0x24be346892e9557 0xdda193c2f7064d 0xbe41ba437785f2 0xdce17c837286eb) (w 0x18ca2cac55b0b29 0x157c31746338abe 0x97e0c1825e8c5f 0x10620dcc17f0371)) (q (w 0xbec20a441985f6 0x105e17d8416882b 0x6ea0f4c18103d1 0xbdc19241bb82fe) (w 0x152e0c2854a864b 0x15322a4c1850a91 0x1a3c533454d830a 0x2b4628e8b5294cf))))) (q (q (q (q (w 0x25b24acc69112b1 0x280c4c0496d8d1a 0x280e3488a869303 0x2d124b2c18312c9) (w 0xbe45aa4a878d22 0x6060c081e4962b 0x2cea0f2c51f13f5 0x14845af49fb85f2)) (q (w 0x2c7e28e8b70962f 0x24b259ac2fb1691 0xbec5a7492d8d1e 0x1a6e34d80029677) (w 0xa34ec69d0005 0x1a6400146978d2e 0x8635580208007 0x64a029c6b100a5))) (q (q (w 0x1b4c0c946998da2 0x1ac636a81928d57 0x82a0c9c6d70325 0x1c44181420b8dce) (w 0xc0e38a83028da3 0x82a342c7c50d09 0x1d8c365420b8f1a 0x863b180208d97)) (q (w 0x1d92029c76300a5 0x1eb438d46d38f5a 0x1b0e3d686c28dab 0x1b8236bc7ad0db5) (w 0x1ebc34b46db8f5e 0x1b463d786d08d2f 0x1aba370c79d0ecd 0x1e7436e46af8f3a)))) (q (q (q (w 0x1aae3ce86aa8dbb 0xa373c79d0e25 0x1e0c35840038f06 0xc0e3c183028d63) (w 0x1b1a360c7570d81 0x1d5c38f46c78eae 0x1c4e3ab87368e23 0x1c5a34dc7570d35)) (q (w 0x1c2c35a47158eae 0x1a76385869c8d6b 0x420c3c1870021 0x63400841998332) (w 0x5f60be8010831b 0x420c4c1890021 0x65c008418b8316 0x1c2e4128010832f))) (q (q (w 0x4238bc82b0021 0x20dc008471b9066 0x1cde41780108e3f 0x69a008c7c90021) (w 0x340d340098012 0x3e00781a6801b 0x15220d3c2fd0a95 0xbf42a6454985fa)) (q (w 0x69e2ac81a68a97 0x152a2a4c5590a91 0x15842aa454b8ab2 0x15562b089748a9b) (w 0x275a3abc5671555 0xe9c2eb476393aa 0x1d9e2908a868ecb 0x2cea3c1c68b163d))))))))) (q (q (q (q (q (q (q (q (w 0x10fc29f478d8306 0x11fc23b87148f3b 0x1ebe1cf853c8f5b 0xb1a3e2c7690a95) (w 0xdac52342c78bb6 0x15445c786148f93 0x28a43954825858e 0x20be14a87ba9057)) (q (w 0x252c42588250621 0x185a412c84b0622 0x240c5483381ba 0x20cc2144837801a) (w 0xfbc2f348338c2a 0xa408b49758a82 0x2094289897493ab 0x1840fb4825858e))) (q (q (w 0xb3410781f692eb 0x247c26749d785a2 0x1e2c2fc491f8cda 0x2a1e15b85ac948f) (w 0x28a455e866b09a6 0x2aae4988b6b0f62 0xc4258fc3a70e75 0x2d164258b3b8a1e)) (q (w 0x2d2616e813702c1 0x2bfa5a7c2ed0cf5 0x110c30e4aff8882 0x1a1c4294b538c2e) (w 0x2d5631d863710aa 0x1dc5afc12d02dd 0xa5416287ba96e3 0x5bc0b882f501b2)))) (q (q (q (w 0xef42fc80770466 0x1df455e87310f0e 0x2c925c7c5bf168e 0x2e3c42a8b259392) (w 0x213c2a0853f07a6 0xb1c42583110a1e 0x2e3c5ce8618971f 0xecc5a0884506d6)) (q (w 0x213c42583110a1e 0x4bc0f44b8f858e 0x2e3e2a28b8e9723 0x2d1c5d8c77b0ec1) (w 0x17844204bb7909e 0x2e3e4128b8f1773 0x143c5c78b9d0c29 0x1a4a5c7c84b0622))) (q (q (w 0x1c5450586e51722 0xc7c18a82010732 0x16bc26684d30092 0x1d441de83bb0b52) (w 0x1d844a989990ef6 0xdac403883f1092 0x2e4610d85d68dcb 0x1ef63de8b9d8cf6)) (q (w 0xc44287879d171d 0x2d04422479d9096 0x21043748525083a 0xb1c287879d0bc2) (w 0x1e764258311104a 0x4d40b7805502bd 0x2ed62028bb4971f 0x10a25e3c7ab0f39))))) (q (q (q (q (w 0x151430e4bc981ae 0x33414380e69797 0xa1e0b6815f02c6 0x2f360d3869d0ed5) (w 0x20ea5e7c513165d 0x2f461278267172a 0xb4416d805d03ed 0x1ee25e9c16f059a)) (q (w 0x2edc50985450852 0x1e74185884b0976 0x2f1c33082c70982 0x77c0e5869e97ab) (w 0x25ac2fc85f50ed6 0x27f43c281a70b5a 0x24c45db883d157a 0x21244298bd516d6))) (q (q (w 0x20942b485fd100e 0x2f56163884f0b7e 0xba45ebc2a90011 0x28ec58980e702ca) (w 0x12c414381350266 0x20ac2694bd99096 0x11c403b8405077a 0x28ec19a811102e2)) (q (w 0xa1c09681350266 0xea45ec8bd5093e 0x144c5b48bcf0a82 0x2f1c3ce830b104a) (w 0x2ee4163884f06d6 0x2451d4bc7904a 0x18625eac00d001e 0xc5459a4bd9880a)))) (q (q (q (w 0x2a3e0968a8e97b7 0x14445eec3a70b99 0x2f7e3ce8bc710aa 0x2f2e12784051795) (w 0x21542888bdf0a81 0x2e1a5e3c79d178e 0x24d25c3c84f0b7e 0x64c38c87ad0c56)) (q (w 0x8fc0e585910d3e 0x16fc4b585f90bea 0x24c43c28b6b13fa 0x26e430f893497bf) (w 0x20f45e08bdf10aa 0x20fc424884b029a 0xe3c163884f100e 0x1f2c3ce8bc7108a))) (q (q (w 0x26e62df8a46858f 0x138c21082c71085 0xfe41ce83a709ba 0x2f1c42284fd07a6) (w 0x1502163c8530f3a 0x1e745e3884509fa 0x1441b942c7858e 0x1fb407987b2948f)) (q (w 0x1eac23984b108b6 0x137420289530e86 0x13f42a084fd073a 0x10841ce84dc9783) (w 0x210a5efc4fd175a 0x21141638bdf1782 0x2ee2163c79d178e 0x1ba25e0c8450a4a)))))) (q (q (q (q (q (w 0xcd423846e98bc2 0x51c51d8111178f 0x108459684dd06fe 0xb1c5e084fd0dd2) (w 0x2152163c8250f3a 0x2d3c28686e98d12 0xc44344885516aa 0x1cea3cec2c71096)) (q (w 0x1cee163879d0756 0xb1c3ce8b1f0a81 0x8cc5c042c78e76 0x1fc19083be8e77) (w 0x1e7620989fa80ff 0x2f52412c0e908bd 0x2c7e42582a50552 0x116a5aacb450a7d))) (q (q (w 0x24a42fa4bc181e6 0x2c942de89298bb6 0x2cc43c288550cee 0xc4422484731262) (w 0x11c2694b259096 0xf4c5924bdf877a 0xb1c4288b450a82 0x27ea592cb5510a6)) (q (w 0x187c3024be1862a 0x1dd638a877497c7 0x28ea5f2c08f02e1 0x2f9e2358b9901a6) (w 0x138406980631475 0x2fa62358b9909ba 0x16fc5b94beb8836 0x18842ed87a896e7)))) (q (q (q (w 0x12400d8a6497db 0x164c12e825503fa 0xaf415f83bd0776 0x1a9c39885f50bf2) (w 0x24c434289530f0a 0xb4c16f85bd107a 0x2fb442a8b230cee 0x2da4403883f1092)) (q (w 0x13741b188411682 0x2e525f6c4e1025a 0x20f4087883b04b2 0x51c0a681711476) (w 0x18c5f68541078a 0x16921e2c4dd09c2 0x14fc24a843f158a 0x2d144258311164a))) (q (q (w 0x172c2e489ba8b4b 0x2d160968a70964b 0x17d24cdc31d1335 0x16fc2fa4bed8f16) (w 0x16942538b5497df 0x19da5aac84b0622 0xd8c26e4bf1973a 0x1cc422f83bb080a)) (q (w 0x2fce4df895313ce 0x9325fac61f16c5 0x1eac5aa4bf7853a 0xa26144864697f3) (w 0xbd25fdc7930e99 0x33c0734bfd8466 0x11c2067c16502c6 0x28a45b54bff805a))))) (q (q (q (q (w 0x300e2398b309803 0x301642982c710a2 0x19f259bc36b166d 0x174a144c6770512) (w 0xc2c1448b550a22 0x21545aa8511058e 0x2e422e9cbf9180a 0x139c48a867b014e)) (q (w 0x301642583110c76 0x301e1ee8851174e 0xef418f80491669 0xdac37285af121a) (w 0x2af41ee88071092 0x1b964a9873116d6 0x1b94604c5db109d 0x1c543b486e5834e))) (q (q (w 0x1944299859109d2 0x26fc4a98921132e 0x214c41f88491086 0x302e2b4884107ba) (w 0x6c368871d064d 0x194448683bd0b22 0x26fc4a989210e62 0x21242748c0d87ba)) (q (w 0x1ea42b4838f107e 0x21141b5845110a6 0xc9c1808416981f 0x32434e87210e72) (w 0x1334268801b008e 0x1d645128749121a 0xdac60785330ece 0x301c1ee8807107e)))) (q (q (q (w 0x214c3d48569108a 0x1ea46058c0908a2 0x2114603838f10a6 0x139c5a743019082) (w 0x254c4cb85330ecf 0x10142334c0787ba 0x1334607c3131817 0x28943a48c11921a)) (q (w 0xc0430f8c069827 0x139c2e643019082 0x2f564258bd4982b 0x105a60bc5190cf9) (w 0xc0442a44178e96 0x139c5b7867c8603 0x134060869c8e97 0x2dbe1b585ad09a6))) (q (q (w 0x30c4fd8bdf0d39 0x16f45b785490c16 0x1c5438c87690b9a 0xc7c27384eb09d2) (w 0x116c299831d062a 0x2af4398899708b2 0x254c4f387931452 0x21241ee89bf16d6)) (q (w 0x10344208807107e 0x14ca5efc84316df 0x265c22c84cd076a 0x2dac4a989e71452) (w 0x2f7c42343b5937e 0x306600d832697bf 0x306e1ee83bd121a 0x20f416981fd057d))))))) (q (q (q (q (q (q (w 0x1894595867b0326 0x139c40388490c3e 0x307626186049657 0xdac26385491656) (w 0x1c5438e87691836 0x16242c985910da2 0x20fc42485f50bf2 0x1a9c1ee84e909d6)) (q (w 0x1cc44df87930d0a 0x2cae498878512a6 0x2cac60fc5bd0b99 0x211c273845110a6) (w 0x2e9a5efcbdf1082 0x211c5ef8c2187ba 0xed25efc8551082 0x2f7c18043b5881a))) (q (q (w 0x2caa180c845108e 0x11ec4298c150b7a 0x1a743904bdf90a6 0x104c02687218036) (w 0x134448683bd1836 0x28a41b58b370b5a 0x254c3988b6b157a 0x11c3904c1587ba)) (q (w 0x24341de8c1b0826 0x1c861ee84cd09a2 0x1014611c10508d5 0x1da42a48605184b) (w 0x305439083650e2a 0x21242fa864f0b12 0x11ec2448807107e 0x1e4c24687ed0906)))) (q (q (q (w 0x1cc45b58a29137e 0xf74498878512a6 0x145c28c8310982b 0x30a60968b60984f) (w 0x101418984cf077e 0x30ae0828c2308de 0x28a424687ed07ba 0x30b64a9873116d6)) (q (w 0x30aa612cc25166d 0x30b44204c2b8a62 0xb9c1538bd4985b 0x17ec11982f505d6) (w 0x30b2617c3dd0b12 0x2914422884117be 0x30ac29b4bdf90a6 0x254c5148731132e))) (q (q (w 0x1fb442283dd16d6 0x11ba615c841091a 0x30ac52247a38f46 0x15ac2fa4c2b90a6) (w 0x1e142d48c1b121a 0x254c4988abd0e62 0x29c427836b16d6 0x173423d84890b7a)) (q (w 0x1c7429584e710a2 0x20fc42484eb0da2 0x2f7c61584890906 0x210442988470602) (w 0x3082180c855108a 0x306e4238bdf88e6 0x211c2398b6f1655 0xa22595c84110a6))))) (q (q (q (q (w 0x2cac2de89150892 0x2cae27388470bfa 0x301c3a7861f1819 0x215441f88491262) (w 0x2dbe03b81708e9f 0x29c427836b0e9d 0x29e428845110a6 0x30343a7c36b1811)) (q (w 0x13a4275883f1092 0x245430f87a90ad2 0xc2c25a8451014e 0x13a45958851180a) (w 0x214c4238c1b09d6 0x29e23988551082 0xa2448ac4471419 0x21140538300941b))) (q (q (w 0xc065a184d2814f 0xef41dd871d1831 0x2cae244852b0da2 0x15225a1c5930ca5) (w 0x9d430386530b12 0x1c543b48b430326 0x19a433685cb0b92 0x24844fe84890906)) (q (w 0x26fc5b58c210f26 0x16fc3344c058c42 0x13b43108c05181b 0x29a615cb6b13fa) (w 0x30ac26085290766 0x212441f880710a6 0x30562398c14985b 0x15241968c0b0c09)))) (q (q (q (w 0x17ec2c4864f109a 0x1e043b4890b040a 0x20fc42486e70e2a 0x30423c0c4730676) (w 0x11cc1ee878106ca 0x1e064298a450906 0x1e041b58c2f0e41 0x26fc3c987510e62)) (q (w 0x20fc4038c2b10aa 0x254c616833b1092 0x305424687ed08f6 0x1d845218c21148a) (w 0xbb417a478190a6 0x17e460ac2331217 0x290c2fe82890b7a 0xf7461683070ec2))) (q (q (w 0x30ac42a878109ce 0x212441f880710a6 0x30ae0e381928f03 0x11bc23380d70859) (w 0x133a618c32d185b 0x30d60968c33880a 0x213261bc9891846 0x30ee2c48c398bb6)) (q (w 0x30945218929109d 0x11ba494c3dd0ec2 0x30fe1898c3d820a 0x30bc4264c418f4a) (w 0x213c621c5db185f 0x11cc3b08c251486 0x291442a848d0fda 0x18b43294c4590a6)))))) (q (q (q (q (q (w 0x15d42fd81c70326 0x201c424884d0b12 0x290c4df892115c6 0x1da42a585db0ec2) (w 0x24a42e585c90e2a 0x20fc4248c25109e 0x2914241848908e6 0x214c24687ed0f02)) (q (w 0xeea494cc4507ba 0x256a60cc3bd1832 0x24a4610495b866a 0x117400b83c09253) (w 0x18ac3344c25863e 0x21343a78b2a988b 0x1cc452185f50b12 0x14ac23d89530ec2))) (q (q (w 0x13a4275883f1092 0x215427385cd0b7a 0x311e494885309da 0x1144426874f1831) (w 0x2124368871d07ba 0x29c19d8a9b107e 0x26fc4a989210e62 0x130429488530766)) (q (w 0x24a427684e909d6 0x107430a40a7988e 0x187c5a7474f8c76 0x1164261890c969f) (w 0x1da4372884c9893 0xc7441f88490e2a 0x279c3988c49062a 0x13a427589bf12a6)))) (q (q (q (w 0x1e0449480a71086 0x18f430b40a7988e 0xeea131c2630dcb 0x1a723c0c3970726) (w 0xefc1dd804b002e 0x1b9c3a984f89253 0x312641f8849188f 0x116422e80c50831)) (q (w 0x117420889289897 0x1d54373831508b2 0x1ce227cc4f90ea6 0x117406284191252) (w 0xf6418a841988b2 0x3a403b8ac08e73 0x5041c384e28ea7 0xf6c19d83028eab))) (q (q (w 0x116462584050e6a 0x1cd6428883f1092 0x17c04780d71475 0x5bc27084e302da) (w 0x17d433186509583 0x64c4b581e89897 0x2edc2d5836f03fa 0x16fc2fc8b31034e)) (q (w 0x201c4248c39109e 0x290c5b589fd157a 0x1b8c2c487690ec2 0x164c2c886e70e2a) (w 0x212427a84f31896 0x290c4df8921107e 0x2f52371c3dd0ec2 0x212427c4c4b8496))))) (q (q (q (q (w 0x2f5227cc807107e 0x17fc22d4c4d85de 0xe4c1de85a90ea6 0x211449a84f90732) (w 0x2dac55e89bf13ce 0x13e61ee89530e62 0x313e22d84050c29 0xef42d487530a8a)) (q (w 0x187c62483990726 0x13e44288739126a 0x20fc42685db109e 0x2af44df89e7100e) (w 0xf744a9873116d6 0x214c4218a450dc6 0x106227cc0a7108a 0x24bc3d284590bfe))) (q (q (w 0x20fc27c8569063a 0x210c0538853100e 0x24844f383dd148a 0x13e64a98731137e) (w 0x291427c843d1269 0x32c20a44f990a6 0x2f9a371c6070c0a 0x13841c3837d124a)) (q (w 0x28ea3a9c84b09ba 0x137427184230282 0x3146172800c9893 0xefc1dd804b06ed) (w 0x139c2108ac498a7 0x2b145988850958b 0x13e4053884510a6 0x139c5a7893498ab)))) (q (q (q (w 0x2d3e62a885310aa 0x2bea5e3c115178d 0xe1c1888a3b065a 0x312262ac84b06fa) (w 0x315e595836312b6 0x114441f8849109a 0x11cc24687ed0906 0x194a62cc4f509ce)) (q (w 0x1cc462c8c5b8b12 0x18844df89531242 0x41934c59908a 0x1c74392837718a6) (w 0x122436886e71656 0x3122000c52b0906 0xe3c3c0831315f6 0x1d4c2118c550002))) (q (q (w 0x20fc424884b0b42 0x2fac24687ed08a2 0x139c4228473109a 0x20fc4248c568003) (w 0x120c239845109ce 0x254c398848d0fda 0x9540f44327909a 0x7f430486db0326)) (q (w 0x164c38e87110092 0x30642d684050c9e 0x2d042fa85f9077a 0xc9c1c783990726) (w 0x201c4248001109e 0x14ac24484510766 0x2dac55e89bf0f26 0x1d8452189530e62)))))))) (q (q (q (q (q (q (q (w 0x139c27c8853169e 0x141a000c0a7108a 0x1262fa85fb0732 0x21242d081e98b12) (w 0x11ba0fec853107e 0xe4c2d443278626 0x170c61543778732 0x193c2ba85f50bf6)) (q (w 0x282c39986e30c4a 0x213c2a383770e2a 0x2af4521800103fa 0x2dac3b08ae30f26) (w 0x20fc4248c59137e 0x29c27c8451100e 0x2d3c29584830912 0x10845f4400190a6))) (q (q (w 0x7f4000885083fb 0x139c27c8b4f08e6 0x3084000c0a7108a 0x141e0a08ade89f3) (w 0x308a36dc32d08cd 0xe1c283471188e6 0x1d4e2108c228a0f 0x16846028c4310a9)) (q (w 0x1fb4403883f1092 0x290c42984f9091a 0x2cae42880010ec2 0x31225a7c6211819) (w 0xcb4486850306c6 0x30f44258313066a 0x29c4228a4508e6 0x1cc427c848d0fda)))) (q (q (q (w 0x213c5a7885512a6 0x2dac4fe88511656 0x215461788530002 0x2144595884f169e) (w 0x214c27c848d0fda 0x1d845218b6b13fa 0x291423987530002 0x12343f680a7108a)) (q (w 0x28ea000c85309f2 0x187c30b40a78052 0x1d4e0a184e289f3 0x9ba595c33508dd) (w 0x2fa616882cf04fa 0xb3a5f5c96305a1 0x7ce0f98c05827e 0x306627180db0855))) (q (q (w 0xc2c27e837d0e7e 0x1fb45a5853e86fb 0x211c421884b078a 0x19aa1e2c8530002) (w 0x1eb434f85c905ae 0x152412a87690ed6 0xc7422986050c12 0x11cc5be83bb1686)) (q (w 0x1884403883f1092 0x24844fe8731078a 0x26fc5b589530f26 0x214c42184dd06c6) (w 0xf1600088470b42 0x114e0008501108d 0x4423884b12f5 0x114c1e2842b01b6))))) (q (q (q (q (w 0xdf42d283070c86 0x21544288001108e 0x42e98846878b 0x442389dd0b4b) (w 0x133c15a866c8ba7 0x1e4c51489fd0c12 0x174c27389bf16d6 0x210c1e28845081a)) (q (w 0x214c42a88510c42 0xc2c21584dc878b 0x25ec5aa839d027a 0x211c42589dd0a82) (w 0x442385010002 0xdac2df8aaa8ba7 0x213c2e98845081a 0x21443108843078a))) (q (q (w 0xbd21e2c85310aa 0xf1441e45d395ae 0x190e2f68652878b 0x211c4bdc9dd058d) (w 0x27b44264aab8002 0xf142808aaa93db 0x1eb2555c001108e 0x101422c84cd06ca)) (q (w 0x15142a587690f72 0x176c42689ed063a 0x20fc424884b0b42 0xc1c2fe884310a6) (w 0x442383c5058e 0x26fc4f38aab108a 0x13424f6cb6b1452 0x2e1c1b585bf150e)))) (q (q (q (w 0x20f442a89ed109e 0x2af45148aab108a 0x139c4ee49ed96d6 0x211c1e282c713da) (w 0xc7422c43c58002 0x2a1e28089dc93db 0x93c4ee84e7123d 0x2a1c422840d0c12)) (q (w 0x210c00088470b4a 0x28a44df8793078a 0x21443108b6b13fa 0x25ec48fc85310aa) (w 0x11724bdc001108e 0x8344ba4aab863a 0xb2c17a8ad7859a 0x2d0e5c382d317a2))) (q (q (w 0x2e1c2df82d30ba5 0x174e3b08a43109e 0x1fb42c48c391685 0x248423984af0cae) (w 0x17ea5a1c2c7137e 0x150c1e985d31876 0xb7417a82331686 0xf14421885510a6)) (q (w 0x25ec27387611486 0xf160008847123e 0x247e16d81ef059d 0xf5c4bdc5c90be9) (w 0xc1c1a68c2c87af 0x2f461838c309687 0x44238c030a7d 0x114c42a885110a6)))))) (q (q (q (q (q (w 0x300e5a1854288a7 0xf142d2849b08a6 0x1fb2229c001108e 0x26244fd8a59090e) (w 0x4b44038849025e 0x16943e0883c8b4b 0x133403f85fb0466 0x28a43988a43099e)) (q (w 0x2dac4a987611262 0x169642284e70b12 0x21342ed8b37109d 0x101421088450b4a) (w 0xfec1a687cb08ce 0x14fc2a184e707a6 0x126c19d845110a6 0x211c1e28453058e))) (q (q (w 0xc2c14443c58002 0x27742a08b55074e 0x442383c50a2a 0xe2e1c584e288a7) (w 0xb1c1e2851513b9 0x6000884708a6 0x288a1e2c54509f1 0x10144124453932e)) (q (w 0xefa27cc4e102da 0x213418e8bf3177a 0xf743b089990bb6 0x114c4a945a5908e) (w 0x1414188445387ba 0x14c422e4a238a12 0x5b403b80e9077e 0x279c4cc813902de)))) (q (q (q (w 0x213418e89bf0ec2 0x169427384530bb6 0x4445954453908e 0x5b41c38a5a8b4b) (w 0x14da5dec13909c6 0x139c1ee8bf3926e 0x211c2298843177a 0x2240ba87ca9857)) (q (w 0x26240b78a5b0fda 0x269a4c4c84302da 0x11cc4c484d71732 0x2ef42738c2b1842) (w 0x114e42384531086 0x269e62986a11415 0x21125dec32f08dd 0x1dd42ca445388a6))) (q (q (w 0x1f2c09c8ac08b2b 0x2b0622282868eeb 0x5bc06b805f014d 0x4e457e84e109c6) (w 0x30ae03b83be814f 0x2112617c07702dd 0xd8c54f40a7814e 0x2a7e27084e3080a)) (q (w 0x9c614c827b04e1 0x174a618c10f037a 0x174e42a84e707ba 0x30aa61dc3dd0a6d) (w 0x30ae4c4816f063a 0x114c053850b0ba5 0x28ea053c845108e 0x1dc5df44538216))))) (q (q (q (q (w 0x2efe0b985d388de 0x310e25084970621 0x312627984750a65 0x244a62ac44d0c91) (w 0x1372489c447074a 0xab45ea4c199832 0x1242c3865f0c82 0x10e423e84790fda)) (q (w 0x20fc42485370a72 0x72c2ca40498cc2 0x73c14b81be855b 0xbe2378585005e) (w 0x6fe2e882e10cf9 0xb2c16780d904dd 0x31662c385f498af 0x192262ec5db0aa5))) (q (q (w 0x306262fc30706ae 0x14fc0534c6186c6 0x318e05388450a02 0x31964df87930c09) (w 0x319e60c89470a81 0x212c57784fd094e 0x4631849d108a 0x29c422f40a7814e)) (q (w 0x4b42ed884d063a 0x254c3a18751099e 0x214405384ed081a 0x2f9a538c84710aa) (w 0x4b42678405026a 0x21341ee85371856 0x1d6439887510bb6 0x29c276893112a6)))) (q (q (q (w 0x29c44218855108e 0x1744178867c94e3 0x19ec5948c4c98c7 0x19041548bd4989b) (w 0x42738c63189a 0xf744944c4d94e2 0x11d406083650e32 0x133c266845f08f2)) (q (w 0x2124206831d076a 0x1d0c3988807107e 0x214405389530ea2 0x31a62e88b1e876b) (w 0x30b2635cb1f0001 0x16ea2cec59d06a2 0x243417a8363041a 0x31ac1788c2d0626))) (q (q (w 0x31a44a987310c7e 0xed442184c10aa6 0x176c42680a7189a 0x29c6000884714e2) (w 0x2ca435283070b39 0xed44218a710cbe 0x211c2ed884d189a 0x29c26080011096)) (q (w 0xc1c1858b54876b 0x5b427385b68b3b 0x1d4422f80e90a7e 0x213418e89530e86) (w 0x2144053840d0bb6 0x300c5fc45b7876a 0x16dc42180a70982 0x17fc5b143b5876a))))))) (q (q (q (q (q (w 0xdac5db83dd0b7e 0x214405384ed166e 0x30322dbc587109e 0x1ec4538c65f0c3e) (w 0x13b442780011262 0x211c42a85b7014e 0xbc45ea45b7876a 0x139c33e82ef85de)) (q (w 0x103419f872096c7 0x16f45b18b371842 0x16641ee890d0bea 0x4403883f0ad2) (w 0x161c2db884706d6 0x1d4439889310f0a 0x29c1da884f12a6 0x104c34e459990a2))) (q (q (w 0x1c6441e830103ce 0x212427584e90e96 0x16f42d78807107e 0x302c59b43018b52) (w 0xc8418b88430602 0x151c2b98313063a 0x1e4c55e8599109a 0x26fc5b5875115c6)) (q (w 0x213c1b5885112a6 0x16dc42380a7076a 0xd0415645998b0e 0xf7448685f90bea) (w 0x193441f88490b7a 0x73c2c247218ad2 0x1c84486831316c6 0x1eca390c4e909d6)))) (q (q (q (w 0x197c30f860704b2 0x16a42de874b107a 0x2af4390884d0a8e 0x2dac3c287310f26) (w 0x21444988953137e 0xed4427836b0a9a 0x42db8847014e 0x304442145998b32)) (q (w 0x2cdc3988751081a 0x213c1b5885112a6 0x166442380a7076a 0x16de2738b7c8b33) (w 0x16dc59b85ff0cd1 0x2edc3c287b10bea 0x29c1b588511262 0xed442785bf0b32))) (q (q (w 0x442586490b0e 0x16de42a85990b3a 0xc4c18e8c2d1085 0x212c5cb85b68bff) (w 0x192600085970b32 0x2cdc390c4e70a7d 0x29c2cc8851081a 0x2eb23a5c3b5109e)) (q (w 0xbc4e28313171a 0x1cc43a5884317a2 0x1534260884b12a6 0x29c1da884f06d6) (w 0x42cc86490b6e 0x15cc2f585a88b6f 0x1cc45718abd0776 0x17fc4a989bf16d6))))) (q (q (q (w 0x16742db884d0a8e 0xed4427836b0b32 0xed642880a70982 0xed22ccc40b0f39) (w 0x16de05384ed17be 0x17fe27382ef0cf5 0x134a324c4e718c5 0x301a3a5c45b168a)) (q (w 0x21541da84730cb6 0x2a3a2dbc0010b6e 0x16dc423479d80ee 0x2a3e2768c208b6f) (w 0x1f0e3e1840d13d9 0x16dc24e88431872 0x214405383b508e6 0x1d443a549ed8002))) (q (q (w 0x213c1b589530e86 0x1274421840d13da 0x29c1da84730b6e 0x11b2053c00110a2) (w 0x119a1dac3db06a2 0x16de21083db06a2 0x1d2e2e882f10cf1 0x5924f6c5bd0cf1)) (q (w 0x16fc5fa4b63842a 0x2e941ee857d0c2a 0x213c1d9858706a2 0x2df623384e710aa) (w 0x211a5c6c2670599 0x2eb62398a8f951e 0x11cc4238ac51841 0x2f560538bad108a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9150368757270153125934),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(16,129659876868988179732037639),(19,109412682498185),(23,70126220951342823417364654),(27,84628054184646193696653329),(36,2256096856938446101256015839027985062777888846039925243936),(41,129660024460957366941220875),(44,792727552393306248),(63,100949106390483070995275783),(83,8929007828385638506542),(103,8117522258919379107980),(167,986403780672577675),(190,80273610948643),(192,2170465435547780508135207559380998),(195,91819019944070),(196,94018043199622),(197,98416089710726),(198,124804368777350),(201,14905419600110310195234),(202,92918531571846),(203,95117554827398),(204,99515601338502),(211,194621209362531),(220,10846928735012546469894),(221,10847144912192706764806),(223,1139539913106481325),(224,1035923583082487942),(225,1035927981128999046),(242,316941969755201819257287737366),(244,4103511361706986547238525150220001306152075330),(249,129205234262155),(250,837765199746654346),(251,1053937981860438154),(252,1053944578930204810),(254,73450361095388234645880878),(261,128452353101016640017219596),(279,118209782136966),(303,11289920813158069854226),(305,1139544311555612853),(310,837769598330101906),(311,1089971177462849682),(312,8929061901822569136274),(323,990908476590063756),(324,9335169527061367455956),(342,2434149150677748508063339809095729),(355,1094498417932353582),(375,1139514621251878958),(384,18582440449218798859426628188563482451122263231973940439400454),(385,14794739153262386675778),(402,12027664488512367419398),(403,118761685434439),(441,12175256455500821782538),(442,12175328513094859710474),(443,1630361895557636173),(446,8929282601297611768013),(453,70730278001249820706291850),(474,4929207435933718996129756887564334),(481,68010121070601563676983434),(482,133602609111139),(483,1013428677844287695),(491,13577380167728990117965),(493,8966176081197418266670),(504,1026937277300465809),(522,12470404365078758055954),(523,2312442308819152052944432278290450),(524,31243321877580584061201579937868077580969868541986),(553,7932883661052659679278),(555,1843295),(635,247617025508246573941046968386),(636,103371275130816213738512454),(641,1139536064883155144),(643,1094503916765896843),(676,194620672491619),(677,194621209395299),(678,16242262243),(680,15705358563),(681,16242229475),(682,1859759),(714,2434149150677748508063339809095720),(716,2332724719933924086383570313297926),(718,1013427025824710702),(719,136355079848104),(722,127008090284167),(731,601709892081766318493719183406),(742,16980476124),(745,827009236169668783868652159055),(747,130307833036972),(748,138554371571884),(767,9335151475274898186286),(791,13724918087124272185396),(792,2515308503280075497729613917339700),(793,13724936103172250435636),(801,13872528070710125240369),(802,1135043461982863540),(803,1117027414004367540),(804,139103992914013),(805,1135043461982617780),(834,28992077918),(841,14351864145614343323654),(842,3121521),(843,14499438098204019736582),(844,14315123789751604543522),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(848,3187019),(849,231450888945686),(850,9187577553475574890696),(851,3547451),(852,9774907366230932845343811769662205679758682996746),(853,14647165183078376472610),(855,3252489),(856,14794739135668052885538),(858,3350797),(860,3514641),(862,3252501),(864,3318037),(865,3186967),(867,3318039),(869,3514649),(872,14499591248083033849922),(873,3187043),(874,3187015),(875,3186983),(876,11745312907),(877,1040450275608510665),(878,3252519),(879,10884029409635961733186),(880,3252579),(881,916177787583101432530488442964),(882,1139544311555596466),(883,14647165200672710262850),(884,138550143098926),(887,20335034462),(889,3547439),(890,3186995),(891,1914089222441615402),(893,128108205899977),(895,3547447),(896,3383611),(897,2580783),(900,114852675792889122835365948),(901,80273610948709),(902,576512433041326102),(903,2028448957264014187361744988487686),(904,118211594100825),(905,3318099),(906,14942313105852063088706),(907,1035908187906162790),(908,15052993570294320398402),(909,1089951383434608754),(911,1116972981198831736),(912,15101263965),(913,2028463814962558657141726528421898),(916,4722789871818260496410),(919,1532046),(920,3514703),(921,3187027),(922,3813747323286663575134931386451626389903294510),(923,1053922586415644778),(924,31243321877581082602834589758426393108004337106978),(925,499761),(926,12654889823513367691290),(927,1058469622188753101),(929,3514711),(932,3383643),(933,139104597401773),(935,1139544311555875029),(936,3514715),(937,120960977551547),(938,129207382007947),(939,136355885326525),(944,28455207006),(945,1008923973872508974),(946,130307833077932),(947,16980541533),(950,1441965),(951,4722789854223926706202),(952,138555110105300),(954,990912326222069776),(955,3383659),(956,2973999),(957,3481963),(959,12013715603),(960,12322848430735546228806),(961,563003285842886688),(964,1026944424864284875),(965,24764219486),(966,19109680895795185690677181221496520744),(967,3023201),(968,9298086821201158496334),(969,3449203),(974,1812127759),(977,8486475169637231820950),(978,569505011067339635129632473134),(980,569505011067339645025237270574),(981,15101264077),(982,122408203798455938494070850),(983,1013428677374484683),(985,136900875042862),(986,15101198425),(988,76171477315282266889027794),(989,102266796662930),(990,76473561155699288189870284),(991,576527279736995928),(992,1532080),(993,316947410474823938545774420047),(994,222109000089699),(996,826976288808761382545797021775),(1013,684627416971264024),(1028,113809252540462),(1030,8264961080428006727734),(1032,837749804301860922),(1034,927821796849270862),(1036,1026944424931369167),(1038,981864992377716826),(1040,8264952085322104832046),(1042,12618253041643951898694),(1043,1053965471932301407),(1045,2842959),(1047,102266595106962),(1049,9003105606939157643476),(1051,8412526043962317013138),(1052,1135006073687965820),(1155,1094495120471548102),(1156,1008901983707070513),(1157,2072752),(1158,1504255607157899334),(1159,196819561537603),(1160,196819561537571),(1161,125359158403281),(1162,139104060383445),(1163,166579703005222),(1164,2941231),(1165,1117019166458323040),(1166,9150621011629736509529),(1167,129205167038618),(1168,3449209),(1169,15101239504),(1170,1026940026482163865),(1171,3383599),(1172,67963555842068352477073370509482319890),(1173,3088737),(1174,36573806509522562972909593),(1175,1693419988130259032),(1176,27717009502),(1177,12550815898),(1178,576527280542302296),(1179,23690477662),(1180,4722803383716452892704),(1181,1532082),(1182,1035907085978312785),(1183,3481959),(1184,1914086473058533414),(1185,25301090398),(1186,38690090808156714751541270),(1187,1026940026280878283),(1188,3023183),(1189,15101239507),(1190,2515288693821595292415957181939756),(1191,11142297321521979711530),(1192,1661854653933240334),(1193,28723642462),(1194,1204366),(1195,13892788359),(1196,12986944728738331566097),(1197,1040450275608043655),(1198,123159933796447),(1199,120960977617043),(1200,11142315338119512449038),(1201,1094477525801844870),(1202,282280554095039643588122443794),(1203,118209782169742),(1204,1117027414004408500),(1205,14020088512500382261301),(1206,1657391190573965353),(1207,118211527385238),(1208,1612355193965133894),(1209,4612231012813084753968),(1210,1053937981860438171),(1211,139104596893867),(1212,139102986125452),(1213,13577380167728990126157),(1214,1139547611231568050),(1215,12684591162),(1216,102815881175164),(1217,123709018415257),(1218,14429667481),(1219,14429659278),(1220,6420160545325624705057),(1221,84672663699510),(1222,963850593868234838),(1223,819733752497750062),(1224,1116996073896181912),(1225,6715272446999947296814),(1226,9297816617319285096494),(1227,3514721),(1228,3481935),(1229,38689426680333516856221710),(1230,93693927983656080322551830),(1231,15369183352),(1232,136904298856649),(1233,2744623),(1234,3449143),(1235,3724368744495445259213762556098501381221564482),(1236,1163403),(1237,3416379),(1238,3121499),(1239,1134987379708313724),(1240,1008886590141939808),(1241,102264984354874),(1242,10402971706),(1243,125359426830543),(1244,4722929491653247500336),(1245,2028448957264014187371642338213922),(1246,1139536065151566031),(1247,28186771550),(1248,123709823770829),(1249,1139536065151492249),(1250,1139536065151606984),(1251,16913375441),(1252,16980345005),(1253,119861129502799),(1254,1008926173097484383),(1255,3481903),(1256,8264798949191549976654),(1257,8265105195616082903135),(1258,7896026202252887867535),(1259,8633918497494601515146),(1260,1026944424327389391),(1261,125359426855066),(1262,15101296841),(1263,125903880405126),(1264,7822338331537795268742),(1265,3383607),(1266,16980418780),(1267,3449175),(1268,136900874977304),(1269,819735405792378934),(1270,139104597016685),(1271,4722789847626051534862),(1272,13872528070710125060121),(1273,2810191),(1274,12617900205),(1275,16979976365),(1276,9150593984536427307062),(1277,2028466290842674116885172300431366),(1278,3416445),(1279,13892796555),(1280,6899902018972895789110),(1281,12986944728738331623441),(1282,1400645875545718798),(1283,1135006074023149614),(1284,963869287847886934),(1285,14315123807345938333762),(1286,9335169527061367455961),(1287,16980418748),(1288,10336018579),(1289,12550611091),(1290,16309330098),(1291,78624410157102),(1292,824241204979908742),(1293,96217603424395),(1294,173176772771862),(1295,1139547611231699122),(1296,14698602643),(1297,125359158419656),(1298,3383631),(1299,2892111),(1300,3416411),(1301,1896072624640409638),(1302,1139547611231748312),(1303,136354475286653),(1304,16644833409),(1305,990912328639307915),(1306,8486484121853924925523),(1307,8929260079443331440723),(1308,1612355193964904486),(1309,783706608773414958),(1310,8634085096041432768608),(1311,16309330130),(1312,102816619602090),(1313,3481969),(1314,9150548926544216793134),(1315,12175256455500821782571),(1316,136351657074840),(1317,1794190),(1318,8634062630277010899082),(1319,1396172513025081391),(1320,8486484158686758821927),(1321,35063091961344202671177750),(1322,1228947),(1323,1761427),(1324,1855553423341846616),(1325,968369587530842158),(1326,12550840474),(1327,34760565182894980355899406),(1328,123159933730911),(1329,9298280542513307254996),(1330,2028404384168011861222355525255174),(1331,1693419988130209817),(1332,1466515),(1333,3416435),(1334,14429667475),(1335,4280162592937524740118),(1336,940909694049422117687337508956),(1337,11142315338119445266446),(1338,12282183827),(1339,10335936647),(1340,13651153631026661179442),(1341,8265127718561686536288),(1342,1139545411738575036),(1343,9150422825756194070571),(1344,1089994268951330911),(1345,1008919578443243574),(1346,120960977617083),(1347,15101288649),(1348,11142297321521912561678),(1349,14429569159),(1350,14161232019),(1351,4543690593041883824374808819916846),(1352,13208332681418425950255),(1353,13892763783),(1354,67706118485021866007650355),(1355,123159665295455),(1356,1855553423341838424),(1357,1693423836756500568),(1358,1666466560019808306),(1359,7505387898412236316570225952514146),(1360,123159128006751),(1361,173176772771878),(1362,13651108582383788974135),(1363,1400971),(1364,9187262228374806519854),(1365,103366958029716727928578070),(1366,8154447284909110681770),(1367,139102986403957),(1368,76472970801338835457925319),(1369,1094477526070509718),(1370,139104060407989),(1371,76473708765686722736128212),(1372,11585073225236054728730),(1373,13355929156954310008879),(1374,3416427),(1375,8265069166818728394847),(1376,8117517736626174992524),(1377,761188061149233288),(1378,133605361377373),(1379,139102986403949),(1380,1950091627960090666),(1381,139102919409818),(1382,1035951073422786655),(1383,12322888965331752706122),(1384,12765709902292852490266),(1385,8006823787225169404044),(1386,139104597278907),(1387,70729097265498520244568235),(1388,13892763787),(1389,14020102025498220789820),(1390,1094495120471548054),(1391,1094495120404332698),(1392,13577380167729191452720),(1393,3449191),(1394,8412728729038447345864),(1395,1026942225639637192),(1396,1103507267595632840),(1397,1026944424662982860),(1398,968389382498336903),(1399,1121521666642092236),(1400,8412728725738905714838),(1401,1026942225236984008),(1402,1026944424931451080),(1403,136904768684149),(1404,111225898257474144967196711),(1405,8412683683694915035271),(1406,1794198),(1407,133605831188693),(1408,126455515504774),(1409,8486326530506415587462),(1410,1094498968963555482),(1411,120957890101388),(1412,995414279334830278),(1413,10335953035),(1414,1117016417008984216),(1415,4243016879570600280086),(1416,1482928),(1417,12148129936),(1418,262466865186225991416331452422),(1419,316941969755170293510409076768),(1420,515043508832489561450664263814),(1421,62871522002217068389302406),(1422,16616688732438838669006218255830958086),(1423,136900876009518),(1424,119861130412127),(1425,1139544861244612796),(1426,2535571101611267883558907536539682),(1427,1121530462063894697),(1428,136905573990569),(1429,1040450275608019079),(1430,120410617782426),(1431,123709823754385),(1432,4722929499351238295640),(1433,4722803383716721393696),(1434,2028466291749516060052333485178886),(1435,38689574254288856049926223),(1436,563003285842837578),(1437,1026944424931328200),(1438,1121520016703504534),(1439,1139544860908822701),(1440,8634067138824709456076),(1441,8929206035155875668169),(1442,221207),(1443,1630371791766306890),(1444,14765482132),(1445,1026944424662892697),(1446,62871522110316104501043340),(1447,114852675792889122835488860),(1448,1040449725517127830),(1449,133605831123122),(1450,8301953677456122576942),(1451,13892763793),(1452,1099011914909311159),(1453,13577380158383074320457),(1454,84672462856331),(1455,1163291),(1456,10335993871),(1457,990895283994206356),(1458,13577380158383141429327),(1459,871548476862227118711013711904),(1460,15101296721),(1461,27918336094),(1462,569517707998579937309006938246),(1463,1228815),(1464,221199),(1465,4722929496601922355260),(1466,25569525854),(1467,4722929496601989464156),(1468,15200693646216236204092),(1469,14429905038),(1470,23021360647046356118742747673070208737355149991982),(1471,12550750362),(1472,1441853),(1473,14161199251),(1474,15101263953),(1475,579408531381640689528177393710),(1476,12617998506),(1477,6936777508117383954478),(1478,1094478076094898330),(1479,14765162635),(1480,130307833036989),(1481,4722789853673566847002),(1482,4722789869067065245721),(1483,1139536065151566024),(1484,118761685926023),(1485,129204293845038),(1486,9335151509913944686796),(1487,15101296729),(1488,1950088878576943126),(1489,1228939),(1490,8486475169637500305608),(1491,4722803383716721393744),(1492,4722789869618968805446),(1493,75264635318071910108684488),(1494,4543797069788020112724365828284462),(1495,4722911482203144437848),(1496,24361566302),(1497,1139547611231781084),(1498,134156726853715),(1499,579408531381640691727334981678),(1500,127005270589486),(1501,1163287),(1502,972895730502123655),(1503,827009236169686802115452338255),(1504,103366625961301253300871193),(1505,139104060407995),(1506,614087779140219919708721971246),(1507,1040449725516931207),(1508,981902380739747991),(1509,133597307232307),(1510,282281160218219458583758716934),(1511,15101173905),(1512,8929264583050610270409),(1513,1053945129088696474),(1514,4543797082181206877756937661440046),(1515,1121521663621824647),(1516,134156727500883),(1517,16617195862012035674647215093927985158),(1518,139102986576077),(1520,16617195862012337906097615151594356742),(1521,1666466560019808338),(1522,10067517575),(1523,65289927304993260203753518),(1524,8929066404872709161106),(1525,8965959886421984624774),(1526,576520132911415376),(1527,13577380167729191649360),(1528,1139544861848600780),(1529,4722803383716721328160),(1531,824256050266210448),(1533,3039579),(1534,1540145),(1535,968389378673074311),(1536,23287824478),(1538,103366643761291),(1540,127005270818862),(1541,118761685827667),(1542,14020102025498824892508),(1543,118761684885575),(1545,8377170021388453065394537611518026),(1546,2072625),(1547,139104060285116),(1548,8929215044004330766538),(1549,554662728245607906873984016430),(1550,111829918476946138735534155),(1551,16980344941),(1552,4722803383716721393743),(1553,118761685926041),(1554,846851935645522180025751257095),(1555,139103523545288),(1556,10066550799),(1557,55498798344607938603231645609000026145),(1558,8929206035155875692742),(1559,1261583),(1560,8929264565456209068167),(1561,12766097210211606159386),(1562,12766097243746845032539),(1563,57493492350538811074895058042863927342),(1564,129204294041646),(1565,106390194929471084095463456),(1566,118761685827737),(1567,118761685459015),(1568,38219686411657530917942993999517958190),(1569,1121521666105204940),(1570,114852675792889122365603925),(1571,307039356319764441765379637314),(1572,871548477895258300936702566480),(1573,6641625099338538688558),(1575,846824740312332085432238661654),(1576,1026924630433398923),(1577,6775141880085588885621298107613254),(1578,623997044472097264001439473880),(1579,8929070911221921120426),(1580,1657452764567797840),(1581,1693423836756607079),(1582,16242270435),(1583,76171514204266814009647305),(1584,8929215044004330766411),(1585,139103993299117),(1586,4722888963654916227154),(1587,599231896087867832412541731028)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404417,get4 s2404417 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404417 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10625efc3dd17dd 0x3084398874309e6 0x10661ee831d12a6 0x211c2fe8807107e) (w 0x176c4268bad08e6 0x2fbe5ea8843014e 0x17e427a87390559 0x2f7c20c8c211892)) (q (w 0x1e143ac83dd0b7e 0x254c3a187311262 0x210c5f7884f055b 0x212442a8bad17aa) (w 0x17f43268807107e 0x11cc4238001014e 0x306c15485fe8833 0x29c20c80010c6a))) (q (q (w 0x1e145ef8c088833 0x17fe42385871262 0x105c1ec833f0775 0x171456884330192) (w 0x176c427836b166e 0x1d4432f861f0cd2 0x24c44a987b10e62 0x29c2fe883f1092)) (q (w 0x211c27684190002 0x20ea2e2c5ff151e 0x93c07482950e1a 0x29c20c8619076a) (w 0x133c0968c2a876b 0x213c1da85ff880a 0x13b41ee8bdf0a6e 0x1e143ac8843108e)))) (q (q (q (w 0x254c3a887311262 0x161c42a85c5109a 0x17fa1dac0010cb2 0x14dc4a987510e62) (w 0x13b4498875907ba 0x31438645ff908e 0x32e21984170196 0x2c7c0358a5b08d5)) (q (w 0x32c267812d02c6 0xf6c182833b0a36 0x213c150883b0bfe 0x212461085bf0b92) (w 0x1d4426085fd107e 0xb4c334863712a6 0xed432f861f0cda 0x442180a70832))) (q (q (w 0x24c43d8884709da 0x32e42a85c5109a 0x13b40008aa91841 0x16fc42743b5908e) (w 0x21541da80ca87b7 0x7f42db8b7c8197 0x141c22943b58842 0x2114210846b1732)) (q (w 0xf6c05384190196 0xed432f861f0cd2 0x215420c88470002 0x1ec405380cb108a) (w 0xc7461c43b59262 0x1b9c3928c53082f 0x30841eb8c4908f2 0x20fc42485a107ba))))) (q (q (q (q (w 0x1d640658855108e 0x254c39889310f0a 0x10ce2c383b51086 0x161c2198bdf109d) (w 0x24c43c28855108e 0x19a42e489a68867 0x312423c865f0c3e 0x20fc42483dd1842)) (q (w 0x215420c88470002 0x24c43d887590196 0x105c2d089530e62 0xed61da88430866) (w 0x215420c8a710001 0x213c21989310f62 0x11e437343b5876a 0x105c62987350e4a))) (q (q (w 0x17f441f88490b42 0x213c55482ac8867 0x20fc42483dd0866 0x1cc42fe864d100e) (w 0x13d427989530e86 0x7f4421884710aa 0x211400083b509ce 0x32e20c80a70196)) (q (w 0x17d4156c2ef13d9 0xb8c33c43b58f0a 0xf7449883b48867 0x197c2c38b29108e) (w 0x32c05384190c6a 0x12b437d40cb8002 0x405380cb058e 0xad438687b28833)))) (q (q (q (w 0x133c09682cd107a 0x119c07484050c22 0x416384ad08de 0xb4c4a98751108a) (w 0x187c49887b10cda 0x150a229c0cb014e 0x197c2298507869a 0x29c16384ad0832)) (q (w 0x114e42a80010196 0x1fc0b88b351049 0x21242a183fb0f96 0xdb4163833b100e) (w 0x105c1df80770776 0x176c42684531086 0x19a42e485bf109e 0x254c3d887310e86))) (q (q (w 0x187c42a88451262 0xb1c25684190cbe 0x1fe00080a70196 0x1c32229c50103f9) (w 0x6e434e827501ea 0x15e42c680190d56 0x1b74426854b0ae6 0x1c9439385db0dc2)) (q (w 0xeec1df8c530096 0x213c2298843082e 0x19b42e485cb0b7e 0x1ec43988ae30cd2) (w 0x13044988953137e 0x201c41f884900fe 0x197c30f88550bfa 0x32c16384ad0832)))))) (q (q (q (q (q (w 0xb1a03fc001014e 0x29c06581b99342 0x1c8403f83d30002 0x29c06582c7095a) (w 0x1b4c34c407f8002 0xd5c28a853c882f 0xb1c25686350cbe 0x1fc0658001014e)) (q (w 0x5ba03fcb9b0003 0x32e09680a7812a 0x1d4422d8b45099d 0x103420cc9530e86) (w 0x26222dbc84308a7 0x296c0b845c58272 0x26243e58135012a 0x1fb43c185ff82ea))) (q (q (w 0x16dc2398451094a 0x18de23980011082 0x1b7622885c51665 0x1f2c370c139014d) (w 0x1bee4f486e782ea 0x211459980011082 0x11cc42888550c6e 0x14602887228c6f)) (q (w 0x1c8633485ab0c4e 0x17fa31bc637108d 0x1c8e59985ff88a2 0x1fb2393c0011082) (w 0x442084a50e46 0x21442db8473108e 0x11cc36e45b788e6 0xc441bc8c188dbb)))) (q (q (q (w 0x12ae25984ab0a06 0x442086e71665 0x1b7425587ed08e6 0x210442585b7108a) (w 0x12ae31b88470002 0x18a4259c1c71375 0x17d41c881ff0c4e 0x16ac33485f716b6)) (q (w 0x151c2df8bb70aea 0x1784427884d170e 0x1ec45718abd0bba 0x24c44df8b6b0f0a) (w 0x2104403883f1092 0x21542c388510002 0x19a42ee83da8b6f 0x442089310f62))) (q (q (w 0x16dc32f861f10aa 0xc1c31f86a487b7 0x18de39389e88b6f 0x1a7436ec1b71075) (w 0x17ac2d483710542 0x18dc24885ff0a6e 0x104c38c86d10e8e 0xe3c30f86050816)) (q (w 0x15e418886a50b16 0x30b418983290ae6 0x213c42685470b6e 0x1e4c55e85dd0bc2) (w 0x26fc5b5875915c6 0x20fc424884b1262 0x19340008841100e 0xf6c22888510982))))) (q (q (q (q (w 0x28ea1edc8470956 0xdd2048c091011a 0x15ca205ca0b0d42 0x197c34985870646) (w 0x1814305861f018e 0x9dc31944138a8e 0x282a248c6050c16 0x213c42683690826)) (q (w 0x133c02785dd0bc2 0x1d445718793099a 0x254c4df847908ea 0x201c41f884908a6) (w 0x214420680011082 0x211c25583db1086 0x104e0008bb887b7 0x197a229c47d1781))) (q (q (w 0x171429b463786ae 0x2edc2df87208b8b 0x1ec4000883f1092 0x213c5b58abd1262) (w 0xf441c18a5a8e43 0x119c23784230122 0x442085730626 0x1c8e4df8ae31086)) (q (w 0x10142338ab109b9 0x16a430f83630c0a 0x1c8c2c385eb0cbe 0xfb43e5872110aa) (w 0x17141e983e307ce 0x2dac3ac8793157a 0x213c2a38931137e 0x210442588430bba)))) (q (q (q (w 0x171642888450002 0x197c391c39118b1 0x19a45ad861f0e42 0x1e142a38bb70b7e) (w 0x213c42689310f62 0x11442858c188e4f 0x166c32c82ac8e6b 0xd8c1bc85a90622)) (q (w 0x4420884b0e6a 0x21445b58abd0a8e 0x79c1778b8a855b 0x201c41f83230d26) (w 0x1e343d9459b83b2 0x282c2cd85730b1a 0x17042e1833b03aa 0x16a42d7831106c2))) (q (q (w 0x1cd41b183790796 0x181c2048411049e 0xab432f861f0c0a 0x212c39388550b6e) (w 0x2b8c2a3883f1092 0x2dac55e89bf0f26 0x21342e285dd109e 0x21440008841108a)) (q (w 0xf4c37d8536855b 0x104c4988759055a 0x442083db108a 0x17e2156c4ab108e) (w 0x288c27143618f1e 0xf6e07e88088797 0xa2618885cf0511 0x12ae18383291859))))))) (q (q (q (q (q (q (w 0xc922cdc92b0a69 0x15d4368801f0e3a 0x16241f383e30c46 0x20fc42487a50f52) (w 0x26fc571884d0002 0x24c43ac85470a66 0x17162288853109a 0x214442685471881)) (q (w 0x171424687ed08e6 0x2a622e2c85110a6 0x1c9e42686fb9262 0x213c42985c5148a) (w 0x1cd6368871c8b8b 0x211c03f84130b89 0x6bc2ba42ad855a 0xb7c165458f8b1e))) (q (q (w 0x1c543cc862e8b8b 0x1d1e61b88448e73 0x19a430f86150842 0x24c44a987b10ea2) (w 0x1fb425285e10aa2 0x442084510bfe 0x2eea3c6c84f0b7e 0x101406e845b0122)) (q (w 0x19a430f86150c2e 0x24c44a987b10e86 0x1e3442185e10aa2 0x14d429983ed0f96) (w 0x1fc42785bf126e 0x211c000884110aa 0x2e23c6c853055a 0x109433c8091043a)))) (q (q (q (w 0x185458f82ef06be 0x154432f8b290d4a 0x1fb42f087cb094a 0x14cc2ff83d307da) (w 0x210442589370a6a 0x1e3403f86350002 0x87642382ad10a6 0xde426a8b9d1765)) (q (w 0xc4c5d442ef8c6a 0x106442282ef07a2 0x185c20280dd0122 0x1f2c20985510c2a) (w 0x24dc29983d307da 0x18d403f821d1086 0x442088530f1a 0x20ca10ec2ad108e))) (q (q (w 0x1c9c10e435f8c3e 0x9244c0421d8826 0x313a20cc2df05ea 0x1ea44a9861f0e86) (w 0x9e421d87388bff 0x1ac23c6c66f0cd2 0x17e43cb858d0406 0x9e41f1862f0bea)) (q (w 0x2d6c334878d0876 0x24c45c387850f62 0x213403f884f0b7e 0x20fc42488550826) (w 0xab42fe8847100e 0x1334422462f843a 0x2441e8836305de 0xed43a883ed0f96))))) (q (q (q (q (w 0x4420893112a6 0x185c06e84050c6a 0x15441a883570c2a 0x161c03f84130d4a) (w 0x18bc31a865f1652 0xab4423884b10a6 0x30f2177c21d08e6 0x291424687ed0662)) (q (w 0x442084730c9a 0xc4c48387468663 0x1c540c981c70aee 0x19a41f182030c5a) (w 0x1d4457185f50bee 0x26fc5c387850f62 0x213c2df893112a6 0x20fc424885500fe))) (q (q (w 0x120c23d8489100e 0x1934522848d0fda 0xcc4426858908e6 0xbbc42382ad043a) (w 0x15d400f8324876b 0x101426685a30f4a 0x1704368871d1846 0x162441f88490bea)) (q (w 0x1d444988785109a 0x44df8ae312a6 0xf4423281728b47 0x1334048812d06c6) (w 0x308c2028425099e 0x168c1e983ed0f96 0x120c03f884f08f6 0x1fb44a987510912)))) (q (q (q (w 0x11cc3268a45091a 0x24619880011082 0x212c4838ab103f9 0x7f4048884483fb) (w 0xbbc3268a45076a 0x4420821d08e6 0x11aa048c2ad108e 0x18c0b741fd884a)) (q (w 0xab61cf8af2843b 0x1e62177c5970cbd 0x2d6c02843318e2a 0x2edc55e8a430b56) (w 0x21242a38b6b0ec2 0x213c2df8001107e 0x1442f0884c80a3 0x13cc000884100fe))) (q (q (w 0x211c04884ed09ea 0x16ba028c85510a2 0x2b1402843b583ce 0x24442a84ed108a) (w 0x109c4af4051908e 0x139c50187748b47 0x13b442289310eb2 0x18be42388550122)) (q (w 0x18bc358caa91489 0x14642380511086 0x2d42317c43f0859 0x15ca368c0db01a6) (w 0xc042f58575003e 0x1c9c24884c30b52 0x1d4442686610a8e 0x2dac5358abd12a6)))))) (q (q (q (q (q (w 0x1c543cc89bf15c6 0x13a441f884907ce 0x1c76048884709d6 0x14e438e807f109d) (w 0x211c02889310eb2 0x1c7642288510826 0x11ac18081130db9 0x187c30284050986)) (q (w 0x214c2c383490cbe 0x211c3d285730af2 0x151c23980510122 0x29ac55e89530ea2) (w 0x21344df8ae316d6 0x162460584908603 0x1e64192801f0aea 0xcfc50587150daa))) (q (q (w 0x20fc42483010626 0x13a427580510cc2 0x442188470122 0x2dac535854708e6) (w 0x178442689bf15c6 0x210438e807f109e 0x1fe42288510002 0xc0602887670121)) (q (w 0x24c43ac87850091 0x211c02885a10c92 0x29ac24840498122 0x124427854716d6) (w 0x1c543cc8413109a 0x14ac23d8a4508f2 0x1144206871d08e6 0x211427584e900fe)))) (q (q (q (w 0x244423883f1092 0x12642880510cc2 0x20f203fc1471011 0x104416f869d03ce) (w 0x15d430f801f0dc6 0x17ac33e86770ae6 0x1ccc2d785a90b7a 0x137438c8a0b06c6)) (q (w 0x20fc4248405086a 0xddc26084e7100e 0xcc424843498a8e 0xd24302843d0663) (w 0x14e41bb872707ce 0x1d6455e8a6b15c6 0x151c4988b6b137e 0x20fc42485dd109e))) (q (q (w 0x1443308091108e 0x213400088410092 0x2f9a1a4c8510826 0x1a9442946499466) (w 0x187c18983290f4a 0x101426d860507a2 0x4420884b0c92 0x1ac635888428dab)) (q (w 0x19ec33b83a71721 0x1014302861f0dbb 0x1fc35886490daa 0x2dac55e8a6b153e) (w 0x11cc2ee884f0a8e 0x124209884d0692 0x211c000884110a2 0x126028809109ce))))) (q (q (q (q (w 0x1fe30f86351789 0x24c43c28c1f0be9 0x14ac02884e70b12 0x214c0488847109a) (w 0x124028863500fe 0x14618585d68093 0x21042f080490601 0xf6c0b640498002)) (q (w 0x1b9c3f681391496 0x211402480011082 0x211c048885509da 0xc06206845a80ff) (w 0xbb417a82a70499 0x1f2c0ba87ed1392 0xf6e4928c3c8693 0x312a209c40d08b1))) (q (q (w 0x272417a867b050a 0x12403f834905da 0x126423809109ce 0xa4203fc6210f51) (w 0x3b4387409181e6 0x116c00e83190c4e 0x1fb420684130c0a 0x11cc24e84b11086)) (q (w 0xd26403883f1092 0x7fc313833d0965 0x15cc2ba85f704f2 0x161c5c386690bea) (w 0xd2429e8a6309ce 0x290c1b883690b56 0x2b8c3c98abd13fa 0x2dac3b08bb70e86)))) (q (q (q (w 0x21442a38953137e 0x2764403883f1092 0x213442580490b3a 0x177442785bf0bc2) (w 0x6e442a80011082 0x212c024859d13b2 0x6e642280011082 0x18845a78c1d176d)) (q (w 0x26fc3c988450a8e 0x6e44298b6b13fa 0x177442785e1109a 0xcf642a80011082) (w 0x11cc24d835f0f51 0x17742f085510b3a 0x6e442980011082 0x12419e8851058e))) (q (q (w 0x1242ce89d90a86 0x6e600088411096 0x2bbc24e84fd1831 0xcf403f8852867b) (w 0x1242ce884b08e6 0x151c5db83630372 0x213c2f0884d10a2 0x442088550bba)) (q (w 0x298c391872080ff 0x2d3c5aa88530676 0x1fc29e84e709fa 0x1d845db89fd1486) (w 0x2764428854716d6 0x213442580490b3a 0x177442785bf0bc2 0x130442a80011082)))))))) (q (q (q (q (q (q (q (w 0x20240b8407f8372 0x210c21385ff01d2 0x12b424d88530f72 0x15442ce884b08e6) (w 0x442085dd0bc2 0x12403f82c70372 0x1084194846680ff 0x276403f85428373)) (q (w 0x442080490b3a 0x27142a0407f9096 0x16744ec82c7895a 0x1fc42580011082) (w 0x2714144407f8092 0x214c2f087268513 0x11cc000884100fe 0x21042ce89d90a86))) (q (q (w 0x6024884b0002 0x211a024c4ff0a81 0x1ba4000407f8d22 0xb1e16385428653) (w 0x214c194807f1096 0x2f721a4c0010d1a 0xd7e4258aef1226 0xd7c1b4c5150a7d)) (q (w 0x1fc34688530692 0x19ea000c3290002 0x14542a0407f8c7a 0xd2631e86788653) (w 0xafa1afc7310ef9 0x27144e044278d4e 0x2bba259c4ad15de 0x85c33c44fd87de)))) (q (q (q (w 0xfb41b08a028b3b 0x18b43158b2486c3 0x192609989ea8bff 0x5b2358c49f08dd) (w 0x2e0c23546d5826e 0x1ba608287ee8dcf 0x217a38ec0610311 0x123437447218272)) (q (w 0x1ba6294886d13f2 0x1c8e2c885931649 0x2172324c1350c91 0x3f408587ef08fa) (w 0x1d1e06389648e4f 0x27aa3b3c5131675 0x1dd6432800f001a 0x1dd23bec3df0f99))) (q (q (w 0x37c08f47758012 0x112421f8614823f 0x1e3e21f84288f1b 0x1cf6209840d0e79) (w 0x2b9209ec13d13d5 0x36c26e47a5888e 0xc419c47a989c6 0x10fc5e447b3869e)) (q (w 0x12e418384bc8f97 0x12f643287748973 0x1db23bac3f70a81 0x9ac16648078492) (w 0x2ec0e98026904b 0xb9425e40278172 0x193c33441d385d2 0x5c4016846e907b))))) (q (q (q (q (w 0x21265da8b46908b 0x20ec4c780930ef9 0x58410c80748efb 0x8f4113484b82be) (w 0xa8c15384bc909b 0x214e62a865e909f 0x1c9242ac2590c0d 0x16f42fc47258d56)) (q (w 0x354014818a9257 0x257e3798226926f 0x254657081e312a1 0x1d8c55f8a2114c1) (w 0x87c04b809b013e 0x42c0a381728ec7 0x2626550816e9303 0x18bc23747638ec6))) (q (q (w 0x268608889b0931f 0x5ba4e0c0d50315 0x9fc13649e98296 0xcda4f6c61d0c2a) (w 0x11c42358a3b869e 0x296e210861c948b 0x108430a827f0c39 0x9fc136861c84ff)) (q (w 0x17943b1427f8842 0x29c611f81928ec7 0x2a3e088810b1039 0x298404c89cd14aa) (w 0x26a45474a9992ba 0x2a664ae8a9902e2 0x42c4e889a91361 0x29841d9895d0222)))) (q (q (q (w 0x235a54cca990a3a 0xf3c2384a9f83c6 0x5c40b689cd01b6 0x25764ae8a611532) (w 0x21e24e6c14b14f5 0x2a8c15e4a61953e 0x6cc2ed88d494f7 0x1d8c42389270452)) (q (w 0x16ec1f0892a924f 0x1e1434185db0aa6 0x1d8c4844683924e 0x26240888abf0112) (w 0x249e54b816d0216 0x24ae37689a5051d 0x211c41381e3044e 0x2a0454a80e90ec6))) (q (q (w 0x2b7c5f48879124e 0x42c55f805f00ba 0x5b40898a830222 0x25744c48077152e) (w 0x1dc44f89270d06 0x2b7c54180890fb2 0x44455f805d00be 0x5b4089810b1312)) (q (w 0x932341c95d152e 0x4e4341492783a2 0x292c4ae468392ba 0x35c1e684e49313) (w 0x2744d889cd02da 0x257434189890132 0x6cc52f88108d07 0x1c6c39b871717a6)))))) (q (q (q (q (q (w 0x20242ee85e10316 0x5b401480770132 0x8f41f686a8939b 0x210440988891142) (w 0x1aa634185210ec6 0x8f40d98a050525 0x1aa441385db159a 0x1f4c5f4887304b2)) (q (w 0x2a04022808900ba 0x20344e68841102a 0x35c4e98adf0226 0x1a0c290876309ca) (w 0xa4074895d00ee 0x42c55f46a982da 0x1aa41e6805f1136 0x148428f816d0052))) (q (q (w 0x4e44ae46838d06 0x42c3f546838d06 0x1a0c4c446a98fea 0x1d8e28581628d07) (w 0x9c2406c32d0621 0x6b453248279602 0x8f43e74841836a 0x262612c860892bb)) (q (w 0xc9617b87350649 0x89239aca6b0c11 0x96414649cd8de6 0x297e2f088e093a7) (w 0x2a0617e855914c9 0x28ea541c0810451 0x28ee238846b005a 0x209e413802b04e1)))) (q (q (q (w 0x2b2a193c473064d 0x2c08b4a958272 0x12044974a97800a 0x2a660d988d4925f) (w 0x2a7e12882d50575 0x26f222bc4570d05 0x13f42a044b38966 0x2a8e341853f1543)) (q (w 0x26a2554c34f0671 0xb0c1364ab18132 0x19e41cf827d0b76 0x16ea55fc5cf0cee) (w 0x19dc33c84d50586 0x2ab633a8aac958b 0x2ab433d82c509c5 0x1eec56285b30b6a))) (q (q (w 0x37455f8c431066 0x1e3431a86170c2a 0x1594219826c858b 0x185406e82c5034a) (w 0x19e2162c6350c2e 0x158c41b85d105c2 0x2ca432f87bb04f6 0x185c30a80dd058a)) (q (w 0xf842fd42c58c6a 0x16ce54c88608867 0x17d22daca4f0001 0xf741de478d8d12) (w 0x2ab63488b649533 0x1f8a55fcac90d09 0x2438d4ac5848e 0x2f0a564c8e9001a))))) (q (q (q (q (w 0x22565c5bd09ce 0x2042566c2450486 0x2b9643e800d0012 0x404580c09b02e1) (w 0x28460a38a10963f 0x70e11885e30385 0x2d02415c82b0779 0x3c5724b3b8bca)) (q (w 0x295607e8a5495cb 0x135e26b84410859 0x2d4633c844d0c8d 0x2d4c3b84b558cfa) (w 0x26c0cc4b5b8c2e 0x166c32a4b65812e 0x2df614082ca8b37 0xb842e88b51037d))) (q (q (w 0xb862208428837f 0x175a53eca7d0c8d 0x2d4633d86790756 0x36414c497792ee) (w 0x2df613d8b7c9707 0x73e0e881cf0461 0x28ea322ca7d0c89 0x21f40074a7d978e)) (q (w 0x155430b4b87828a 0x233424687f69717 0x8be089822e9723 0x29c25cdc5bb0bcd) (w 0x1dac0d34a718e2a 0xeea5d4c69f173b 0xdac1de4bad86d6 0x15041d48164976b)))) (q (q (q (w 0x1840fc4bb78a26 0x70a5dcc16f039e 0x5145364bbb839e 0x44404d817294db) (w 0x2f060898a1882e7 0x28625e1c2a517ad 0x2f160898089011e 0x1f8a5e3c62111f5)) (q (w 0xb3a5e4c7e70c42 0x2f4e0a4816f00ba 0x2972164c27b0591 0x24dc1664bd5826e) (w 0x18d433c493782de 0x2f762a3886697af 0x1f3249bcbd3126d 0xd9459a4be78102))) (q (q (w 0xeb403a436586da 0x2f625f7c15d02c2 0x2a345264bd98c3e 0x139c5cf4a8d8016) (w 0x12340ba836097eb 0xfe41fd831086c3 0xffc182840097f3 0x10062c485f687ff)) (q (w 0x4aa307c60f0aa5 0x309c33e4c03807e 0x30263c9860a980f 0x1342605c6410ced) (w 0x1c19b4c1186d6 0x2fb260dc42d185a 0x167a5f6c6890b7e 0x75e32e81d706b6))))))) (q (q (q (q (q (q (w 0x8a21adc1e30b55 0x165c188459f9346 0x237434789048cbb 0xbc43404a2f945e) (w 0x25043b042f1984e 0x12043f849418a8e 0x12043f74c1d910a 0x120438f4c1f90da)) (q (w 0x4cc53a4c2b8fd6 0x11ec24087f8986f 0x200c23e88da9873 0x12343fa4c3d9872) (w 0x2e0c53a4c419162 0xc2c1fe4a758212 0x101430e4b83860e 0x30f462088bc9897))) (q (q (w 0x31361b588fe987b 0x313e3f9847d1135 0x2e92629c7850be9 0x1ffa1a8c46706a2) (w 0x236262ac8d708fa 0xdd262cc80108fa 0x3c39b43758e4a 0xa944728bc3001a)) (q (w 0xc542ca4c698552 0x17e22cac55b05ee 0x30843c284e7158e 0x216a635c3dd1262) (w 0x92c25e4c6d87ba 0x12544ec4c6f8492 0x2bac2a14c718a82 0x31d65fc824c98e7)))) (q (q (q (w 0x1e923b1c1390ec5 0x4044f547a58936 0x85c3b24c7781fa 0x1f2e23087ca8ecb) (w 0x213a26bc0db09ad 0x30e4620484f853e 0x40e0818c769873 0x1c9a570c68915c1)) (q (w 0x3c41b47278212 0x1c263438708906f 0xc0256dc68915b5 0x4045f243018a46) (w 0x1f2629287c89883 0x2d0a624c51f1891 0x6145404b4386aa 0x30ee3488c3a9503))) (q (q (w 0x1ee20dfc1a1037d 0xc3c2db47b9947e 0x30c60038c308b6f 0x2f7a39cc55f0e71) (w 0xbe42054bdf8d22 0x1f0e29287c28817 0x29f2178c1a305e1 0x51c5464a7d8052)) (q (w 0x2cee2ef8b3a951b 0x2eba2cac31d0b29 0x1a1c5984baf8d1a 0x30962938c249663) (w 0x2c92610c6911841 0x156c3914b258aba 0x17fe2ae85fe8e47 0xd82420c17f1081))))) (q (q (q (q (w 0x129c19e43618d1e 0x29663468a58867b 0x3122635c52118d5 0x1a241eb4c498d16) (w 0x114e28f845287af 0x12aa209c5230825 0x148454c44ab8942 0x30ee2908c3a9533)) (q (w 0x30825a7c68d169d 0x149459b4c218a42 0x1cf6291873c966f 0x7a24a8c68912a1) (w 0x1a4463541e98d1a 0x219c555885a98d7 0xefa555c5e30bca 0x147c18e83df0102))) (q (q (w 0x18c26c838c8a3f 0x2b9643e8ae489b3 0x31de5a9864b0c2d 0x29625ffc02917fd) (w 0x31e643688670b12 0xb94071813317dd 0x139c27040e38016 0x31ee2a3857497df)) (q (w 0x31f645683df0fcd 0x152a63fc31d0aed 0xc7447c4c818ed6 0xcdc2374c83915a) (w 0x2da62738b68990b 0x321e47c85891209 0x61a644c0971351 0x322e0b6817100b6)))) (q (q (q (w 0x5c2646c2e91411 0xff429e4c8f8126 0x3246183830b0882 0x324e58580570171) (w 0x32563ec83e1113d 0x325e47a85891201 0x3266479858911f9 0x2b34006800f0e2d)) (q (w 0xa6c566c2450486 0x3c38f4c9b91c2 0x32764768009001a 0x744121829b0542) (w 0x328604b89e8993f 0x19b4651c5ff0cdd 0x22ec31088be994b 0x32a61b585ae994f))) (q (q (w 0x68452089750599 0x99c5ad497585b2 0x32ae20686049483 0x10ca656c51315d5) (w 0x18844784caf8b12 0x2b22658c8ed11d2 0x3c38f89af0c42 0x32ce6588009001a)) (q (w 0x24006800f0319 0x98441b4cb58ac2 0x61e0078186996f 0x32e63f183e11151) (w 0x217265dc62110d9 0x108430a4c1f983e 0x32fe2108b98997b 0x2b820a7c387029d)))))) (q (q (q (q (q (w 0x31742dd46958d2a 0x330613382ca98bb 0x11ac238834f15cd 0x7bc66081be95cf) (w 0x18b44dd41bf85b6 0x2d5402886469987 0x85c5aa405196a2 0x10145f74cc580a2)) (q (w 0x1a1c5ba870897df 0x133c5ec866c96eb 0x254c49887510f62 0x1204079894497b3) (w 0x331e12c828e928b 0x332615482a51969 0x332e4a987310781 0x1aa2666c49d0a85))) (q (q (w 0x1faa354c4510222 0x243fd800d001e 0x2cfc33d4ccf8ff6 0x340048736967f) (w 0x622668c8e5001e 0x31da669c00f0012 0x3356150829d196a 0x3c00680091029)) (q (w 0x6cc42d4cd79146 0xdac4604cd9914a 0x2044544cdb913e 0x215c0f1886899bb) (w 0x3386074846a99bf 0x26c2671c68f17e5 0x3396006800f0012 0x5940b0805700e9)))) (q (q (q (w 0x33a6347893899cf 0x33ae4348bb510b5 0x14ca676c00d0021 0x3392677c48d0d1e) (w 0x2438b4ce591a6 0x2384678c00d001e 0x2b260078ac899e7 0x268e11389a30779)) (q (w 0x33d62de83630b59 0x23da4e6c9cd0d09 0x138267bc86d0366 0x33e62108b2d15ce) (w 0x33ee1a68355120d 0x330267ec6890ec1 0x95c14941ef83de 0x2622680c0c119ff))) (q (q (w 0x15b44e94989881a 0x1a143cf86ff0ca6 0x2d40204d039262 0x158c32f404186b2) (w 0xdac47940b58ace 0x34161df83bd063a 0x21a4683c1b311e5 0xd6a684c22912c2)) (q (w 0x91c17a4d0b8b7e 0xb6c0f68cc09a1b 0x343e22484ba83db 0xefa688c24905e9) (w 0xcac1e14d13863a 0x26e2195c9d9013a 0x194a1e1c68907c2 0x13cc38a49439286))))) (q (q (q (q (w 0x24de49b816c9a2b 0x2d9a4bdc3e312f5 0x13d468a4b678912 0x18843168ba89a2b) (w 0x89c00c81ba9a2f 0x20f429941bb844a 0x29a68ccd15107b 0x4ec4c64d1b826e)) (q (w 0x1a6436b81ba8277 0x22ec65388549a3b 0x17e4333853690ab 0x3486049816e9a3f) (w 0x2532691c5ff0be9 0x1dec2d5494d8732 0x349e27685369a4b 0xf9c38a8d151889))) (q (q (w 0x1ec43c285f512f6 0x17cc2c88d18988b 0x2c2a622c7b1188a 0x4dc49b4d19826a) (w 0x33f2694c2dd126f 0x1a12695c5bf1a4a 0xfdc2a14427884e 0x14fc2878bf89a5b)) (q (w 0x2d2c698c5431a5f 0x4cc0b44d33979e 0x2d4c214416981fa 0xa9c5044d358c3a) (w 0x34de15182f505d2 0xbd458882a91919 0x9141218a089a73 0x347a69dcd370546)))) (q (q (q (w 0x254c1f68a43132e 0x1a2434188b119fa 0x32361728c8c9a3f 0x1a0c45e8c3d19d1) (w 0xa145c54ce99162 0x34f612282431412 0x349a69fca4319f9 0x33a2693c68907da)) (q (w 0x33a645883ed054a 0x1c34188832b1641 0x3a408b8a970a1e 0x2c340b88a4b19ce) (w 0x38c152828316ca 0x282442e88b5191a 0x1f541518ce91a83 0x9141218a09048e))) (q (q (w 0x34f445d82590d12 0x2dca674c87510ba 0x2e2c45c861f0d12 0xbd416984570bbe) (w 0x1c326a1cce916e7 0x1a246a2c76f168a 0xbd41698d4788ae 0x21746a188bb04b2)) (q (w 0x22c2674cce910ea 0x1f543fa81751a82 0x34f445d82590546 0x91c1218a090d12) (w 0x33a443a885d048a 0x351a5b9cb7319d3 0xb4c5b988bb04b2 0x21d442e8ce905ea))))))))) (q (q (q (q (q (q (q (q (w 0x33a65fc854296e7 0x282269ec3ef1695 0xbd4122824304f6 0xb94534826c9a83) (w 0x572534cb731a82 0x28a46194b73842a 0x350615a870c9867 0x194a6a1c3a71695)) (q (w 0x10dc3194d478396 0x1a0c61e89348c67 0x352e0988b929a93 0x2fe26a6c44b02c9) (w 0x353e29f85410952 0x5926a8c6350cf5 0xa0c3408ce7075e 0x338a1d7c2e7050a))) (q (q (w 0xfb469d87f502ea 0x22c41d784e70faa 0x90c1228a090d06 0x19ea1d7c8bd048e) (w 0x338e14286818a2a 0x90c50482e7075e 0xebe53488bf048a 0xbd453482ed117d)) (q (w 0x1a3462d43af875e 0x354e2ed88b69a77 0xbac5044d559172 0x90c1528a089aaf) (w 0xebc17682f50552 0x1dba1d7ca69117e 0x1a1437f82571a02 0x34060d3835a94d3)))) (q (q (q (w 0x245c1114d598b8e 0x245e0d5828c8447 0xf161ad83c50cd5 0x15d26adc2390fa9) (w 0x357e3b48d5d8a96 0x7840d881ab1639 0x31140c94d6183b6 0x176c45c82370b7e)) (q (w 0x1a0c40b88b31116 0x6ac45b88b10d16 0x2a7c113822b0366 0x358e2448532988b) (w 0x6ac568804b1639 0x292c11288af0362 0xb4c16b82f50466 0x1dc5b882c1057e))) (q (q (w 0x205c459888b188a 0x254c4cb87511262 0x1a143798b6b1356 0x2b46458868b0d06) (w 0x22dc07481b30525 0xae4622c5db02da 0x1a0c34286ff025a 0x78c45c88b10d16)) (q (w 0x1a2c2768bd89acb 0x23c6ad8b1c9acf 0x16c0a3898d0026 0x22cc445816d02e2) (w 0x3a46b388af102e 0x93c6b082290522 0x205c459888b0ede 0x1a0c34286ff0de6))))) (q (q (q (q (w 0x76c0f088b10d16 0x8a40d98d529ab7 0x356c16982f50466 0x1a0c34286f310ba) (w 0x22e445f88b10d16 0xebc421887503c6 0x359e07482909ab7 0x1dc1108d6982e2)) (q (w 0x1bfc5688d651ab6 0xebc421885d0d0a 0x22c4345868310ea 0x3ea568c8bd117e) (w 0x1b0c112870d0362 0xb5c17a86990466 0x26ac54f82bb05a6 0x1b0e34286f316d6))) (q (q (w 0x139c27684e1115d 0x32436182b716ea 0x245c40b88b3025a 0x1a2c34186850dfe) (w 0x1b0e20282591162 0x1a643698d030a91 0x2ae40f181db05aa 0x245c53386c31726)) (q (w 0x1bfc3cf88550c12 0x1a1449889ab14d6 0x22ec653825916d6 0x205c45988bd15a2) (w 0x21d41d7884310ba 0x22fc458868b0d06 0x1dc54488b68d87 0x1bcc42e816f0bb6)))) (q (q (q (w 0x2b46096868b0d0a 0x2b4445c85bf0789 0x2af44d582bb049e 0xf163458b6b13fa) (w 0x6ac02380c114c9 0x894113870d0362 0xb5c15a82f50466 0x222c54f83c505a6)) (q (w 0x26ac42e88171166 0x1a2c34286f316d6 0x3a45b08228878b 0x6cc69c82930466) (w 0xae445c85db116e 0x217409683c503c6 0x1a0c34286ff0de6 0x1f521e2c8b10d16))) (q (q (w 0x6ac1248b1d00f2 0x8941138a090362 0x34e411982a50552 0x222c5c982bf05ae) (w 0x2dac4d588171166 0x35a2568c6850de6 0x1dc34586850dfe 0xf145688d5b0442)) (q (w 0x1a2c341887510ba 0x210c36188bf1162 0x176c45c43c5875e 0x2afe0f18abe96c3) (w 0x22dc0d98ba10d09 0x4b40b685db01d2 0x22ec12c8abf1172 0x1dbc34188b10d16)))))) (q (q (q (q (q (w 0x964458868b0d06 0x5d468f4d039176 0x28243fa82490faa 0x8cc15282ab0552) (w 0xf1468182d305ea 0x217443a88b10d86 0xf1645f83af1086 0x311445b82b91511)) (q (w 0x1bfc379812d0bb6 0x2c743b58d588d87 0x6cc0d881ab0d3a 0x22e40f18abf0456) (w 0x1a1455e86f30d86 0x205c459888b16d6 0x115c09781310bfa 0x1dc45e8687115e))) (q (q (w 0x4b44ed812d02de 0x359c0b646c3916a 0x7140098b1c9513 0x222c0998c8d131a) (w 0x5c402d88171166 0x78417a829101d2 0xafc6b08a8903b6 0x1b0c3b78b6b1356)) (q (w 0x1bfc44588b3102e 0x22fc45e86870d0a 0x21741d78843078a 0x1dc6b44c4590ea) (w 0x8a41198c449a07 0x1bfc15f8d611a06 0x1a143b789ab0de6 0x205c459888b16d6)))) (q (q (q (w 0xf1436188bd0d0e 0x21741d78843117e 0x8ec2ff46c390ea 0x1a74640858e988b) (w 0x8aa2c7c257163a 0x115c3614c819a06 0x5bc03b82228d87 0x88e09682b7056a)) (q (w 0x4cc5908a931319 0x5b40b8805b0272 0x1d8414880e91643 0x340e37689cf134a) (w 0x1bfc68fc4570d09 0xacc6acc28d1a73 0x22dc0d98d03044a 0x8cc42e88430bb6))) (q (q (w 0x16ba6adc2d305ea 0xa3c0d38b1d0096 0x5c434c80e90da6 0x1dc0d981b10356) (w 0x1bcc37f8961044a 0x78c5b58685157a 0x356c45c84571acb 0xb5c16a82f50466)) (q (w 0x22f434386c305a6 0x217440b88b31116 0x210c2fe8875117e 0x16346af46c3875e) (w 0x15da6adcb1d0d36 0xc8411483bf0be6 0x4b43b78d5b010a 0x320454481e103b6))))) (q (q (q (q (w 0x273c4cc893f0dfe 0x1a2467e868514d2 0x16842ee84571136 0x17f440b88b31116) (w 0x273c67e45778366 0x26ac09682be8be7 0x320403b86f902de 0x17ca534c1e30456)) (q (w 0x15dc45c8a6908ae 0x13c58e45778366 0x8dc55f877b0b5a 0x89c3448cfd0b7e) (w 0x222c096816f00ee 0x6ac0d888171166 0x22e40f185f314d2 0x17ce2bb88b70bb6))) (q (q (w 0x78c2f9868915a1 0x15dc45b85db1172 0x17ce57785428aef 0x2b46287851313b2) (w 0x115c2bb4aa39546 0x6cc5414577917e 0x176c2ee88b71136 0x33f46b289cf1172)) (q (w 0x17f440b88b31116 0x9243ea84570d12 0x8cc15282a91412 0xb4c16b82d505ea) (w 0x2b822bbc8bf0aee 0xf4c1fc87d5047a 0x139c29f854115de 0x1c0452187b115b6)))) (q (q (q (w 0xfe642188b50e0e 0x15042a1851315dd 0x21742bb86c29ab7 0x15de43a83af1086) (w 0x1bfc361c12d1511 0x6cc6afc6850ede 0x2d141494d6588ae 0x1bb44d589a51572)) (q (w 0x9646b24d698dd6 0x357a6b5c85d1176 0x22fc34388bb04b2 0x10d438984149abf) (w 0x1c243b484c90192 0x29ac4fe85490c12 0x2a2407486f914a6 0x29a453d812d02da))) (q (q (w 0x22ec12c88bf1abe 0x287415d40c9994e 0x4bc4ed88ae886b 0x29ba264c12d116a) (w 0x132434d87690a92 0x5b4074843503c2 0x96440b888b025a 0x14fc2398654886b)) (q (w 0x24843d8870909ce 0x10d455c87050e02 0x19aa21ac6871176 0xaec38087b10b7e) (w 0x1326343825903c6 0x22ec12c8d690191 0x3240d884348193 0x217445d8d6b0992))))))) (q (q (q (q (q (q (w 0x22f465388bf0d0e 0x278c3cf8c5a8193 0x1a7a21ac1b313a6 0x78c2a4876b0b26) (w 0x1e7c16088550ca6 0x1be44f189ab14d6 0x205c45989d30446 0x10d416a82d704b2)) (q (w 0x329c16982f50466 0x88e45f88bb0d0e 0x2e4a264ca6b16d5 0x15240f1870d168a) (w 0x22ec12c84c910aa 0x2c3a264c8bf0d0e 0x273c0f1896116e2 0xa3c53786fd0a92))) (q (q (w 0x1dac2648b2101d2 0x10d411181ab0d3e 0xb5c16a82f50466 0x1a1c65380c905a6) (w 0x22fc40b88b3117a 0x32642e88bb04b2 0x3592111c2591ad1 0x22ec12c88bf0d12)) (q (w 0x21d4421857710ba 0x9646a24435875e 0x10d621a8d548993 0x10d40f183f90575) (w 0x217445d8259117e 0x210c1e285770192 0x226a1fcc875075e 0x8a434280811546)))) (q (q (q (w 0x22d44e98d030dfe 0x355422b89b8886b 0x1a243ea84350366 0x356c50483d30492) (w 0xbd411982a50552 0x22ec06483f905a6 0x22d445f83c50aee 0xebc421885d10ea)) (q (w 0x181c319860a8193 0x1a7c369879b0a92 0x153c16243c58d32 0x1a6c0f08d4a87f3) (w 0x182c31180c5082a 0x1c4c5b58a6b0c0e 0x16b42858ac6882b 0x10d6098804f115e))) (q (q (w 0xafc115879d0521 0x28e2311c1b30aef 0x76c2c78291003a 0x22cc445862303c2) (w 0x15da2c7c1b3102e 0x9642c7457783c6 0x1bfc5718577149e 0x1a144df89ab0de6)) (q (w 0x355a2c7c1b316d6 0x15dc5b0462385ce 0x1bfc5b589ab0de6 0x1a3c2c788b70d0a) (w 0x69c2e1835a8aef 0x10d434d8b1d0ed2 0x176c15f88b905da 0x22cc44582571ac2))))) (q (q (q (q (w 0x6c445b85fd102e 0x2afc5b046338356 0x22dc2bb86330cd7 0x2dac55e89ab0b1e) (w 0x189430345778d1e 0x1be63b481930a92 0x1be434d80c10e19 0x7840ed89d30362)) (q (w 0x2ae455f82bb122e 0x1bfc2bb88bb04b2 0x2dac34289ab14d6 0x205c459888b0b1e) (w 0xebc421885d10ea 0x22f434786830192 0x17442a845779162 0x28241278bd7143e))) (q (q (w 0xa94154828d0c46 0x1a1437f81b30ad2 0x305411446fd90ba 0x1bf44e988ba8e0b) (w 0x21740d986850dfe 0xbac66446fd8d22 0xd6c2de8bd68e13 0x1eea389c5450e12)) (q (w 0x1c4c30a879b81ba 0x93c15d87070ef6 0xfe445c81e30c6a 0xebc42188750192) (w 0x287c5d887128e0f 0x1a441fc88b90e0e 0x1a0c45886fd116e 0x21d41d788430192)))) (q (q (q (w 0x96433547078aee 0x1bf445b87071176 0x210c341885d10ea 0x3242bb8691075e) (w 0x76c11245779162 0x34dc61e466b8406 0x22c445e868f0cae 0x89411988bd0b12)) (q (w 0xa340d989210566 0x1a144df86f30dfe 0x22c434188bd0d1e 0xaa450446fd8366) (w 0x9b2383c5d1054a 0x18540d0885581ba 0x15442ebc5d7143e 0x2f5c6a883ab0e0e))) (q (q (w 0x32443a86fd0c6a 0x21742b4857705a6 0x274a37ec3af1086 0x1a3c383c6850dfe) (w 0x1a4438349e3917a 0x21d40d986fd1176 0x1a0c1d7884310ba 0x187c6a346fd9162)) (q (w 0x16f40258679163a 0x3ea383c35b0b5e 0x187c3638a1d94ce 0x15140d386170ed2) (w 0x5c2ed88b90e0e 0xacc11582250522 0x22cc445824f04ae 0x2dac55e82d3102e)))))) (q (q (q (q (q (w 0x19ac4df89210dfe 0x22f434786850de6 0x1bf445b89e31176 0x210c34188b10aee) (w 0x32443a885d075e 0x1a1437f885d051a 0x1a0c45888bd0d1e 0xd6c0258bcc802f)) (q (w 0x80c10489610b5a 0x190e30f86428cd7 0x16f4025867912c2 0x1b4c0d3835b0b5e) (w 0x22e43358b1d0d32 0x94412b82b30bb6 0xb4c40b88b31116 0x17f40d581b1116e))) (q (q (w 0x1c1e31d867a8cd7 0xd6c2de86430cf1 0x3044b0869d173a 0x205c445828f0f3a) (w 0x176c45c82d3086a 0x2dac55e88b71726 0x248434286ff0de6 0x2d82321c5fd137e)) (q (w 0x22dc335864303c6 0x1a143798b6b157a 0x190e0d889bf1242 0x3ec34f827914cd) (w 0x1b1c20a85490ed6 0x30411382030df2 0x205c459888b0f3a 0x1a143798b6b14d6)))) (q (q (q (w 0x9645c989bf1242 0x2e4c2d08d410d1e 0x287207dc68f04b2 0x80c362869904f2) (w 0x3044b080030d26 0x22cc4458cc70f3a 0x1a1437f86f3102e 0x10d434789bf1242)) (q (w 0xb4c5c980fb1172 0x9643478b6b157a 0x189434f40039176 0x3142a486090ed6) (w 0x2dac53586f9082a 0x1be434d870d0183 0xc0f181e103b6 0x6ac32188bb04b2))) (q (q (w 0x2dac53580170362 0x22cc44588bd0d1e 0x210c42e8875102e 0x22c434180c9075e) (w 0x22e2001c6fd0aee 0x22ec1fc8a1f0e26 0x5e42e824f04b2 0x22e41d587130bad)) (q (w 0xfe431a8bd71aa2 0xb4c1d7884310ea 0x22dc00180c90aee 0x1bfc14640fb8dfa) (w 0x89a101c6910d0a 0x2e4c6a0879d17fa 0x1a1437982d310ba 0x22dc5b58abd002e))))) (q (q (q (q (w 0x1a740628cc687f3 0x181c30485490ed6 0x7840ed83c504f2 0x6c40d583f903c6) (w 0x5c07d88bb0406 0x1a1455e8a6b0dfe 0x205c459888b16d6 0x1a0c330885d10ea)) (q (w 0x1bf432688b70aee 0xc34883af1086 0xafa001c8b10192 0x1bb44d589a50d86) (w 0x115c49840178dd6 0x21742c78d5281f7 0x29a2101c8b908ae 0x18ca00bc1e3002e))) (q (q (w 0x22ec5b589ab157a 0x5c22b81b304b2 0x5e346885d0406 0x217437986ff1901) (w 0x115c32142039a3e 0x22ec10183c58366 0x217412c80170566 0x1d8200bc8bd0d1a)) (q (w 0x8944e7820388ae 0x210c00b887487f3 0x2daa00bc0c9075e 0xaec4d584570d1a) (w 0x22dc22b858e882b 0x78c45c868d0bb6 0xa3220ac85d082a 0x34e420a885d078a)))) (q (q (q (w 0xebc42188750d1a 0xa3600b88bd0192 0x4b40b780770e09 0x10566ac885c878b) (w 0x150429f8d431419 0x1a6c37c443589fe 0x25840f081db0182 0x1dc09682331726)) (q (w 0xb4c0b8816d05ea 0x132453586f301d2 0x272c5b586850e1a 0x222c4e1889b086a) (w 0x22f440b88b51166 0x6ac0d881b31176 0x217422b8d448183 0x7446718a08886b))) (q (q (w 0x10d416982f51492 0x210c42e84150182 0x29ec11183c48183 0x1a34060422390ba) (w 0x21d400b828d117a 0x5e00180c9075e 0x20cc57782ef0aa1 0x17442ea89c50a1a)) (q (w 0x28245eb8d511646 0x22d415282a90c46 0x5c00180c90c6a 0x19ec32d853e8183) (w 0x176c2a68584851b 0x27141ab834d078b 0x6cc45b82ed051a 0xb1c12c82230352)))))))) (q (q (q (q (q (q (q (w 0x88e45d885d116a 0x22da20aca0513a5 0x10540d481b3078a 0xd343ea889b0102) (w 0x271412483f306ae 0xa94154828d1412 0x88c16982f50466 0x22ec42e88b5058e)) (q (w 0x210c43a80170182 0xe00180c9075e 0xaea00bc1e31a39 0x151c69540c183c6) (w 0xa1414086788193 0xa362a3860a8447 0xaee3798b6f12c1 0x14fa1d7c36b1575))) (q (q (w 0xfec4e2441595de 0x258438182be886b 0x344450444c983c6 0xc14d829d191a) (w 0x28243118d108aef 0x163e001829b053a 0x175648284ed1199 0x7922ebc31d1521)) (q (w 0x79618a847907b2 0x18261f683dd0fa5 0x2272311c31d19ad 0x14d429c84ed07be) (w 0x190e0068cd28c67 0x17ea335c6351065 0x6cc4f746838f16 0x1b1e51f88e88d87)))) (q (q (q (w 0x1be60d9831d1281 0x1f5a37ec8e91591 0x344a381c7e709da 0x1dba2cfc1b30b3e) (w 0x156c3284705849e 0x1abc35947138abe 0x1e761b587e08d67 0x33b209dc13f0275)) (q (w 0x57a09fc009001e 0x23f2282c50501ca 0x1c8c2fd484394fe 0x272e12c876e90bb) (w 0x358a4f1c51f11ed 0x166426749ef87b2 0x6cc63f459989a2 0x111c227812a940b))) (q (q (w 0x15e618e8578943b 0x229a132c2650599 0x244c0af4a498b7e 0x294e09a8b5c949f) (w 0x29a612c840d0c15 0x230c40d888d1375 0x23fc27688c894df 0x18543cd861694f7)) (q (w 0x4bc098869a8f37 0x2a261ea8b3494ff 0x19a2551c4090e1d 0x83432149ad935a) (w 0x2aee0d98c7a9573 0x2b92028c2df00a1 0x11ec49a4ac78496 0xbac1738cb49593))))) (q (q (q (q (w 0x2d7630f8ac89643 0x2d8617582e71939 0x2dbe0d082e716a1 0x34d2236c60d08d9) (w 0x8f43f34b9d906e 0x325404089509763 0x9325e6c89f0fb2 0x1f4a5fec19d0342)) (q (w 0x1a244cd4c15847a 0x22c446e88d5192a 0xb6c688499b913e 0x92c14d8c9c98ff) (w 0x2e72640c2f50492 0x20725cec00f196a 0x329e007800d0012 0x334e3f9848d1155))) (q (q (w 0x2212653c8c5194d 0x12343e34ce3891a 0x14dc66983df0fca 0x190c2e24ced8a6a) (w 0x34765078cb71a07 0x344209fc7dd027d 0x18fc0734d3785d6 0x201424689049a83)) (q (w 0x338e67187f09a87 0x14e429a84ed18f9 0x33b42768d4298fb 0x201423e88be9a8b) (w 0x31f66a28c7c9a8f 0x14d429b83dd19a5 0x351623e87fc99a7 0x352e44e80810fad)))) (q (q (q (w 0x1f5c6a5823d0451 0x1fdc27688049aa7 0x2e9c6aac70302ea 0x355e2948c3d0c12) (w 0x22f26accb310df9 0x19ba4f1c7e513c6 0x39a6afc8ad1492 0x113e0ae8163089e)) (q (w 0x33426b1c2490c11 0xb946534d658eda 0x20dc50f4d6985d2 0x7be16d81ee9ad7) (w 0x24e22c1c58308e1 0xe242dd4d6d87ba 0x233c5c886329adf 0x18ce6768c7d0e06))) (q (q (w 0x33525b9c2e916e5 0x12fa5c8c29b106e 0xa6c66a4c7d8616 0x29042c0855099ab) (w 0x6322c0cab30542 0x3272520c10d022a 0x3142676c8391ab2 0x50426f4c5185d2)) (q (w 0x22a41ef87e29ab3 0x221c0f188fe9ae3 0x23f442180c89ae7 0x326482890111ee) (w 0x9c613881bd1431 0x2c0a130c26112e9 0x61a4bac8370012 0x12fa0c3c00d0012)))))) (q (q (q (q (q (w 0x11c41a7857f0e9e 0x16745a8474f88d6 0x11c41a784be8b3b 0x19143a5434f88d6) (w 0x190a322c2eb0ba2 0x7bc2dc8263053a 0xb7c6608a0f0bce 0x25d614e89748b73)) (q (w 0x3084498866318a5 0x198e1ee8589175e 0x17e2581c2170499 0x16f462e485d90ba) (w 0x8f43c5843298a7 0xfb411e85fa9aeb 0x16243414d778b12 0x2f1e2df8bc68d07))) (q (q (w 0x2b826bcc5bf16ed 0x315445c493d927a 0x18246ab893898ab 0x1fc423e88749aaf) (w 0x7d655381f49af7 0x8724f4c08913d1 0x43c5f24aa78112 0x2dee5e28b7a9afb)) (q (w 0x2d6e0c6829516b5 0x5b409c87831039 0x26bc246817516b6 0xa7c3f5871f0022) (w 0x33525adcc370542 0xa5402a844f05d2 0xa6c09a816d02de 0x355a6bfcc37053e)))) (q (q (q (w 0xa8414f8529187a 0x43c0b681391526 0xbd26c0cd7f16b6 0x245b1c2e916c6) (w 0x39c18283090a36 0x11bc5ff841d097e 0xa7c14d85291b02 0x4e461b829d0542)) (q (w 0x43c0b8802d02da 0x33e25adcd7f16b6 0x35fe210814b147e 0x2862309c6130b09) (w 0x1b4602d80a10da2 0x70600381c114e9 0x277c14e81971721 0x35f461b8d191b03))) (q (q (w 0x2ec1ac80429b07 0x360c5ad4043816e 0x1c5c37d871e8177 0x1c7c59889ae96b7) (w 0x1b440b84d838e36 0x33b26c2c11302da 0x5bc02a844f05d2 0x33b661b8d83026a)) (q (w 0x87c6188d85187a 0xa8414f829b0a52 0x5c26c1c0bb053a 0x209e08981c1104e) (w 0x2a4c0b681391aad 0x209c61e8ced021e 0xa6c294821f1b06 0x2ec14e82a1053e))))) (q (q (q (q (w 0x33b45bd8c3c9aaf 0x2ec6ab8d7d186e 0xa6c14f82a1053a 0x20445540bb8a52) (w 0x33743f14d578fca 0x13661cf84d899bb 0x1aa2020c0230081 0x238456646a9820a)) (q (w 0x344e2938d12959b 0x19125d6c5251759 0x68407146458342 0x25ee344897a81c7) (w 0x10025b3c52116cd 0x147469344018d1a 0x27be34789ee8a3b 0x1ef2693c68d1aed))) (q (q (w 0xc2462f47bd8a1a 0x324621f8c9098bf 0x253268bc1851a2d 0x60c6b0494d8aba) (w 0x148e2918d049ac3 0x1be258ec1831639 0x66c5dc45278a4e 0xcae183832a8df3)) (q (w 0x20f25dcc5251995 0x1a1c42e483d8d1e 0x2d9e3478b6690bb 0x3042290c52113dd) (w 0x18ec3de49ef8a4a 0x30461aa8c5e8f7b 0x26e262fc55f1a2d 0x1419549b98d12)))) (q (q (q (w 0x149629285988657 0xef22ccc9e31155 0xc2c1c549e387be 0xe2e526842b0882) (w 0xb3205dcd290175 0x4dc16e816d052a 0x2ffc016898e9997 0x2d5410b8050931f)) (q (w 0x190a028c2df04c2 0x20dc68142118422 0xa7414d81bf1a07 0x283c17a82a100a2) (w 0x14605d821f05be 0x1fc20dfcbfd1989 0xbd2682c7cf02ea 0x2d420dfc2ed037e))) (q (q (w 0x327456482ed0c3e 0xa6c0df858f1a6e 0x14405d821f053a 0x335c2f08b5a80a3) (w 0x9346358d7d1a32 0xbb461b82f50466 0xa7414d829f187a 0x14a410f80510c8a)) (q (w 0x30bc4b040518176 0xa8402841bf825a 0x2b2611e896080a3 0x7da68bc5b10aa1) (w 0x330417a8bd3041a 0xa7c61e4bd385be 0x93c625845a9aef 0x78c4a98b930e86))))))) (q (q (w 0x3a40968ae519a2 0x98c04a817102de 0x163c10f85510bce 0x2d6c14a8a9284c7) (w 0x70422781351a6a 0x2e9a625c5510bce 0x139c62585e10c12 0x93410a89c90ec6)) (w 0xa7414f82ed05ea 0x14414d85291aee 0x3b1c21f0176 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677712430),(1,117660227911766),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,3367558182780851589345545382985070349239255074),(16,129659876868988179732037639),(19,7674741834561635860620),(23,70126220951342823417364654),(27,84628054184646193696653329),(32,114910240563337),(33,53198934853679317580349574),(36,139103322202320),(40,73147908117377719821123631),(41,129660024460957366941220875),(44,792727552393306248),(63,1139544311153000629),(72,1396163716931960857),(83,13892796561),(90,16711983320),(93,9297983242256677322799),(96,11585037196439035723823),(100,5111781311528352694292798984093790),(101,13892722715),(103,8117522258919379107980),(113,12147908752),(125,3383424),(129,84122774093878),(143,5679758058523620567344125720018952),(157,963873134997454934),(158,8080493644638378311734),(159,810742502202146832),(167,1058466323049701515),(180,10268860558),(185,118209245298823),(190,80273610948643),(192,2170465435547780508135207559380998),(195,1026919682631073959),(196,94018043199622),(197,98416089710726),(198,124804368777350),(201,14905419600110310195234),(202,92918531571846),(203,95117554827398),(204,99515601338502),(211,194621209362531),(220,8966104026902922125513),(221,747804643539490373091471999016),(223,11142315338119512449051),(224,1035928531287474323),(225,55012618834602977764950150),(231,96218677321870),(233,103916064014390),(235,1908953),(242,38689205287875036433350678),(244,500916249595990120877827675837286534676546),(246,1094477526070567051),(247,1094503914618151085),(249,129205234262155),(250,102266259734699),(251,1053937981860438154),(252,1053944578930204810),(254,1094493471136465043),(257,3473536),(261,128452353101016640017219596),(264,1067478468093370536),(270,13624262795),(273,16980476085),(279,14429905030),(303,11289920813158069854226),(304,1053945129424298158),(305,189339275258913087066774776471021856648611231578128431),(306,1094478076094881946),(310,837769598330101906),(311,1089971177462849682),(312,73148535320217264954949770),(319,73450582456316567458594962),(323,990908476590063756),(324,626472622208501129055070486728),(326,13651108587333000773682),(342,1026942225236975816),(349,15975555966604409176111),(354,9335174031210683580598),(355,1139547610225058000),(356,846779546430947482),(368,995415378779332754),(375,1121530463137759433),(376,1139544861982654637),(384,12618090910408166268950),(385,14794739153262386675778),(402,247614002861602096447494873094),(403,118207567044679),(404,16980386000),(405,8412728727388374507655),(408,503638508511097500995821946896978467684418),(414,75264561522086766345658570),(420,1139544312226742453),(423,74961665925842512922214550),(424,8597218685024632193230),(429,13355929156955920621615),(431,2974031),(432,36573990976963297920884753),(434,2028466291749516073564784185065478),(436,16980386008),(441,12175256455500821782538),(442,17614299378252118969355661541422415882),(443,1630361895557636173),(446,8929282601297611768013),(453,599233709255209296722970951818),(471,109411771653779054783848495),(474,13355924648406880313355),(481,4612167955269865046033),(482,1089998668676251814),(483,1013428677844287695),(485,1026941125121343642),(491,1657393389329047629),(493,1026938926232289433),(504,1026937277300465809),(508,576487143736950822),(511,123159329751184),(512,1657391190574424112),(517,262473514573395310948597170186),(521,12618090910408166268998),(522,1121521666642116812),(523,13097638680886774136866),(524,1139513520330776700),(531,4722789854223926640666),(537,13577380156182440050705),(538,9335079445721964486801),(551,6936786504320315179148),(553,12618009843415447429145),(555,95),(566,74055672591451736891768982),(584,921139219441970303187357958226),(597,9187568539678377894089),(601,1139547610225057999),(604,1117015867454570648),(606,819754099772031030),(612,32340979549718945017839630),(619,133055739748507),(620,128657693171867),(635,247617025508246573941046968386),(636,103371275130816213738512454),(638,9187505493132019638479),(641,1139536064883155144),(642,986405426718515340),(643,123709555286215),(654,12987070831177366765585),(655,100949106403997718168330257),(656,12987052816778924777545),(657,827014676888993628745944915982),(658,57491443542417847953778846112267059206),(659,316947410622438421332469669935),(676,194620672491619),(677,194621209395299),(678,16242262243),(680,15705358563),(681,16242229475),(682,1859759),(699,117660227608662),(700,13208332681419566997542),(704,9298253516514476351638),(705,1040449725516800150),(711,1139528365952344150),(714,297137346941367964621597106216),(716,6774938895400274232340153258221615),(717,316949224343182218854402818080),(718,1139544861848338609),(719,2089320948200596116642836349575182),(721,133605428519059),(722,127008090284167),(729,8486511180284925698087),(730,11437765008666241982514),(731,1139547610359202005),(732,76473524244186294685982894),(738,139100771729578),(742,16980476124),(745,827009236169668783868652159055),(746,9298276025712023183453),(747,108202661326189092844003375),(748,138554371571884),(761,1121521666642018508),(767,309521584144417456451582492706),(772,113259362132049),(775,134705611301043),(777,73450803871286449283686566),(785,62266321312731439733334087),(791,1089990971155439762),(792,2515308503280075497729613917339700),(793,479159448337125967234458777065634606596128),(795,1121530462131069129),(801,1026919682631098536),(802,1139547061408850093),(803,1117027414004367540),(804,100065961099318),(805,1135043461982617780),(814,9187528014429429596364),(817,316950433453496297467838922831),(821,76473745663672971553325268),(832,139104597319868),(833,4722911475055714762800),(834,28992077918),(841,14351864145614343323654),(842,1715940184686198832),(843,14499438098204019736582),(844,14315123789751604543522),(845,14942159955973048975366),(846,15089733908562725388294),(847,15089887040847405711394),(848,3187019),(849,231450888945686),(850,9187577553475574890696),(851,3547451),(852,118207634554904),(853,14647165183078376472610),(855,3252489),(856,1013428126947156118),(857,2203913),(858,3350797),(860,3514641),(862,3252501),(864,3318037),(865,38689426680315922522431502),(867,15369650290),(869,3514649),(872,4685768987975204993897372616614022),(873,3187043),(874,1532054),(875,3186983),(876,11745312907),(877,1040450275608510665),(878,1139544861848600785),(879,10884029409635961733186),(880,14698537105),(881,916177787583101432530488442964),(882,1139544311555596466),(883,118761685434515),(884,9150404798711757217846),(887,20335034462),(889,3547439),(890,3186995),(891,1914089222441615402),(892,1053944579131515022),(893,576527279669887064),(894,1089970077414260850),(895,3547447),(896,3383611),(897,9298140877039728304144),(898,6604510890821396422682),(899,1139544311153205436),(900,139104932880573),(901,80273610948709),(902,576512433041326102),(903,2028448957264014187361744988487686),(904,118211594100825),(905,1693423836756484184),(906,14942313105852063088706),(907,1035908187906162790),(908,15052993570294320398402),(909,1089951383434608754),(910,94018647244934),(911,1116972981198831736),(912,100065960738870),(913,309521583849251543470790049826),(914,12212194965348715659298),(915,680124364347875382),(916,4722789871818260496410),(919,1532046),(920,3514703),(921,3187027),(922,1878064824006098994),(923,1053922586415644778),(924,297140974714950986839901093940),(925,499761),(926,34760011924706101771681818),(927,1058469622188753101),(929,3514711),(931,282280554095039643588122443803),(932,3383643),(933,139104597401773),(935,5132063721434125112150308842307734),(936,3514715),(937,120960977551547),(938,129207382007947),(939,136355885326525),(944,28455207006),(945,5030617002328283329409931247599663),(946,130307833077937),(947,125359426871496),(950,1441965),(951,4722789854223926706202),(952,138555110105300),(954,123709823770769),(955,3383659),(956,2973999),(957,3481963),(958,6715258910908740976686),(959,12013715603),(960,12322848430735546228806),(961,563003285842886688),(964,1026944424864284875),(965,24764219486),(966,1657393389597687888),(967,981904030141407378),(968,9298086821201158496334),(969,3449203),(973,1099011914909302966),(974,8633724794875492786192),(977,8486475169637231820950),(978,8412728729038447386839),(980,120960977551507),(981,15101264077),(982,122408203798455938494070850),(983,1013428677374484683),(985,1035947225669755031),(986,15101198425),(988,9298276039463033012434),(989,102266796662930),(990,9335147004664445837516),(991,576527279736995928),(992,1532080),(993,38689869442725882091987023),(994,222109000089699),(996,100949254004974105169363023),(997,119861331779735),(1013,684627416971264024),(1027,1417361),(1028,113809252540462),(1030,8523422700980582056135),(1032,837749804301860922),(1034,927821796849270862),(1036,1026944424931369167),(1038,981864992377716826),(1040,8264952085322104832046),(1042,1094478076094660755),(1043,73148498557335158211854504),(1045,12802463769505168965646),(1047,102266595106962),(1049,9003105606939157643476),(1051,1026919683100868776),(1052,1135006073687965820),(1054,63145469517485573163278127267844948048),(1056,2089335797133173826439968242941962),(1057,9150639005139001606187),(1058,118761685434503),(1060,109416789780675346681192522),(1061,8117486211428514922634),(1062,1360112928807854094),(1063,11543978038),(1065,76171514204269013838307544),(1066,950361788171845811),(1070,7464236255726741517752486557253666),(1155,1094495120471548102),(1156,1008901983707070513),(1157,2072752),(1158,1504255607157899334),(1159,196819561537603),(1160,196819561537571),(1161,125359158403281),(1162,139104060383445),(1163,1396146124410445865),(1164,2941231),(1165,1117019166458323040),(1166,9150621011629736509529),(1167,129205167038618),(1168,3449209),(1169,15101239504),(1170,1026940026482163865),(1171,97318457409680),(1172,67963555842068352477073370509482319890),(1173,166579703005206),(1174,36573806509522562972909593),(1175,13872496542763081981977),(1176,27717009502),(1177,12550815898),(1178,576527280542302296),(1179,1540283),(1180,4722803383716452892704),(1181,1532082),(1182,911193387461893025515791196208),(1183,3481959),(1184,38689869460746878073749542),(1185,576527280542384222),(1186,38690090808156164995727385),(1187,1026940026280878283),(1188,3023183),(1189,15101239507),(1190,307042076882487431396084695084),(1191,11142297321521979711530),(1192,37782879826509344557883406),(1193,28723642462),(1194,1204366),(1195,13892788359),(1196,12986944728738331566097),(1197,1040450275608043655),(1198,837748699420827695),(1199,1950085030084952078),(1200,11142315338119512449038),(1201,1094477525801844870),(1202,282280554095039643588122443794),(1203,118209782169742),(1204,1117027414004408500),(1205,14020088512500382261301),(1206,1657391190573965353),(1207,118211527385238),(1208,1612355193965133894),(1209,4612231012813084753968),(1210,69521647167396488634794134),(1211,1139544861848338603),(1212,139102986125452),(1213,1657393389329195085),(1214,1139547611231568050),(1215,12684591162),(1216,120410952851598),(1217,123709018415257),(1218,14429667481),(1219,14429659278),(1220,111829918476942290041921591),(1221,84672663699510),(1222,963850593868234838),(1223,73148055835457595490033799),(1224,1116996073896181912),(1225,6715272446999947296814),(1226,9297816617319285096494),(1227,3514721),(1228,3481935),(1229,5111736740246034254464636911599630),(1230,93693927983656080322551830),(1231,15369183352),(1232,8265109701964690702432),(1233,232756908816962640674497576974),(1234,3449143),(1235,3724368744495445259213762556098501381221564482),(1236,1163403),(1237,3416379),(1238,12802616916633994494044),(1239,1134987379708313724),(1240,1008886590141939808),(1241,102264984354874),(1242,10402971706),(1243,125359426830543),(1244,563008783602286640),(1245,2028448957264014187371642338213922),(1246,1139536065151566031),(1247,28186771550),(1248,98416425255046),(1249,1139536065151492249),(1250,1139536065151606984),(1251,16913375441),(1252,16980345005),(1253,38689869402176441069002778),(1254,4722789847626051567654),(1255,3481903),(1256,8264798949191549976654),(1257,1396179110363324454),(1258,7896026202252887867535),(1259,8633918497494601515146),(1260,1026944424327389391),(1261,125359426855066),(1262,15101296841),(1263,125903880405126),(1264,7822338331537795268742),(1265,100948885029553636389298190),(1266,16980418780),(1267,3449175),(1268,14698029195),(1269,819735405792378934),(1270,8966135548799832473746),(1271,12765628834750780792858),(1272,13872528070710125060121),(1273,2810191),(1274,12617900205),(1275,16979976365),(1276,9150593984536427307062),(1277,2028466290842674116885172300431366),(1278,3416445),(1279,13892796555),(1280,6899902018972895789110),(1281,12986944728738331623441),(1282,108202698242195238399959087),(1283,1135006074023149614),(1284,963869287847886934),(1285,14315123807345938333762),(1286,9335169527061367455961),(1287,16980418748),(1288,14698094739),(1289,12550611091),(1290,16309330098),(1291,78624410157102),(1292,824241204979908742),(1293,96217603424395),(1294,995412625906122888),(1295,1139547611231699122),(1296,14698602643),(1297,125359158419656),(1298,3383631),(1299,2892111),(1300,3416411),(1301,1896072624640409638),(1302,1139547611231748312),(1303,138555109933185),(1304,16644833409),(1305,990912328639307915),(1306,8486484121853924925523),(1307,8929260079443331440723),(1308,1612355193964904486),(1309,8486470663288824971407),(1310,8634085096041432768608),(1311,16309330130),(1312,1022435325195247754),(1313,3481969),(1314,8486470663288824971398),(1315,12175256455500821782571),(1316,1053955570891857998),(1317,1794190),(1318,8634062630277010899082),(1319,8412692693639996014732),(1320,8486484158686758821927),(1321,10067517579),(1322,1253523),(1323,1761427),(1324,226507516346456),(1325,1094498968963571890),(1326,12550840474),(1327,15369625702),(1328,8634085135073625366571),(1329,9298280542513307254996),(1330,2028404384168011861222355525255174),(1331,1693419988130209817),(1332,111829881506892948957519927),(1333,3416435),(1334,14429937811),(1335,539769061058762446553242501160),(1336,16617053857906804222948496783427518481),(1337,11142315338119445266446),(1338,12282282131),(1339,10335936647),(1340,13651153631026661179442),(1341,9298212975316300472413),(1342,7933045820878834753671),(1343,122407096840672632358789126),(1344,29922832695026112912244742),(1345,11142189231282564939793),(1346,120960977617083),(1347,15101288649),(1348,136129065503738978077645951747797083570182),(1349,14429569159),(1350,128657558978707),(1351,981902926401323098),(1352,13208332681418425950255),(1353,13892763783),(1354,16980336842),(1355,963870386017198219),(1356,1504255607157899278),(1357,1693423836756500568),(1358,1666466560019808306),(1359,11585118260682304167978),(1360,9187505493132221030607),(1361,156546505898354161178027518096747805097990),(1362,13651108582383788974135),(1363,13624287371),(1364,1035947225669755014),(1365,846805999452776386206116528150),(1366,1657384043480358991),(1367,139102986403957),(1368,1695883),(1369,1094477526070509718),(1370,139104060407989),(1371,76473708765686722736128212),(1372,1026919682966642856),(1373,108203104088588605979025455),(1374,3416427),(1375,38689574254271261716135983),(1376,8117517736626174992524),(1377,761188061149233288),(1378,1089968428347703312),(1379,6862999540671202861114),(1380,11142315338119445094414),(1381,139100771164253),(1382,1035926882221416550),(1383,12322888965331752706122),(1384,1121521666642125007),(1385,8006823787225169404044),(1386,139104597278907),(1387,70729097265498520244568235),(1388,13892763787),(1389,1711436585058926652),(1390,1094495120471548054),(1391,1094495120404332698),(1392,1657393389530382384),(1393,3449191),(1394,837768498281513018),(1395,8412710711340798935190),(1396,1103507267595632840),(1397,1026944424662982860),(1398,968389382498336903),(1399,1121521666642092236),(1400,8412728725738905714838),(1401,1026942225236984008),(1402,1026944424931451080),(1403,136904768684149),(1404,111225898257474144967196711),(1405,8412683683694915035271),(1406,1794198),(1407,133605831188693),(1408,11745280135),(1409,1067450430144184464),(1410,1094498968963555482),(1411,120957890101388),(1412,995414279334830278),(1413,10335953035),(1414,1117016417008984216),(1415,4243016879570600280086),(1416,1482928),(1417,12148129936),(1418,262466865186225991416331452422),(1419,316941969755170293510409076768),(1420,515043508832489561450664263814),(1421,62871522002217068389302406),(1422,2028404386284037923462673126735878),(1423,11745304711),(1424,139103456174248),(1425,1139544861244612796),(1426,309517956149306867213540851746),(1427,1121530462063894697),(1428,136905573990569),(1429,1040450275608019079),(1430,120410617782426),(1431,123709823754385),(1432,563016481593081944),(1433,4722803383716721393696),(1434,2028466291749516060052333485178886),(1435,4722848418613416312911),(1436,563003285842837578),(1437,990912328639283375),(1438,1121520016703504534),(1439,139104597278893),(1440,8634067138824709456076),(1441,1089990971021205705),(1442,221207),(1443,1630371791766306890),(1444,14765482132),(1445,1026944424662892697),(1446,62871522110316104501043340),(1447,14020088512500852416604),(1448,1139544861848338604),(1449,133605831123122),(1450,9335169527061367193780),(1451,13892763793),(1452,1099011914909311159),(1453,614087778107247297475147186264),(1454,9039481123396947525719),(1455,1163291),(1456,1139547057851531384),(1457,14765367444),(1458,99517547561103),(1459,12987052816778052313120),(1460,15100256337),(1461,27918336094),(1462,569517707998579937309006938246),(1463,139104597393589),(1464,221199),(1465,97318390153364),(1466,4612231017210527318076),(1467,4722929496601989464156),(1468,15200693646216236204092),(1469,118209782104209),(1470,12550840490),(1471,12550750362),(1472,1441853),(1473,117112015798416),(1474,15101263953),(1475,6641602578040726118458),(1476,12617998506),(1477,134156727500975),(1478,1094478076094898330),(1479,14765162635),(1480,9298253513215672942760),(1481,4722789853673566847002),(1482,4722789869067065245721),(1483,1139536065151566024),(1484,118761685926023),(1485,71335109877463806742216874),(1486,73450656238788712510881960),(1487,15101296729),(1488,1950088878576943126),(1489,1228939),(1490,8486475169637500305608),(1492,282281160255261575416230772770),(1493,75264635318071910108684488),(1494,12322906976431257542726),(1495,544999333499224152),(1496,1134986279256465455),(1497,1139547611231781084),(1498,100949253964441708053258254),(1499,123708816982164),(1500,4722776353871411855374),(1501,6715407572583371096198),(1502,972895730502123655),(1503,827009236169686802115452338255),(1504,968374534997622918),(1505,136904499888263),(1506,968374534997680271),(1507,8929278042715825545325),(1508,9298248963432396005392),(1509,133597307232307),(1510,4543769826040101425720461051166767),(1511,15101173905),(1512,8929264583050610270409),(1513,9335147004661895454894),(1514,1532085),(1515,1139547611231781052),(1516,4929066279031579845472555744329754),(1517,16617195862012035674647215093927985158),(1518,8486321992267675230262),(1519,13577366647034503503951),(1520,16617195862012337906097615151594356742),(1521,1666466560019808338),(1522,10067517575),(1523,6715263404610951700495),(1524,8929066404872709161106),(1525,8965959886421984624774),(1526,563008784273490000),(1527,120406858768467),(1528,1139544861848600780),(1529,4722803383716721328160),(1530,15100256345),(1531,824256050266210448),(1532,1026944424327389329),(1533,3039579),(1534,99517682008208),(1535,118211594018951),(1536,23287824478),(1537,7969898747490334834833),(1538,103366643761291),(1539,1139540463399272636),(1540,1896078671618916402),(1541,1139547610761887925),(1542,14020102025498824892508),(1543,118761684885575),(1544,1135044011537080521),(1545,8377170021388453065394537611518026),(1546,927820693310414895),(1547,139104060285116),(1548,8929215044004330766538),(1549,4908912642396202648349303235002568),(1550,9150422813659485626426),(1551,9150548930945954291766),(1552,53332488683599),(1553,118761685926041),(1554,103375480398456633684475911),(1555,139103523545288),(1556,10066550799),(1557,74959009283906837427200087),(1558,8929206035155875692742),(1559,1261583),(1560,1089998115900416135),(1561,15385534868678362488858),(1562,12766097243746845032539),(1563,1499283),(1564,1008923974476701785),(1565,1585320401323024416),(1566,1117015867252736089),(1567,118761685459015),(1568,10268844167),(1569,1121521666105204940),(1570,2535600817311067803251364384333858),(1571,307039356319764441765379637314),(1572,12987070831177098764368),(1574,9298212923638247186507),(1575,7896134288640320413774),(1576,125357010518155),(1577,1090000315997306989),(1578,8634085150470546735193),(1579,8929070911221921120426),(1580,8929233021562488823895),(1581,1693423836756607079),(1582,1090000867967975594),(1583,37783396502000237560561704),(1584,8929215044004330766411),(1585,139103993299117),(1586,4722888963654916227154),(1587,599231896087867832412541731028),(1588,136904902541418),(1589,9334899231359198945328),(1590,927841585306673206),(1591,819754100107386934),(1592,8412728728488557338831),(1593,1026944424528707788),(1594,564568667813847565138505597096),(1595,9298276039463032750258),(1596,15201234135900310143030),(1597,13208386729564038815782),(1598,9150593986187239162008),(1599,12550774929),(1600,1116996073963004024),(1601,9298194954321929101383),(1602,69521204589668203077222534),(1603,1135043460975263849),(1604,1433739),(1605,91819288445062),(1606,117660429123670),(1607,11745280145),(1608,1013427028308377744),(1609,936828446616674440),(1610,1008919575893114961),(1611,1117025763930816617),(1612,1117021365884239977),(1613,1035928531488858214),(1614,1116991675178483832),(1615,100617193644152),(1616,14698274955),(1617,517250467903359840428736478162111164645410),(1618,63140926257734354598658716892435644450),(1619,981883686357368922),(1620,13355924648408021327914),(1621,13651113095330339184727),(1622,1026944424931434711),(1623,111225898316020938780835857),(1624,1135043461781430389),(1625,76171477310752275358351477),(1626,124806650757288),(1627,8412557571359201657000),(1628,1089984369185931345),(1629,9150404784419448447030),(1630,1099011914909573335),(1631,1094495120471548039),(1632,1094478076094898346),(1633,170161290407195015609613930756355599433762),(1634,76473708765685620539818161),(1635,1396179110363324438),(1636,16711966892),(1637,1532087),(1638,136904298914000),(1639,810742502202212376),(1640,1053941280395296874),(1641,7140022261010161634711677545709600),(1642,1135040709042520236),(1643,927840490828922958),(1644,8486430115490425069607),(1645,8265123242997524987979),(1646,8929151952371149299727),(1647,8633913996085943459883),(1648,118761685925911),(1649,9150422813660022513722),(1650,1008905284121591904),(1651,8117486230121823240336),(1652,1026944424595849361),(1653,6774904225824438227951665614864398),(1654,41875712504024849622691038497782612056),(1655,106389936675054052161749017),(1656,8486529193589024817254),(1657,1035926881885814886),(1658,1630433370859986986),(1659,9150620988537844391975),(1660,8966144560948835467414),(1661,1094495120404390089),(1662,28455182430),(1663,11437247068317056942099),(1664,896375582583995310105178890287),(1665,9335079424828491792552),(1666,6862873421734660751393),(1667,8634112112688173015079),(1668,747786514375139103323181146126),(1669,13356005718149585920047),(1670,12617900177),(1671,9150688561780017922200),(1672,12617883793),(1673,12322888959833724805134),(1674,122408351372412926619615298),(1675,15906685155),(1676,1187979),(1677,13893066897),(1678,76471494908670757804802216),(1679,3539072),(1680,11745312913),(1681,500916914291154794182937254895251276234786),(1682,1914089222441812010),(1683,13577348630436500594705),(1684,187),(1685,563008783870836778),(1686,123709555335313),(1687,1026944424595824785),(1688,125359426830481),(1689,125359426314385),(1690,8966135553199758000274),(1691,16979959953),(1692,2547840),(1693,206716307144807),(1694,8412728726838752960665),(1695,24764194910),(1696,76473745672654877610909842),(1697,9298275989428407902297),(1698,8486186877131357364311),(1699,9298122867041077305433),(1700,74961665921305922442829940),(1701,8043708236831480209423),(1702,990911229328851084),(1703,1026944424863801489),(1704,1139547611231649980),(1705,91281943089141334170525734),(1706,76170370100764090078830625),(1707,9150512881256066572303),(1708,990912328639266955),(1709,136904500322512),(1710,108211921663782136115421222),(1711,940910600817528768955568209980),(1712,247607957310063223079140941863),(1713,927838841628008529),(1714,1053941280663732330),(1715,170434436194342),(1716,119859452379226),(1717,626472924476817994559859818664),(1718,4722803383716452884512),(1719,584378731273512068515273982090),(1720,8929151952371149709393),(1721,9298212957725321977899),(1722,4722834908913240236049),(1723,1117015867252990041),(1724,4722929496601922355292),(1725,7896044216647773003834),(1726,12282110087),(1727,1094495120403906699),(1728,9298253488474178011270),(1730,8523364136590689566854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404417 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x279441b8b5d0c2d 0x178466b8c2109ce 0x327423d8cb504c6 0x1d8c69b829d0b1e) (w 0xa6c028821f17a6 0x19542cc40518176 0x1d643ae8a251242 0x1d2c273861f0a66)) (q (w 0xbb417a824d18c6 0x176c2ee8609053a 0x14a405d80511aee 0x3438b4263843e) (w 0x2964273858913ca 0x70466b89311842 0x35f469b829d193a 0x176c2ee8d7704c6))) (q (q (w 0xa6c294821f00a2 0x25d2028c2a10176 0x2fda131c2df141e 0x29b417a8217178a) (w 0x163e14d82df16aa 0x3a2ccc29d104d 0xa7414f834f061e 0x9c436880db1a6e)) (q (w 0xa6c2c785991862 0x44c0b6817100b6 0xd3e58182f484e3 0xa6430882ed0cf2) (w 0x2f1450c8bff0056 0x44c0b6817100b6 0x1d3c0e0458f853a 0x44c138858f084a)))) (q (q (q (w 0x144150829f053a 0x14610f85290176 0x181205dc5bf11ad 0x24843c986510ad6) (w 0x1034267873d0e9a 0x181648d87be84e3 0x2584040889f0bc2 0x184646d8761139e)) (q (w 0x2042fd89491a25 0x227c64a88d51236 0x184446b85dd0bb6 0x18463ec821f1212) (w 0x227a39ec4ff1065 0x176c2ee899b0102 0x2664689474d8fb2 0x78c11e87e08e9f))) (q (q (w 0x16fc3c584008ebb 0x23743108d488ec7 0xa7c02888db11b2 0x25d668c89b08f17) (w 0x248e2a189230975 0x266e38b87630e6d 0x2d7658683fd1245 0x22fc45b87631171)) (q (w 0x1a5634a8b4e8ec7 0x1ffc464848104e1 0x9c6310869511e6 0x14fc34ac4731661) (w 0x9c61388b4f89ce 0xbd41698b4f16e9 0x1a542a14b4f8466 0x9c6096827107a6))))) (q (q (q (q (w 0xa44cd80990bcd 0x30dc138816f02da 0x1e2c14f8b4f0ec6 0x9c6694821f0192) (w 0x201464384810f7d 0x9c44cdc8bf0d2b 0x87c14f8d290192 0x31742ee838884e3)) (q (w 0x8342278135174f 0xbd41268b03042a 0x120459888389607 0xba46468ccf193a) (w 0x2c341388c371606 0xa7410f878b053e 0x2e1457042718536 0x290c23984810ffe))) (q (q (w 0x1a543108cfd126a 0x2d3c5d846958ec6 0x1a5610f80c90d2a 0x2d723b1cc1d10e9) (w 0x9c434a85dd150e 0x9c6694878b053e 0x24042408c970f7d 0xa7c13888011176)) (q (w 0x161414b8c8a84e3 0x11cc2a1834d06ae 0x17845ae8c3719da 0xa74618829f0a9a) (w 0x34a413885db0536 0x5140c442718f16 0x28242408934852f 0x1a566678cb3193a)))) (q (q (q (w 0x1a523c5cc2b16b5 0xa7414f829b100e 0x16c050427184e2 0x2a1e02f84de8d2b) (w 0x2c0e3df8b31190d 0x2d3e2878d4d0a7d 0x2d6e40382e51939 0x9c25d8cb4b0a85)) (q (w 0xc7446342718542 0x5c434a816c978b 0x84465b85c48d2b 0x283c5aa8cc50ba2) (w 0x164c2c480168423 0x1efc46b8625139e 0x7ec3228d490ec2 0x236443c8ce5187a))) (q (q (w 0x5e46d881f11a2 0x120449a861f0d01 0x189664e8a09199e 0x25a629f89690cf5) (w 0x191c31286450b39 0x84400b89690a1a 0xa7414f82f50466 0x9c414d828b00a2)) (q (w 0x5e150827105da 0x99c660820d19a9 0x246c2f08bcc84e3 0x9243a687bf11ae) (w 0x23746728c3d10f2 0x1b7a312c23311b6 0x16b40dd839105fa 0x16fc0f18ae11a16)))))) (q (q (q (q (q (w 0x176c4708b908723 0x1644315839119a2 0x1dec2ad85930b12 0x1efc49a8a43139e) (w 0x333c572848119fa 0xa2c41c8c9d1412 0x191e14f829b002e 0x164c2c883e51375)) (q (w 0x195c4dc862d0c56 0x30743e7888113e2 0x221c43d8871101e 0x1e7c43a87f1110a) (w 0x18ac1c846df9262 0x321c2c985890b22 0x1e143df89350e26 0x2dac55e89310f3e))) (q (q (w 0x26e23a6c761139e 0x12042a1880507a6 0x342a4ddc74d08e6 0x241447b85bf15f2) (w 0x1e140f189cd1376 0x26ee5b58abd1262 0x1ffc47984810df5 0x10024ddc9bb11fa)) (q (w 0x22dc45c8af98b7e 0x1e144dd88bf117a 0x15645d449bb9262 0x16fc685896d12d6) (w 0x2042f088ac96ab 0x1ec43c28b550fce 0x15a45b58abd1262 0x5fc3b089cf12c2)))) (q (q (q (w 0x355a5e9c1e3139a 0x273c4b08bd30bc2 0xf9438a4bd38ec2 0x164c2c8819310ba) (w 0x27c43df862d0c56 0x22543ff88e30902 0x23fc45c87e1105a 0xa2c4dd8bd311fa)) (q (w 0x1b7c498879f0f0a 0x22941f0885c87cb 0x18ac44987df1052 0x1efc49a85890c5a) (w 0x1fca36fc9310f0a 0x26ee3e387fd195e 0x1b7e3df86df190d 0x1f5445b8caf1135))) (q (q (w 0x1e144dd86df0902 0xf8468946df9262 0x23dc6ab88ab0fab 0x266436f88bd0fca) (w 0xf942ed85dd0ec2 0x17f432381fb0492 0xa7c13886250466 0x5c14e82f50536)) (q (w 0xf844a8427180a2 0x27742738ca487cb 0xbcc13846258676 0x99c16d8cd48dbf) (w 0x2c441748ae497a7 0x9c436f8bd3053a 0xba43234bf7802e 0x5c1388bd3053a))))) (q (q (q (q (w 0x31c2ac89648c8f 0x78c15f8d0b12d6 0x1ec46b285bf157e 0x2dac55e89ab1262) (w 0xa741748c9c983b 0xafc13b87469897 0x35cc40289f1157e 0x307447788bf11fe)) (q (w 0xa2c11d82371896 0xa7458882d30bfa 0x26ac498879f053e 0x5c1388bd316d6) (w 0x1d1e36f8bf70c8e 0x2d32302cc390c09 0x2382569c54315a6 0x333c5c884810df6))) (q (q (w 0x2c44174829f053a 0xf4c2478d22969b 0x162449186570ca6 0x205c44588b70c4a) (w 0x1e7c3d88b4d0fea 0x33f449886051486 0xa7c4cd829f05a6 0x1dc6be80428c4b)) (q (w 0x266456983d3077e 0x1f9467e8219063a 0x241464e88f71156 0x8ec31288db117a) (w 0x2c440288647047a 0x9c436f829f053a 0x5c3a385db0bba 0x22e424087fe84e3)))) (q (q (q (w 0xbd41068d1c8c4b 0x191e14d82df1982 0x339461c82490c21 0x184646d88b110f2) (w 0x34d40cb829515b1 0x15442f381c10656 0xf840408bb4852b 0x21dc14a85e110e6)) (q (w 0x1e7c3e784ff144a 0x27c418882491392 0x22144408ae50fe2 0x159c30f821f10ea) (w 0x1844586859d0c76 0xa6c14e864705ea 0x9c414f8051002e 0x34007878a8657))) (q (q (w 0xc4236fca090012 0x1b7c4e484ff052a 0x167431d8567043e 0x191c17a8611161a) (w 0x14400b829b053a 0x24d214ac271053e 0x24006800f1856 0x25923a3cc9d1412)) (q (w 0x133c44d8275081e 0x4b44f78b93084e 0x194c0b7855b0392 0x273403b8d571a96) (w 0x24c43cf81e312c2 0x1d844e78b6b1452 0x23f4312893484eb 0x272427384ff04ea))))))) (q (q (q (q (q (q (w 0x17843a381fb0492 0xa2c308832b052a 0x191c14d85fd00a2 0x187c119829f053a) (w 0x5c17a859d0ace 0x9d613882ed04e2 0x22ac452892f0fe5 0x1f946ab87d4852b)) (q (w 0x27c44dd432b91ee 0x22da14ac2950656 0x266414a88bd18b6 0x24c43b087850f3e) (w 0x87c126874b0c3e 0x143441942958466 0x34d2195c67b1646 0x20dc0078c750092))) (q (q (w 0x32d419585670c76 0xa7c30882950492 0x16e414d805105ea 0x5c13a85db0bba) (w 0xa5614e821f04e2 0x159c187873d13c9 0x1d5c3c485ba8657 0x20dc5a986170ce2)) (q (w 0x2c84672832b0c86 0x9d414e829505d6 0x9c414d801700a2 0x21d423d8878802f) (w 0x9d657c8acc84e3 0xa563df8b03192d 0xcae45b84810ff9 0x184646e847b117d)))) (q (q (q (w 0xb4c56d8b690be9 0x1e9c17a89fd1486 0x25cc32b82330f42 0x236a31dc5890b7e) (w 0x1db436f46058c0a 0x1b7e4708c9b0ce3 0x30f414d829d0df6 0x320414e8b5a8e7b)) (q (w 0x1cf440189590fca 0x1d6400b80010c0a 0x3342302cc3d1262 0xa6c36f427584ea) (w 0xf4c5f646df853a 0x1bec23986250a86 0x5c00086df0b12 0xa7464f86708dbf))) (q (q (w 0x266a338c8ed0536 0xba44fa46df8dbe 0x19c436f86048e7b 0xa7c00b80010bbe) (w 0x181600b80010bc6 0x32c44788d7911c9 0x143c2808b430622 0x1eac2a1853f09ce)) (q (w 0x15d400f83248ce3 0x188448d8942803f 0x1b7e46c88db11ba 0x9d23a3c23d0fbd) (w 0x9d612182450466 0x32cc329858919e5 0x281c69f82748ec3 0x18144138275843e))))) (q (q (q (q (w 0x1e2e14e829b1996 0x332c3c58c9f0191 0xf4c2a186de8193 0x2f1c40085f5091a) (w 0xa5423987850c42 0x1e2e498879f0ca6 0x1e2c6a186710dbd 0x11cc14f86050b12)) (q (w 0x19c448e478b852a 0x181414a878b08e6 0x1db464e4671853e 0xa6c14e80c90ce2) (w 0x2ee05d88dc8193 0x17ec23983d30a86 0x1e142c486fb0802 0x6441c844019262))) (q (q (w 0x1d345aa848f090e 0x23e443f88f30ffa 0x2af4200882911be 0x2dac37987850f62) (w 0x402886851262 0x17f4665828b04ea 0x8cc14f829b0192 0x14ac1748ce48193)) (q (w 0xbd42a182d315b6 0x2fb43d8847307a6 0xa7414d89310df6 0xa6c6b285890192) (w 0x20e20c8c0c9053a 0xa7414d81910eda 0xba467841918192 0xa6c0c888e105ea)))) (q (q (q (w 0x2732064c0c9053a 0x44218d0b0ada 0xbd411982430bee 0xa6c14e8c9d05d2) (w 0x221467e8a430ef6 0x23dc48288fd0b7e 0x17d2064cccb0192 0x244432985fb188a)) (q (w 0x35720c8c589121e 0x1c5434f8769035a 0x64213ac62d0e32 0x1e7c571854307a6) (w 0x26fc239848f0f0a 0x194a1c8c6fb1262 0x24fc3cf83d704ea 0x24c424784871486))) (q (q (w 0x207c37d81fb19fa 0x1fe448d889f111e 0x9d646a88d119ca 0xcec5d2841d0621) (w 0x150c3d583d30322 0x1bec1c884730ff6 0x2e921c8c9310f3e 0x1006210873f15d6)) (q (w 0xa54246873d199d 0xc42295c0510002 0x140428781a31686 0x1eac2a1853f0ec2) (w 0x24c436f84730f3e 0xa6c302852b052a 0x1662295c29d053e 0x24fc1c845f58e7a)))))) (q (q (q (q (q (w 0x2bc21c8ccfd1486 0x1a54073802d176e 0x2d3c0898c3702e2 0xba440382f5042a) (w 0xe444708cf30ce3 0xa7c14d80010bba 0x9d430285df053a 0x168414d829f053a)) (q (w 0x402885dd0bfa 0x9d6064852b0bbe 0xa7c14e86711721 0x23c446e83918536) (w 0x1774000805104ea 0x324302852b0bbe 0xa742fa8c9c84eb 0x9d466586050536))) (q (q (w 0x1441c888da8a57 0x14ac2ef85dd0002 0x1814064827511da 0x9d611e83e48193) (w 0x31dc65a81ed1b01 0xa741308115021a 0x176c13385e30b02 0x7b621084dc821b)) (q (w 0x1b4453e862f1655 0x5b40b88b7b029a 0x109a130c11314da 0x178413043919702) (w 0x4360648605021a 0x2582117cc31045d 0x8bc30242618de6 0xa62086c10d0192)))) (q (q (q (w 0x6f419a81d70c26 0x5c450c8bff1656 0x44c61b816d026a 0x21e45e688d683af) (w 0xa6636d8310845f 0x32430281d70219 0x3612064c0c90bc6 0x8cc1c8410d9862)) (q (w 0x44c0b682bb025a 0x75e668868503c6 0xbd414d829d0421 0x191a108c0c905be) (w 0x1842ee81f70336 0x99c66085b9059a 0x84606482df0422 0xb7c17a829b1989))) (q (q (w 0xaee06482110bbe 0x1b940f5829d1a39 0x177c1338cc10aa2 0x32416f82110576) (w 0x42cc801683d7 0x20dc30b41eb83d6 0x1d2c33c8cb50aca 0xa740e0858e8423)) (q (w 0x3240f58001002e 0x327423d8ce48383 0x9c444241eb9412 0x33cc37d8c9c84e3) (w 0x70414d89f7053a 0xa7c66742bb8192 0xa744108c9d091a 0x198415d829b13ee))))) (q (q (q (q (w 0xaee06481c1043e 0x1bec166c47306d1 0x27dc14e8cf3193a 0xaec06481c10536) (w 0x331414e86468383 0xaee14d82df05ea 0x2e1a1c8c80719c9 0x5b45bd8d3703ae)) (q (w 0x5c14d8113021a 0xa7406485db0002 0xbb44b4410d8382 0xaec08641d78a2a) (w 0x43606481c10bb6 0x163c212858314e9 0x1d9433e429d8226 0x1454176854105ea))) (q (q (w 0x5c14e810c8577 0x178c06481c10002 0x2d944d440178382 0x1ac0a0844e8193) (w 0xf74689406b832e 0x5062398ce0821b 0x32120e0cd190e3d 0xa762168307087e)) (q (w 0xf960c181850c15 0x2912146c40d0519 0x36c30e429d853a 0x1044551452b81b2) (w 0x160e003898e8b03 0x18722c7c14b13fd 0x2d2134c269084a 0xdfc26e4599893a)))) (q (q (q (w 0x16e660883fc86ff 0x28321bfc37f1681 0x17d624e8aeb074e 0x2762302c0e9198d) (w 0x9d21f7c3ef0f7a 0x4445f242758102 0x18be09982868c27 0xa2457584210e7d)) (q (w 0x323a323c49513ca 0x107c5a04671820a 0x12043f9441f8616 0x1a7e3b385408d2b) (w 0x1b9a0fec10b03f9 0x203448346d18216 0x1b7e2df85ac8db7 0x2112373c7670a7d))) (q (q (w 0x2bd420f473f8222 0x1d862208ba48e9b 0x4aa3b6c1111525 0x2b6c464478b82a6) (w 0xb4014846e8f43 0x259c23783370f4f 0x30544a847f58226 0x26a4304800100ee)) (q (w 0x205409a8d190db2 0x203622b889f114e 0x1ffa40bc73b15b5 0xadc56d482782ea) (w 0x1d443d885ad13de 0x33f44a989310ef6 0x210e22b85bf0d12 0x211622b86911665)))))))) (q (q (q (q (q (q (q (w 0x201c43ac2a919a1 0x205e40b8ae09163 0x1d7c3ad8a4313fa 0x1d7e08889c08eb7) (w 0x1c1622b870517b1 0x22fe18283070a35 0x3042d78bcb0999 0x1d24380836b03c6)) (q (w 0x282380c4570eee 0x101459b47498f4e 0x5c409a87488eef 0x8aa3a4c10502da) (w 0x1bbe22b81b30dde 0x1eec00380d516d9 0x110422686190542 0x210e1b58842800f))) (q (q (w 0xa62487cbf911ca 0xc4c5d64299947e 0x101415a84ce925f 0xd3407484670e1a) (w 0x216c3b3854312de 0x5c27388a31abe 0x1a245b589fd1452 0xae442642b588ae)) (q (w 0x26a4386800100ee 0x21a439b812d0db2 0x101459b84cf0fc2 0xd34074811108ce) (w 0x150c48783fd12de 0x1bcc00b81fd0f56 0x1a245b58a290d0a 0x139c15a850f08ae)))) (q (q (q (w 0x7f439f880c856b 0x261c08285d2901b 0x23f41ee8cef0ffe 0x265c398884311ae) (w 0x203422b868912a6 0x2d1a15ac4e7056a 0x16245378c5f06ce 0xb5c5f689b90482)) (q (w 0xfec3d083d30fae 0x18b431585430676 0x35e43b38abd13fa 0x231434484e716d6) (w 0x174e22b88c9119a 0x30846bc864f17d9 0x174c460845707ba 0xad444e88cd1192))) (q (q (w 0x2c9215ac68909ce 0x224c41487670676 0x204c1ba45d391c2 0x20a429085fe86eb) (w 0x6dc51c464f91aa 0x148418b8a7f10c2 0x162448885ff0326 0x133417c83750c9e)) (q (w 0x4b43fa8ba5080a 0x172c316855d0262 0x31da18bc4570b92 0x24421bac1a50ac2) (w 0x1c542e981930b12 0x172c316862b038a 0x32d417c83950aba 0xba4266866f0cda))))) (q (q (q (q (w 0x31dc4c8840505a6 0xd34589874908ce 0xdd43b38bf90676 0x139c0fe87bb0bbe) (w 0x150c2878689002e 0x109413645cb88ae 0x2e940d283750ba7 0x2b8c2e5464f8ece)) (q (w 0x2dac4df8a2913fa 0x1a2415a82b10bb6 0x8f436145cb88ae 0x5bc03b85df0002) (w 0x119c20284cf025a 0x150c1fd834d0fca 0x28a432788f710da 0x5c2ed8b6b0b96))) (q (q (w 0xad434482b109ce 0x6dc01045cb88ae 0x216c3f980390636 0x63c452840b162a) (w 0x235448e8c208043 0x63e0d782908073 0x63c43086e90cc5 0xc5c31580210072)) (q (w 0x1bfc337866d0aba 0x2dac4fe8a290d0a 0x26fc5718953132e 0x414074812f0262) (w 0x3464589402188ae 0x113c5b281990073 0xa4082802105a6 0x16840b7816d00ee)))) (q (q (q (w 0x1334267812d002e 0x2dac5148ba5080a 0xe3c1d684570d12 0x2e9421284410a36) (w 0x172c2ed88bf09ce 0xc844fd4021856a 0x200c1df84850916 0x2efc0b7810500ee)) (q (w 0x133c266812d025e 0x23ac41a8ba5080a 0x308422b88f71156 0x8446d88ab07ba) (w 0x2dac4a98a290e62 0x176c45f868909ce 0x8622b82b50b96 0x354c1fd876117f1))) (q (q (w 0x150c2ef80010366 0x217c22b88c7118a 0x1a1437985db002e 0x17fc329418f88ae) (w 0x1b4c2a58575038e 0x14842fd84831416 0x23041ee8663155a 0x1e7c57183d7031e)) (q (w 0x24c44df89970f0a 0x16842fe84e712a6 0x227440d88c3111a 0xad42ed88c70b12) (w 0x115c01088cd0d12 0x2d432e865e8043 0x1cda0c7c50f0a26 0x18dc6ad42b58112)))))) (q (q (q (q (q (w 0x1c043d843179756 0x141c3b3431b95b6 0x20ba190c11308de 0x26b44f7440b81aa) (w 0x44c3d145078b7e 0x18de10781f48b97 0x197a327c0b50d49 0x19762268aff0af6)) (q (w 0x165c196860d005d 0x1a961888299031e 0x1d8605a85e30cba 0x179c39e85bf18d1) (w 0x65c09a8b728f43 0xbd43d085df18ea 0x1ec4336866905a6 0xaac08880e701f6))) (q (q (w 0xc5c4b7861f0552 0x1d8428782a50ece 0x2d427387ab0a86 0x185a3b0c02103fa) (w 0xa8432f87bb0af6 0xaac41387e08af7 0x235c6688c3b100e 0x1ec43db8701132e)) (q (w 0x141c39b47018cda 0x113c09681350b4a 0x187c38082d30556 0x203428d83ad0af6) (w 0x178c2ed865d0002 0x7f415884e70552 0x16ea283c457054a 0xbd415487a11572)))) (q (q (q (w 0x1ec4336866905a6 0x183415683ab01f6 0x1c5d2861f0a36 0x22fc15285070c9e) (w 0x2d415884e70ec2 0x144c35242ad8042 0xa942e945078a1e 0x15ee15086150c2e)) (q (w 0x141a2e9c0b5062d 0x84283c5e3016a 0xab634482ac8cbb 0xa440d985df0001) (w 0x1a146bc86ff1192 0x25bc15080e910be 0x174c30f87670a86 0x2314273865d118e))) (q (q (w 0x115c01082ad0d12 0xaac09a844e8cbb 0xbd440e8ca7042a 0x35a40fe85a5054a) (w 0x1a9615680210552 0xbd439e820d1735 0x18341548d69194e 0x193c31c82ad174a)) (q (w 0x1c28d839f0756 0xac401088bf0d4a 0x176c47f40078cba 0x178c0174021966e) (w 0xab622b8c12805f 0x2414202868d0041 0x143c28985070532 0x1c45688cf09ce))))) (q (q (q (q (w 0x1d240ba88048043 0x4d468c86d90fce 0x30ec0fe85a5135e 0x23fc1b582ad0eb2) (w 0x139c01088dd0bb6 0x8600388ad119e 0xc5c156c68d1209 0x16ec11e860d0d86)) (q (w 0x42f3807700be 0x4d436c89a900ba 0x4444e3886f135e 0x1f9c4b788f90642) (w 0x119c212850f17f2 0x23c43b38543069a 0xc5e010800708ae 0x3a437781b31339))) (q (q (w 0x5b403b87a7132a 0x1bfc267812d02de 0x21bc5b586851452 0x115c47c84e70b96) (w 0x2e943488405084a 0x8418b88bf11ba 0x9b2003c007119e 0x10943438021802e)) (q (w 0x69451f88ed06ea 0xac424e8cad08ae 0xc6c46b4317800e 0x4b451489ee8637) (w 0x12fc082816d16d6 0xe44117432188ae 0xb4c17a82330552 0x8be44f82b10636)))) (q (q (q (w 0x439e82a919c9 0x227c19082a5045e 0x111c273845711ae 0x8be45f88c10d12) (w 0x20545b58c3317fd 0x10145ff431b88ae 0x115c4f784cf0e6e 0xc6e22b831b1802)) (q (w 0x265c3eb83df0a65 0x227440e8953011e 0x4b409a81330636 0x115c4c3810502da) (w 0x22fc23984e7097e 0xc5c117868b088e 0x201c66b431b800e 0x1f4c1bac2a90643))) (q (q (w 0xa943f9884502ea 0x141e2df83ae8723 0xe422e5c2a51161 0x8bc23984e71842) (w 0x1c18b831b094a 0x28ec61a816c845f 0xc6e22b8987020a 0x28bc4608b6b1452)) (q (w 0xf7444e439188ae 0x28a44cb831b0a66 0xe4422b8b6b12a6 0xc6e23984bf145e) (w 0x1f2c08587bb0c31 0x1c1430f812d02da 0x2dac4fe82b10cda 0xacc2da439188ae))))))) (q (q (q (q (q (q (w 0xb4c17a8233044a 0x1a1437986ff0722 0x446088610366 0x177c34482a108ae) (w 0xace04086c2844b 0x176c18d822511a9 0x111c18b88bf045e 0x335a112c4e7000e)) (q (w 0x14cc17a82a91ac6 0x254c1c8899705a6 0xe4622b868b08e6 0xa94154880719e5) (w 0x11cc6108390897f 0x115c3458051054a 0x144610889c80a3 0x115c23985df0002))) (q (q (w 0x22fc2ed831b044a 0x139c0038447062e 0xdac5a34051845e 0x23c46568006844b) (w 0x139c610422f80a2 0x23744568473062f 0x1e003822f00a2 0x1872028c3fb0a85)) (q (w 0x8be23589ed01aa 0x8218dc1151779 0x23b43468617084a 0x27140d28561147e) (w 0x1a34455402188ae 0x16d634688fc8723 0x154232ec68d1199 0x167417a46858532)))) (q (q (q (w 0x8ba352c00705da 0xd4c3c546858d0a 0x264408283db02da 0x1d5c1a9cc270a32) (w 0x1a942b380070c7a 0x1a9451880168d4b 0x1a9622b80070a2a 0x144401085670621)) (q (w 0x159c10840218a1a 0x632380c1a5033e 0xbb40fe83530072 0x1c041588b99045e) (w 0x1a9400385df05da 0x88c2d886e48073 0xbb438083530f76 0x1c3528039084a))) (q (q (w 0xf843f240398562 0x145451841fd8d1a 0x115c0038039002e 0x15f458483108073) (w 0x2f5c2a883ab0b2e 0xa9465a8b210e96 0x2d432f8b290af6 0x1c15880390c6a)) (q (w 0x8be24d89c48073 0x44c127870d10c1 0x187c573861901d2 0x139c59b8935080a) (w 0x115c46b889f11a6 0x126c010411391b6 0x28c428c81128043 0xe423982b10042))))) (q (q (q (q (w 0x1bec46a4113800e 0x8446d8a310bb6 0xe423982b10226 0x1672010c457000e) (w 0xbb417a89910c7a 0x283c4928a31002e 0x1c01c851905da 0x44e22b80210a52)) (q (w 0x88c13d85b10c2d 0x88e17689910c7a 0x115c2948a31002e 0x14641768701124a) (w 0xe400380210226 0x139c61088c08043 0x2314117889d08e6 0x8601080070072))) (q (q (w 0x309c089c2ed141d 0xe401084a1000e 0x2af430f8848800f 0xdac5b58d79166e) (w 0x1a24156402188ae 0x292434486688073 0x1f7c0d987cc855b 0x15ee4b189d68757)) (q (w 0x6f60de81151565 0x33045c68061052d 0x15f609b8984852f 0x19a6157849f0a85) (w 0xba352cd2910ed 0x18343b38597065a 0x12740c78299016a 0x16aa017c50f0a26)))) (q (q (q (w 0x63e45688a71492 0x5ca0dec1bd052d 0x1a240104299826e 0x139c4398881110e) (w 0x1c35280071a52 0x183622b80168043 0x21fa380c5df0041 0x215c3e7895d0566)) (q (w 0x1d9c00b80510bb6 0x21cc43e8021195a 0x1c44388850d0e 0x642382c4570002) (w 0x1e7c571852107ba 0x24c44df89970f0a 0x176c43c887f12a6 0x1a1c38080010e0a))) (q (q (w 0x139c4398887110a 0x64622b8021000e 0x4dc14c86d917d5 0x2e9214cc02103e2) (w 0x642380c441088e 0x257415941919a52 0xaa4572873d0002 0x1f3c2e986890c72)) (q (w 0x221c43f885700a2 0x1d9c017800710e6 0xace22b849d016a 0x8342dd860f0595) (w 0x174c63a8389042e 0xaa40f982f51ab6 0x84159829905ba 0x2d401785130a1e)))))) (q (q (q (q (q (w 0x6441508191093a 0xb4c155844e805f 0x18e4267866d025a 0x193c20284250c3e) (w 0x11cc51489fd174a 0x21e43458c2116d6 0x1c2738873110e 0x176c380851b075a)) (q (w 0x840c8802f117e 0x1a2446e402188ae 0x34a4010402f8d22 0x646226864e8043) (w 0x8601080070d49 0x1ddc30a41f38a2a 0x308214cc8810aa2 0x2cdc202868508e6))) (q (q (w 0x145c442868f1102 0x7cc43c84e70a32 0x84003887310ee 0x310c17782988567) (w 0x18d43488519184e 0x21f401084e70566 0x7cc43c887310ee 0x128c1a941f3800e)) (q (w 0xbb461382230546 0x84003887d03e6 0x2c9c15282108447 0x88c31a8c2705da) (w 0x84003887d03e6 0x84622b872883e7 0x35aa0f9cd2903e5 0xc6c38e4223996a)))) (q (q (q (w 0x27141178b8d1982 0x9a45ac85670eae 0xdac41584cc84d3 0x184660429988ae) (w 0x145443c4061971a 0x115c44280170d1e 0x1e0f98021000e 0x15442bf8a4108d9)) (q (w 0x25dc5188269045e 0x18413385c5002e 0x1c16f8a0f03e6 0x98a00bc4570042) (w 0x6f414b829b022a 0x171400b81ef03e2 0x84003826705be 0x1e0f982a103e6))) (q (q (w 0x1c5d287011835 0x1d9c6568bd0802f 0x18622b859a8043 0x14e208ac45708b1) (w 0x115c29a41bd88ae 0x7c622b895883df 0x133a0f9c45709a1 0x115c266426388ae)) (q (w 0x9a622b853684cf 0x117214bc4570a65 0x115c22f42b388ae 0xc6e22b845a85df) (w 0xef21a9c45709a5 0x115c1df43bd88ae 0xeee22b83ba877f 0x2cca1e0c4570781))))) (q (q (q (q (w 0x115c501445988ae 0x117622b8b3088b7 0x1c3222fc4571259 0x115c5ca446d88ae) (w 0x133e22b8934899b 0x2daa268c457137d 0x115c4a944d388ae 0x14ce22b89288a37)) (q (w 0x1e0229ac4571725 0x115c27c453788ae 0x14e622b89a689f3 0x24e2000c4570001) (w 0x115c5f6457f88ae 0x174e22b89408b37 0xd82307c45718c9 0x115c555436188ae))) (q (q (w 0x1a9622b8bf28d0b 0x33aa382c457175d 0x115c4d1470d88ae 0x1ca622b8b768e3b) (w 0x1dba3a4c45716e9 0x115c1e1476188ae 0x1dbe22b8cfc8787 0x2afa3bbc4571a55)) (q (w 0x115c4dc478188ae 0x1e8e22b883c8f43 0x167a361c4570d85 0x115c213459f88ae) (w 0x1ede22b8cd2884f 0x1bea3fac4571395 0x115c14a46fb88ae 0x203622b8d78852b)))) (q (q (q (w 0x35d2331c4570cc5 0x115c4f1481b88ae 0x18ce22b8632904f 0x35b23dfc4570f7d) (w 0x115c341482b88ae 0x1504474876688af 0x5e57a80168d07 0xaca417c2a50df9)) (q (w 0x148c45c48358e86 0x1a2441c452386d6 0xaa4424c2a5107b 0x243e01485829163) (w 0x82488c4ff1685 0x1c62010c8e90a02 0x1c6a494c4850916 0x26a40b881110216))) (q (q (w 0x13b452588ca925b 0xdac0f1871c9263 0x9a41cc85f8926b 0xe661f187590f0a) (w 0x24e61ea84eb04d1 0x31040b681330e35 0x22438d494194a6 0x3ec3ac4943811e)) (q (w 0x19ea4a9c29712a3 0x14142154959850a 0x1a3c23d89528a0b 0x258e155890092a7) (w 0x3564465496592a6 0x394481842b09da 0x139c0b18b8f05da 0x200408288bb12ca))))))))) (q (q (q (q (q (q (q (q (w 0x15402f81751ae2 0x26a409a87e30132 0x1c6a072c00b1a32 0x264207ec10101fa) (w 0x34dc1768bc312b2 0x23a427389311206 0x58e40081750fc6 0x1bec498c5e111e9)) (q (w 0x259661088a90d22 0x24041548d11105d 0x24b445d8c5912ca 0x2b0c37e482f8a52) (w 0x259617482e502aa 0x43c0128163105e 0x1f8c4a1871b02de 0x39407e880102ea))) (q (q (w 0x29c61088a882c7 0x13b427088ca905f 0x139c0b082ed1206 0x34c45d8c59105e) (w 0x58c08580d7019a 0x3f440081750fc6 0x1bf2072c52901ca 0x20be15381638546)) (q (w 0x23ea4b3c0e502d9 0x17e41b181d918a6 0x1e14413822712c2 0x3ec11e87310de6) (w 0x2404347851b1a3e 0x21444548d710556 0x220c3f1809b013a 0x4cc09b89410e36)))) (q (q (q (w 0x259c0b8805b00ee 0x250c0b8494181ca 0x1f8c4b3c16d0266 0x3944a0880102ea) (w 0x2c4179815c81cb 0x358411b82269283 0x1bfc12882910d56 0x1dbc68f846d139e)) (q (w 0x56c05e49738d12 0xb744b9888292ef 0xbb437e8903038a 0x21ac4a082f51622) (w 0x250c42880cd0212 0x239c03b81670126 0x3a44038831112e 0xec203811e8213))) (q (q (w 0x95c2c985910636 0x11b43df86cb0e86 0x1204139868d0a36 0x21ac4b289011322) (w 0x4c08780251786 0x22ec465871b1106 0x24b452589550e5e 0x259c074810902de)) (q (w 0x1b3c40386af0d7a 0x394474817b1a32 0x2e2084c0a31002 0x1ec4651410f82ae) (w 0xabc0e280fb099e 0x20c444b82d305ca 0xd940f9411f9202 0x4c28d82110ea2))))) (q (q (q (q (w 0x22a40b7871b025a 0x38c2f28b650192 0x47c17a899117fa 0x1834465883111ce) (w 0x1a343b3833b0a02 0x356c48085151206 0x4242a084e711d2 0x32b445d80e511b2)) (q (w 0x39446c88e90a82 0xaa437e40c988e6 0x55e39e811f854a 0x1abe1aa85e516b9) (w 0x26c1d4862f0e35 0x24b45758495012e 0x39446c81570d5e 0x23a406489130212))) (q (q (w 0x59c2c1871a8c5f 0xa1c09981350272 0x24b457584950752 0x32448980e511b2) (w 0x2454481458391d2 0x1e142fc885d0b7a 0x133407d84cf04ee 0x1a34218860d10d6)) (q (w 0x20c444b89010976 0xd541e984731002 0x18bc428823d0192 0x160c45d81090fc6) (w 0x12ee62e88fa84ef 0xb4c17484c903ea 0x4dc0738883176e 0x3374143812d0266)))) (q (q (q (w 0x13f41ce83a70752 0x23641528aef094e 0x23a4064891301ca 0x1f8c3178851047a) (w 0x3172064c2770212 0xef4113836303b2 0x22a43f1823d19ba 0x844f888ba84ef)) (q (w 0x10cc2c98c970bfe 0xcec41888970bf2 0x240c34488e90ece 0x3292010c9010a2a) (w 0x8cc12082f505a6 0x40ab89010042 0x1ec440b88fb04ee 0x1cc437987850f3e))) (q (q (w 0x225c28d8d1f01f6 0xcec27387e31062 0x240c34488e90ece 0x22a407288d90a2a) (w 0x1d9c1e989c707e6 0x32429f85430a2a 0x39446c88e90212 0x1e2c29f40219002)) (q (w 0x240c3d084ba8193 0x12a4489894712d2 0x23a41e980410192 0x5b4155819b0342) (w 0x8410682170466 0x10607288d902e2 0x10dc2c985911985 0x84448187bf099e)))))) (q (q (q (q (q (w 0x139c4e2838f1196 0x15042398b4b15ea 0xbd402085431306 0x23a40b6812d05d2) (w 0x2364418889711ce 0x240434681fb01ca 0xbd2020c0210556 0x6841758645198a)) (q (w 0x220c0a4891e8213 0x21440d881ab163a 0x240c40b88fb0bbe 0x1e143d882910212) (w 0x11b468f80fb0dfe 0x14fc2a184e707a6 0x3a407e8127008a 0x21ac480868d0082))) (q (q (w 0x225c473829f0556 0x7ec01080e511b2 0x3172010c021105e 0x2346494041874e) (w 0x2361718936808b 0x14d2072c3dd1151 0x145433e40fd83c6 0x173c1768c168213)) (q (w 0x55e06b8a4c824f 0x1362120c9490779 0x84213bc3d10bba 0x10341a9429f881a) (w 0x12ee140867a886f 0x79c59a44c98c82 0xe261cf838889b3 0x15422c1cb7d18ad)))) (q (q (q (w 0x80415f462f8bba 0x2fe42a042018412 0x1af60288b968d5f 0x1a4a1a8c3510cbd) (w 0x1b0c42b478b808e 0x98a417cd0910fe 0x10341774915881a 0x24b65218202923f)) (q (w 0x22b218cc3190ae5 0x1d0c17749418d12 0x148e29183bc85df 0x15da39ac73509a5) (w 0x92c3e0494997aa 0x15dc63f89491412 0x1bde37b82028aef 0x1f0609b8a770e5d))) (q (q (w 0xa8445e868d0c19 0x25263e08003117b 0x2e224aacb83050d 0xc45a82a51572) (w 0x259617a81d1117a 0x25245098c051319 0x22d44c88ab90006 0x259417a81d1117a)) (q (w 0x5b4071811692cb 0x15dc4b282a30276 0xb7445e80031292 0x4ee45e80038006) (w 0x293a2bbc4ed03dd 0xc4c2c248bd8166 0x25963bd82029293 0x16fc34480fb16f1))))) (q (q (q (q (w 0x25ce2768c3a92d3 0x1424c6c3ed04d1 0x353c4e2898f895e 0x266e1ee81bc932b) (w 0xfb44c68acb0bf1 0x107c4ee83109347 0x2d4220fc775165e 0x146a4d3c1a10c82)) (q (w 0xdac37b49ad8e62 0x50e0a189328def 0x2572499caf50a7d 0x1d76114822b0eba) (w 0x26e623a84790e31 0x21b43468a9b10cd 0x1f264d687c89377 0x26fe17a81d11571))) (q (q (w 0x20d618e88350a35 0x2a2a4e5c10302d9 0x1dc52549cd8136 0x1ca24f1cd13139f) (w 0x9dc0b74a038c42 0x150c3d982778a82 0x9da3d9c5e102e2 0x150c0b887b308c6)) (q (w 0x191e24d864684ef 0x347a3d9c9650b5d 0x96429a49659742 0xbf42d48894940f) (w 0x9042fc4a1985f2 0x74414286fc8483 0x142c33e4a2f85ea 0x28fe28585cc9477)))) (q (q (q (w 0xb8c1678a5d137d 0x249c17a42cf826e 0x26fa171c50d17f2 0x12bc144492784f6) (w 0xf7422f42898952 0x237454c88ac88bf 0x29361ee87a09483 0x229c452828d1135)) (q (w 0x2352146c89d1152 0x11f43e3489b947a 0x11645f7831a947b 0x1052527c4d113ce) (w 0x29763b38415979e 0x10248fc31d123d 0x28dc18d4041873a 0x110c2164a37906a))) (q (q (w 0x29d63048c9494df 0xefa53ec0b519d1 0x27646ad4a9b87c2 0x3cc1594aa390b6) (w 0x2aa2559c47d1557 0x18d42ce446388c6 0x2ae63468c9c9553 0x240a55fc64116dd)) (q (w 0x101408a4ac38d12 0x2b3623d81ee9597 0x319a565c31d1595 0x14fc02484490bea) (w 0x2b664f487368beb 0x1ef230ac6350c29 0x1a444c647bd8616 0x15de3458576931b))))))) (q (q (q (q (q (q (w 0xdfa4cdc6911335 0x1a441cc437f9466 0x214e05a88528733 0x182519ca0f180d) (w 0xc1c38040618d1e 0xa2625882888e03 0x2032578c9411abd 0x1a3422b480d8d12)) (q (w 0x1ae0d0806a88af 0x2a8a2c0c2fb0b01 0x1a443314aa390ca 0xa5634682948cc7) (w 0x178401884631a59 0xfdc04a83d102e2 0x22c6458803888c7 0x280a37dc68d0df5))) (q (q (w 0x1a4441546878d0e 0x191e24e86469057 0x2214ac64d0529 0x632004c2a70546) (w 0x33e42388147066a 0x1832501c4211afe 0x2f144574b039462 0x1fa291c523077e)) (q (w 0x283c681407f85ce 0x1542274b0985be 0x7444e48ab8962b 0x2c0c176851505ea) (w 0xa6e30680390536 0xa6a306c68d1109 0x2424541429b8542 0x26b43ea42a18fb2)))) (q (q (q (w 0x351c27687f69507 0x11440de826908fa 0x2c8662688ce9607 0x227c46b80bb0ded) (w 0x290205dc02f1182 0x1eda520c8ad1642 0x1124325495192a2 0x354410d8bb28893)) (q (w 0xef454c8c948437 0xd7e1af83bc8c97 0x2a6644e84ed1159 0x21aa591c31d0229) (w 0x3cc3fe4b258536 0x2c9e591831b10ce 0x2bf20c8c4470321 0x63430e4b3181d2))) (q (q (w 0x11ac27089c101a6 0x7b42108b99070e 0xe4c17c85389667 0x4ea59ac3bb0a73) (w 0x2cde239847b197e 0xfee6ad83fb14b9 0x2f3c6398aeb1a5d 0x213c60f89ba94bb)) (q (w 0x8f42cf4b4d8536 0x85c33e4b598102 0xef25adc5150426 0x151c4b84b5d86d6) (w 0x16fc3c64b65863a 0xbac5ad82f48f1b 0x2dae2cb89c496d3 0x109a594c6351651))))) (q (q (q (q (w 0x7f449a4b6d83c6 0x7f632e860d0b6a 0x197614d82ed1321 0x231a5bacb290445) (w 0x233446488af16ca 0x7e00f8572915f 0x1a25dc2850975 0x20c3774b7795be)) (q (w 0x3d467f4b7983c2 0x2d4140822296fb 0x11aa594cd511652 0x1c1a24cc41d0932) (w 0x151c43f47078a2e 0x2f744344b819102 0x2e3623d857e970f 0x175a5c8c1e3129d))) (q (q (w 0x1bbc26885a715c6 0x169e18e89ad0782 0x2bd25c9c42117fd 0x86c5944b95931e) (w 0x1efc22a82908437 0x992594cd1f0dfe 0x3584213426585b2 0x1acc03242d98ec2)) (q (w 0x1ace276895280cb 0x2e5e047810102d5 0x2e6e1ef81750afd 0x29de09c8a771495) (w 0xdca2fdc92d0bf5 0x15741ca82090e4a 0x239c65588b28413 0xe562af85591186)))) (q (q (q (w 0x24044818af911f5 0x1d0c18d455f91ea 0x22ce4c789328e4b 0x230e2a08d3d0a7d) (w 0x14443358b3f1991 0x19ae57784a70c6a 0x24b6088810b0e3d 0x280c0a3814d04fd)) (q (w 0x5d4008493399f2 0x263e08581110d52 0x2be63ac8a250775 0x1f8259fcca9031d) (w 0x205a5d0c8a70102 0x1cc5834bab89da 0x42c0a5818c80e7 0x10844998b2d0222))) (q (q (w 0x152430749338ac2 0x1a6c4fd87690c4e 0x2352313c36d06d6 0x26c4084b079a8a) (w 0x2b925d7c16f0db2 0x251446d4bb5854a 0x220a4a2c8610ff2 0x1bf41d782e50b06)) (q (w 0x2b14125824910a2 0x8cc2fc83c31972 0xecc101877b1486 0xa6c2df86f703b2) (w 0x178c5cf82948b07 0xebc15480011202 0x2b6c44186fd09ce 0xbd416982dd05d2)))))) (q (q (q (q (q (w 0x1dec2df85831622 0x240c26989fd0406 0x164453845839586 0x195c31687a114e3) (w 0x24043f183d308e6 0xaa43ba85410a7e 0x139c27884ef038a 0xba456d89690dfa)) (q (w 0x20c458882f505a6 0x134c4fe88e7112e 0x240c56184d11242 0x356c2f0855e8eeb) (w 0x1dd411985f907a6 0x168447485831152 0x2b0c1018a430b7e 0x77c62f455f9206))) (q (q (w 0x13dc1c983770b5a 0xaa448085890b22 0x25a444186fd087a 0xbd416982dd05d2) (w 0x205c11981cb1622 0x15041e987a10b36 0x27f42af88cb0a02 0x80c2698a430ef6)) (q (w 0x2b0c29488e7112e 0x1c6a27bc9030b7e 0x157e3098d1914ae 0xa6c137814516fd) (w 0xb0c493414584f6 0x51649d88e9028a 0x240a161c28302b9 0x1a2448088d90966)))) (q (q (q (w 0x160e474868d0d22 0x14543baca2f0cf5 0x4242e8811e924f 0xbb4561410985da) (w 0x32e41198934823f 0xbd469b88a919ba 0xaa415286fd0b06 0x240408488fb023e)) (q (w 0x1a4446c8ac30d1a 0x232c0a2888310a2 0x8043b48d008213 0x14d412b8b1d0d36) (w 0x1dc03c816f025a 0x2e4411381b10356 0x239c44b883107f2 0x1bcc0f1829b10d6))) (q (q (w 0x80c3bd8d1f0d4e 0x6c403e822a823f 0x1e045b68131163a 0x8e411a82f505a6) (w 0x239c44b811f0466 0x1bcc0f1829b10d6 0xbb427b42359a3e 0x804540423985ea)) (q (w 0x22a437b8ca90106 0x2d7c29a82570bc2 0x6ac47a807704e6 0x2e4411386fd0362) (w 0x8cc125824907f2 0x21ac11a87e30472 0x220c0f188cb0536 0x1dec68f86a70de6))))) (q (q (q (q (w 0x17fc32a42358406 0x6ac18a89031202 0x17e423982890962 0x32e406482291536) (w 0x2a4c011823d1152 0x200409981350e36 0x3a4079816d02e2 0x21ac47488971062)) (q (w 0x11b2064c7e30536 0x1bcc11382291ac2 0xb6414842399a3e 0x8cc144c2f505a6) (w 0x8e668f86ff0472 0x4cc09a890f0e35 0x3240b681711176 0x239c44b823901d2))) (q (q (w 0x146c398829b10d6 0x13444908d1f0de6 0x3372064c2031486 0x8d447d80c90bba) (w 0xae423640c99106 0x8f468f86f3044e 0x3a403b829b10d6 0x3245af812d02da)) (q (w 0x51444181090fc6 0x9cc53240c990a2 0x7840ed81b10356 0x92411382290dfa) (w 0x225c41882330496 0x14d614d886b11ce 0xa2668f86ff0511 0x1ab2346c0e912cd)))) (q (q (q (w 0x164c207803b0d2e 0x1efc18d81210b22 0x11cc48088011176 0xa9415180210abe) (w 0x20c12586fd1a62 0x20c411c8289010a 0x21ac47488e7112e 0x1d0c36580a30536)) (q (w 0xee28d868d100e 0x22f40ea89770a81 0x33417a8b11055e 0x5b429a8a5507f6) (w 0x2d7c03b89431a62 0x1bcc01d812d025e 0x220c14d88e91a3e 0x1774454403b9196))) (q (q (w 0x23ec064803b025f 0x4240a28851046a 0x32623d89628077 0x75646c845b18b2) (w 0x3a414881b31261 0x7543f1809502e2 0x146c68f89970dfe 0x42414d886b10a2)) (q (w 0x75645480210076 0x26411aca550e35 0x14d6454898712ae 0x139c0b28d4105e1) (w 0x263410a82171206 0x1bf417482f50a3a 0x157c52b82a50fc6 0x123448084ab0552)))))))) (q (q (q (q (q (q (w 0x146c4cb88011176 0x1f8a0b2c8cb0042 0x265c0b2855f03e2 0x14d440088a90a36) (w 0x236408481d51176 0x318c3ba41658076 0x13b447d890305da 0x33743528b5d09ce)) (q (w 0x1cc41d9855f1ae2 0x75645d80210a36 0x8e41de81311511 0xedc1b2851b0e62) (w 0x114c2bf81e5063e 0x200462c80f31566 0x21ac47388971062 0x75428d87430536))) (q (q (w 0x3242bf41e591b2 0x75401081e507ba 0x42401d88d902ca 0x51444188511196) (w 0x1542828d588077 0x250c050898500be 0x2844525813914ee 0x1aa064c4e70076)) (q (w 0x29dc15286fd05d2 0x22ec4808a210552 0x3244008c59091a 0x14a41d986a50afe) (w 0xf74348803b0042 0x32609c89da80d7 0xec03588d911d2 0x47a084c12f00d7)))) (q (q (q (w 0x23ec441823d0b06 0x22a40a288510212 0x1b8401d410980d6 0x4243f1806b1152) (w 0x1ae09c89848077 0x15fc27483d90e31 0x265c49c892908b2 0x27dc0b141098a36)) (q (w 0x8d208fc03b054e 0x4be01d8b1f1912 0x51638d80d302ad 0xea0abc12f1001) (w 0x120455541658bbe 0x1984561842683ab 0x13dc2ef88fa83cb 0x17e210bc6610076))) (q (q (w 0x3ec35287850cce 0x34346b882f50466 0x2b0c01d81e505a6 0x179410b88d90cc2) (w 0xbb451941e58076 0x1bf41738926842f 0x8d601d82450486 0x8cc1b0811f1001)) (q (w 0x240455a85bd158a 0x1bf4173867b0c82 0x240c01d82450486 0x1a44352411f83ca) (w 0x47c27383ed05e3 0x8d401d8ac511b2 0x240c48581e51206 0x130c1dd411f83ca))))) (q (q (q (q (w 0x22a44978c2c83cb 0xec2f185e50b6e 0x123445d89010982 0x23ec097880118b2) (w 0x14a4276890302ca 0x1a9423982031332 0x4be01086910afe 0x47c01981d90461)) (q (w 0x1d4c0a588830e36 0x138c09680210076 0xefc1b180770f52 0x80c4cc8313121a) (w 0x8434886a509ce 0x2ab208fc12f1196 0x170429b83770ad6 0x225c19f8c46846b))) (q (q (w 0xcfe330843911ce 0x138c088814b0289 0x11bc19f890d06c6 0x15fc23988bb023e) (w 0x1794454823509ce 0x4bc46585e311ea 0x8435288fb0076 0x1e1410189990ef6)) (q (w 0x2b3a08fc69101f6 0x22a408f845118c2 0x178c2f288f50b6e 0x11cc10189990076) (w 0x8435284e70afe 0x47e09788cb0d22 0xd8c26e841b156d 0x24320a2c5bd11d2)))) (q (q (q (w 0x325c5568145187e 0x80c4cc80fb0f0a 0x232c35284e708e6 0x200423d88bb025e) (w 0x1a442bf8901091a 0x47c01d85e30042 0x47c2f288a8823f 0x110c59d411f8076)) (q (w 0xec32f8a630616 0x4bc46584e708e6 0x166c352857f0b0e 0x1a4447d811f1206) (w 0x12340ab411f8042 0x842bf811f1202 0x58a08fc1650d22 0x12344008243048a))) (q (q (w 0x1a442bf803b1202 0x23ea097c11f0042 0x302c481816515c2 0x91437e85f90b7a) (w 0x3ec3c2803b0486 0x8434886a509ce 0x86097811f0466 0x39601d85e501c9)) (q (w 0x8208fc0e9191d 0x178c01d402181ca 0x4be30f896881cb 0x1e8448182e71465) (w 0x1d9412282430dfa 0xf4c47d803b0466 0x11cc37d8900828b 0x271437e853f0552)))))) (q (q (q (q (w 0x39447a88e913ee 0xec01088d91622 0x22a407988348077 0x127427e88011176) (w 0x11cc14a89010556 0x236407288f511d2 0xec3738ac30042 0x51401088d911d2)) (q (w 0x8434188d88077 0x1ed437d403b8076 0x39447a802111b2 0xec18285f31202) (w 0x516474802111b2 0xf4c2cd8c11192d 0x23ec0728903028a 0x8446c82bb0076))) (q (q (w 0x5ba010cb2502ca 0x17b41fc403b962a 0x396101893f18f6 0x20a2c23d0785) (w 0x26b45d641578bc6 0x5963cc849082c7 0x8d610d8b6b1459 0xcfe0038cfb15e9)) (q (w 0xe942dc891107f9 0x1e6c3a5855086c3 0xa6c11a863516ea 0x131439a4235854a) (w 0x188412c87490fea 0x7960f28296876f 0x34643098a570fd5 0x106e54b8a5287b3)))) (q (q (q (w 0x8222cc50b12f1 0x1c8c3d1448194b6 0x194c298852d0906 0x1e7c3ac862108ba) (w 0x12ae34580fb0f62 0x10142cb8a791005 0x1ff41e284e50796 0xefc0d481b30626)) (q (w 0x1bfc39887930526 0x347c28d84d104b2 0x845f4868b0fe2 0x116456f83df100a) (w 0x17c3f980e90fda 0x1740b686d900aa 0x4e43f580770132 0x1f1c53b8a211496))) (q (q (w 0x1fbc3fc87fb07b2 0x1d644d143cb8536 0x1a4443044598f0a 0x137634888c0898b) (w 0x21843ec8b59113d 0x13de53a884711aa 0xa6c17a8bfd1321 0x23542c489448a0b)) (q (w 0x14c651888db0b66 0x298229ac68f0379 0x2da4634455f8d22 0x235c34488ff0b6a) (w 0x5838d22 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,14362787926),(3,1094496220117393614),(4,125355869544583),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,569521335145023207765188395208),(15,59485062437019639940397353020015870024),(16,1982578),(19,7674741834561635860620),(23,16913268865),(27,84628054184646193696653329),(28,16913465473),(29,6936786504320315179147),(32,1090000316467355818),(33,53198934853679317580349574),(34,936862531678462088),(36,139103322202320),(40,123709555286161),(41,129660024460957366941220875),(44,792727552393306248),(48,4464634536726975152160),(50,1193495685647933450),(53,14698602649),(57,120960037789844),(63,139104530170037),(70,2072763),(72,1396163716931960857),(83,13892796561),(90,16711983320),(93,76170960720874311200276522),(96,11585037196439035723823),(100,15302664411),(101,13892722715),(103,8117522258919379107980),(113,12147908752),(114,316947410696243420819762790438),(125,3383424),(126,4722848400468722704410),(129,84122774093878),(132,8275540061166663158907882950623257),(134,12322888965331752706062),(135,8154397714523997978760),(137,2072805),(138,1540279456911474758),(143,11745239063),(147,16980467917),(151,134698563887164),(157,1753174),(158,8080493644638378311734),(159,810742502202146832),(160,118211593576471),(161,14698373298),(162,563008782595383313),(167,1058466323049701515),(171,1892398),(177,4722848418062922276934),(178,1000367381956234640780901908562),(180,10268860558),(185,118209245298823),(190,80273610948643),(192,2170465435547780508135207559380998),(195,1026919682631073959),(196,94018043199622),(197,98416089710726),(198,124804368777350),(199,109417084888092659004588074),(200,1121522765885251784),(201,14905419600110310195234),(202,92918531571846),(203,95117554827398),(204,99515601338502),(211,194621209362531),(220,8966104026902922125513),(221,747804643539490373091471999016),(222,12987084341976047943712),(223,11142315338119512449051),(224,1116972981668593784),(225,55012618834602977764950150),(231,96218677321870),(233,103916064014390),(234,12618117929805699014681),(235,1139547061408768180),(242,58492806456285887931575897983376023622),(244,500916249595990120877827675837286534676546),(245,74961665921321318558793817),(246,1094495670428688586),(247,12987084341976316444704),(248,1585320401054146577),(249,1558296054712582170),(250,102266259734699),(251,1053937981860438154),(252,1053944578930204810),(254,41210814492977724043178403652346175502),(256,1414190210337841178),(257,3473536),(260,2211005499581924213504224828604426),(261,128452353101016640017219596),(264,576511335945879578),(267,16980476104),(269,1139547611231650008),(270,13624262795),(273,76473745663674068514472104),(274,13356005718149586182223),(279,9335079445721964552407),(282,76473745663674071534731450),(284,2596396037224723877486126872838158),(288,38689611084719460719132686),(303,11289920813158069854226),(304,15975362285431414972430),(305,1558296054712647706),(306,133603213615258),(307,1558296054712647754),(308,12987084341976316379168),(310,837769598330101906),(311,1089971177462849682),(312,9150593984536695742522),(314,4612167947022185652241),(315,123709018464398),(319,73450582456316567458594962),(323,990908476590063756),(324,3570021033118331778291167169560598),(326,7505090787060779112545627602010162),(330,1135040162440355928),(331,12987084341976316444752),(332,32342160285473544417697806),(333,183),(334,599232500292500697545736077446),(335,4722884447410435317786),(336,747783489994383614051980009510),(342,114856586867426518167683150),(345,1540279456911376406),(346,8633733831765856927850),(349,16980459745),(353,103366240977036),(354,9335174031210683580598),(355,1139547610225058000),(356,846779546430947482),(358,16980385881),(359,16980410555),(364,2596396037224760788993072257359898),(368,995415378779332754),(369,626466576952150696560445210796),(375,1932092074401251350),(376,53332488618016),(384,12618090910408166268950),(385,14794739153262386675778),(395,121502545150031),(396,13208337187768711700553),(397,1540279456911474710),(400,927840490560299086),(402,247614002861602096447494873094),(403,118207567044679),(404,16980386000),(405,8486466127797655748697),(408,503638508511097500995821946896978467684418),(414,75264561522086766345658570),(415,73450656270317760542286030),(420,1139544312226742453),(423,1067456477458137232),(424,75264635318065312367788238),(425,1558295504352788506),(429,13355929156955920621615),(431,1634850650502807566),(432,616567287878236308863308120208),(434,2028466291749516073564784185065478),(436,16980386008),(441,12175256455500821782538),(442,1121509568993697870),(443,1630361895557636173),(446,8929282601297611768013),(447,1053963273782313099),(452,995415378242396298),(453,599233709255209296722970951818),(456,136353267327054),(458,1666464917665529957),(460,1855536377958367264),(469,8486322008206566809616),(471,109411771653779054783848495),(474,13355924648406880313355),(475,316950433453550337362550546487),(477,1504246261309063238),(478,1504246261309063182),(479,1504246261309030414),(480,1504245711217672206),(481,563008782595391505),(482,1089998668676251814),(483,1013428677844287695),(485,1008926727483883544),(491,1657393389329047629),(492,118207701721112),(493,1026938926232289433),(498,203417369329699),(503,76473524262212790373720271),(504,1026937277300465809),(508,576487143736950822),(509,136904500322449),(511,123159329751184),(512,4929207435027467398317500863725768),(517,12483715223),(521,12618090910408166268998),(522,1121521666642116753),(523,13097638680886774136866),(524,1139513520330776700),(525,963870386017149067),(527,73450877644759643297898641),(531,576493741612023834),(537,13577380156182440050705),(538,9335079445721964486801),(539,12765664862997775466522),(548,1135043461982658740),(551,6936786504320315179148),(553,12618009843415447429145),(555,66527366348848),(556,1020139063828902769461389688849),(557,1585320401054203921),(558,68727597850712),(559,4464575989930946461721),(561,123708951314577),(566,70372435574806),(576,1017933926738837618),(584,921139219441970303187357958226),(588,1094492921246458006),(597,309521584070576433661741383713),(601,1139547610225057999),(604,1117015867454570648),(605,16980345013),(606,819754099772031030),(607,136904633884774),(610,123157517180982),(612,139104932823221),(614,576508584750628889),(615,70376865300568),(616,3440768),(617,3408000),(619,133055739748507),(620,145657470238023674397888280710453490106374),(622,123159933100122),(635,569520125518051654855073464407),(636,12618563858742213533766),(638,9187505493132019638479),(641,1139536064883155144),(642,1116996073359081616),(643,109412398843077560908603439),(653,3506304),(654,12987070831177366765585),(655,100949106403997718168330257),(656,12987052816778924777545),(657,827014676889565655717609332750),(658,57491443542417847953778846112267059206),(659,316947410622438421332469669935),(661,133605830647955),(664,614087780985137541250898649135),(665,8296332496021207130562548075782162),(666,12987052816778656350240),(667,1504253408134668358),(668,454634856505789181738788928763192979030086),(676,194620672491619),(677,194621209395299),(678,16242262243),(680,15705358563),(681,16242229475),(682,1859759),(687,8634085135075839959083),(699,12987070831177367224352),(700,13208332681419566997542),(701,73450877460084016599351430),(702,14429937817),(703,576514084523606048),(704,2332724718724998253256490438705158),(705,15704531050),(711,14698537099),(714,297137346941367964621597106216),(716,136904567431383),(717,68726658236496),(718,1139544861848338609),(719,255041945181199821217651351566),(721,133605428519059),(722,127008090284167),(723,316944992623153177490748727310),(729,8486511180284925698087),(731,1139547610359202005),(738,139100771729578),(741,136904902320234),(742,16980476124),(745,4722884455657577693222),(746,9298276025712023183453),(747,108202661326189092844003375),(748,138554371571884),(762,76473598085217882230980827),(765,70375724154928),(767,309521584144417456451582492706),(770,1396198905330753591),(772,113259362132049),(774,136351925149754),(775,576524531696156754),(776,9298167937122211668057),(777,14429593735),(778,1139547611231699154),(785,62266321312731439733334087),(786,8634040080387332194393),(787,95792390568091402064855578647472985836203183930753030),(791,15436898511),(792,2515308503280075497729613917339700),(793,58491143595840572172175143684769849376),(795,103916332499115),(797,68006800282822241778720856),(801,1026919682631098536),(802,1139547061408850093),(803,76473229073770815925461207),(804,100065961099318),(805,100953571006987251344818190),(807,1121530463070650568),(814,139104865386648),(817,4612231010613658845263),(820,74961702819328459439243432),(821,626472924476817994012654510294),(824,118209245290641),(832,139104597319868),(834,103369872980071943854538774),(835,563016481593196636),(841,14351864145614343323654),(842,7600743172038122463310),(843,14499438098204019736582),(844,14315123789751604543522),(845,14942159955973048975366),(846,15089733908562725388294),(847,125359426765000),(848,3187019),(849,231450888945686),(851,3547451),(852,118207634554904),(853,14647165183078376472610),(855,1026944424864284817),(856,1013428126947156118),(857,4612231007314721300560),(858,3350797),(860,3514641),(862,1139536065151565969),(864,3318037),(865,4722830383871055749134),(867,15369650290),(869,3514649),(872,14497276051),(873,3187043),(874,1532054),(875,3186983),(877,601708682971479263127449272524),(878,1139544861848600785),(879,1630371791766110250),(880,14698537105),(881,916177787583101432530488442964),(882,1139544311555596466),(883,125359426830536),(884,9150404798711757217846),(887,4722830383870988599310),(889,3547439),(890,3186995),(891,4722852930459380867114),(892,1053944579131515022),(893,8121016408),(895,3547447),(896,1035949424760234190),(897,9298140877039728304144),(898,66528238952536),(899,139104530112700),(900,139104932880573),(901,80273610948709),(902,827014676003959742973000204302),(903,2028448957264014187361744988487686),(904,118211594100825),(905,1693423836756484184),(906,14942313105852063088706),(907,1035908187906162790),(908,15052993570294320398402),(910,24181431311148993462222862),(911,1116972981198831736),(912,100065960738870),(914,1932092624492707862),(915,680124364347875382),(916,576529479565672540),(919,1532046),(920,3514703),(921,3187027),(922,576524531696025650),(923,1053922586415644778),(924,297140974714950986839901093940),(925,499761),(926,1433773),(927,14497276039),(929,3514711),(931,1035907085977919535),(932,563016481593065532),(933,139104597401773),(934,601709589665870997346227699912),(935,15680196381248863199246),(936,3514715),(937,120960977551547),(938,129207382007947),(939,136355885326525),(941,1589839395119923280),(942,91282533294879697443012622),(943,118209513709706),(944,576493741612089370),(945,9150548933144977547322),(946,130307833077937),(947,125359426871496),(950,14430101639),(951,3473533),(952,138555110105300),(955,68726658187306),(956,2973999),(957,3481963),(958,6715258910908740976686),(959,12013715603),(960,4722848401019082522671),(961,563003285842886688),(964,1026944424864284875),(965,117570471080877648846643206),(966,1657393389530579024),(967,981904030141407378),(968,9298086821201158496334),(969,3449203),(974,8633724794875492786192),(976,68726658039856),(978,8412728729038447386839),(979,118761685377159),(980,120960977551507),(981,15101264077),(982,122408203798455938494070850),(983,1013428677374484683),(985,576519582752784426),(987,871584748658466996424765308960),(988,9298276039463033012434),(989,102266796662930),(990,1139544312092827861),(991,70376865202264),(992,1532039),(993,38689869442725882091987023),(994,222109000089699),(996,38689574294820702671994959),(997,119861331779735),(1002,12322888959833657188366),(1013,684627416971264024),(1018,4722884429816101527578),(1027,1417361),(1028,113809252540462),(1030,68727262240860),(1032,837749804301860922),(1034,927821796849270862),(1035,14021182889408789708880),(1036,1026944424931369167),(1037,576517932210053137),(1038,981864992377716826),(1040,8264952085322104832046),(1042,1094478076094660755),(1043,12322861933837510909966),(1045,53332220174368),(1047,6125867125761287662362824324538382),(1049,9003105606939157643476),(1050,4722830402015615115286),(1051,1026919683100868776),(1052,1135006073687965820),(1054,1135006073687965825),(1056,2089335797133173826439968242941962),(1057,4612167954171158978619),(1058,53332488683552),(1060,1135044006839124097),(1061,8117486211428514922634),(1062,1360112928807854094),(1063,11543978038),(1065,9298280542513307295960),(1066,950361788171845811),(1070,7464236255726741517752486557253666),(1082,1121524962156707946),(1101,8634112177563386011744),(1111,7261716727097430492021553269260367),(1112,16912842881),(1113,8412728727938733908113),(1118,68916778546298847352725647),(1119,1135030266232520905),(1121,1026944424864243865),(1155,1094495120471548102),(1156,1008901983707070513),(1157,2072752),(1158,1504255607157899334),(1159,1089990971020664967),(1161,125359158403281),(1162,12765664863547799822362),(1163,1396146124410445865),(1164,2941231),(1165,1117019166458323040),(1166,9150621011629736509529),(1167,103367400792108542871592982),(1168,3449209),(1169,9150598488137800417432),(1170,1026940026482163865),(1173,166579703005206),(1174,1117010915222438008),(1177,73450766959788302542676150),(1179,1540283),(1182,911193387461893025515791196208),(1183,3481959),(1184,138552290582606),(1187,1026940026280878283),(1188,1044962122310926407),(1189,15101239507),(1190,307042076882487431396084695084),(1191,11142297321521979711530),(1192,74961001559282895781855264),(1193,544988887400505424),(1194,66498631745653611036803212),(1195,13892788359),(1196,139102986404021),(1197,1040450275608043655),(1198,837748699420827695),(1199,1950085030084952078),(1200,11142315338119512449038),(1202,576490992228941846),(1205,14020088512500382261301),(1206,1657391190573965353),(1207,118211527385238),(1208,1612355193965133894),(1209,12987070831177367150624),(1210,1008886590611701856),(1213,1657393389329195085),(1214,1139547611231568050),(1215,12684591162),(1216,120410952851598),(1217,123709018415257),(1218,14429667481),(1219,14429659278),(1220,111829918476942290041921591),(1221,84672663699510),(1222,1585320401322639377),(1223,7932780074412939157537),(1224,1116996073896181912),(1225,6715272446999947296814),(1226,1139536065151049873),(1227,3514721),(1228,3481935),(1229,1585320401054588960),(1230,93693927983656080322551830),(1231,15369183352),(1232,8265109701964690702432),(1234,3449143),(1235,1139547610627408053),(1236,1163403),(1237,3416379),(1239,1134987379708313724),(1240,1008886590141939808),(1241,102264984354874),(1242,10402971706),(1243,125359426830543),(1244,123314123386405015691821122),(1245,13873068562593222426678),(1246,1139536065151566031),(1247,125356943507627),(1248,98416425255046),(1249,1139536065151492249),(1250,1139536065151606984),(1251,16913375441),(1252,16980345005),(1253,84672664125494),(1254,14429839495),(1255,1794063),(1256,8264798949191549976654),(1257,1396179110363324454),(1258,7896026202252887867535),(1259,8633918497494601515146),(1260,1026944424327389391),(1261,125359426855066),(1262,15101296841),(1263,125903880405126),(1264,7822338331537795268742),(1265,12323411386187062575183),(1266,16980418780),(1267,3449175),(1268,14698029195),(1269,819735405792378934),(1270,8966135548799832473746),(1271,12765628834750780792858),(1272,13872528070710125060121),(1273,2810191),(1274,12617900205),(1275,16979976365),(1276,9150593984536427307062),(1277,2028466290842674116885172300431366),(1278,3416445),(1279,13892796555),(1280,6899902018972895789110),(1281,73450766964296300485075094),(1282,108202698242195238399959087),(1283,4722884429266077171738),(1284,963869287847886934),(1285,14315123807345938333762),(1286,9335169527061367455961),(1287,16980418748),(1288,14698094739),(1289,12550611091),(1290,16309330098),(1291,78624410157102),(1292,199027308986435),(1293,96217603424395),(1294,995412625906122888),(1295,1139547611231699122),(1296,14698602643),(1297,125359158419656),(1298,3383631),(1299,2892111),(1300,3416411),(1301,1896072624640409638),(1302,1139547611231748312),(1304,16644833409),(1306,8486484121853924925523),(1307,6937183316949163393809462680215574),(1308,1612355193964904486),(1309,139104060399804),(1310,5608458770086332391440),(1311,16980476123),(1312,827020117203354897943815487502),(1314,8486470663288824971398),(1315,12175256455500821782571),(1316,1053955570891857998),(1317,1794190),(1318,563008783803605040),(1319,542264285573855104046893105174),(1320,8486484158686758821927),(1321,10067517579),(1322,1253523),(1323,1761427),(1324,226507516346456),(1326,125359426822289),(1327,15369625702),(1329,9298280542513307254996),(1331,1693419988130209817),(1332,111829881506892948957519927),(1333,3416435),(1334,14429937811),(1335,1103514964244193426),(1336,164714113735627850600897935855355498348561),(1337,11142315338119445266446),(1338,123159127916625),(1339,1794183),(1340,13651153631026661179442),(1341,9298212975316300472413),(1342,1121520016770629777),(1343,122407096840672632358789126),(1345,4722830401465321922574),(1346,120960977617083),(1347,8117553796209653702795),(1349,14429569159),(1350,128657558978707),(1351,981902926401323098),(1352,13208332681418425950255),(1353,13892763783),(1354,16980336842),(1355,963870386017198219),(1356,9298140911124588765262),(1357,1504245710948802574),(1358,1666466560019808306),(1359,11585118260682304167978),(1360,9187505493132221030607),(1361,9187491975183962062902),(1362,13651108582383788974135),(1363,13624287371),(1364,9335174031210616160433),(1366,1657384043480358991),(1367,139102986403957),(1368,1695883),(1369,12618009843414642122777),(1370,139104060407989),(1372,1116991675178483841),(1373,108203104088588605979025455),(1374,3416427),(1375,139104932937909),(1376,8117517736626174992524),(1379,6862999540671202861114),(1380,11142315338119445094414),(1381,12618523262569463603279),(1382,106390195037559124419862560),(1383,12322888965331752706122),(1384,1121521666642125007),(1385,68009751991583457846370444),(1386,139104597278907),(1387,70729097265498520244568235),(1388,8634062595088545005674),(1389,1711436585058926652),(1390,1094495120471548054),(1391,1094495120404332698),(1392,1657393389530382384),(1393,3449191),(1394,837768498281513018),(1395,8412710711340798935190),(1396,1103507267595632840),(1397,1026944424662982860),(1398,968389382498336903),(1399,1121521666642092236),(1400,114857251076358489888112700),(1401,1026942225236984008),(1402,1026944424931451080),(1403,136904768684149),(1404,1589814654229102662),(1405,8412683683694915035271),(1406,1794198),(1407,133605831188693),(1408,11745280135),(1409,7140032168157253376597763792961568),(1410,1094498968963555482),(1411,8486511163792654278743),(1412,1139513522142937256),(1413,10335953035),(1414,1117016417008984216),(1415,4243016879570600280086),(1416,1482928),(1417,12148129936),(1419,316941969755170293510409076768),(1420,515043508832489561450664263814),(1421,62871522002217068389302406),(1422,2028404386284037923462673126735878),(1423,11745304711),(1424,9298212975317508284491),(1425,12618036865563303231567),(1427,846820506821127387566534443087),(1428,38690090808156166069608486),(1429,1040450275608019079),(1430,120410617782426),(1431,123709823754385),(1432,1794071),(1433,8966176086696251818199),(1434,55497419007054343473973257905663180870),(1435,8966103982366392066137),(1436,563003285842837578),(1438,1121520016703504534),(1439,896344759403255067514730405930),(1440,8634067138824709456076),(1441,1089990971021205705),(1442,221207),(1443,1630371791766306890),(1444,14765482132),(1445,1026944424662892697),(1446,13873068562595370598454),(1447,123709353853068),(1448,1139544861848338604),(1449,133605831123122),(1450,4237642543515028428393852107909265964690407458),(1451,13892763793),(1452,31133049948876931300974609),(1453,139103321858221),(1454,12322906976431257542670),(1455,1163291),(1456,1139547057851531384),(1457,14765367444),(1458,108203325485547936780312655),(1459,12987052816778052313120),(1460,16980385965),(1462,4722848401019082498074),(1463,139104597393589),(1464,221199),(1465,97318390153364),(1466,76473745663674070930456748),(1467,8966113033551817031834),(1468,38689426612764127604891659),(1469,118209782104209),(1470,11437373171306787553299),(1471,12550750362),(1472,8634112156672665083962),(1473,117112015798416),(1474,15101263953),(1475,8634112154473641828406),(1476,12617998506),(1477,134156727500975),(1478,4722911471756710117408),(1479,14765162635),(1480,91277847448039477437923375),(1481,1094495120403849351),(1482,8412728729038446862481),(1483,84672664182919),(1484,118761685926023),(1485,4722803380417313579025),(1486,73450656238788712510881960),(1488,8634004047191259602959),(1489,1228939),(1490,8486475169637500305608),(1491,73148720008353628869181578),(1492,282281160255261575416230772770),(1493,114861530230036805630779472),(1494,12322906976431257542726),(1495,837765748294303802),(1496,1026944424058912921),(1497,1139547611231781084),(1498,1121498573340737594),(1499,123708816982164),(1500,4722776353871411855374),(1501,6715407572583371096198),(1504,968374534997622918),(1505,136904499888263),(1508,9298248963432396005392),(1511,15101173905),(1515,1139547611231781052),(1517,16617195862012035674647215093927985158),(1519,13577366647034503503951),(1520,16617195862012337906097615151594356742),(1521,1666466560019808338),(1523,6715263404610951700495),(1524,8929066404872709161106),(1528,1139544861848600780),(1530,15100256345),(1532,1026944424327389329),(1533,3039579),(1534,99517682008208),(1535,118211594018951),(1537,7969898747490334834833),(1540,1896078671618916402),(1542,14020102025498824892508),(1543,118761684885575),(1544,1135044011537080521),(1546,927820693310414895),(1548,8929215044004330766538),(1551,9150548930945954291766),(1552,53332488683599),(1553,118761685926041),(1554,103375480398456633684475911),(1555,139103523545288),(1556,10066550799),(1558,8929206035155875692742),(1559,1261583),(1565,1585320401323024416),(1566,1117015867252736089),(1568,10268844167),(1569,1121521666105204940),(1571,307039356319764441765379637314),(1572,12987070831177098764368),(1575,7896134288640320413774),(1576,125357010518155),(1578,8634085150470546735193),(1579,8929070911221921120426),(1582,1090000867967975594),(1583,37783396502000237560561704),(1588,136904902541418),(1589,9334899231359198945328),(1590,927841585306673206),(1591,819754100107386934),(1592,8412728728488557338831),(1593,1026944424528707788),(1594,564568667813847565138505597096),(1595,9298276039463032750258),(1596,15201234135900310143030),(1597,13208386729564038815782),(1598,9150593986187239162008),(1601,9298194954321929101383),(1604,1433739),(1607,11745280145),(1608,1013427028308377744),(1612,1117021365884239977),(1614,1116991675178483832),(1616,14698274955),(1619,981883686357368922),(1620,13355924648408021327914),(1622,1026944424931434711),(1624,1135043461781430389),(1625,76171477310752275358351477),(1626,124806650757288),(1629,9150404784419448447030),(1630,1099011914909573335),(1631,1094495120471548039),(1635,1396179110363324438),(1636,16711966892),(1638,136904298914000),(1639,810742502202212376),(1640,1053941280395296874),(1643,927840490828922958),(1644,8486430115490425069607),(1645,8265123242997524987979),(1647,8633913996085943459883),(1649,9150422813660022513722),(1650,1008905284121591904),(1651,8117486230121823240336),(1657,1035926881885814886),(1658,1630433370859986986),(1659,9150620988537844391975),(1660,8966144560948835467414),(1666,6862873421734660751393),(1667,8634112112688173015079),(1668,747786514375139103323181146126),(1669,13356005718149585920047),(1670,12617900177),(1671,9150688561780017922200),(1672,12617883793),(1673,12322888959833724805134),(1674,122408351372412926619615298),(1675,15906685155),(1676,1187979),(1677,13893066897),(1679,3539072),(1680,11745312913),(1682,1914089222441812010),(1683,13577348630436500594705),(1684,187),(1686,123709555335313),(1688,125359426830481),(1689,125359426314385),(1690,8966135553199758000274),(1691,16979959953),(1692,2547840),(1693,206716307144807),(1699,9298122867041077305433),(1701,8043708236831480209423),(1703,1026944424863801489),(1706,76170370100764090078830625),(1709,136904500322512),(1715,170434436194342),(1719,584378731273512068515273982090),(1721,9298212957725321977899),(1725,7896044216647773003834)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404417 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5bc54b80290141 0x18322cbc29b02da 0xa622dac58303c6 0x2040108003081a) (w 0xd343e78a2d185a 0x14ec43b8bf906ae 0x139c27f850d138a 0xc0214cc3d310fa)) (q (w 0x306443b8b5d13e6 0x1fc45d980f30042 0x251c04083a70006 0xff4239849d0962) (w 0x277429f87cf1706 0x21cc1e98299082a 0x21f42da84b3058e 0x160c0f1829b19be))) (q (q (w 0x2a844a04299811a 0x160e34487e68a1b 0x16d614d868910dd 0xaa441e82db126d) (w 0x16e614c8039054a 0xa642dc86891ae5 0xbd45548c568533 0xbc51882df134e)) (q (w 0x76414d82990abe 0xa6634488ee83b3 0x2aea2afc69111ad 0x20122dcc94f1232) (w 0x1dfc3dd45c18d12 0x2e242f6c29b0816 0x17b22f9c8b1041a 0x17ce17a85f3011a)))) (q (q (q (w 0x29f45fc84b115a5 0x194e34488f88c1b 0xaa441e82db0bd9 0xbb42f9803904fa) (w 0x1874010427d8be6 0xd7e1af85ac85b7 0x151c11587790b55 0x1d3401045f38366)) (q (w 0x1a0e56b85c48c3b 0x1312345c69110f1 0x764113829b1256 0x1a2c12c82c1168a) (w 0x28c42628aa90042 0x89c37589ab0536 0xbd434181d90466 0x82346c21f04fa))) (q (q (w 0x7f41c8468f9552 0x9244e484ff1386 0x8cc14d8ab9055e 0x2d6c63a41fd83a2) (w 0x7f431f865b0a86 0x1a0c34681d1050a 0x87c50782f50b3a 0x1a2447f41fd84fa)) (q (w 0x2c740d582908723 0x201444380f30582 0x165c096836f0d12 0x1c7400182f7063e) (w 0x27644a0833f077e 0x14fc1e9844d10a6 0x159c32d86590a86 0xa642da821f0536))))) (q (q (q (q (w 0xe4401780390556 0x1bb44d286eb1356 0xb2c12481fb0e62 0x1bc413e88b1041a) (w 0x7f40ec8233044e 0xa3c0d58b1c889b 0xd82147c31f0522 0x12742a1853f120e)) (q (w 0xa3a2cec02f0072 0xc4c2ce800301e6 0x2a6c40288871642 0x16d414d82f90d12) (w 0xa3e1d985830532 0xa661de85ef0b59 0x76414c836f051d 0x17a42f9428f8722))) (q (q (w 0x185c0d9802118f6 0x25042f085510ca6 0x924165844d051e 0x1cc445881fb041a) (w 0x1bc455e89a515c6 0x8cc11386eb0dda 0xaac2da827d03b2 0xbd40fe83910072)) (q (w 0xafc09689da83fb 0x23c438e8b2112fe 0x26ac344823d07c2 0x25040fe82d303b2) (w 0x16d40d986530bc2 0x2132147c583005e 0x7642c1828f0dd6 0xa6617981fc851f)))) (q (q (q (w 0xd7a15fc6891641 0x13ec15f871d0be2 0x1054569860d07a6 0xaa445881a30432) (w 0x17844a0828f0532 0x7f40ec81b30ca6 0xe4401785b50072 0x151430182da851f)) (q (w 0x3cc2e04299880a 0xc14882bf8b6a 0xe414d8543093a 0x1bb44d2802f0b6a) (w 0xb2e14781d90456 0x2bca1afc2910b69 0x25bc29f87ab016a 0xafc001849d167a))) (q (q (w 0x2694165835f01d2 0xa6c147822b0dda 0xaac017803903b2 0x1a44672422b8072) (w 0x7f4176822a851f 0xe415d8a3083fb 0xb2e1428ab88457 0x821afc2a90455)) (q (w 0x12f465a8a1f161e 0x212455f8b0915ca 0x5bc0b8812d01d2 0x9f40ec829b06be) (w 0xd7e11581fd00ee 0x276427e81910a7d 0x6462f0827707e6 0x250404083fb0b05)))))) (q (q (q (q (q (w 0x7f403b8b690322 0x6461af81a30456 0x9de124824b051d 0xbc69b82a9051d) (w 0xbd4175828e86bf 0x16aa1c8c02f0552 0x226c2dc8abd0bd2 0x287c4a780210dd6)) (q (w 0x227c2f0855111aa 0x1a4448487d90102 0x7f413e81d9043e 0xd7c14d84c50abe) (w 0x8ac0c8802f157e 0x7445ad824c8323 0xb1c21a841483b3 0x846648a1e83fb))) (q (q (w 0x67c0d18ab88457 0x18f45b7427d834a 0xbac1738ab886bf 0x67c0d1883c886b) (w 0xf842cf444d834a 0x20411985db0ca6 0x201c174858305ea 0x250445885b50322)) (q (w 0x298a27dc1910bba 0x1c0400b833f06ae 0x176c29f85430bba 0x13ec0014017893a) (w 0x64414d844d002e 0xb1c29d8b7489f7 0x15842d8874b0cee 0xa6c1628635054a)))) (q (q (q (w 0x13ec2568216858b 0x343218ba6842f 0xb1410b82a90f56 0x13ec0fe8b130322) (w 0x19d41714217843e 0x85c2e78aef0a7e 0x13ec1638191043e 0xbac0ec82f4842f)) (q (w 0x13ec0fe821f042e 0x76428a89e483b3 0x13fc33b41d989f6 0x85e2b38565089a) (w 0x14fc5c189470679 0x13fc02481fd0966 0x1d02162c217058a 0x160c15980810e9e))) (q (q (w 0x105423983d3063a 0x140429f85410a1a 0x194c00b8003057e 0x7642ed8217058a) (w 0xe400bc1910536 0x85e17382f483b3 0x343a15fc51503b1 0x2cbc4ee867b15d6)) (q (w 0x69400b82bf0a7e 0x85c10f8bfd05ce 0x10d44c8421783b2 0xe414d8017042e) (w 0x19740ec4217802e 0x5e00b8217033a 0x2e0c18885cf0b99 0x270c28a854113ba))))) (q (q (q (q (w 0x5c13e8039132a 0x5e00b82ab0322 0x8201cc2a5051d 0x6841c841d992fa) (w 0xaa401c4217802e 0x85e00b82170073 0xe213ec0071765 0x5c01781910ba2)) (q (w 0xb1600b8038857f 0x18c15580e716e5 0x18fc62e83890016 0xbac3a5820d0cfa) (w 0xafc13e82c50342 0x64401785dd042e 0xbac01c4217802e 0x65a13ec017005e))) (q (q (w 0xe1c5cc80a11302 0xe41068c5d09aa 0x190428182770942 0xafc33c867d17ae) (w 0x177413e8a0f05ea 0x5c017821f042e 0x174451d42178322 0x5c017819105d6)) (q (w 0xbd41068c5c84ef 0x1e543a8826706c6 0x9dc26e840d1312 0x18d433e802109ce) (w 0xbac3a585d10c3e 0xa6c0018191098a 0xbc10b808d0d16 0x28c400b8039002e)))) (q (q (q (w 0x9141654017802e 0x5c00082f50486 0xa3a017ca310d02 0xaa415282f50486) (w 0xe601780170002 0xe41b4865b0d01 0x22c2017c2ed005e 0xbc00b80010e7a)) (q (w 0x216c6378be6802f 0xf845ac402f8536 0x22cc0038d4e8073 0x1faa0c8c49f1a5a) (w 0x2934439420d82ea 0x17ea10bc8871102 0x84c0674277802e 0x172439440cf842a))) (q (q (w 0x1f3a13ec01709e2 0x21cc57280810496 0x2b1a125c2df05d6 0x21cc04087cf1a22) (w 0x2592125c08d0496 0x5c50382590442 0xeac0408cd88443 0x2c745af80fc851f)) (q (w 0xafe0f183f90356 0x1f443f08d290f9e 0x20404180850fb6 0x9240fd80770466) (w 0xb1600b81a1005e 0x222403b82bf10e5 0x1e403e88a71142 0xb1469480170fa6))))))) (q (q (q (q (q (q (w 0xbc12481fb0466 0x34e414840798342 0x176c147817101d2 0x684017807900ee) (w 0x1e600b829b0492 0x5c409680e90441 0x335a03ec07702de 0x10840104221854a)) (q (w 0xb1631c8020857f 0x82165c63d0041 0x186401042df8c2e 0xcf630d802085c7) (w 0x15321c4c54f0041 0x17f413743918bfa 0x10862fe842c84df 0x7ba0dec0170379))) (q (q (w 0x5c32a41ef802e 0x10d600b8656885b 0x82226c0170ca1 0x17f4215441d883a) (w 0x10be2fe842e8857 0x17e2212c4250041 0x5c33744c5802e 0x13ee00b85f689bb)) (q (w 0xa5a134c01704d1 0x5c3364297802e 0x9ae13580208a07 0x154a286cadf0041) (w 0x2c14010453b8bfa 0x153e3dc80208a9b 0x11b22a9c017162d 0x2ecc010446d802e)))) (q (q (q (w 0x133600b84cc8abf 0x30b22b2c7bd0041 0x5c07d45678bfa 0x133e00b84ce81f7) (w 0x13422c1c0171a3d 0x5c26944d1802e 0x146e00b851a89a7 0x82101c0170405)) (q (w 0x2d4c010459d95fe 0x16c648380208b3f 0x2d0a2dac5fd1821 0x20cc01045b98bfa) (w 0xdf62fe837c8b83 0x28322f4c0170f85 0x6e401045ef8bfa 0x168e2d180208373))) (q (q (w 0x15fa13fc27f0041 0x17f45f4457f802e 0x135e2fe84d68be3 0x822e9c0170ba5) (w 0x5c30745f3904a 0x10ce00b84328bef 0x822fcca1f0041 0x17f45e445fb9716)) (q (w 0x183663b80208c07 0x82307ccbf0041 0x17f46584617997a 0x186e2fe8cb28c33) (w 0x8231acbd70041 0x5c4f846398dca 0x18fe00b87288c7b 0x1d82320c9ed0041))))) (q (q (q (q (w 0x33e40104651802e 0x195600b8bb88ca7 0x8232bc0170f01 0x5c1fc46599a6a) (w 0x19b600b871287f3 0x109a337c0170d85 0x5c2934427802e 0x19d600b87b68a4f)) (q (w 0xa5233bc0170fe9 0x5c40d42958bfa 0x19162fe86448cf3 0x18ca200c4010041) (w 0x5c31d4633802e 0x1a0600b87be8c77 0xa72341c5fd121d 0x17f40eb429d8bfa))) (q (q (w 0x14ae295802083af 0x1bba003c0070041 0x7b40104689802e 0x1a2e36d802083db) (w 0x82108c0170421 0x5c14f457b8af6 0xf162fe83c4853f 0x821c5c5fd0715)) (q (w 0x5c417468d973a 0x185630a80208d23 0x20d220fc41f0041 0x5c12046a5802e) (w 0x1ab600b87b28483 0x1f22361c0170ded 0x5c56646d9802e 0x1b9600b8a4e8db7)))) (q (q (q (w 0x1bb600b85fd146d 0xa32377c0171605 0x17f4020428d8bfa 0x17d62fe85f48083) (w 0x1cd2378ca030041 0x5c54146f7802e 0x1c0650a80208dfb 0x2542389c5fd14dd)) (q (w 0x88c010471b802e 0x1c7659980208447 0x82391cb770041 0x5c07e407f80fe) (w 0x1ca600b8c0c81fb 0x2de239acb370041 0x1c1c0104741802e 0x99613280208e0f))) (q (q (w 0x2db2144c0170511 0x5c16c474b802e 0x169e00b85a685b3 0x4221cac5fd0729) (w 0x86c0104109802e 0x1d3656e80208437 0x189a24cc4990041 0x5c11c4627802e)) (q (w 0xfbe1f780208473 0x823a7c0171735 0x19ac01047619266 0x1dd65c980208cd7) (w 0x2e323bcc0171651 0x5c072477f802e 0x58e00b816281cb 0xd8219fc33f0041)))))) (q (q (q (q (q (w 0x8d401043618bfa 0xede00b83b6846b 0x11620f2c01703c9 0xd240104017802e) (w 0xd7e1af80208693 0x353a010c1910041 0x32442104191972a 0x17f65e089ea88b3)) (q (w 0x1e0610185471a49 0x1b0e43986c310ed 0x21fa3cac9fd09b9 0x80a3ccc8810ba6) (w 0x9e437b479b8ef6 0x160c35382550182 0x9e62c48c7a8183 0x220443f8abb10ad))) (q (q (w 0x1ece30989748f47 0x1ed643c882b10e5 0x3f23dbc25908d9 0x187c26747b984b2) (w 0xb432447bd85c6 0x1f323dfc46902e2 0x21843a786490c26 0x11cc24d84a30fde)) (q (w 0x21b422e886e8f87 0x11cc24e85110f93 0x265c29085248fa3 0x1f32290c51b0ea2) (w 0x11c434180270e9e 0x148443684a50fde 0x1f4443086490026 0xc441d6813910be)))) (q (q (q (w 0x216c096880b10c6 0x2194489847309ce 0x1f0c26b87bf088e 0xeb626b885b0f7e) (w 0xeb4001829f0e41 0x31f21d6c4e7025a 0x20ac42d4447860a 0xe9c25885ee894b)) (q (w 0x12bc3b38b4b0d3e 0x13bc18143a790ca 0x3e431386c504ce 0x104c53c801d0186) (w 0x202c431840d0602 0x127c001811910b2 0x1d443a18b4b071e 0x216c26887930a36))) (q (q (w 0x1c1425787671186 0x21bc65d844d0b22 0x11cc07d879f074e 0x30e258886d10ca) (w 0x137c0af80d10855 0xea4061885f0272 0x12a43b3869f073a 0x219424f84af1696)) (q (w 0xc441d482868187 0x154059807481a3 0x57c0b0816b0432 0x2f84549885a80eb) (w 0x1d40968649086e 0xc6c00e80e901da 0x10343a18751022a 0x125422580030a36))))) (q (q (q (q (w 0x202c431830b0862 0x32442f87ef08e6 0x762a088650186 0xc0403ac9e709a1) (w 0x3a408880030167 0x219c2c383c481db 0x1a0c00185e904ee 0xac0168001047a)) (q (w 0x1f341e981710136 0x744ec885b0d5e 0x217c32480ed0a82 0x34423988650192) (w 0x21944ee8541003a 0x356c3e4401d8186 0x219400e89130a2a 0x2abc267401d88e6))) (q (q (w 0xbd2015c47305da 0x11ba061c2a903a6 0x4144328913069a 0x295c68c89ea81db) (w 0x178442d40f98c26 0x1bec4338c210433 0xa94436848d0603 0x1f3417682f518de)) (q (w 0x21821d3c4e702ea 0xe9e3f783a70a2a 0x1922209cd37109d 0x219c08284a31656) (w 0x254c22b80031316 0xbd4436823307da 0xe9c27382ed0556 0x14544308865184e)))) (q (q (q (w 0x300c07089ea8863 0x3464081444d94a6 0x11364328c27089a 0x2e5c08081531805) (w 0x11364328c27089a 0x43e5cb808f021d 0x5ac05c80690205 0x1a404489ca80d3)) (q (w 0x1134489810f0c92 0x1f344328c27007e 0x31ba01fc3a70862 0xfc17682f512b2) (w 0xa14094865c80d3 0x14fc33d8bb70cb6 0x2724427410f85da 0x43c430416b8fde))) (q (q (w 0x1f3401f816b02ea 0x2ba433d410f80d2 0xe9e17689dd0a7e 0xe9c430817502d5) (w 0x1f3401f8865021e 0x23c4f5403f80d2 0x36417140698112 0x43e0e884bc81b3)) (q (w 0x213a0b5c807109d 0xdac12043a796c6 0x176c43442418b7e 0x904226c8670863) (w 0x20ec040823d08ae 0xaac427886d0e7a 0x21bc1ff850110be 0xf4c0b587cd007e)))))))) (q (q (q (q (q (q (q (w 0x40a120c85b074e 0x22fc0958a4b0132 0xe9401f840306b2 0x90440c88651226) (w 0x9061d3816b10ca 0x27aa1acc5131761 0xe964ab864913fe 0x9d422643ff94aa)) (q (w 0xb7442b84038dfa 0x262c03b805502ba 0x322409a89a91076 0xffc42d803f10de) (w 0x12d2226c16b0f9a 0x287415583ad000e 0x2bf401188bf0256 0x40c4f5816d02e2))) (q (q (w 0xd6452a83ff089a 0xfc43283a70482 0x1acc59580028047 0x29d422b886110ce) (w 0x4a4119886d0a7e 0x27ac0b582f50556 0x8c0a9815101c2 0x217c01f886f02da)) (q (w 0x5b2081c10315fa 0x8c08181350246 0x8e01180e1074a 0xb8a070c8650d3d) (w 0x141c41d4103849e 0x2d342ed85e310d2 0x2d24174885f10ae 0xfc43782f50192)))) (q (q (q (w 0xfdc42d8bf90896 0x80c3bd80fb0f3e 0x15044328a5d07f6 0x56c4c8412b98de) (w 0x12b41ae8c6f017a 0x219409587671226 0x1ec426e40bd8046 0xcec07d84cf0bfe)) (q (w 0x216440584e70ece 0x11cc01f886f10ca 0x26ea095c86d038a 0xfc43788170862) (w 0x5463d8879f0f0a 0x54e2a083d308e6 0x1e34570896b14e1 0x26ec2ed88690b7e))) (q (q (w 0x1ec40a984f109de 0x202c43187850f3e 0x32442f847310b2 0x71401f886f10ca) (w 0x3ec2a083d310da 0xb7415488570256 0x1f3417a82d303a6 0xfc3d0886e8257)) (q (w 0x139c3ca86ea82a7 0xf4c054854112c2 0xfc43785bf02a6 0x1e142ff84fa82a7) (w 0x115c2c480fb07d6 0x21a42ed88670e0a 0x91442b883b02a6 0xb4c0e982dd038a))))) (q (q (q (q (w 0x2164405886d1322 0x8cc01f886f08e6 0x8c05e87cd0256 0x56e2ed886682a7) (w 0x215c41d802f0805 0x2a8c25e8137048a 0x1d9c00180cf01a2 0x356c24e84a709fa)) (q (w 0x1f340958153095a 0xfc4378865017a 0x16d4373402f8046 0x1bf2095c543017b) (w 0x1cf4001883b00f2 0x140456880071546 0xfec29f8b4f0f9a 0x219409585db10ce))) (q (q (w 0xaa425e82150426 0x2bda095c03f005e 0x1d9c4fe872906ae 0x2b8429f878709ce) (w 0xf0c551415387a6 0x8cc437812b10d2 0x12f410a8213169e 0x34c43e6803f0552)) (q (w 0x165a095c02f10ca 0x5643a48245000e 0xfcc4c882d303a6 0x21b427387670a02) (w 0x4ac698853f0a86 0x8c01f886f10ca 0x3ec0a8412b805e 0xb4c3a48007183e)))) (q (q (q (w 0x14041e983f305ea 0x14fc2a184e70ece 0x8c01f886f10ca 0x30c095802f10da) (w 0x8dc570402f8256 0x13745aa852f0257 0x176c2c885ff10d2 0x133c3c287b10ef6)) (q (w 0x3ec101845d0d02 0x1bec43385e31076 0x30f443788591016 0x714169886d01f2) (w 0x264416e885703a6 0x5d43e68c6f0186 0x8c3f7802f10c2 0x30e588802f807e))) (q (q (w 0x14042dc8c1f08b9 0x219429f85430ece 0x21b4011803f10de 0x54600e802f054a) (w 0x21840acc48d08b9 0x21bc152886d02a2 0xbc01187ef007e 0x21bc276830082a3)) (q (w 0x21b407c8c3d007e 0x5d43e6802f054a 0x5ae43080230fde 0x4e452580b102b9) (w 0x5740b5885e82bb 0x30c3e682e50506 0x8c3f7886102ea 0x77443440c3805e)))))) (q (q (q (q (q (w 0x1bcc0dd85db0d56 0x160c36b88670b26 0x1b3436786fb0d02 0x3e40bd883b183e) (w 0x202c43180a3048e 0x8cc29482730046 0x30c01782a510da 0x9ec0a885fa8047)) (q (w 0xb8a07cc02f050a 0x3e463a8c7305c2 0x8c0718ce70a1e 0x9ec1428283176e) (w 0x6840ce886505ca 0x2c440618151005e 0x30c43280c9005e 0x1cbc09b88bc8047))) (q (q (w 0x21946988bf90896 0x30e07d8c78805f 0x217a071c50702ad 0x176c43480e30c3a) (w 0x21bc3b7877b0186 0x215c42d801d10ca 0x3e6176870681c7 0x2fe41fb802f01c6)) (q (w 0xfec6998c1f06aa 0x2194698801d14ba 0xf0461481f2805f 0x103c07480f113f6) (w 0x2c9c18e86a5080e 0x1cc43f7880b10c6 0x219c28d87510e86 0x5462ee885a81c7)))) (q (q (q (w 0xc60f85db01c6 0x118c421885a82bb 0x574434841b071a 0x140442f851510de) (w 0x150427389230676 0x29741fd8bcf005e 0x15ea0b5c8651a66 0x4b420d872f011e)) (q (w 0x307c07189ef0bc6 0x21a428d87510006 0xcec280885f02ba 0xbc2a084e71246) (w 0x215c6998a5d07f6 0x2194698801d02d6 0x1141c6846281c7 0x217c0ae80e310b6))) (q (q (w 0x139c280833b06ba 0x34c401785411246 0x34cc52e83fb179e 0xb742f9402f90ca) (w 0x5b450080e90166 0xecc3978137013a 0x97c0988650808b 0x37c35d86f50d26)) (q (w 0x48408e862d006a 0x8c42c880b099e 0x47201ac0fb0d92 0xb5c0c986c101be) (w 0x101c207803505aa 0x218c05980370636 0x3ec36480231016 0x192201ac51b0e86))))) (q (q (q (q (w 0xd4074816d1526 0x307c00187ef10da 0x7407c89d8806f 0xdc43783690652) (w 0x1f34432804510ae 0xde60f8003005e 0xdc42f88650191 0x116638853e806f)) (q (w 0x1d9c28983f318e5 0x219401b8045808a 0xf4c11e8456806f 0x1f342ef883b0a82) (w 0x38e433886d005e 0x2c8c03b83650781 0x3c4398874302e2 0xc74352851b01d2))) (q (q (w 0x1d9c656833b0006 0x1fbc432880b10c6 0x219c071885f08e6 0x38e01b885b0bb6) (w 0x3c604085df1075 0x146c39883e10e19 0xbc3e6885f01c6 0x2194064803710b6)) (q (w 0xc3a1868481c7 0x3a432481110a36 0x20441d817102de 0x1f3423980e300ee) (w 0xde01b885b005e 0x4440018c1f0069 0x5c40b780e90c92 0x1f3403b872f10ae)))) (q (q (q (w 0x140442f886d005e 0x1fbc29f836910de 0x307c2ed80c2806b 0x38c2dc800681c7) (w 0xf4c28d87310e1a 0x1d9c1f9850110be 0xd42a188650a7e 0x1c3437e815a806b)) (q (w 0x27aa07cc85b01c7 0x2c7c644815b82d2 0x57603b80811076 0x1cc4076800301f2) (w 0x217c42d851b006a 0x1d9c28083d307e6 0x1f34432853f0a86 0x176c3864035805e))) (q (q (w 0x146c37e873110ce 0x216c0ae80c910be 0x38400188c307a6 0x2d2c257849f0a26) (w 0x1f344328035006e 0x2f6c1594035805e 0x1ec0b880e90636 0x1cc43a180e300ee)) (q (w 0x4c40588630a36 0x2a8c14380030c92 0x244c27e838f0752 0x12c424e8aef094e) (w 0xf4c01787cd08e6 0x32442f80351ab6 0x178c41d403790ca 0x176c4348153047a))))))) (q (q (q (q (q (q (w 0xda4437802f0f9a 0xd401b88651ab6 0x1bf4078886880f7 0x1ec43340e18db2) (w 0x2b44003800301c2 0xdc29f850f1546 0x356c1e980c910be 0xbc3e68865006a)) (q (w 0x741b480bc805f 0x219401a8d5b005e 0x356c27e89b6805f 0xde2808006806b) (w 0x264433e85cf1695 0x1454176853f0576 0x2f627682f080f7 0x19da070c0810cdd))) (q (q (w 0x2e4446a40e3825a 0xa7c5a2846c81db 0xfc3f882590fee 0x3c63fd82cf0536) (w 0x11b4059825910ed 0x54e682887881f3 0x3e4663847d10f1 0xfc07985830dfe)) (q (w 0x4ec078829b011a 0x3c627385150a16 0x2e4013835d08cd 0x11b40748ae6804f) (w 0x277c167881104b2 0x108428c8d190c26 0x3e6285851714ae 0x5c40aec98f1361)))) (q (q (q (w 0x2ffc0ae41699516 0x146428a816915ce 0x142c28b8a570842 0x3c414d803f01f2) (w 0x1fec0ba87dc82bb 0xb0c01d416b91a6 0x57409a89a900aa 0x145452b80f902d6)) (q (w 0xa6c01f82ed01e2 0x3c608589a0807f 0x106207cc3910b09 0x354329415d8cc2) (w 0x35613f84810a56 0x2bac436806110c1 0x187c01184731886 0x2cb42a888650c2e))) (q (q (w 0x5ae15f84e109ce 0x8c1ee8af904d1 0x5ec017886082f7 0x16c40dc831310b6) (w 0xc44273836302d6 0x1534270850d165a 0x5ae4328551057e 0x219406a82bf1509)) (q (w 0x27ac0a7816a82f7 0x2cb4621860f0d16 0x354240826b057e 0x53406a414f90ca) (w 0x142c2a7416b90ca 0x5ac2ce82bf029e 0xf742a9414f82f6 0x216c2a8840110c2))))) (q (q (q (q (w 0x2bb4189832f066a 0xafc432802308e2 0x11cc0f68363029e 0x18c09e81110c1e) (w 0x4f615f81ed09c2 0x4f2081c61f0205 0x1c6a0b5c8651446 0x1e9443084e70046)) (q (w 0x4f40b584a30942 0x42c0c6416b90ca 0x5ac2f0862e82f7 0x52c4f5416b829e) (w 0x5ac3a6860f01a6 0x14341c3817a833b 0x1d34307814f033a 0xcb4511417b82d6))) (q (q (w 0x5ac2d8814f0aa2 0x4f60bd813d10ca 0x17842df878110cd 0x20ec2ee886919be) (w 0xde4284875310de 0x16a40f38372829f 0x17844338b870f02 0xc4421f8a8510ae)) (q (w 0x177443485bf0982 0x134c55e84e710ca 0x13cc1f38a0b0d42 0x8c2bf8845072e) (w 0x7443083b308e6 0x16a20b5c85910c6 0x219c5c38781148e 0x282c35085bf10d2)))) (q (q (q (w 0x2164431833b0bc2 0x17740b5886910b6 0x2af42bf839710b6 0x217c42284f309a6) (w 0x11cc00e88610f06 0x8c2bf83dd0046 0x5ae00e886108e6 0x5ee00e83dd10c1)) (q (w 0x74430857f0432 0x5420cec02308e6 0x74430857f02f6 0x17da0a8c02308e6) (w 0x5920dcc409087a 0x6e46238715081a 0x218c1f38151170e 0x15fc422839710b2))) (q (q (w 0x7443084730046 0xc32684d10f26 0x6740b588651886 0x5961a2831882a3) (w 0x6e40b2845d188d 0x21644318867170e 0x8c2bf8845072e 0x2b8c00e886108e6)) (q (w 0xaa0b2c86d09a2 0x544436884509ce 0x74430878310de 0xae011847310be) (w 0xecc10c85dd02c9 0x5960a8802b0982 0x6744338acb09c1 0x2494001816510b6)))))) (q (q (q (q (q (w 0x218442284e710ca 0x279c0118473003a 0x596015813909a2 0x29dc2308a870bf9) (w 0x12e452b8a4b02da 0x544273813902ca 0x21840118473108a 0x1732015c02b003a)) (q (w 0xac54a85190742 0x104c223415190de 0x1f320b2c02b003a 0x5962bf816507da) (w 0x74430802308e6 0x1e4c261833082d7 0x134435683e909d2 0x218c5c3857f108a))) (q (q (w 0x6e6434802310b2 0x2040de8a270e19 0x6e42f0885b07be 0x49c41d802319be) (w 0x49e326886f071e 0x337c0ce8b870d59 0xac1b1837b10d2 0x337c3c0419d9076)) (q (w 0x219c2de85cf10d2 0x216c0ce85e10762 0x1f3403883d302f6 0x217c0b58473024e) (w 0x20ec437851902a2 0x15fc00e88610056 0x74430802308e6 0x146432d8ad480e3)))) (q (q (q (w 0x594015886f00e2 0x2184011847310de 0x53c2524071803a 0x1e0c42f86610056) (w 0x2184239802300e2 0x49e4e68071803a 0x49c6448a570bf9 0x1df40ad412780e2)) (q (w 0x12dc2bf8c89163e 0x21840118473024e 0xac1858305003a 0x218200ec071043e) (w 0xae011885b1056 0x1ed2038c79309a1 0x227a093c8791af6 0x28f43ec414f989e))) (q (q (w 0x56e2ea88da82a3 0x20420b2c40d0ded 0x1bda0b5c1470296 0x103433b829f0cca) (w 0x27f4269417b84b2 0x16fc3c0419d95b6 0x6ee24f8c228373 0x69438088550d8d)) (q (w 0x64c062869a83db 0x18a416b81e70c16 0x20340ce81b90a8e 0x96444888230aae) (w 0x13443c9829b10ca 0x27840a48b0a818b 0xc341848c411426 0x6bc0624149861e))))) (q (q (q (q (w 0x297c66389d301de 0x228c30d82ab0ff6 0x21942768843101a 0x1bfc0f6887d1072) (w 0x68c69481130b06 0x3160cf81a50536 0x3144628b31198d 0x21f443285830dfe)) (q (w 0x31614d8d2903da 0x13b40748afd1189 0x68c41c8c2108da 0x9640cf8113034a) (w 0x21f414d886503da 0x6e605a84731a52 0x23940dc85dd1145 0x176c47041b9818a))) (q (q (w 0x186407d879f1a76 0x31447281b911da 0x44c14d8d2903da 0x2c2414d81ec818b) (w 0x44e0cf81a50346 0x219404f860502e1 0x68c584887d0226 0x160c37f819f034a)) (q (w 0x1a2467941b98536 0x42f081e300fa 0x44c43e88e50372 0x67c0d28b090bba) (w 0x44e14d88650346 0x19a20dcc0910ff5 0x23b42c4859b07a6 0x239408988390b32)))) (q (q (q (w 0xa6c06288d30bba 0x67c0d185e119e6 0x11cc31d41f3834a 0x84e2cd83d30a86) (w 0x239408988390b12 0x33cc06288d30bba 0x6940cf81a30bc2 0x44c4cf81b88227)) (q (w 0x33cc0d981f31412 0x1bfc2f280010bc2 0x68c0cf81a50b06 0x2822089c29b10ca) (w 0xabc148859901e6 0x21940d1819f034a 0x1fec14d80c511a6 0xc4c35888b48373))) (q (q (w 0x3a42c48a39140a 0x2b8c0dc8291133e 0x228c2c184d10dfe 0x443281b30226) (w 0x7ce14d80c511a6 0x86614d8d2903d9 0x3cc0d489490565 0x1fec0dc8a0908e6)) (q (w 0x23b44cf8599016a 0x68c0cf8561034a 0x234c14d88650ac6 0x5143ee40b5818a) (w 0x69458481491072 0x44c45181a3033e 0x258439d8656828b 0x21f40f6807d04b2))))))))) (q (q (q (q (q (q (q (q (w 0xa6c2c186f310ca 0x5240a282ae8293 0x1bfc4f380b50c9a 0x40d2858309a2) (w 0x7cc47085db11ca 0x178c05ac19f0536 0x8c416e81f8828b 0x2d40d182471a1a)) (q (w 0x28942398a588293 0x1f741fe8a9b0a86 0x14019802d0292 0xc341848313066e) (w 0x166447685890b42 0x51467980c511a6 0x67c0d181131146 0x11cc3404033834a))) (q (q (w 0xc3418483fd0a86 0x314469859911da 0x1640e141498226 0x41c09289e10116) (w 0x91c15786b101fe 0xc242c480330292 0x2d414d830f061a 0x314469859911da)) (q (w 0x67c0d1814519e6 0x177c4724033834a 0x261a019c0b50066 0xabc019805980ee) (w 0x166414d819f034a 0xaca019c0c511a6 0x4fc2a18473023e 0x13444f380b50faa)))) (q (q (q (w 0x33cc68983d3063a 0x6940d18a09028a 0x80c4cc88a3033e 0x44c01980c511a6) (w 0x3a423986a48117 0xc241fe81710a86 0x228c06288d3061a 0x33cc0198a090226)) (q (w 0x6940cf81a3028a 0x2312045c08b00ee 0x19dc48f887d029a 0x3484647812d01d2) (w 0x279c50488a310ca 0xa6c089803309a2 0x67c0d1814519e6 0x34341698219034a))) (q (q (w 0x27aa019c0b50116 0xa403b86890536 0x33ca045c8090132 0x1cdc0f1808b0bc2) (w 0x6541688ae50bba 0x27040c481970332 0x35c01480991012 0x2d6177851a8117)) (q (w 0x275c0fb81a104dd 0x184448240c58be2 0xc2c220884a81ff 0x33dc23d85b2820f) (w 0x1bfc18d89f90526 0x146c2c1824f0e86 0x193c00085510b3e 0xc2f285e10bba))))) (q (q (q (q (w 0x9646044113860e 0x1c5c408854709a2 0x4964f5811f8e6e 0x5161e887af0719) (w 0x230c2a1844113b1 0x252c4ec41498066 0x2bd43c7419f8066 0x45c4c185430a82)) (q (w 0x150a0d1c03301ae 0x5120d2c19f08c2 0x5161e8853d09aa 0x1e3c21f84d50f11) (w 0x27401883d1028a 0x35c0d281a3000a 0xa6c2ee8033033e 0x67e221864e828b))) (q (q (w 0x68e18583790851 0x2742ee8a4b0719 0x35c08b8a970346 0x275c08f41a58536) (w 0x17843af85e513d6 0x101415f838309b6 0x6e6088829b01ae 0x19f410d8a6716c1)) (q (w 0x2ce426889af1242 0xb7c1cf83a10c3e 0x6540c6838d151e 0x1014078875f0d52) (w 0x4441b1814501ae 0x8720e1c1b908c2 0x159c0e181ed8132 0x6940dc846108ca)))) (q (q (q (w 0x7b60f6838c8387 0x6940dc81c30616 0x66434641a58bba 0xe142178197032a) (w 0x41408080d70702 0x7b20dcc033034a 0x35c0d281050346 0xaac0f541b98372)) (q (w 0x65c0ca81990dca 0x6e41c184db1362 0x69408281010006 0xa6c0a280d701d2) (w 0x6e6045816e834b 0x6e20e1c25914f1 0x178419c41b98272 0x11940188429060e))) (q (q (w 0x13420f6c1b901ae 0x1c5c0f9c1b30d46 0xa6c06b80e913d6 0x7de2f085e50002) (w 0x44e21484430225 0x3a455881f70222 0xa6c0a280d7080a 0x26ba0fbc1b90f96)) (q (w 0x2ac40788a8f017a 0x2fc42178111028a 0x110418587130bba 0x35c0dc81f70842) (w 0x264062812483f3 0x7e41e983d102ce 0xa6c20285e10bba 0x4440d281ed0bca)))))) (q (q (q (q (q (w 0x35c0dc81f7085e 0x10ac2228106818b 0x31404a8167131e 0x41e06b81451362) (w 0x2c62092c4db02dd 0x444078898f032a 0xc141d181a3020a 0xf340b78063071a)) (q (w 0x1774062814501ae 0xce4183842880c7 0x68e06b84650062 0x41c4e0898f0cb1) (w 0x17742f08551018a 0x35c01489d1012a 0xf4404c81450766 0x18e2f080630346))) (q (q (w 0xa045c1670115 0xf441898465016a 0xa6c20280e90116 0x22c1e681248117) (w 0x67c1f8406380c6 0x44a045c03307ea 0x1832083c405085e 0x66408f808b0cba)) (q (w 0x4dc3af80f1131e 0x41c0828111026a 0xf240b781b90f96 0x17842ee855100c6) (w 0x51414d80c50046 0x18e074840501ae 0x1a045c03318a1 0xcc52e40c58842)))) (q (q (q (w 0x160c147895e820f 0xcc4de411387f2 0x5160198afa824b 0x3a0cfc03315d5) (w 0xcc006400f8066 0x68e0198c42801b 0xf6a0d2c033058d 0xcc41b41b98066)) (q (w 0x7de01989c283db 0x2b9a0fcc0331785 0xcc6a742198066 0x9060198d5a843b) (w 0x190a12fc0331a65 0xcc117426b8066 0x9fe0198af4845f 0x1d9a141c0331959))) (q (q (w 0xcc346428f8066 0xb1e01986bc8567 0x31ca167c0331a61 0xcc20f42d18066) (w 0xc0601989be85df 0x17d20c3c033030d 0xcc25943058066 0xc2601986f0860f)) (q (w 0x88a004c0330011 0xcc1fd42238066 0xc36019869e8617 0xfba187c0331185) (w 0xcc33543118066 0xca601984148633 0x7f211ac0330469 0xcc0c841fd8066))))) (q (q (q (q (w 0x8601980208323 0x342196c033067d 0xcc06440d18066 0xcbe01989b68193) (w 0x1ea01ac0330069 0xcc022407b8066 0x35601980d4808b 0x1d2a019c0330f49)) (q (w 0x336a198c2d3025a 0x24c32589b1151a 0x1cc403b80970136 0x25e44f88d70a36) (w 0x331c2fd812f1041 0x3a420586f905a6 0x87c0b88b1105ea 0x13444d2829b10c2))) (q (q (w 0x2372097c8d710f2 0xf0c66387bb0c72 0x5c444f80e901a6 0xa6c43085e50aaa) (w 0x26943ec8ce510f2 0x8cc12282470486 0x4be46b812f09a2 0x4bc04bc09f012d)) (q (w 0x25c0b7409f826e 0x139c10d4097813e 0x40f186ac813f 0x4be43882fd05f2) (w 0x1c417d82fd1549 0x86e49f820280e3 0x90e17e82f71521 0x9161e98049111d)))) (q (q (q (w 0x22542ed82431125 0x1cb455e8ae3168e 0xcd617e82f90e56 0x177444a879b168d) (w 0x223219bc2fd05f2 0x4b40a684e70422 0x223c1e9816f0a82 0xf0448683bb00ee)) (q (w 0xbdc19a83371112 0x226219ac2fb05f2 0xcd641f8335011a 0x1d441e08b7106a5) (w 0x2234101851b1332 0xcde17d82f905ee 0x24341dd82451131 0x1dcc49f87310ede))) (q (q (w 0x3541c488930486 0xa2c17c82f7066e 0xcd40978895107e 0x1c619a887100e2) (w 0xeec2398b85111d 0x279c4cc8115121a 0xbe417b84d10406 0x1c6038888b05f6)) (q (w 0x225403885dd1111 0x1794038c335025e 0x17ac2ef8a18822b 0x26643bd85730776) (w 0xbdc268820315c6 0x222403882fd05f2 0x1c42f18893022a 0x1c414d885880e3))))))) (q (q (q (q (q (q (w 0xc4c202846880e3 0x26ba08ac5730c16 0x1e42097c1110216 0x133c14a8c210bc2) (w 0xb542554243891a 0x1fc440287e90e92 0x702121c0710486 0x4ec0e0ca570c26)) (q (w 0xa6c0118259099a 0x221440181750fca 0x295c5bd42438486 0x83e107826a848b) (w 0x1c427584e90c61 0xa56597819e8517 0x1c404280830d25 0xbde6bd88788107))) (q (q (w 0x1c3a17cc5890869 0x99c1a980470a6e 0x11fc23b89fb0caa 0x1d12023c071081a) (w 0x124c1e083530f16 0x20a2133c07113f6 0xbee0bf81850af2 0x15d217ecb07116d)) (q (w 0x11f40de421b8436 0xcd6050816e837b 0x24219bc4af051d 0xcdc18743398366) (w 0x14442a0430f865e 0x1c40c0433785a2 0xcfe03887ac8303 0x1a721a2c0710d35)))) (q (q (q (w 0x1c40f4435380e2 0xd560388c4683d3 0x1c52181c0710605 0x1c4505435780e2) (w 0xd76038871886b3 0x1a5a1b9c0710d25 0x1c4299437980e2 0xe06038873886f7)) (q (w 0x21021c1c0710bfd 0x1c468a438580e2 0xe260388b1c870f 0x29fa1c7c0711299) (w 0x1c442e439180e2 0xe8603889b8873f 0xb62144c0710511 0x1c408442d980e2))) (q (q (w 0x1c603882388213 0x11b211cc11102d9 0x74a081c4cf0206 0xa6c3dd41d38536) (w 0x31606282e08747 0x191a170c29b1321 0x68406743a58066 0x2e005803a819f)) (q (w 0x1f3201dc25d01f9 0x138212ec861131a 0x1cc428d43a7857e 0x14dc1d043ad9482) (w 0xe8607a845506f6 0x11b428d86010e49 0x13ea1d8c0f3099e 0x3ec1fc87850ada))))) (q (q (q (q (w 0xed61b783b48793 0xf363ef81750ff9 0x18d434785d10445 0x88e0e882ed054a) (w 0x254a106c20d0021 0xdcc34c43db87be 0x1fdc2768c2087d3 0xb9409f43eb900a)) (q (w 0x3943c043ef85d2 0xef41c982f087e3 0xe4e28d873107aa 0x21121f9c38f0989) (w 0x308440a43f58906 0xa5c3048d190c26 0x13b440e43f794ae 0x1c0c68c8613135e))) (q (q (w 0x7043f243fb94ae 0x5d41fd83f7091a 0x6321ffc0fb0eb2 0x34a427280d500be) (w 0xa6c09c8a4b14ee 0xffc200ca21057e 0xb8c20080c487ff 0xe8c38382cb0976)) (q (w 0x295c04682ed0cba 0x12ec32e42cb87fe 0x133a01fc03f07ff 0x100e3f28603091a) (w 0x34640e08159135d 0x295c01f84030c26 0x40a0acc2cb02ea 0x3a4031848d0f6e)))) (q (q (q (w 0x184c5ab81c11022 0x7065588a571a36 0xb2e008898f1525 0x5d452b8ab10382) (w 0x5660ac829b0046 0x16fc38b83c90eed 0x334441c85e103c6 0x41248233001a)) (q (w 0xb14171400d848e 0x362ee81d9001a 0x3417a81550085 0x42c1d182a90f6e) (w 0x2d5c0b780e900c6 0x3615880950c26 0x10e52b8ab10595 0x184c00689b502dd))) (q (q (w 0xa6c0118043012a 0x2dfa021c15902ea 0x201c1358ae5026e 0x5560ac82a9054a) (w 0x2c617a80b1089d 0x6c40d582050711 0xae426e8291044e 0x1ec437986ff0262)) (q (w 0x3ec2c1846d00e2 0x1edc200881d07f6 0x2c416982ed135e 0x348407480770002) (w 0x1c2c152816d02de 0x2c63098a571a32 0xb6c3db811b07ed 0xa6c0118211080a)))))) (q (q (q (q (q (w 0x31aa08dc0fb0eb2 0x76617682f50466 0x207408d852d07f6 0x32d4058812d0272) (w 0x201c68c81ed19ae 0xa6c01182a514ae 0xaa4309804302ea 0x263a08dc15902aa)) (q (w 0x11aa0aac1711352 0x113c20e849702ce 0x4fc17a8215019e 0xaa452b82a507de) (w 0xaa41f740cf800e 0x83402d81ed8016 0x295c15280cf0d06 0x56408d804302aa))) (q (q (w 0x7b4106404382ea 0x295c021813914ee 0x5640ba811b054a 0x33e20282108087) (w 0x46e142827b05c5 0xfc6aa8d290485 0x2c154808a807f 0xa94341820d00b6)) (q (w 0x295c29483cb007e 0xfe02183d902aa 0x834174805b0015 0x295c15487a7199e) (w 0x10c15283d902aa 0x2ac404e820c82b3 0x1cc0fc820c83db 0x125c0d180e7171e)))) (q (q (q (w 0xfc00382a502b2 0x5540f685290796 0x39e02183d914ae 0x16c5c78ac108cd) (w 0xefc106831300aa 0x146c23987310f4e 0xf7c07383ff07d6 0xfc0f687f3000e)) (q (w 0xf643e3815500ee 0x14a402183cb14ae 0x10e52b87b2807f 0x2ac40788a931361) (w 0xb0c00540e794ae 0x5b40b780f100aa 0x1c1ff415585da 0x23542ed86830d1e))) (q (q (w 0xbb417a82330cde 0x26c000807701ce 0x21e413a88d682b3 0x2354484866e8347) (w 0x23740d185db03db 0x26c03b800102b2 0x4e409a89b102d2 0x295c14d8023026e)) (q (w 0x39c44f80430fb2 0x7b40114159807e 0x68c2ed80010536 0x237403b80430fb2) (w 0x3224000816f02aa 0x227c0ac816d01e2 0x1745bf803f01ce 0x5640b6816f01e2))))) (q (q (q (q (w 0x8bc14a403f807e 0x41c01f40e7858e 0x150424a80d081e3 0x17c391853f13ba) (w 0xfc09a816f0132 0x125414182868133 0x1d740d9874682ab 0x5a62dc828e82b3)) (q (w 0x14fc2a181ed8a02 0x15401f809902aa 0xe7a02ac13502de 0xe2204cc62d0c56) (w 0xaf421381db03c2 0x262106c5830d4e 0x834443880f12ba 0xabc0e281950026))) (q (q (w 0xb4c14d866d099e 0x1e7c3c2821f0a0a 0x714106409981f6 0x23ac64e80138026) (w 0xba404c871f110a 0x4b416982ed05ca 0xc341e980d10a0a 0x125424d849d0506)) (q (w 0x26652b821f08e6 0xb4c09787491259 0xd341b0850508d2 0xa3c01b8501018a) (w 0x150c1b484e70a1e 0x295c02280990a7e 0xfc14d802300aa 0xcd202ac0f1043e)))) (q (q (q (w 0xb2400540998472 0x1f0402280a100ba 0xfc397813705ba 0x15602a80f1043e) (w 0x27340cc8195055d 0x322452b829b093a 0x150c0f6803680bb 0xde022805d0a7e)) (q (w 0xfe02a8001007e 0xf1a02ac2950a7d 0x150c29f832d0292 0x504663405d893e) (w 0xe1c0c940c588ba 0x21e4130858281a3 0x109423840f191ae 0x261c4ab83cf0022))) (q (q (w 0x1dd40034011820a 0x14640dc412f8142 0x50601f8987079e 0x4bc0a6855501a9) (w 0x16c14d8141000e 0x50601f8985130e 0x19ba0a4c22d1215 0x15442958717047a)) (q (w 0x2842ee85e10022 0x27240a480010012 0x1dc14d80230282 0xfc4c2898700b6) (w 0x19bc39d86768023 0x17842e287171022 0x414d818904de 0x3e153800e8283)))))))) (q (q (q (q (q (q (w 0x16c03b89570281 0x5064c2812d130e 0x3c0a080090141 0x27244c2898700b6) (w 0x135c28c82188143 0x261414d80230142 0x4401f82a3020a 0x4601f89870292)) (q (w 0x176c119866f0e2d 0x3f4169873705ea 0x10b2050c2590cee 0x3ec108879f0a5a) (w 0x101430f8c9d19ca 0x17e40738195194e 0x28424082db05be 0x3c0c6881104da))) (q (q (w 0x184c0ae8d370002 0x8c1518011191e 0x16c03b81050536 0xfc4c2812d130e) (w 0x84420282da8023 0x329c27680a1831a 0x62c0ca89b10902 0x16c007818d135e)) (q (w 0x843098985025a 0x3620a0c807130e 0x62c30640d9884a 0x16cc1504149831a) (w 0x5140948072829b 0x16c0a0812f005a 0x26c0828a93130a 0xb600489870f4e)))) (q (q (q (w 0xaac3b880cf0679 0x26c42408ca709da 0x6344d7818b032a 0x4b44c3805b001e) (w 0x41402e8499130a 0x3e01f8011005a 0xb40078a55032d 0x444c2898700b6)) (q (w 0xa8c01f400f807e 0x295401f400f801e 0x6ec0228458805b 0x1ce0828afd020e) (w 0x26e1318bfb14f1 0x1014235847308b9 0x1cc4d884ed0136 0x15f440e881104b2))) (q (q (w 0x1c7c4d7812d15fa 0x8c008800f0556 0x261c02d802d0536 0x4601f8105130a) (w 0x261a016c6370601 0x3c008806b0d06 0x5a4003400f807e 0x460cf832f0a7e)) (q (w 0x127c09a806d02a9 0x1ae4c28954807f 0x1b654d879d0781 0x2dfa008c01105a1) (w 0x4dc0888d190312 0x282039c6d514da 0x4e440e812d0746 0x26e3098d1914ae))))) (q (q (q (q (w 0x1aa4082800d0381 0x522006c24513d6 0x35400383ff0332 0x63440889eb0f6e) (w 0x88c1fd809a8143 0x4b409c87b70512 0x1c2c05180a10162 0x9144f5810501d2)) (q (w 0x184c52b8811001a 0x91c118409b9a32 0x2c4000818702ce 0x28404d82a50552) (w 0x28c0748105001a 0x624408824513d6 0x201c3098a571a32 0x109c1038066801b))) (q (q (w 0xd4c0f0836d00a6 0x42407780eb0d6a 0xfca029c51b0726 0xb640ff8483017a) (w 0x89c41583dd1876 0x1e14119822912c2 0x2d9c2c186f301f6 0x502033c51b132e)) (q (w 0xbd416982ed0cee 0xaac151871f00ce 0x3c038805307b2 0x1c2c12289eb0146) (w 0x184c52b8d1902fa 0x24c40a881d0002 0x2d5c096813900ee 0x2044006816d02e2)))) (q (q (q (w 0x363098a571a32 0x157a029c0730086 0xc9c1df40678b9e 0x9e0138b1a80e7) (w 0x26e3bc8a2b09a1 0x2b62050c47b0d01 0xa415a40b194ee 0xb941538cd08053)) (q (w 0x344466840cf85d2 0x33e06782a70546 0x5b4066831702bd 0x315409980a7114e) (w 0x336067800f0a52 0xa60b6802902dd 0x334414b834914f5 0x92417983d30eca))) (q (q (w 0x2de05b80b903a2 0x23c05b802502e1 0x265c01481350e6e 0x2c446480b30a36) (w 0xa6c43480f3019a 0x14a40078c550276 0x1ef2012c0cf0ffe 0x11b447e824f0762)) (q (w 0xa6c43480f318d2 0x114c202802500de 0x1ffc62a851b0e86 0x21a409d8529019e) (w 0x342012c00f0536 0xd3c33f40298c5a 0x139c01488ff13ee 0xfb42c88593052e)))))) (q (q (q (q (w 0x1a040fd82e90c3e 0x23f4668847b085a 0x1e7c15582a70546 0x146c07d87ff132e) (w 0x20b401287e102ea 0x96007813b11c6 0x1f8401283ed0afd 0x18c0b8406f819e)) (q (w 0x16c06d8736811f 0x261c61189850f4e 0xaac47e847b1172 0x35202dc06f08e6) (w 0x15c4486406f9a52 0x3a430583630526 0x52c50d840509c6 0x4e40b940b186fe))) (q (q (w 0x108c085846a816f 0x96405880b70e6e 0x146c3988d291102 0x160c37f84d314d6) (w 0xf7401282f109ce 0x155447988a700de 0xa6c43485e30bca 0x16c2948c5508e6)) (q (w 0x1bc012882a80df 0x229a037c5e5114e 0x942f2857f07ba 0xaa44fa8cd08163) (w 0x2f447f82ed157e 0x232401288a707ba 0x16c3ff848d11fa 0x1be2f2806f0162)))) (q (q (w 0x11bc21183330e6d 0x2d5a058c58f08d6 0x9428e87e11ace 0x1bc00088f30366) (w 0x1bfc07d875910d2 0x2de14d85e10b06 0xe3a05ccd3710e9 0xfe4262888103b6)) (q (w 0x8f400b84850916 0x1f841f681f1131a 0x2dc47f8abf0172 0x6cc02d87ff004a) (w 0x21a4037800111e6 0x178407d87850eb2 0x178536 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1425454),(1,14362787926),(3,995415378846400626),(4,11543978119),(5,846775696328163467),(6,118209983422561),(7,1761313),(8,123709689618636),(9,418464538214489589809387266074),(11,9187532504826729209947),(14,119309226369078),(15,59485062437019639940397353020015870024),(16,1013428123927191666),(17,12214255649),(18,128649974784033),(19,532377693172773447768952897670),(20,20771641895409548283599857640418902050),(21,1008919578443186230),(22,102266662404267),(23,15100985398),(25,1013431426891849943),(26,16711950543),(27,123709487964312),(28,3800421135786149535761),(29,4243233054552072863763),(31,1013429227600060555),(32,1058460825155879027),(33,123159731904608),(34,15101255887),(35,31608697296444705490859237808514012121835503763462),(36,139103322202320),(40,123709555286161),(41,15034146961),(42,123709823836305),(44,14429659151),(45,128653128974433),(46,123709487784050),(48,4464634536726975152160),(49,14161666199),(50,1193495685647933450),(51,9335174026811630264434),(52,819735406262214710),(53,66498853120121881870073996),(54,100953939662616411580710926),(55,128654605369441),(56,30225322453890246868385806),(57,100953238713362108937527310),(58,343),(60,927838841627598863),(61,1139547060267565236),(62,517946396431998991),(63,139102986346610),(65,14351922699557398528015),(69,12684951691),(70,2072763),(71,14161666190),(72,1396163716931960857),(75,128657894269024),(76,7933027788886193078410),(77,4464580496829645774886),(79,1139547609418842205),(80,66527433597015),(83,13892796561),(88,70730241094255822408695914),(89,517963990832963606),(90,47834259308566),(93,76170960720874311200276522),(94,563003285842821152),(96,4243233067197262110767),(97,1117019163639611446),(98,767587811867935584195201949751),(100,1843419),(101,13892722715),(103,128653129293930),(106,8338914727845095194738),(108,1098996516981465202),(112,3800385093794521276433),(113,698121168188039223),(114,34760639186070445586989094),(115,139103322169489),(118,6125857220424669676987534625079343),(120,70730425426523139070091278),(124,8634121188616502034547),(125,413),(126,481917599077490714),(127,9298276029016866521177),(129,7748177509190992322582),(131,15101255825),(134,12322888965331752706062),(135,819754100107608118),(137,69520835506133846121111594),(138,61484056442545548688442607980019204146),(141,14094344306),(143,4746653355892999837050313785360439),(146,139103322177743),(147,67707742032726569492365344),(149,13577366647032892481581),(157,1753174),(158,986406528108871734),(159,810742502202146832),(161,14698373298),(164,76171477031510404481728626),(166,6125857220427437039926093988618287),(167,8265105228602035347534),(168,8264825971336050040848),(169,8264979098125117898785),(171,1892398),(172,6125867125761287491185906377154574),(173,9298276029017134923869),(177,481935193277063238),(178,522480784801194034),(181,986390583378493498),(189,37783175023969513712836634),(192,264949393471234821048244518918),(198,124804368777350),(199,109417084888092659004588074),(200,123709756219537),(201,14905419600110310195234),(202,92918531571846),(203,95117554827398),(206,68726658138172),(209,579423645094208186041808314385),(210,139104932864208),(211,194621209362531),(222,12986944724889504055321),(223,11142315338119512449051),(225,111830250545370408382062647),(231,96218677321870),(233,12684951606),(234,12618117929805699014681),(235,1139547060267548787),(236,139094731194447),(242,7140235153751439452691640003190854),(244,61147003124510512802469198710606266440),(245,74961665921321318558793817),(247,1585320401323098144),(249,56628540203030),(250,102266259734699),(251,139103322103961),(252,16711516295),(254,139104932864145),(256,1414190210337841178),(257,424),(260,2211005499581924213504224828604426),(261,128452353101016640017219596),(263,103915929821352),(264,50583642456090),(265,8301597849650354520167),(267,76170960639791918406385712),(269,57181517660198),(270,123709823328401),(272,1121509568457015374),(274,13356005718149586182223),(277,1139547606869180530),(282,9335174021313803534450),(288,16711950544),(293,76472158959928907233878031),(302,106393737087166692446355488),(303,15100747921),(306,102816485163122),(307,17377065107396725235215872413134773559489896203139951542550534),(308,1585320401323032608),(309,98967590625448),(312,9150593984536695742522),(314,4612167947022185652241),(315,6979977264),(316,13208413755560050876454),(318,68727262109773),(319,123709890977992),(323,990908476590063756),(325,2515308503280075556285756197109812),(326,7505070978810781986970028349177906),(331,1585320401323098192),(332,97863179329587),(333,183),(334,569518312461471699435135221875),(335,517964540790104090),(336,747783489994383614051980009510),(342,114856586867426518167683150),(345,8043744285425212391538),(349,16980459745),(351,120410953375858),(358,16980385881),(359,15101264017),(364,30225359365397192252907546),(365,124258908258418),(368,136352059785368),(369,134154512908402),(375,8634089657373205602418),(376,53332488618016),(379,8265105217606919069754),(380,206716307038296),(381,1612415116274950179),(382,8486511197880870289497),(385,1805998431794724936),(386,9335156006915562758259),(387,139104932864207),(388,8523418199580178825330),(389,16711950481),(391,15101190297),(392,9335106467318923386994),(396,76473745582603780147036274),(397,1540279456911474710),(400,927840490560299086),(402,247614002861602096447494873094),(404,136904298954897),(405,8486466127797655748697),(408,851265548905308207),(411,139103322169552),(412,11437445244293988343833),(415,14942407690241203429452),(418,1823976541990764550),(424,75264635318065312367788238),(425,1841990940500246534),(426,37480390175752495332687944),(427,1824012830304206920),(428,1747451636638908488),(429,13355929156955920621615),(430,1837523629186318408),(431,139103925870706),(432,616562149795901969203138265203),(434,2028466291749516073564784185065478),(441,1751918947952836614),(442,1121509568993697870),(443,1630361895557636173),(444,1769933346462318598),(445,1012735900393213761052850970642),(446,8670983144970533838963),(448,36272091640008665385730100),(449,37783396502004084039286818),(450,255045873156951779398740230154),(451,14942425704640249831496),(452,247605841542286926641138581510),(453,579422134970316159343226077299),(456,14942272559708702466054),(458,1666451723256750181),(460,1855536377958367264),(464,454633859523945113938808465196839636058135),(465,12483715218),(466,9335110970919221928151),(467,990912328974418034),(469,8486322008206566809616),(470,76170960720874311200505870),(471,109411771653779054783848495),(472,4464630028179209642009),(474,13355924648407215857675),(475,37783396492986988374745143),(477,1504246261309063238),(478,1504246261309063182),(479,1504246261309030414),(481,563008782595391505),(482,1044962120431878259),(484,3984960645111929495594),(486,8486186900221437157409),(491,1657393389329047629),(493,4464548965584940425233),(498,203417369329699),(500,247603725516224686323537100806),(501,76170370100738250951483416),(504,4243233078741328805926),(506,544988887400488992),(508,26391433527334),(509,9298140916072391090192),(511,139104865714328),(512,14698602610),(523,13097638680886774136866),(525,963870386017149067),(531,32989308600346),(537,1657381842778980369),(538,206716307046488),(539,12765664862997775466522),(548,1135043461982658740),(553,12618009843415447429145),(557,1585320401054203921),(558,68727597850712),(559,4464575989930946461721),(561,123708951314577),(566,3691397142),(584,921139219441970303187357958226),(605,16980345013),(606,819754099772031030),(607,136904633884774),(610,202317387923504),(612,139104932823221),(614,47832447205401),(615,8121122904),(616,420),(617,416),(619,121510196109427),(620,145657470238023674397888280710453490106374),(635,569520125518051654855073464407),(636,12618563858742213533766),(641,1711436585662906428),(642,1116996073359081616),(643,109412398843077560908603439),(653,428),(654,12987070831177366765585),(655,100949106403997718168330257),(657,827014676889565655717609332750),(659,34760565381070958293868591),(661,124255217016946),(664,614087780985137541250898649135),(666,12987052816778656350240),(667,1504253408134668358),(668,454634856505789181738788928763192979030086),(669,15436898419),(676,194620672491619),(677,194621209395299),(680,15705358563),(690,1139539363686424690),(691,8043753311868605218931),(699,12987070831177367224352),(703,53332220182560),(704,2332724718724998253256490438705158),(705,432),(711,14698537099),(714,297137346941367964621597106216),(715,7896134300738774040720),(717,68726658236496),(721,120960977100914),(722,127008090284167),(723,32342566095827116572925966),(729,8486511180284925698087),(731,1139547610359202005),(736,9003029041347177382002),(741,136904902320234),(745,517972787932479526),(747,108202661326189092844003375),(748,138554371571884),(756,4243215057748501389391),(758,1523891),(763,63779392733266),(764,1139547610090455154),(765,134152365400178),(770,1396198905330753591),(778,1139547610090717298),(785,62266321312731439733334087),(786,8634040080387332194393),(793,7140032177226632345236223594078240),(794,1139547610761625714),(798,1693419988130127897),(799,68727262249052),(800,8338874179505261527154),(802,1139547060938580083),(804,100065961099318),(807,1121530463070650568),(811,481918149437308975),(812,8338910223695174844530),(814,139104865386648),(817,4612231010613658845263),(822,206716307021912),(823,463901001410535438),(824,118209245290641),(826,106394622638973019944091680),(827,517946946456313882),(828,57179906629649),(833,981902925864427635),(835,563016481593196636),(836,463901001343385614),(839,9335174026259726737522),(840,747786514375157185341655736334),(842,7600743172038122463310),(844,14315123789751604543522),(850,463919145969901590),(851,3547451),(852,118207634554904),(853,14647165183078376472610),(854,58830449360938),(857,4612231007314721300560),(860,3514641),(865,65894058065284569856688170),(869,3514649),(872,14497276051),(873,3187043),(876,3948067152569081397327),(877,12987052816778924843040),(878,1139544861848600785),(879,1630371791766110250),(880,14698537105),(881,916177787583101432530488442964),(882,66194370657973198062354454),(884,9150404798711757217846),(886,846820508149126327687409426454),(887,871585958027008451779867836448),(889,3547439),(892,1053944579131515022),(893,8121016408),(895,3547447),(900,139104932880573),(902,827014676003959742973000204302),(904,118211594100825),(907,1035908187906162790),(909,9150512885652569948192),(910,8670960626972531286130),(911,1116972981198831736),(915,680124364347875382),(920,3514703),(921,3187027),(922,8080281956762583310425),(923,1053922586415644778),(925,499761),(926,1433773),(927,14497276039),(928,3800385095994014294027),(929,3514711),(931,1035907085977919535),(933,481918149437284378),(935,436897547668365329),(936,3514715),(938,129207382007947),(939,136355885326525),(941,1589839395119923280),(942,91282533294879697443012622),(944,69823841890960828628648050),(945,9150548933144977547322),(950,14430101639),(955,68726658187306),(959,544988887064903712),(960,517973337956999210),(961,563003285842886688),(969,3449203),(972,70730646787462470421659686),(976,68726658039856),(977,7261682063565781206096727329161263),(979,118761685377159),(980,120960977551507),(981,15101264077),(986,8265069188805604884512),(987,63225878470678),(988,4243233054552609906714),(990,945853786403782744),(994,222109000089699),(1013,684627416971264024),(1027,1417361),(1032,837749804301860922),(1034,927821796849270862),(1035,14021182889408789708880),(1038,981864992377716826),(1043,12322861933837510909966),(1045,53332220174368),(1057,4612167954171158978619),(1101,8634112177563386011744),(1111,7261716727097430492021553269260367),(1156,1008901983707070513),(1157,2072752),(1162,12765664863547799822362),(1163,1396146124410445865),(1165,1117019166458323040),(1166,9150621011629736509529),(1167,103367400792108542871592982),(1174,1117010915222438008),(1182,911193387461893025515791196208),(1193,544988887400505424),(1195,13892788359),(1197,1040450275608043655),(1198,837748699420827695),(1200,11142315338119512449038),(1206,1657391190573965353),(1208,1612355193965133894),(1209,12987070831177367150624),(1213,1657393389329195085),(1218,14429667481),(1219,14429659278),(1220,111829918476942290041921591),(1222,1585320401322639377),(1225,6715272446999947296814),(1227,3514721),(1229,1585320401054588960),(1230,93693927983656080322551830),(1234,3449143),(1239,1134987379708313724),(1240,1008886590141939808),(1241,102264984354874),(1248,98416425255046),(1251,16913375441),(1252,16980345005),(1254,14429839495),(1255,1794063),(1257,1396179110363324454),(1258,7896026202252887867535),(1262,15101296841),(1265,12323411386187062575183),(1267,3449175),(1268,14698029195),(1269,819735405792378934),(1271,12765628834750780792858),(1275,16979976365),(1276,9150593984536427307062),(1282,108202698242195238399959087),(1288,14698094739),(1291,78624410157102),(1296,14698602643),(1300,3416411),(1306,8486484121853924925523),(1308,1612355193964904486),(1311,16980476123),(1314,8486470663288824971398),(1316,1053955570891857998),(1317,1794190),(1318,563008783803605040),(1320,8486484158686758821927),(1322,1253523),(1323,1761427),(1324,226507516346456),(1331,1693419988130209817),(1332,111829881506892948957519927),(1337,11142315338119445266446),(1338,123159127916625),(1339,1794183),(1340,13651153631026661179442),(1341,9298212975316300472413),(1349,14429569159),(1350,128657558978707),(1352,13208332681418425950255),(1353,13892763783),(1354,16980336842),(1356,9298140911124588765262),(1357,1504245710948802574),(1358,1666466560019808306),(1359,11585118260682304167978),(1363,13624287371),(1366,1657384043480358991),(1368,1695883),(1369,12618009843414642122777),(1370,139104060407989),(1374,3416427),(1375,139104932937909),(1380,11142315338119445094414),(1383,12322888965331752706122),(1389,1711436585058926652),(1393,3449191),(1400,114857251076358489888112700),(1406,1794198),(1408,11745280135),(1411,8486511163792654278743),(1413,10335953035),(1414,1117016417008984216),(1416,1482928),(1417,12148129936),(1423,11745304711),(1424,9298212975317508284491),(1425,12618036865563303231567),(1427,846820506821127387566534443087),(1434,55497419007054343473973257905663180870),(1439,896344759403255067514730405930),(1440,8634067138824709456076),(1448,1139544861848338604),(1450,4237642543515028428393852107909265964690407458),(1451,13892763793),(1454,12322906976431257542670),(1458,108203325485547936780312655),(1459,12987052816778052313120),(1464,221199),(1470,11437373171306787553299),(1472,8634112156672665083962),(1475,8634112154473641828406),(1480,91277847448039477437923375),(1488,8634004047191259602959),(1489,1228939),(1490,8486475169637500305608),(1492,282281160255261575416230772770),(1493,114861530230036805630779472),(1494,12322906976431257542726),(1495,837765748294303802),(1498,1121498573340737594),(1501,6715407572583371096198),(1519,13577366647034503503951),(1521,1666466560019808338),(1530,15100256345),(1543,118761684885575),(1546,927820693310414895),(1552,53332488683599),(1553,118761685926041),(1554,103375480398456633684475911),(1559,1261583),(1565,1585320401323024416),(1566,1117015867252736089),(1568,10268844167),(1572,12987070831177098764368),(1575,7896134288640320413774),(1578,8634085150470546735193),(1583,37783396502000237560561704),(1588,136904902541418),(1590,927841585306673206),(1601,9298194954321929101383),(1604,1433739),(1612,1117021365884239977),(1614,1116991675178483832),(1616,14698274955),(1619,981883686357368922),(1620,13355924648408021327914),(1626,124806650757288),(1635,1396179110363324438),(1636,16711966892),(1638,136904298914000),(1640,1053941280395296874),(1643,927840490828922958),(1644,8486430115490425069607),(1647,8633913996085943459883),(1649,9150422813660022513722),(1650,1008905284121591904),(1657,1035926881885814886),(1658,1630433370859986986),(1659,9150620988537844391975),(1667,8634112112688173015079),(1668,747786514375139103323181146126),(1669,13356005718149585920047),(1670,12617900177),(1673,12322888959833724805134),(1675,15906685155),(1676,1187979),(1680,11745312913),(1683,13577348630436500594705),(1684,187),(1691,16979959953),(1699,9298122867041077305433),(1701,8043708236831480209423),(1706,76170370100764090078830625),(1715,170434436194342),(1719,584378731273512068515273982090),(1725,7896044216647773003834)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404417 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11cc62a8d670161 0x116c2e587e08163 0x1bfc00b88c90162 0x14a407d85830eb2) (w 0x23cc0d9805b004a 0x21a403780010bc2 0x315441540178536 0x229c02d80250a52)) (q (w 0x6cc4e940b1802e 0x22c09a800a816f 0x31a402d819b0017 0x1d3c08880728173) (w 0x1f8439b808107be 0xa9405c805314ae 0x229c058851b0e62 0x16c3ff8529002e))) (q (q (w 0x23fa00bc06f0002 0x1234012865d0f06 0x16c3ff801711fa 0xe9c2d1811680e7) (w 0x7bc53384e70c42 0x23fc07d87590f3e 0x4e453b816d0cba 0xa6c01280731192)) (q (w 0x1ffc00b88fd091a 0x31c213407380b6 0x1afc0ed80df08da 0xd5418180290cca) (w 0xd1c1cb843d039a 0x14d40f78a67086a 0x1d643cf811d0242 0x130407d848d0d92)))) (q (q (q (w 0x401288e3105a 0x1ffc00b88fd00de 0x9cc14d886900b6 0x1edc145406f80e6) (w 0x7bc53384350696 0x1d643cf81210aee 0x1bc46480fb0d92 0xa6c434802511c6)) (q (w 0x1ffc00b88fd091a 0x1be039827300b6 0x29ec132862100c1 0x94046813711fe) (w 0x1ffc00b88fd091a 0x186440807300b6 0x1840a1824f08d9 0xa6c434806f1102))) (q (q (w 0x1db43a788a680c3 0x5b43f081350e6e 0x3cc45c8a5700a6 0x21a4294806101d2) (w 0x5c47e848d0536 0x174a00bc05b0ffe 0x1ab200dc0190036 0xa62026c04d009e)) (q (w 0x6cc2eb8293049e 0xbac34782f480b7 0x1be16980e280c3 0xf7423a84790a71) (w 0x1ed4567831d1876 0x1ce43f887310f6 0x15fa046c82b1149 0x162c1ae40b187ce))))) (q (q (q (q (w 0x1044204836706f6 0x1bb456783dd0ae6 0x1cc417d831d1646 0x1344571851b0e86) (w 0x27e401540b98a8e 0x33613887b4818f 0x282068c5810169 0xf7436c40a18b12)) (q (w 0x22ac46688f711fa 0x2c8c18e81e481c7 0x22ac46688f707ba 0x30ec36d88aa81d7) (w 0x152c1a9876a81df 0x48633688ea8213 0x9a2094cc0f1759 0x2ab2097c3d509ea))) (q (q (w 0x12209bc55b0aba 0x50627f83050dba 0x50e47e8d0b1209 0x1220a2c2d716a9) (w 0x120c0f440498622 0xf744158c3b16ce 0x171c2d5414b826e 0x8142d5415583be)) (q (w 0x139c38e415d83be 0x57e4cd8c3b08e6 0x1f120b3c47b1335 0xe5c0f44169867e) (w 0x58c66b417385fe 0x221a0baccd1194e 0x21ca0bec877017a 0x27c443418787ba)))) (q (q (q (w 0x20ac05e82f108e6 0x27e43b8873030e 0x2e94327840517c5 0x14fc028827e8313) (w 0x62e04b800080a3 0x23320ccc6951155 0x66e30388cf0c42 0x964b0802501e1)) (q (w 0x9fa0cfc3b10fe1 0x6e60288329095a 0x6a42c383130789 0x1f3c11484331536) (w 0x27741fe41bb92ba 0x5c46b41c18a82 0x28fc67a84e2802f 0x6cc14841c58a16))) (q (q (w 0x7461538cf2839b 0x335a0efc2a30e7a 0x5cc17841e5854e 0x27e4061417387c6) (w 0x4260c2810883d3 0x972058c4890161 0x59c66c418589ce 0x2674344416799ee)) (q (w 0x28409d41ed8366 0xb541c040a1801e 0xfc4191818083df 0x1e642c6825b04a6) (w 0x21ec0d987a30526 0x2694440885710fe 0x5ca0c0c4d115c6 0xbe20b9c0fb0f0a)))))) (q (q (q (q (q (w 0x66645288ab0332 0xa6c28a807f00f5 0x21dc48f887283e3 0x1d603a81fb90fe) (w 0x7fe0d980910fe1 0x21fc43980390f9d 0x21fc37d8884840b 0x83614082ae840f)) (q (w 0x21e04383790d6d 0x64c1a2804f0dbd 0x139c178404f953e 0x8662f28000842b) (w 0xa440d985e110fd 0x3a410c85830dfe 0x80420b422396ae 0x1ab42d68559034e))) (q (q (w 0x6404381ab0096 0x734119896107f2 0x94412b82d305ea 0x78c07e874b0306) (w 0x2d5c07482230f72 0x1bfc37983b30432 0x134c55e85830d4e 0x177400b80cb0146)) (q (w 0x4446bd845a8033 0x1f3c0b589571526 0x23dc39a87bc8097 0x2e4403b808f0e2e) (w 0xb4c17a823312c2 0x146c4cb804b0e96 0x179400085830de6 0x51c1d1812d0b1e)))) (q (q (q (w 0x242407640878bc2 0x1b9409d408f90f2 0x20445088a211af6 0x5b40b780e9013a) (w 0x163c28d89970096 0x4b4302816c8147 0x28c43c40cb8f72 0x5c2c186ff0196)) (q (w 0x28e2ee85e50002 0x18c04e89c105b5 0x265c025816d02de 0x1c5a025c58f0a36) (w 0x1b943448b071422 0x5bc0748077013a 0x1faa076c58f02da 0x18c15584531526))) (q (q (w 0x21c1d182db080a 0x12c0f180ed028e 0x400b851b0e86 0x35409d858f0bca) (w 0xa6c2ee85e10aa2 0x178404780190146 0x177400b85e50002 0x12e00c85830de6)) (q (w 0x6cc1d5851d11f1 0xc940748180810f 0x1dc00d84e902e2 0x25743ae898d0732) (w 0x21fc548856f0682 0xecc14d8b810f46 0x1bcc28d899701f6 0x21dc43d84d115c6))))) (q (q (q (q (w 0x1bfc00080cb0f9e 0x32c43c85e10b06 0x1bfc2f28001002e 0x12c00c85dd0b06) (w 0x14ac03186408097 0x1a42031c16f02e2 0x4031807702b2 0x1bcc14d85510bca)) (q (w 0x12c2ee80190b06 0x185406e83a28033 0x178400c404b8bf2 0x404780168033) (w 0x5bc19882f4811f 0x29cc1fc80770466 0x28e0f185830de6 0x1c7a052c0a50415))) (q (q (w 0x29c0c240dd9422 0x3b614d81470f52 0xf4409d83d30379 0x27401881110fde) (w 0x3b44f589571526 0xc62c7829b10c2 0x2e1c09e804b03d1 0x265c01883630d5a)) (q (w 0x337c00b85510a36 0xa6c2ee85e50002 0xd8c018409d8bc2 0x134c4cb8abd0b5a) (w 0x17940008cdf0a36 0x5c04e886f0b7e 0xc600c829b0bba 0x95406084cb0581)))) (q (q (q (w 0xea04ec5830d4e 0x2740c983850722 0x1e042d785c306e2 0x2af44058863170e) (w 0x219c0da81ad09a6 0x349c5ab87cc8077 0x12c061886d0dd2 0xf2204ec29b10ce)) (q (w 0x16fc3bb819d0e76 0xec04e886f09da 0x17940008cdf0146 0x1e142ee80170aa2) (w 0x218442b886701f6 0xee2f0829b10be 0x2760ae81bf0401 0x6600c80310075))) (q (q (w 0x1c6c178867114e9 0x24b4580871e8063 0xc7409b8b348077 0x11e423a83dd1876) (w 0x1c5c05b88108183 0x852076ca770187 0x51e4f4875514ea 0x160c37f8a2101d9)) (q (w 0x177c0008019028e 0xbf450880ec82b3 0x1cc4e981b3011a 0x177c00081590276) (w 0x265c39884c10b42 0x51c2c186ff0a36 0x177c00040738032 0xa6c4e985b301db))))))) (q (q (q (q (q (q (w 0x1cc43c85830dfe 0x5663418a8a80e7 0x42c0b680db1489 0x160c37f81590186) (w 0xb40d081f481b7 0x56667187b48217 0x60e2c186ff198e 0x139c15484c90015)) (q (w 0x60c66388731876 0x36c5d180e9020a 0x146c4cb85df0002 0x20720c2c5830dfe) (w 0x295c1ef89af017a 0x20ceca9907f6 0x1cc2ef80db81b6 0x4140c141a18032))) (q (q (w 0x61c0be418381d2 0x6cc25f808682fb 0x265c0c189d314a2 0x5f42c186ff0a36) (w 0x177c0008ba30536 0x6403981850342 0xb8400480c28307 0x1bfc17681330976)) (q (w 0x265c07784e70b06 0x59c4e940098a36 0x240b680e903f6 0x265c3a1829b0c8a) (w 0x262c186ff0a36 0xa6c43b8a5113a5 0x30a0b3c5830dfe 0x139c09989c903f2)))) (q (q (q (w 0x146c3a8812d122a 0x30e0b385830dfe 0x61607487b703f5 0x400480c302da) (w 0x4ec28d87430bbe 0x240c28ba28013 0x2609d851b0e86 0x6cc66c897311f1)) (q (w 0x146c4cb89d302ce 0xa6c0be85830dfe 0x1cc0c1800901da 0x53400040098032) (w 0x1bcc14d80530bbe 0x344a029c89f0b06 0x11c03b82670686 0x3dc07980f502e2))) (q (q (w 0xc742f4843b01d2 0x4ec2068989123e 0x230446a889f00a6 0x244688879103e) (w 0x1cc43a187510f26 0x1cc00c851b09a2 0x5b4580816a8013 0x30f423d80dc808f)) (q (w 0x1ce53b89b080a7 0x56c061c47b1055 0x4ea06ec0ef1532 0x29e40b28405018a) (w 0x160c37f82590c42 0x66a062c4d10f26 0x220a6c25914d2 0x11c00040098bb6))))) (q (q (q (q (w 0x56413c81050366 0x1faa023c87f110a 0x101422f882b0e22 0x273408f8717102a) (w 0x32c0008ca10076 0x2b8c2c186ff008e 0x64004801709a2 0xbd411681708077)) (q (w 0x19dc3db82d301d2 0x179c650838b025a 0x24546803b019a 0x1645ae403b8032) (w 0x21dc439818702b2 0x13a4058801e808f 0x22ac2a3858909d6 0x2b8c45288a1113a))) (q (q (w 0x117c354401f89a2 0x1b4414e87170e3e 0x1664e6882b08e6 0x2e8c0b2c0e90f6d) (w 0x4018801f00b2 0x1cc422880470196 0x5c2c186ff0a36 0xa3405c808c803f)) (q (w 0xe54071825908f6 0xec00f813b019a 0x642688793002e 0x32c000401f8012) (w 0x10140b28a448063 0x151c000860b139a 0x21cc45282590196 0x13443c985830dfe)))) (q (q (q (w 0x161c2cd84908077 0x19341a8865f080a 0x17dc09486e280b3 0x1ccc3cb80590c3e) (w 0x62419d83590606 0x30ec239843906ee 0x21ec5c087b5030e 0x1e4c28d89970e62)) (q (w 0x11442698abd09a2 0x151c54e835080b3 0x328408f8717080a 0x5d205cc9cd1442) (w 0x27dc2b3811f8626 0x672094c5b7157e 0xaa405c81291912 0x20ac1ee8c3b08e6))) (q (q (w 0x13443c9851b132e 0x9640658001139a 0x160c37f803b00b2 0x640048017003e) (w 0x2a34037838a803f 0xee65089f716a2 0x55431481e707d1 0x104401d88ad031e)) (q (w 0x4303860b0c3e 0x151c0d781b7051a 0x204c12c80cb13a6 0x1bfc43988a51142) (w 0x2af426887930b06 0x34201dc13b09a6 0xe8429b836f0036 0x2b3c0868c3b08f2)))))) (q (q (q (q (q (w 0x21fc3da8187063a 0x146c4cb873110f6 0x6e2688ae305f6 0x4dc61d83a1198d) (w 0x265c398882b07ba 0x1e142c186ff0a36 0xec17d801b01f6 0x2b8c00b801f0276)) (q (w 0x6e004801909a2 0x16cc0f180e506b5 0x25c46a889b0002 0x2af400b829b10f2) (w 0x6e004801b09a6 0x11cc4c2895b02d5 0x1ed40ac80cd008e 0x11e0658156803f))) (q (q (w 0x7c02cc5830dfe 0x5c28d87310036 0x200fc0190012 0x2ebc4f480770376) (w 0x28840b5881102de 0x2d744d98c2e80df 0x1cc42d2806f10ee 0x1e142c186f30a36)) (q (w 0x49a037c87301f6 0x61c239806f0556 0x5a037c0170f6a 0x1bc2c186ff008e) (w 0x6c0048019003e 0x21e404b80308037 0x5c2c186ff0036 0x5cc1ac40098012)))) (q (q (q (w 0x6e05886fb0906 0x25ec1c383f506ad 0x152c3b486d30036 0x177c00081b30aea) (w 0x228445580b10b12 0x16840048019114a 0x134457180fb0f0a 0x146c4cb815e8037)) (q (w 0x52c0e8891c803f 0x1c03f89c91056 0x265c2d08019003e 0x198407d87850a36) (w 0x30ec69383fa8063 0x2f40068a74808f 0x231c05e88f880df 0x7c01883dd008e))) (q (q (w 0x177c00080c30276 0x1e1428d89970012 0xffa018c01b01f6 0x272464e8047854e) (w 0x29dc38f407f80fe 0x1fc0ad81470b46 0x6c0188c3b09ce 0x146c4cb80090032)) (q (w 0x4ec50280ec8037 0x177c33c80008063 0x246c01880430fb2 0x2b8c00d88d5113e) (w 0x79200dc01909a2 0xa8c0e840318546 0x345c38486348173 0x29dc0c640c38096))))) (q (q (q (q (w 0x2052066c0d51442 0x1b92068ca1114ee 0x313c3f980f30272 0x51c066813b01a2) (w 0xa941ba40cd8536 0x33444e80bd14ea 0x273c33740cd915a 0x1cc4060882a81a3)) (q (w 0x3ec3c2851b132e 0x30417e808c8183 0x130400f813b0556 0x6c06180cd0b42) (w 0x231a00fc0190012 0x2043378229010e 0x30ec1fd800d047a 0x1bcc28d89970536))) (q (q (w 0x16c05a40878b06 0x1d045be810901ee 0x16840d9831d0bae 0x134457185830dfe) (w 0x23e41ee80bc80b7 0x21c09d805b118e 0x64066801f013e 0x6c06185df0002)) (q (w 0x10c09d401b8012 0x227c2d9805b0542 0x400d887911aa 0xa6c2c185df0de6) (w 0x6e2ed80090032 0x4145a084e70ce9 0xafc2a883090ec2 0x11c66b401f81aa)))) (q (q (q (w 0x139c4e4835f0087 0x21e28d899701de 0x139c1ee877f00fd 0x21c28d899701de) (w 0x146c4cb801f0276 0x184115407f8536 0x6454683a300fe 0x10a03fc0090036)) (q (w 0x47c23740439392 0x11cc32e8105054e 0x272402183dd1056 0xaca021c35f000e) (w 0x3bc27389c9008e 0x146c4cb80430276 0x184664404386be 0x1fc021404b8096))) (q (q (w 0x2400d804b0032 0x1f6404080f08087 0x1ca030c0011212 0x1972039ca8d13d2) (w 0x34dc672807f854e 0x10c04b889f00c2 0x64004835f0096 0x27a453a40438036)) (q (w 0x29dc09d88150efe 0x6454688ab0802 0x146c4cb801e80c3 0x72c2ca84f8803f) (w 0x2f7c526812f0272 0x15fc3bf847501fe 0x1e1428d89970e86 0x3bc1ee84e701f6)))))))) (q (q (q (q (q (q (q (w 0x265c030801f0276 0x6400b829b0a36 0x7e004801b0086 0x27a450b8c1512c1) (w 0x292c53b8077102a 0x1862c186f310e6 0x4e40b682ab022d 0x21e546829b14ee)) (q (w 0x2400c801f0802 0x1bc44e401f8036 0x1e9c0ce406f915a 0x18cc4c28987026a) (w 0x20ac61d8473001a 0x4ec037851b132e 0x23628d899701ba 0x11e423a83e303dd))) (q (q (w 0x2f457882ad0276 0x227454c806f0f06 0x3ec3d88873115a 0x2c39f819c80df) (w 0xbc423982a90556 0xa940068a750afe 0xaac1ee86ee8017 0x265c037800b0276)) (q (w 0x7c046864d0a36 0x10c00d80090032 0x1f6403980ba8013 0x237400081a303c6) (w 0x2443c8097113e 0x6c00b80190086 0x2e0d980a28013 0x3364051400d8002)))) (q (q (q (w 0xbd200dc29b10e6 0x272417684bb021e 0x218463682f109ce 0x7e14d80090032) (w 0x4e44f5872702d9 0x2184015814714ee 0x2f442f40438536 0x31b400f886f0086)) (q (w 0x64004829b10c2 0x71c0ae8192803f 0x45413b835704aa 0x1ba42c480b104f2) (w 0x202c431886d018e 0x13443c98ae3003a 0x2af41bb802b0872 0x218463682f109a6))) (q (q (w 0x2afc15484bc8087 0x219c5c3804300df 0xbc427389c9002e 0x10e14d886118da) (w 0x1ba42d28ba313d5 0xa6c0158861018e 0x2a344e4804300de 0x31b417884e7003a)) (q (w 0x4ea00ec29b10c2 0x4b432484370222 0x1c3403b816f02e2 0x1d4400e885f06d6) (w 0x216c42b851b0e62 0xa6c4308c6d002e 0x7600c8009003e 0x74c0b682a90dd1))))) (q (q (q (q (w 0x8cc42f82f50272 0x216c526802b017a 0x5c14d886118da 0x744378019003e) (w 0x12f200ec29b0012 0x4f400389c9008e 0x12c436877f0276 0xa6c4308c6d06be)) (q (w 0x1a413a87cc8057 0x2a345258a771326 0x30ea021c29b10b6 0x10c42f84ed0eb6) (w 0x215c636802b10de 0x5c14d885b10c2 0x2400c801f003a 0x1014079831a8013))) (q (q (w 0x7615181d68033 0x7e27f83a50a7d 0x7c400e851507fd 0x10e4fb80b88057) (w 0x122023c02b0011 0x341c4e940498282 0x1a62c186ff0196 0x1a410384730249)) (q (w 0x1702037c5e50002 0xb842a083370ce6 0x15941af81f70622 0x1262a8804900de) (w 0x1e8a037c01d006d 0x1a443f88850b12 0x1ce2688ae30536 0x22bc20682cd164d)))) (q (q (q (w 0x4037813b0332 0x1d0c0a0801d00e6 0x2b8c07d879f0a36 0x76024829b09a2) (w 0x329c037c3e10db1 0x10c0188cd1027e 0x1d72018c9f7054e 0x160c37980a31742)) (q (w 0x25e3b18206811b 0x27e47e81d50ffd 0x19a058c3190469 0x13fc00f81c106fa) (w 0xd8411a401f8372 0x333424e80e70a7e 0x2ad42ef802c80cf 0xb60e085cf0082))) (q (q (w 0x59c020c12d053d 0x139c2ef80010b2e 0x19c09d801f005a 0x7f415581a5060e) (w 0xc1c033801f0162 0x24023801f8576 0x11e2c48a04805b 0x19e43f888510e6)) (q (w 0x162421981d50f8d 0x78408940b1863a 0x86c1918c150212 0x2b8c2c48a39140a) (w 0x1bfc0d98b7d09a2 0xe43f240b58b06 0x42201cc0b51156 0x1d042eb86a501ee)))))) (q (q (q (q (q (w 0x2f60648008816b 0xff2060c6211311 0x1eac2a1846f069a 0xdc063c105093e) (w 0x271c2dd40cd820e 0x2a9c26b8057004e 0x1402a8b0b0112 0x23e2002cba3020a)) (q (w 0x6cc67b887f076e 0x1428282d30522 0x59c5d180e9020a 0x33400080db0216) (w 0x14ec2c186ff0536 0x28d40e188f8800b 0x19a013c87f11ee 0x9c2ef8001016e))) (q (q (w 0x160c37f80050276 0x16268879315c6 0x4b465a80130319 0x16ec06c82e9007e) (w 0xb4c1038121050e 0x271c1d4839d0892 0x14140e08473092a 0x2c4c000810b00ba)) (q (w 0x177c02a853f0a82 0x1407d879f000e 0xa6c12f80388027 0x403380050b42) (w 0x4c09d84d115c6 0xf41cd806480af 0x7840e48341002a 0x2a6c05684c503b6)))) (q (q (q (w 0x44c21980af0452 0x1f7c3a3808107c2 0x46402b88a504be 0x146c39886b90536) (w 0x3ec3c285830de6 0x2b8c2ef800100ce 0x2f4009813b09a2 0x562ee8009005a)) (q (w 0x106c2a285d91add 0xa6c01c85d7100e 0x134457180670b42 0x1e7c09d8199161a) (w 0x4c4038403d81f6 0x37c35d83730106 0x101c316811d0362 0x133c0798091081e))) (q (q (w 0x23e419587fd164e 0xf446f88f7118e 0x19c00a819905f6 0x4ec2ef80010216) (w 0x1e7c57180050026 0x134436587430dfe 0x177428d858301f6 0xb405e80090536)) (q (w 0x23f464c809a8027 0x258200ac1b30146 0x78c5aa87a1014a 0x1d1c3ef82d30b7e) (w 0x20a447b88f311f2 0xe3423180150a0a 0x2ac409d8097161a 0x4039830f008a))))) (q (q (q (q (w 0x1bcc10180c90bca 0x3ec3d887850b06 0x1c7a00ac4d3157a 0x205439b871716ca) (w 0x1cc0008ca1163e 0xf650884d115c6 0x232022c3e10b35 0xf0c3f2405d8366)) (q (w 0x2032c0b1120a 0x135c6114083848e 0x127c4c280550042 0x3044644021818e) (w 0x22644088fd11fe 0x151c5b2814d1109 0x22609d80890076 0xc7452c816912e1))) (q (q (w 0x23fc64c88a707ae 0x26e3c288e311fa 0x221c43980450f9d 0x233c1f08162808b) (w 0x2963f388ad1906 0x1f92056c5890426 0x2b445588cd00de 0x2b8c07d825f0136)) (q (w 0x224010813b09a2 0x324268879315c6 0x2037c0150042 0x23cc47c850703be) (w 0x1bc43f88c7114a 0x32400a84d3157a 0x4ec044802680df 0x2b8c0398001006e)))) (q (q (q (w 0x32400a84d10f26 0x1bc01b408980de 0xdc02e8000806f 0x14fc239820700aa) (w 0x540648089000e 0x164c11f8c5e806f 0x296426782250f42 0x229447988f90fbe)) (q (w 0xf4c01b88f7118e 0x14fc02a854108e6 0x134c55e80fb000e 0xde04480c9002a) (w 0x343404986f90419 0x17b42fd40558536 0x19411982f50eae 0x2243c280550382))) (q (q (w 0x66418e809f161a 0x1bc07d879f002a 0x146c3a180370276 0x1d0c18e809f001a) (w 0x4ec0cc80970a36 0x1e7c00a806f006e 0xc5426c400d81f6 0x2c9c27885ad184a)) (q (w 0x210c1b585bf03aa 0x23cc47c87fd0656 0x3446f88f7118e 0x4ec04b819905f6) (w 0x54064806f006e 0x1e7c28d87430e62 0x2af42688ae301f6 0x4c006c29b09a6))))))) (q (q (q (q (q (q (w 0x382009c02d0012 0x5643987cf12ba 0x1c201bc1b313a6 0x3cc02ac12d0102) (w 0xd8429f40658002 0x4ea037c49d199a 0x274c185806f040a 0x1bfc2ef80010366)) (q (w 0x14fa044c0350b06 0x1fca04dc49d000e 0x26c09d805b0122 0x40d9830b002a) (w 0x1bfc04482ab0bbe 0x22606480350b06 0x4ec2cb812d02f5 0x177c18582ab00de))) (q (q (w 0x324463887f006a 0x1f7a048c08911f2 0x1ff409d859700ca 0xaac04d830b0bbe) (w 0x21fc46f88a50122 0x19601a80c90112 0xeea01dc03b114d 0xdac112856b07c2)) (q (w 0x21cc44080450f9e 0x5d2022c88710ee 0xa94120873d07a6 0x418e80898552) (w 0x1bc034813b0076 0x32401a830b008a 0x146c39884d3157a 0x188c044406980ca)))) (q (q (q (w 0x415282a90e7a 0x1a404d813b00ba 0x146c398830b008a 0x32403284d3157a) (w 0xaa46794045806a 0x141c00082a50e7a 0x231c45288f311f2 0x32401a804510fe)) (q (w 0xd603284d3157a 0x4e004802d0026 0x169a016c3390ffd 0x21dc44089ef16e2) (w 0x7fc051802c808b 0xb62c186ff0366 0x4ec3b1819f1109 0x1a6049800080bb))) (q (q (w 0x932037c21f0bcd 0x2c7c0004089843e 0x24e37c80008123 0x204fcbbb0001) (w 0x27dc00040ad839e 0x2c66868000815f 0x141205bcd210001 0x87c27b40bd843e)) (q (w 0x31e10f85968183 0x23a04cc21f0131 0x3284000408f843e 0x10e0218000819b) (w 0x15a000c0310001 0x3c09d4031843e 0x2ac054822880af 0x2954558881081ab))))) (q (q (q (q (w 0x22417a40d992ae 0x2ac41768195032e 0xf3406dc95714aa 0x274c0d9802681bb) (w 0x21e40508884804f 0x10e02183cc81bf 0xe2070c50b07fd 0x160c00a86ff13a6)) (q (w 0x1c5a00ac1b30536 0xe64f48a111882 0x142c176812302c1 0x396070813915fa) (w 0xa9c0f586fb1939 0x34dc004800f0546 0x3ac023819881cf 0x1e7c4f38ae30e62))) (q (q (w 0x3ec268851b0eb2 0x52023cc3d0a62 0x3c14d804701ce 0x762023c00900ae) (w 0x235447b88a508f6 0x15c07680e5008e 0x11e2ee85a10012 0x205438f80530cc5)) (q (w 0x284462089af1362 0x14e4f48057001e 0x6645be89d30169 0x25c3cf86ff15c6) (w 0x6cc07d858309a2 0x3c0768053187a 0x17742d0800900ae 0x540764097808e)))) (q (q (q (w 0x16840048057012e 0x35c38b40158bba 0x4e453b816d09c2 0x11ec61084e70eaa) (w 0x5446a88f7114a 0x562ee800900ae 0x1c204bc0a11155 0x42407b808503da)) (q (w 0x2b8c3a085d70ab2 0x1bfc0d98b7d09a2 0x25c44f40858b06 0x1bfc0138084812f) (w 0x9e26887930b06 0x168406f809701da 0x2402b8047002a 0xf7435940978bba))) (q (q (w 0x231c47c88a5016b 0x5404b88d511ee 0x17740048057008e 0x21e4042889e802b) (w 0x1aca023c00900ae 0x274c5da409781aa 0x6cc2c186ff0186 0xaa407684bf002a)) (q (w 0x88206ac0151a6e 0x1bfc01b40d78552 0xaac1e640378b06 0x304061803701cb) (w 0x177414d80d501da 0x30600a800900ae 0x5c43f8810102d5 0xc7403b8ab302de)))))) (q (q (q (q (q (w 0x30e43c8873021a 0x21406ac2a50641 0x160c37f80c313a6 0x146c39884d113ce) (w 0x6cc00482a900ae 0x3b425f85dd0b42 0x305406840e7802a 0x16840618037010a)) (q (w 0x146c39884d113ce 0x2402b85dd01da 0x39446a403781ce 0x5400480e7006e) (w 0x1da41c8817a806f 0x6cc0d8854911f2 0x5b2068c9d314d2 0x221c07484ed0082))) (q (q (w 0x10341f280d100ea 0x1e4c2c186ff02ce 0xaac6bd404189a2 0x221c0c384ed052e) (w 0x34607d875910ee 0x34406a805b097d 0x16e15485a10082 0x23542d989d3008d)) (q (w 0x1bfc2d0829b10f2 0x11e07685dd0b06 0x2a6414b82ab029d 0x29d407d8759010a) (w 0x7242e48594810b 0x9dc26283bf0452 0x1f7c3a38c490102 0x34404288f9114a)))) (q (q (q (w 0x11c020805b14ea 0x1d643c286f30e62 0x177407d85830a36 0x1934060803701da) (w 0x15c00785a1002a 0xf407040158012 0x30c43f403780ae 0x2b408082ae807b)) (q (w 0x20c034809f02e2 0x162405c40418536 0xa9c64e81eb14b2 0x3ec01b835f01c2) (w 0x5410c800f015e 0x14c01c40378012 0x1a45888093055e 0x11e14d82190106))) (q (q (w 0x15c28d873113c5 0xf34048871680a7 0x1840238a7500a6 0x62c00b8037151a) (w 0x2406680150432 0x2410c800f010e 0x9ac0204037802a 0x2c403482e70126)) (q (w 0x2d9401d4047815e 0xffa01dc4d115c6 0x10c01d835f0002 0x11c53a895309ce) (w 0x5c02b800f01c6 0x2401b82190316 0x1edc03a4001802a 0x148c03b817101d2))))) (q (q (q (q (w 0x402580d707ba 0x1cc40c5800f015e 0x86402b80370a36 0x102000c0150012) (w 0x2c45888093041e 0x231a01dc08300d2 0x29453a86b30142 0x62c00b80e30076)) (q (w 0x402b8219006e 0x7e201dc009002a 0x5c40698117100e 0xa6c15580b700d2) (w 0x355440b4041801e 0x1040528a750556 0x1e140c580170076 0x86401b80fb0f62))) (q (q (w 0x40048057002a 0x2c01c80e08003 0x19c00a8001002e 0x15c37084d115c6) (w 0x2d5201bc0010012 0x16cc47c83dd0256 0x1cc051800b19ee 0x1ec43c2829b007a)) (q (w 0x134c55e89e701f6 0x6c17d851b0e62 0xdc2688ae30dc2 0x15c00a80170002) (w 0x32c43f40378012 0xe62c186ff0a4e 0xdc00080db01c1 0x2c3a381128077)))) (q (q (q (w 0x279c398803d03c6 0xa6c01d84d10a36 0x5c000800900ae 0x37a01dc037002a) (w 0x5c00080090016 0x1d1c49e403d802a 0x3ec3c2803d11f2 0xec2c186f3011e)) (q (w 0xdc0008015002e 0x147c00587ce806f 0x18a01dc51b0e62 0x10604a85510536) (w 0x37402b80db0059 0x160c3798041011e 0x2400a800100e6 0x2c03f8cf2805b))) (q (q (w 0x1344571806706be 0x15c000802d00e6 0x34dc00a80170012 0xdac04088268083) (w 0x23c01d88c70fbe 0x1bcc016801b0082 0xdc28d87310b06 0x5c000800900ae)) (q (w 0x5143a5402d802a 0x21fc41488f711f2 0x1ec43c28073007a 0x42698abd01f6) (w 0x4b40168015002e 0x2d44634041814e 0xf446a88f711f2 0xb401b800900ae))))))))) (q (q (q (q (q (q (q (w 0x221c2768044807b 0x134c514800b10ee 0x10401e801a8087 0xf600a80170002) (w 0x21dc44380970f9d 0x1bcc0d9800b110a 0x3422020c0570b06 0x1f7c35980ab0152)) (q (w 0x21fc47b88f9118e 0xb401e808f0082 0xa6c01b85830de6 0x5c000800900ae) (w 0x1dc3ae402d802a 0x604074817116ae 0xe443f88730366 0x1bcc14d804b0196))) (q (q (w 0x1ba01bc5830dfe 0xe600a80010dc2 0x21ca01ec1f30001 0x21e4074804316ae) (w 0xe425f800b007a 0x5c000802d006e 0xde0048057002a 0x15c00d803b01c9)) (q (w 0xe606c81528037 0x255c52a8ab10e2d 0x6c01c800b079a 0x160c3798037011e) (w 0x5c0008009005a 0xfac3f94001802a 0x562ed80008017 0x82200dc1570001)))) (q (q (q (w 0x16bc026866707b6 0x1b4c0bb81a706b6 0x245c35586990d9e 0x1bfc07e8657099a) (w 0x1a9c54f84d3157a 0xb60f180570b06 0xde5aa82d715b5 0x292c53b805f1021)) (q (w 0xee5088039952a 0xdac4d98a9310e5 0x3a40b6812d086e 0xf602b88770166) (w 0xf401d845d110d 0x32c138888500ba 0x160c26986ff1452 0x6c00a8017001e))) (q (q (w 0x4e40e2403b8012 0x134c55e803903c6 0x178400d8017151a 0x242a01cc0150002) (w 0x21dc0c38b5d0496 0x2582020c87910e6 0xacc119804380f2 0xbb432e82a705ea)) (q (w 0x1bcc3988041001e 0xd7c01c85830a36 0x6c00a80170bc2 0xe6000803b0012) (w 0x8ec2c88029099d 0x85c4a98a59046e 0x21e44428887030e 0x3c407887b04e2))))) (q (q (q (q (w 0x6c00a803901f6 0x42f0800900ae 0xbd4153808a8053 0x9415182330292) (w 0x29dc03b816d022e 0x1bcc0078a4b0272 0x2a3400d80390b06 0x400a80090bc2)) (q (w 0x106014803b0536 0x20544d785071039 0x11668c8a551882 0x3c0b689d502dd) (w 0xb4c08d82e0808f 0xa6c023812d0e96 0x1c411b804e809b 0x5bc03b8025075a))) (q (q (w 0x101402680bf0266 0x2c09080f308a6 0x3c2f08045187a 0x3ec3cf80010076) (w 0x279c2c186a70de6 0x1042698abd09a2 0x6ac0d8817f03c6 0xe402b80290146)) (q (w 0x6c0048015002e 0x962f080008017 0x32a459083890059 0xed42d7855d013a) (w 0x1bcc0a1835b031e 0x134c55e85830d4e 0xe8c32c402d83c6 0x355414b404594aa)))) (q (q (q (w 0xb42a28045187a 0x3c005802514ea 0x1d6401d80010ad2 0x6c40bf804101f6) (w 0xe401480a30356 0x6c0048015002e 0x2c2f080ba8017 0xa40f180410002)) (q (w 0x6c00a80170072 0x2a3415580468003 0x414d8139004a 0xbda005c009002a) (w 0x12c065803d0556 0x160c37f8017001e 0x5400084d31452 0xa600580090036))) (q (q (w 0x21dc44381871755 0x201c159402d90f2 0x9d46a340398552 0x355414b814f02a2) (w 0x2ec01c8a750556 0x9401681e30196 0x5c00782a50052 0x3ec3d887850eb2)) (q (w 0x5400085830dfe 0x2c00480570036 0x401180088003 0x178402440018536) (w 0x2600085dd060e 0x178400080350019 0x2004c5dd0012 0x324000400b8056)))))) (q (q (q (q (q (w 0x15c03380ec802b 0x3d423640178026 0xe240bc86cd06e6 0x7840ed8593063e) (w 0x44c21980811536 0x229412f87470fbe 0xc441488df11ee 0x14a414d811901da)) (q (w 0x3ec3c2801300ae 0x5c000851b0e62 0x2c2688ae3002a 0x1014081401b8012) (w 0xcac3fe8b2701e6 0x664076802711ee 0x5400280170036 0x13443cf874315c6))) (q (q (w 0x2414d80fb0a36 0x15c00780010b42 0x162ed800b0026 0x176c000801f00c9) (w 0xd7c03d4005800a 0x414d8005003a 0x4002800c8017 0x1415d400b8016)) (q (w 0x161c07c400d8002 0x1b411e84330626 0x2b243eb400f8fc2 0x2fd422e40139a96) (w 0x25741e140178d0e 0x64001401b8f9e 0x11cc01987f10f7a 0x6c028819105de)))) (q (q (q (w 0x1d0c0ab8a8d0746 0x5c00488730a36 0x221444085bf0536 0x14005800d110e) (w 0x139c31f40198002 0x6c0ee821d18be 0x1e142b4815712da 0x16fc361888501f6)) (q (w 0x2af44398877044a 0x2204443800109a6 0x7e0ab800a803b 0x9f4243848f06ad) (w 0x25b40ee8c5f099e 0x1da400e87f1003e 0x21dc3618225034e 0x21cc2df80170032))) (q (q (w 0x21ec4438881110a 0x2af407d87850012 0x2c006856909a6 0x232200bc001000a) (w 0x23f447f80c9018a 0x160c37f81570196 0x4002800b001a 0xadc2814019802e)) (q (w 0x7607d87b10422 0x7433384c705b1 0x13142c883650706 0xf8413b8227077a) (w 0x6c40d5823d0102 0x3ec3c2808d0fc2 0x160c379851b0e62 0x20b44718009114e))))) (q (q (q (q (w 0x8400180cf000a 0x5c00080090536 0x5446488fd003e 0x76006800511fe) (w 0x187c18d840505c5 0x133431e80f3049e 0x3ec3cf80030c4a 0x8e3ff851b0e86)) (q (w 0x1ac169812d05b1 0x41c1d4808d017a 0x238c00f80170022 0x7401180070a82) (w 0x2400c829b11fa 0x760008005002a 0x1140098545167d 0x401081e304be))) (q (q (w 0x2af42c186f30012 0x5400c800d09a6 0x5c00f8005003a 0x16b4261831a8027) (w 0x22b452480f3006e 0x1e143f9889d1156 0x146c3a180fb0f62 0x860f184d3157a)) (q (w 0x170c0d38251082d 0x20141d78ca9099a 0x2582011c1e3119e 0x7542d682370772) (w 0x23343fb85bf16aa 0x171c5d4402583c6 0x2a7c01283af1952 0x11cc09080210046)))) (q (q (q (w 0x1e1408382cf0006 0x1d0c07d87b10f3e 0x160c35386f30a36 0x860f184d3157a) (w 0x1c008803f0a7d 0x1d2c09680c70132 0xa6c01080bd05a6 0x4c05181ab02fe)) (q (w 0x6400a801f003a 0x40028009002e 0x1e006800b0ad2 0x2005c01b02ad) (w 0x2204439800b0616 0xd40028009110e 0x2e0008007001a 0x3a008c0430111))) (q (q (w 0x1f44e981a90616 0x55c3c287310dfe 0xd407d851b0b06 0x2c0008007001a) (w 0x144648009114e 0xc2c003400f802a 0x15406340138002 0x3cc00987e102ae)) (q (w 0xaac04d87ff0006 0x2445388e3001e 0x3401a829b000a 0x540058001000e) (w 0x8cc15480108007 0x4b421382d305ea 0x1bcc0ab81e3018e 0xaac02c809b0b06))))))) (q (w 0x2c00a80030026 0x4004800d006a 0xa6c000802f000e 0x1a52) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h56 h59 h61 h78 h79 h92 h96 h97 h111 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2404417 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3937,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1083 18),(R Z2062 u120 120),Z2922⟩,⟨⟨Z310,Z4060,Z310,Z310⟩,(R u92 (R u82 Z1325 82) 92),Z2233,(R Z3229 u128 128)⟩,⟨⟨(R u79 Z543 79),Z4165,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u34 Z1720 34),(R u78 Z2359 78),Z3589⟩,⟨(R u18 (R u1 Z836 1) 18),Z1892,(R u119 Z2633 119),Z3813⟩⟩,⟨⟨⟨Z113,Z4000,Z113,Z113⟩,Z1141,Z2102,Z2966⟩,⟨⟨Z349,Z4106,Z349,Z349⟩,(R u96 (R u92 Z1427 92) 96),Z2257,Z3331⟩,⟨(R Z590 u28 28),Z1765,(R u63 Z2390 63),Z3651⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),Z2700,Z3859⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4022,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u56 Z1201 56),(R u98 Z2148 98),Z3004⟩,⟨⟨(R u1 Z417 1),Z4124,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1473 u31 31) u61 61),Z2276,Z3418⟩,⟨(R u78 Z653 78),(R u34 Z1802 34),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3721⟩,⟨Z966,(R Z1984 u55 55),(R u56 Z2756 56),Z3884⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4041,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1262,Z2200,Z3177⟩,⟨⟨(R u78 Z486 78),Z4142,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1535,(R (R Z2325 u111 111) u125 125),Z3519⟩,⟨(R (R u78 Z720 78) u80 80),Z1850,(R u98 (R u82 Z2577 82) 98),Z3762⟩,⟨Z1037,(R u56 Z2021 56),(R u127 (R u119 Z2849 119) 127),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3982,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1094 18),Z2067,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u79 Z328 79),Z4079,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u82 Z1332 82),Z2240,(R u63 (R u56 Z3266 56) 63)⟩,⟨(R u79 Z550 79),(R u98 Z1737 98),(R u78 Z2364 78),Z3596⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1900 u97 97),(R u56 Z2652 56),Z3828⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4005,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1154 u31 31) u55 55),(R Z2112 u97 97),Z2972⟩,⟨⟨Z362,Z4111,Z362,Z362⟩,(R u96 (R u92 Z1438 92) 96),Z2262,Z3341⟩,⟨(R u92 Z607 92),Z1777,Z2435,Z3680⟩,⟨Z917,(R u98 Z1944 98),(R (R Z2721 u55 55) u61 61),Z3863⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4026,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u96 Z1222 96),(R u98 Z2157 98),Z3016⟩,⟨⟨(R u1 Z424 1),Z4128,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1494 u95 95),Z2289,Z3432⟩,⟨(R u79 Z658 79),(R u34 Z1813 34),Z2511,Z3733⟩,⟨(R u18 Z974 18),(R u119 Z1994 119),(R u56 Z2767 56),Z3899⟩⟩,⟨⟨⟨(R u78 Z275 78),Z4045,(R u78 Z275 78),(R u78 Z275 78)⟩,Z1277,(R Z2218 u111 111),(R Z3198 u61 61)⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,(R u96 (R u78 Z1540 78) 96),Z2330,Z3536⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1860,Z2594,Z3773⟩,⟨Z1044,Z2029,(R u56 Z2870 56),Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3986,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1109 82),Z2080,Z2948⟩,⟨⟨Z333,Z4088,Z333,Z333⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2247,(R u63 (R u56 Z3272 56) 63)⟩,⟨(R u79 Z556 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2369,Z3633⟩,⟨(R u18 Z890 18),(R u34 Z1906 34),(R u56 Z2664 56),Z3835⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4011,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1176 u95 95),Z2117,Z2990⟩,⟨⟨Z382,Z4115,Z382,Z382⟩,Z1447,Z2268,Z3368⟩,⟨Z638,Z1789,Z2453,Z3686⟩,⟨Z934,Z1955,(R u119 Z2727 119),Z3873⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4031,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1236,Z2170,(R Z3092 u59 59)⟩,⟨⟨(R u65 Z441 65),Z4133,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1499 u95 95) u125 125),(R Z2300 u61 61),Z3488⟩,⟨(R u78 Z703 78),(R u98 Z1828 98),(R Z2537 u97 97),Z3739⟩,⟨(R u92 (R u82 Z1007 82) 92),(R Z2006 u111 111),Z2788,Z3904⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4051,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1286,(R (R Z2222 u111 111) u123 123),Z3221⟩,⟨⟨Z521,Z4152,Z521,Z521⟩,(R u78 Z1546 78),Z2337,Z3542⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1872,Z2610,Z3789⟩,⟨Z1064,Z2041,(R u56 Z2874 56),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3996,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1119 82),Z2089,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u79 Z341 79),Z4101,(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R Z1393 u95 95) u123 123),Z2253,Z3323⟩,⟨Z565,Z1754,(R u78 Z2375 78),Z3641⟩,⟨(R u82 Z903 82),(R u34 Z1922 34),Z2682,Z3848⟩⟩,⟨⟨⟨Z161,Z4016,Z161,Z161⟩,Z1188,(R u34 Z2128 34),Z2995⟩,⟨⟨(R Z401 u80 80),Z4119,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1464,Z2272,Z3397⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z1796 u97 97),Z2460,Z3706⟩,⟨Z938,Z1971,(R u119 Z2739 119),Z3880⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4036,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1248,(R Z2191 u59 59),(R u92 Z3112 92)⟩,⟨⟨(R u65 Z449 65),Z4138,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1527 96),Z2311,Z3496⟩,⟨(R u78 Z707 78),(R u98 Z1838 98),(R u34 (R u18 Z2551 18) 34),Z3758⟩,⟨Z1023,Z2016,(R Z2805 u120 120),Z3909⟩⟩,⟨⟨⟨Z303,Z4056,Z303,Z303⟩,(R u18 Z1306 18),Z2228,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z533 u15 15),Z4157,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u34 (R u1 Z1666 1) 34),(R Z2354 u14 14),Z3574⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),Z1880,(R (R Z2620 u55 55) u59 59),Z3803⟩,⟨Z1074,Z2052,(R u56 (R Z2883 u55 55) 56),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3938,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1087 18),(R Z2063 u120 120),Z2932⟩,⟨⟨Z316,Z4062,Z316,Z316⟩,(R u92 (R u82 Z1328 82) 92),Z2235,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z544 79),Z4166,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u34 (R Z1729 u2 2) 34),Z2361,Z3591⟩,⟨(R u18 (R u1 Z838 1) 18),Z1893,(R u119 Z2639 119),Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4002,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1150 u31 31),Z2103,Z2968⟩,⟨⟨Z353,Z4107,Z353,Z353⟩,(R u96 (R u92 Z1432 92) 96),Z2258,Z3333⟩,⟨(R u92 Z594 92),Z1766,(R u63 Z2394 63),Z3661⟩,⟨(R u82 Z912 82),(R u98 Z1938 98),Z2706,Z3860⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4023,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u96 Z1210 96),(R u98 Z2151 98),Z3012⟩,⟨⟨(R u1 Z420 1),Z4125,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1478,Z2281,Z3422⟩,⟨(R u78 Z654 78),(R u34 Z1810 34),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3722⟩,⟨Z967,(R u119 Z1987 119),(R u56 Z2757 56),Z3885⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4042,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1265,Z2205,Z3194⟩,⟨⟨(R u78 Z491 78),Z4143,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u78 Z1536 78),(R (R Z2326 u111 111) u125 125),Z3521⟩,⟨(R (R u78 Z721 78) u80 80),Z1852,(R u98 (R u82 Z2583 82) 98),Z3763⟩,⟨Z1038,(R u56 Z2025 56),(R u127 (R u119 Z2850 119) 127),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3983,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1100,Z2070,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z329,Z4081,Z329,Z329⟩,Z1341,Z2241,(R u63 Z3267 63)⟩,⟨(R u79 Z551 79),(R u98 Z1739 98),(R u78 Z2365 78),Z3613⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1901 u97 97),(R u56 Z2653 56),Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4006,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1155 u31 31) u55 55),(R Z2114 u97 97),Z2977⟩,⟨⟨Z373,Z4112,Z373,Z373⟩,(R u96 (R u92 Z1439 92) 96),Z2265,Z3347⟩,⟨(R Z613 u80 80),Z1779,Z2446,Z3682⟩,⟨Z922,(R u98 Z1948 98),(R (R Z2722 u55 55) u61 61),Z3864⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4027,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u96 Z1225 96),(R u98 Z2158 98),Z3017⟩,⟨⟨(R u1 Z426 1),Z4130,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1495 u95 95) u125 125),Z2294,Z3437⟩,⟨(R u79 Z659 79),(R u34 Z1815 34),Z2512,Z3735⟩,⟨(R u18 Z983 18),(R u119 Z1996 119),(R u56 Z2768 56),Z3900⟩⟩,⟨⟨⟨(R u78 Z281 78),Z4047,(R u78 Z281 78),(R u78 Z281 78)⟩,Z1280,(R (R Z2219 u111 111) u123 123),(R Z3199 u61 61)⟩,⟨⟨Z515,Z4149,Z515,Z515⟩,(R u96 Z1541 96),Z2331,Z3538⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1866,Z2597,Z3774⟩,⟨Z1051,(R u56 Z2030 56),(R u56 Z2871 56),Z3921⟩⟩⟩,⟨⟨⟨⟨Z88,Z3993,Z88,Z88⟩,(R u82 Z1113 82),Z2083,Z2958⟩,⟨⟨(R u79 Z334 79),Z4091,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1367 u31 31) u59 59),Z2249,Z3317⟩,⟨(R u79 Z557 79),Z1746,(R u78 Z2370 78),Z3635⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),(R u56 Z2665 56),Z3837⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4012,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,(R u34 Z2119 34),Z2991⟩,⟨⟨Z383,Z4116,Z383,Z383⟩,Z1452,Z2269,Z3375⟩,⟨(R u79 (R u78 Z645 78) 79),Z1790,Z2456,Z3697⟩,⟨Z935,Z1958,(R u119 Z2729 119),Z3874⟩⟩,⟨⟨⟨Z218,Z4032,Z218,Z218⟩,Z1239,Z2172,(R (R Z3093 u28 28) u59 59)⟩,⟨⟨(R u65 Z443 65),Z4134,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1500,(R Z2302 u61 61),Z3491⟩,⟨(R u78 Z704 78),(R u98 Z1829 98),(R Z2538 u97 97),Z3745⟩,⟨(R u82 Z1008 82),Z2011,Z2789,Z3906⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4053,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1288,Z2223,Z3222⟩,⟨⟨Z522,Z4153,Z522,Z522⟩,(R u96 (R u92 Z1643 92) 96),Z2341,Z3543⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1874,(R (R Z2615 u55 55) u59 59),Z3791⟩,⟨Z1069,Z2042,(R u56 Z2878 56),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3997,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1120 82),Z2091,(R Z2962 u123 123)⟩,⟨⟨(R u79 Z343 79),Z4103,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u96 (R u92 Z1421 92) 96),Z2254,Z3325⟩,⟨Z572,Z1756,Z2376,Z3642⟩,⟨(R u82 Z906 82),(R u34 Z1924 34),Z2693,Z3849⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4017,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u56 Z1189 56),(R u34 Z2131 34),Z2997⟩,⟨⟨(R Z403 u80 80),Z4121,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1469 u31 31) u61 61),Z2273,Z3412⟩,⟨(R u78 Z650 78),Z1799,Z2472,Z3716⟩,⟨Z941,(R Z1979 u55 55),(R Z2751 u125 125),Z3881⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4038,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1251,(R Z2193 u59 59),(R u92 Z3113 92)⟩,⟨⟨(R u65 Z450 65),Z4139,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1528 96),Z2320,Z3498⟩,⟨(R u78 Z717 78),(R u98 Z1839 98),(R u34 (R u18 Z2557 18) 34),Z3759⟩,⟨Z1025,(R u56 Z2017 56),(R u127 (R u119 Z2843 119) 127),Z3910⟩⟩,⟨⟨⟨Z304,Z4057,Z304,Z304⟩,(R u92 (R u82 Z1316 82) 92),Z2229,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z534 u15 15),Z4159,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u34 (R u1 Z1668 1) 34),Z2356,Z3575⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z1881,(R u119 Z2621 119),Z3806⟩,⟨Z1076,Z2055,(R u56 (R Z2884 u55 55) 56),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3939,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1089 18),Z2064,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z319,Z4063,Z319,Z319⟩,(R u92 (R u82 Z1329 82) 92),Z2236,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u79 Z545 79),Z4167,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u98 Z1735 98),(R u78 Z2362 78),Z3593⟩,⟨(R u18 (R u1 Z840 1) 18),Z1894,(R Z2644 u123 123),Z3826⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4003,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1151 u31 31) u55 55),Z2106,Z2969⟩,⟨⟨Z357,Z4108,Z357,Z357⟩,(R u96 (R u92 Z1433 92) 96),Z2259,Z3335⟩,⟨(R u92 Z599 92),Z1768,(R u63 Z2396 63),Z3665⟩,⟨(R u82 Z914 82),(R u98 Z1942 98),Z2707,Z3861⟩⟩,⟨⟨⟨Z194,Z4024,Z194,Z194⟩,(R u96 Z1213 96),(R u98 Z2152 98),Z3013⟩,⟨⟨(R u1 Z421 1),Z4126,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1479,Z2283,Z3427⟩,⟨(R u79 Z656 79),(R u34 Z1811 34),Z2488,Z3725⟩,⟨Z970,Z1988,Z2761,Z3886⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u14 14),Z4043,(R (R Z272 u2 2) u14 14),(R (R Z272 u2 2) u14 14)⟩,Z1268,Z2211,Z3196⟩,⟨⟨(R u78 Z498 78),Z4144,(R u78 Z498 78),(R u78 Z498 78)⟩,(R u96 (R u78 Z1538 78) 96),(R (R Z2328 u111 111) u125 125),Z3524⟩,⟨(R (R u78 Z723 78) u80 80),Z1854,(R u98 (R u82 Z2586 82) 98),Z3765⟩,⟨Z1039,(R u56 Z2027 56),(R u127 (R u119 Z2852 119) 127),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3984,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1103 82),Z2076,Z2946⟩,⟨⟨Z330,Z4083,Z330,Z330⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2242,(R u63 (R u56 Z3269 56) 63)⟩,⟨Z554,(R u98 Z1740 98),Z2367,Z3620⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1903 u97 97),(R u56 Z2654 56),Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4007,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u119 Z1165 119),(R Z2115 u97 97),Z2978⟩,⟨⟨Z377,Z4113,Z377,Z377⟩,(R u92 Z1440 92),Z2266,Z3352⟩,⟨Z618,Z1780,Z2448,Z3683⟩,⟨Z924,(R u98 Z1949 98),(R (R Z2724 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4028,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1231 u120 120),(R u98 Z2160 98),Z3071⟩,⟨⟨(R u65 Z434 65),Z4131,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1496 u95 95) u125 125),(R Z2297 u61 61),Z3469⟩,⟨(R u79 Z660 79),(R u98 Z1826 98),Z2513,Z3737⟩,⟨(R u18 Z986 18),(R u119 Z2000 119),Z2778,Z3901⟩⟩,⟨⟨⟨(R u78 Z282 78),Z4048,(R u78 Z282 78),(R u78 Z282 78)⟩,Z1282,(R Z2220 u123 123),(R Z3200 u61 61)⟩,⟨⟨Z516,Z4150,Z516,Z516⟩,(R u96 (R u78 Z1542 78) 96),Z2332,Z3539⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1867,Z2598,Z3784⟩,⟨Z1057,(R u56 Z2031 56),(R u56 Z2872 56),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3994,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1114 82),Z2086,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u79 Z335 79),Z4093,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u92 Z1370 92),Z2250,Z3318⟩,⟨Z558,Z1751,(R u78 Z2371 78),Z3637⟩,⟨(R u82 Z901 82),(R u34 Z1911 34),Z2671,Z3840⟩⟩,⟨⟨⟨Z146,Z4013,Z146,Z146⟩,Z1185,(R u34 Z2122 34),Z2992⟩,⟨⟨Z386,Z4117,Z386,Z386⟩,Z1453,Z2270,Z3380⟩,⟨(R u79 (R u78 Z646 78) 79),Z1792,Z2458,Z3703⟩,⟨Z936,Z1959,(R u119 Z2730 119),Z3875⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4033,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1242,Z2179,(R (R Z3094 u28 28) u59 59)⟩,⟨⟨(R u65 Z446 65),Z4135,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1507,Z2307,Z3493⟩,⟨(R u78 Z705 78),(R u98 Z1836 98),(R Z2539 u97 97),Z3749⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2013,Z2799,Z3907⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4054,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1293 18),Z2224,Z3223⟩,⟨⟨Z528,Z4155,Z528,Z528⟩,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2343,Z3553⟩,⟨Z795,Z1875,(R (R Z2616 u55 55) u59 59),Z3799⟩,⟨Z1070,Z2044,(R u56 (R Z2880 u55 55) 56),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3998,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1121 82),Z2093,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u79 Z344 79),Z4104,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u96 (R u92 Z1425 92) 96),Z2255,Z3327⟩,⟨(R Z588 u28 28),Z1763,(R u63 Z2385 63),Z3644⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),(R Z2696 u120 120),Z3854⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4018,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u56 Z1192 56),(R u34 Z2134 34),Z2998⟩,⟨⟨(R Z405 u80 80),Z4122,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1470 u31 31) u61 61),Z2274,Z3415⟩,⟨(R u78 Z651 78),(R u34 Z1800 34),(R (R Z2482 u111 111) u128 128),Z3718⟩,⟨Z963,(R Z1982 u55 55),Z2753,Z3882⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4039,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1254,(R Z2195 u59 59),(R u92 Z3117 92)⟩,⟨⟨(R u65 Z452 65),Z4140,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u96 (R u78 Z1529 78) 96),(R (R Z2323 u111 111) u125 125),Z3501⟩,⟨(R (R u78 Z718 78) u80 80),(R u98 Z1840 98),(R u34 (R u18 Z2560 18) 34),Z3760⟩,⟨Z1027,(R u56 Z2019 56),(R u127 (R u119 Z2846 119) 127),Z3911⟩⟩,⟨⟨⟨Z306,Z4058,Z306,Z306⟩,(R u82 Z1319 82),Z2230,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u79 Z539 79),Z4160,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u34 (R u1 Z1669 1) 34),Z2357,Z3577⟩,⟨Z830,Z1886,Z2623,Z3808⟩,⟨(R u18 Z1077 18),(R Z2060 u120 120),Z2912,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3981,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1093 18),Z2065,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z322 u15 15),Z4064,(R Z322 u15 15),(R Z322 u15 15)⟩,(R u82 Z1331 82),Z2239,(R u63 Z3265 63)⟩,⟨Z547,(R u98 Z1736 98),Z2363,Z3594⟩,⟨(R u82 (R u65 Z859 65) 82),Z1898,Z2647,Z3827⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1153 u31 31) u55 55),Z2109,Z2971⟩,⟨⟨Z361,Z4109,Z361,Z361⟩,(R u96 (R u92 Z1437 92) 96),Z2261,Z3339⟩,⟨(R u92 Z601 92),Z1770,(R u63 Z2399 63),Z3670⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1943 98),Z2719,Z3862⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4025,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1216 96),(R u98 Z2154 98),Z3015⟩,⟨⟨(R u1 Z423 1),Z4127,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1490,Z2285,Z3428⟩,⟨(R u79 Z657 79),(R u34 Z1812 34),Z2499,Z3726⟩,⟨(R u18 Z971 18),(R u119 Z1990 119),Z2762,Z3895⟩⟩,⟨⟨⟨(R (R Z273 u2 2) u14 14),Z4044,(R (R Z273 u2 2) u14 14),(R (R Z273 u2 2) u14 14)⟩,Z1274,(R (R Z2217 u111 111) u123 123),Z3197⟩,⟨⟨(R Z509 u66 66),Z4147,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u96 Z1539 96),Z2329,Z3531⟩,⟨(R u79 Z761 79),Z1855,(R u98 (R u82 Z2587 82) 98),Z3769⟩,⟨Z1043,(R u56 Z2028 56),(R (R u119 Z2855 119) u120 120),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3985,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1107 82),Z2077,Z2947⟩,⟨⟨(R u79 Z331 79),Z4085,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2243,(R u63 Z3270 63)⟩,⟨(R u79 Z555 79),(R u98 Z1742 98),(R u78 Z2368 78),Z3632⟩,⟨(R u18 Z885 18),Z1905,Z2656,Z3831⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4008,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u119 Z1174 119),(R Z2116 u97 97),Z2989⟩,⟨⟨Z378,Z4114,Z378,Z378⟩,(R u92 Z1444 92),Z2267,Z3353⟩,⟨Z637,Z1781,Z2450,Z3684⟩,⟨Z926,(R u98 Z1950 98),(R (R Z2726 u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4029,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1235,(R u98 Z2161 98),Z3085⟩,⟨⟨(R u65 Z437 65),Z4132,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1497 u95 95) u125 125),(R Z2299 u61 61),Z3471⟩,⟨Z664,(R u98 Z1827 98),Z2525,Z3738⟩,⟨(R u92 (R u82 Z998 82) 92),(R u119 Z2003 119),Z2787,Z3902⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4049,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1285,(R (R Z2221 u111 111) u123 123),(R Z3201 u61 61)⟩,⟨⟨Z520,Z4151,Z520,Z520⟩,(R u78 Z1545 78),Z2335,Z3540⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1868,Z2604,Z3787⟩,⟨Z1058,Z2039,(R u56 Z2873 56),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3995,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1115 82),Z2088,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u79 Z340 79),Z4097,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u92 Z1375 92),Z2252,Z3319⟩,⟨Z562,Z1752,(R u78 Z2374 78),Z3639⟩,⟨(R u82 Z902 82),(R u34 Z1916 34),Z2681,Z3847⟩⟩,⟨⟨⟨Z158,Z4014,Z158,Z158⟩,(R u56 Z1186 56),(R u34 Z2125 34),Z2994⟩,⟨⟨(R Z400 u80 80),Z4118,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1455,Z2271,Z3384⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z1795 u97 97),Z2459,Z3704⟩,⟨Z937,Z1965,(R u119 Z2738 119),Z3878⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4034,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1247,Z2181,(R (R Z3096 u28 28) u59 59)⟩,⟨⟨(R u65 Z447 65),Z4136,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1509,Z2309,Z3495⟩,⟨(R u78 Z706 78),(R u98 Z1837 98),Z2541,Z3756⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u56 Z2014 56),(R Z2802 u120 120),Z3908⟩⟩,⟨⟨⟨Z300,Z4055,Z300,Z300⟩,(R u18 Z1297 18),Z2226,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z532,Z4156,Z532,Z532⟩,(R u34 (R u1 Z1663 1) 34),(R Z2351 u14 14),Z3572⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z1877,(R (R Z2619 u55 55) u59 59),Z3801⟩,⟨Z1072,Z2046,(R u56 (R Z2881 u55 55) 56),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3999,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,Z2096,Z2965⟩,⟨⟨(R u79 Z346 79),Z4105,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u96 (R u92 Z1426 92) 96),Z2256,Z3328⟩,⟨(R Z589 u28 28),Z1764,(R u63 Z2388 63),Z3649⟩,⟨(R u82 Z909 82),(R u98 Z1936 98),(R Z2699 u120 120),Z3858⟩⟩,⟨⟨⟨Z185,Z4020,Z185,Z185⟩,(R u56 Z1198 56),(R u98 Z2145 98),Z3003⟩,⟨⟨Z406,Z4123,Z406,Z406⟩,(R (R Z1471 u31 31) u61 61),Z2275,Z3417⟩,⟨(R u78 Z652 78),(R u34 Z1801 34),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3719⟩,⟨Z964,(R Z1983 u55 55),(R u56 Z2755 56),Z3883⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4040,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1259,(R Z2196 u59 59),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R (R Z484 u2 2) u14 14),Z4141,(R (R Z484 u2 2) u14 14),(R (R Z484 u2 2) u14 14)⟩,(R u96 Z1530 96),(R Z2324 u111 111),Z3506⟩,⟨(R (R u78 Z719 78) u80 80),(R u98 Z1841 98),(R u34 (R u18 Z2561 18) 34),Z3761⟩,⟨Z1032,Z2020,(R u127 (R u119 Z2847 119) 127),Z3912⟩⟩,⟨⟨⟨Z307,Z4059,Z307,Z307⟩,(R u82 Z1323 82),Z2231,(R Z3228 u125 125)⟩,⟨⟨Z542,Z4161,Z542,Z542⟩,(R u34 Z1719 34),Z2358,Z3579⟩,⟨(R u18 (R u1 Z833 1) 18),Z1887,(R u119 Z2632 119),Z3810⟩,⟨(R u18 Z1081 18),(R Z2061 u120 120),Z2920,Z3935⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
