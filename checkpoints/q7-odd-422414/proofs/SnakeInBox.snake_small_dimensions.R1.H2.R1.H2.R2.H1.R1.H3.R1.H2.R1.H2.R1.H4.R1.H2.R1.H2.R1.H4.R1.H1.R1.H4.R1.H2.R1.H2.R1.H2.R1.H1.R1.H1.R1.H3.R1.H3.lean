import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s1761645 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 114852675792889672121417788) (lf 141838208024582) (lf 141838208024582)) (node (lf 128655344099466) (lf 3359103) (lf 128655344099466) (lf 128655344099466)) (lf 129207314800843) (lf 13208364209366475784230)) (node (node (lf 43433863536651) (lf 3416479) (lf 43433863536651) (lf 43433863536651)) (node (lf 16107577518) (lf 1490998) (lf 16107577518) (lf 16107577518)) (lf 7583965263) (lf 7584211023)) (node (node (lf 12282159251) (lf 3547567) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136309) (lf 1785946) (lf 66524279136309) (lf 66524279136309)) (lf 14564384919) (lf 13651140117479000129586)) (node (node (lf 1261710) (lf 3375473) (lf 1261710) (lf 1261710)) (lf 2072765) (lf 1810525) (lf 13872528070710125199448))) (node (node (node (lf 9799024774) (lf 1056863) (lf 9799024774) (lf 9799024774)) (node (lf 91277957943850287122169870) (lf 3473791) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1695823) (lf 66528037642313)) (node (node (lf 13892706439) (lf 3383707) (lf 13892706439) (lf 13892706439)) (node (lf 133053122240658) (lf 138550948364346) (lf 133053122240658) (lf 133053122240658)) (lf 63228026216531) (lf 7449960495)) (node (node (lf 1269787) (lf 3359063) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 1982578) (lf 8120639529) (lf 8120639529)) (lf 8120901705) (lf 68727597867093)) (node (node (lf 56628540203047) (lf 3359091) (lf 56628540203047) (lf 56628540203047)) (lf 1540280) (lf 6376087639) (lf 16711876792))) (node (node (node (lf 9597722763) (lf 909375) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 117659421818926) (lf 97318524510351) (lf 97318524510351)) (lf 100949364644900102929432590) (lf 1925322)) (node (node (lf 10403111059) (lf 3440943) (lf 10403111059) (lf 10403111059)) (node (lf 11437260579666835947542) (lf 133054732320846) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 52232775720983) (lf 1974385)) (node (node (lf 12550627475) (lf 3391835) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487963) (lf 133056342933606) (lf 33539064487963) (lf 33539064487963)) (lf 104576584825608357357961242) (lf 2040023)) (node (node (lf 58827026571307) (lf 3408249) (lf 58827026571307) (lf 58827026571307)) (lf 1630279) (lf 1802456) (lf 8389615675))) (node (node (node (lf 11476885643) (lf 8658067569) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 136351119769646) (lf 1450033) (lf 1450033)) (lf 114363102478478) (lf 68727060930637)) (node (node (lf 1237015) (lf 3359031) (lf 1237015) (lf 1237015)) (node (lf 12416639127) (lf 1753174) (lf 12416639127) (lf 12416639127)) (lf 12617996333166656897046) (lf 1974480)) (node (node (lf 14698373275) (lf 3424615) (lf 14698373275) (lf 14698373275)) (node (lf 102816283967642) (lf 136355683172466) (lf 102816283967642) (lf 102816283967642)) (lf 120960977617098) (lf 1990839)) (node (node (lf 129204361715851) (lf 3375485) (lf 129204361715851) (lf 129204361715851)) (lf 127007486173319) (lf 194621209395299) (lf 8255266907)))) (node (node (node (node (lf 1138823) (lf 2072796) (lf 1138823) (lf 1138823)) (node (lf 7315365933) (lf 3383707) (lf 7315365933) (lf 7315365933)) (lf 129206509461643) (lf 15503769766)) (node (node (lf 11745222795) (lf 3449251) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 113262180548666) (lf 1466419) (lf 1466419)) (lf 16174948559) (lf 7584210991)) (node (node (lf 14429642899) (lf 3342661) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136297) (lf 1884262) (lf 66524279136297) (lf 66524279136297)) (lf 1777753) (lf 13651140117478999998514)) (node (node (lf 1228942) (lf 3408241) (lf 1228942) (lf 1228942)) (lf 4228341815) (lf 16980353243) (lf 13872528070710125199416))) (node (node (node (lf 10134610055) (lf 1056831) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122137102) (lf 3506559) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 52232104534087) (lf 66528037642281)) (node (node (lf 13892968591) (lf 3178789) (lf 13892968591) (lf 13892968591)) (node (lf 133053390676114) (lf 117661569302606) (lf 133053390676114) (lf 133053390676114)) (lf 133055269986450) (lf 7449927759)) (node (node (lf 1269907) (lf 3424599) (lf 1269907) (lf 1269907)) (node (lf 16711622839) (lf 2031736) (lf 16711622839) (lf 16711622839)) (lf 16711885015) (lf 68727597867061)) (node (node (lf 127005338427527) (lf 3391859) (lf 127005338427527) (lf 127005338427527)) (lf 1540272) (lf 6376087631) (lf 8389615731))) (node (node (node (lf 10403045515) (lf 778303) (lf 10403045515) (lf 10403045515)) (node (lf 96768768688294) (lf 1425454) (lf 96768768688294) (lf 96768768688294)) (lf 114912858300615) (lf 1925290)) (node (node (lf 12013723795) (lf 3457327) (lf 12013723795) (lf 12013723795)) (node (lf 11437260579666835849238) (lf 136353267253326) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 48934106488855) (lf 111225898279995991999184976)) (node (node (lf 14698111123) (lf 3514795) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124557991190806554) (lf 133056611369066) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 104576584825608357357895706) (lf 2039991)) (node (node (lf 58827831894059) (lf 3424633) (lf 58827831894059) (lf 58827831894059)) (lf 56630687899719) (lf 1802448) (lf 8255332459))) (node (node (node (lf 13624369291) (lf 8658034801) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688749) (lf 102266795671606) (lf 62125695688749) (lf 62125695688749)) (lf 114363102445710) (lf 68727060930605)) (node (node (lf 5838921751) (lf 3408183) (lf 5838921751) (lf 5838921751)) (node (lf 12282290327) (lf 133055269191766) (lf 12282290327) (lf 12282290327)) (lf 12617996333166656798742) (lf 1974448)) (node (node (lf 120409073868939) (lf 3457383) (lf 120409073868939) (lf 120409073868939)) (node (lf 1548349) (lf 138554706460786) (lf 1548349) (lf 1548349)) (lf 120960977617050) (lf 1892567)) (node (node (lf 129205167022219) (lf 3391869) (lf 129205167022219) (lf 129205167022219)) (lf 126458200121478) (lf 13208364209916567371846) (lf 114852675792889672658419804)))) (node (node (node (node (lf 1204359) (lf 2072764) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 3408255) (lf 1433647) (lf 1433647)) (lf 119860593516682) (lf 66528037642343)) (node (node (lf 13892706443) (lf 3482023) (lf 13892706443) (lf 13892706443)) (node (lf 63225610018867) (lf 1523770) (lf 63225610018867) (lf 63225610018867)) (lf 16107839694) (lf 7449960551)) (node (node (lf 12282159239) (lf 3457359) (lf 12282159239) (lf 12282159239)) (node (lf 8120639543) (lf 1917034) (lf 8120639543) (lf 8120639543)) (lf 8120901719) (lf 16309174450)) (node (node (lf 160532187676712) (lf 3441009) (lf 160532187676712) (lf 160532187676712)) (lf 4228341807) (lf 1810651) (lf 13872528070710125068344))) (node (node (node (lf 11208351879) (lf 1007711) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943849737030778894) (lf 3539327) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 100949364644900102929465414) (lf 109412288176133265261609034)) (node (node (lf 927837190347636870) (lf 3326245) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1499191) (lf 119860592590926) (lf 1499191) (lf 1499191)) (lf 1761367) (lf 7449927727)) (node (node (lf 1532059) (lf 3490135) (lf 1532059) (lf 1532059)) (node (lf 16644513974) (lf 2064508) (lf 16644513974) (lf 16644513974)) (lf 16644776150) (lf 2040051)) (node (node (lf 126456052375686) (lf 3424627) (lf 126456052375686) (lf 126456052375686)) (lf 1507504) (lf 6376054863) (lf 8389615723))) (node (node (node (lf 11476787339) (lf 14093889000143992897598) (lf 11476787339) (lf 11476787339)) (node (lf 96768768655502) (lf 126455514972206) (lf 96768768655502) (lf 96768768655502)) (lf 114912858300559) (lf 15772237994)) (node (node (lf 14161240211) (lf 3506479) (lf 14161240211) (lf 14161240211)) (node (lf 11437260579116744491030) (lf 138552290541646) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 52232641470487) (lf 111225898279995991999184944)) (node (node (lf 12550627467) (lf 3342691) (lf 12550627467) (lf 12550627467)) (node (lf 103366643826842) (lf 138554169589866) (lf 103366643826842) (lf 103366643826842)) (lf 121510733439179) (lf 1990887)) (node (node (lf 58827026554891) (lf 3449251) (lf 58827026554891) (lf 58827026554891)) (lf 56630687948871) (lf 1769680) (lf 8255332443))) (node (node (node (lf 13624500363) (lf 3162371) (lf 13624500363) (lf 13624500363)) (node (lf 7583703087) (lf 113261912113206) (lf 7583703087) (lf 7583703087)) (lf 113813011087502) (lf 7584211051)) (node (node (lf 47832446984211) (lf 3522871) (lf 47832446984211) (lf 47832446984211)) (node (lf 828762948696850582) (lf 136353804124246) (lf 828762948696850582) (lf 828762948696850582)) (lf 14564384979) (lf 1990771)) (node (node (lf 103364428988556) (lf 3539303) (lf 103364428988556) (lf 103364428988556)) (lf 1548475) (lf 120960977551514) (lf 1892535)) (node (node (lf 102266259726474) (lf 3416479) (lf 102266259726474) (lf 102266259726474)) (lf 1663051) (lf 13208364209916567371814) (lf 114852675792889672658419772)))) (node (node (node (node (lf 1204363) (lf 16980345020) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169894) (lf 3441023) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 128656686538890) (lf 66527500754985)) (node (node (lf 11745222791) (lf 3547567) (lf 11745222791) (lf 11745222791)) (node (lf 63225878470707) (lf 133053390143546) (lf 63225878470707) (lf 63225878470707)) (lf 1728595) (lf 7449960527)) (node (node (lf 14429642887) (lf 3490127) (lf 14429642887) (lf 14429642887)) (node (lf 8120639541) (lf 1966192) (lf 8120639541) (lf 8120639541)) (lf 8120901717) (lf 68727597867123)) (node (node (lf 56628540153895) (lf 3482023) (lf 56628540153895) (lf 56628540153895)) (lf 4228309039) (lf 2072797) (lf 13872528070709319761976))) (node (node (node (lf 13355835527) (lf 909407) (lf 13355835527) (lf 13355835527)) (node (lf 97318524510375) (lf 100067235512366) (lf 97318524510375) (lf 97318524510375)) (lf 100949364644900102929465358) (lf 109412288176132714901618730)) (node (node (lf 5570453523) (lf 3408175) (lf 5570453523) (lf 5570453523)) (node (lf 11437260579666835947558) (lf 1687630) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 52232775721043) (lf 7449731119)) (node (node (lf 1794203) (lf 3359067) (lf 1794203) (lf 1794203)) (node (lf 1531963) (lf 131956831289446) (lf 1531963) (lf 1531963)) (lf 104576584825608357357961290) (lf 2040039)) (node (node (lf 1400875) (lf 3375481) (lf 1400875) (lf 1400875)) (lf 178126521466952) (lf 14832836817) (lf 8389615707))) (node (node (node (lf 13624270987) (lf 8658067577) (lf 13624270987) (lf 13624270987)) (node (lf 96218677297294) (lf 131953073193006) (lf 96218677297294) (lf 96218677297294)) (lf 114363102478534) (lf 68727060930667)) (node (node (lf 1220754) (lf 3522863) (lf 1220754) (lf 1220754)) (node (lf 12416639143) (lf 119861129461846) (lf 12416639143) (lf 12416639143)) (lf 12617996333166656897094) (lf 111225898279995991730552880)) (node (node (lf 14698111115) (lf 3359079) (lf 14698111115) (lf 14698111115)) (node (lf 103366643761306) (lf 133057014022256) (lf 103366643761306) (lf 103366643761306)) (lf 121510733373595) (lf 1990871)) (node (node (lf 129205167055019) (lf 3187075) (lf 129205167055019) (lf 129205167055019)) (lf 56630151012359) (lf 63229100089443) (lf 8255332411))) (node (node (node (lf 5301985295) (lf 3350935) (lf 5301985295) (lf 5301985295)) (node (lf 16174686383) (lf 117659958689846) (lf 16174686383) (lf 16174686383)) (lf 1712209) (lf 7584211047)) (node (node (lf 47832446984199) (lf 3522875) (lf 47832446984199) (lf 47832446984199)) (node (lf 1515577) (lf 138552827412566) (lf 1515577) (lf 1515577)) (lf 119311441649815) (lf 13651140117479000129618)) (node (node (lf 1261718) (lf 3391851) (lf 1261718) (lf 1261718)) (lf 16980091067) (lf 120410617757850) (lf 1761463)) (node (node (lf 128654538793098) (lf 3441021) (lf 128654538793098) (lf 128654538793098)) (lf 58829979639883) (lf 13208364209916567142438) (lf 114852675792889672658288700)))))
set_option maxRecDepth 65536 in
private def p1761645 : Prog := (q (q (q (q (q (q (q (q (w 0xa5616781a30529 0xa540cf81ad052d 0xa5e13a8272852b 0x9ce139827504c9) (w 0x8520f0c18503c1 0x9ba167c2290502 0xa0c14042dd8506 0x604112825a8503)) (q (w 0x96e140826e844b 0xb7411c4281842a 0x98614182608473 0x852043c069010d) (w 0x1cc044428b8516 0x95e130825685bb 0x6140f382730369 0x6d60d28217032e))) (q (q (w 0x182130c1230371 0x8c00442df8056 0x916133824485c3 0x8d4123c253048d) (w 0x93e141824e846b 0x8b4077821f0485 0x90e143821481df 0xa1e0b5816d056d)) (q (w 0xae415bc1690581 0x92e13a824a85c7 0x9bc124c2830491 0x8cc133828885cb) (w 0x8da119c08b042a 0x9f413d4237844e 0xb9e0f581fe84cf 0x87e032821f0459)))) (q (q (q (w 0x15602a80510011 0x942116c05300bd 0x6140bf425184fa 0x95e12b81b682ff) (w 0x9b2174c27303cd 0xa0c134426d84ea 0x79e13781e68507 0x152138c26704e1)) (q (w 0xbae0318061008e 0x411582770439 0x1c403a800180ca 0x1d613e826a80e3) (w 0x8ec0f281310161 0x9ac114822104de 0x4c6109820904d2 0x4bc058823903c9))) (q (q (w 0x82409881c3026a 0x17a097c213041a 0x4d602981318082 0x98a10ec04f00c1) (w 0x71c0e1422984ce 0x47607d811c8457 0x8fa11cc081012d 0xa40314227844e)) (q (w 0x4be0e3812e8477 0x1f211fc2e9036d 0x64014802b00aa 0x25a014c05f00c6) (w 0x98e11c80558032 0x17a134c27d04bd 0x9c004426b8086 0xba603b802c84ef))))) (q (q (q (q (w 0x9640c7810b0301 0x8c4110822304be 0x5dc039808d045e 0x42e109820f041a) (w 0x7920c0c27504b1 0x1e404b4213828a 0xabc0b582c080f3 0x1a412b817c8443)) (q (w 0x88e1078209030a 0xa1c15681690555 0xc601880628463 0x95e15c816d055d) (w 0x792032c0ef00c9 0x71c077c21504b6 0x96e128828484b3 0x56c0ac801b020d))) (q (q (w 0x9d607080e884bf 0xa12143c2850429 0x9ee10a827b04fa 0x9e40fe427d83f6) (w 0x936129824c850b 0x85406982270519 0x78413981b281a7 0x8f6120823c844f)) (q (w 0x2c610a80b1051a 0x3ec08c800f022d 0x8a40fd400f822e 0x16c0af40fb8366) (w 0x64400e810480b7 0x51414841058326 0x96c0a841b38532 0x37406a4151842a)))) (q (q (q (w 0x90607a810c8453 0x1e20f0c21b03c1 0xa3410a40798046 0x856144821484a7) (w 0x90208bc0f1022d 0x5ca120c1a501fe 0xb9409c425b82c2 0x5403f41e583ca)) (q (w 0x124093815a80ff 0x31401d81e484e7 0x66c0cc806483cb 0xa3605080ec8513) (w 0x352148c1010321 0xa2a06ac0490146 0x65c0fd429983ea 0xaae07080ea83f7))) (q (q (w 0x7ea0adc04f02b5 0xd409541fb838e 0x41c0ae42ad82ba 0x97c0958007006a) (w 0x41e1568158806b 0x576121826d037d 0x4dc0a780fd022d 0x46208bc249049e)) (q (w 0x4660818195002a 0x5f209bc1c705cd 0x45a0a7c18700ce 0x4a409c41178252) (w 0x61e025800882fb 0x6260c4818b0511 0x46a04bc06d012d 0x7d408b411b8056)))))) (q (q (q (q (q (w 0x62e021822c822f 0x8e20cac05700c1 0x6604b801900da 0x70a036c04700c5) (w 0x1d40e14097814e 0x6fe04e822280eb 0x10602280410011 0x4ba02dc12b00b5)) (q (w 0x9c170412f814e 0x88e07182a08387 0x9aa116c26300c1 0x13402f423980a2) (w 0xa4c07382a0849f 0x9ae06e80e884c7 0x246075809101ad 0x98c02681c300c1))) (q (q (w 0x1de03b819281af 0x70e06b805100c1 0x70c06e80510121 0x54a028c26301ae) (w 0x8d4045409181fe 0x35e0a281e48117 0x7cc0bb82250429 0x74c0ef81b282a7)) (q (w 0x8c0c341b3851e 0x61e031805f004e 0x10403c80230459 0x6cc15081870176) (w 0x1e607180cf01ca 0x5604a80150125 0x38e0f0819f0501 0x4da0c3c1a905b9)))) (q (q (q (w 0x5a40be4137842e 0x6a60b5824082fb 0x38a0d9c1f303f5 0x85c12c40e38436) (w 0x3ee10c80fa8387 0x6ca0a9c1a502a5 0x7ac0e141a58436 0x45e0b481168367)) (q (w 0x2aa0b4c0e50525 0x1400580bd03b2 0x12e0258130800b 0x20413b80530209) (w 0x3b405c802b00be 0x33c04a8093002a 0x2dc07640158446 0x3941498223002a))) (q (q (w 0x64400e807c802b 0x96c08b401d8326 0xac020806280a7 0x18405d805480fb) (w 0x5a4111802300c6 0x1f409082ae80ab 0x1560b480550446 0x1f6168818505b1)) (q (w 0x7840e382750599 0x6140db8265052e 0x82c16182c90596 0x5404c80790422) (w 0x74c0ec81dd00aa 0x82c11f40818446 0x5404c80790422 0xb0c05f818500aa))))) (q (q (q (q (w 0xb2c11181dd0102 0xb2a02ac22303a6 0x3fc0c740798196 0x5a404f82c68103) (w 0x19200ac055002a 0x71c16640558192 0x78a032c2cb0592 0x5140be4093830a)) (q (w 0x2ae0a280e2812b 0x85c0f5827b026d 0x2e606f8204816f 0x2260448235021d) (w 0x44204bc129012d 0x87a05dc0f50356 0x24a05ec0c30182 0x26415540938436))) (q (q (w 0x28605080ea8193 0x5c2065c0bf04e9 0x7ac16940cf829a 0x1a411940df83da) (w 0x22c05d40e5835a 0x65c07d408b80d2 0x3ee0f982d481db 0x44615281f10599)) (q (w 0x45e0fb81f105b5 0x45c15481eb054d 0x2460fc8090822f 0xb6a01bc03700b9) (w 0x79a02ec0df01f6 0x3ee0c280df859e 0x61a0b4c1eb0599 0x5b405d4187802a)))) (q (q (q (w 0x1600680048177 0x392006c1f5012d 0x54069409781ce 0x2260d7808881a7) (w 0x242045c1ab0115 0x39c045409182d6 0x2400b805a8117 0x18402f81310016)) (q (w 0x374050405b80b2 0x5340ba40a1810a 0x4c6042828c81cb 0x540a281b30599) (w 0x28415c82a50596 0x4c405f8085052a 0x540a280ee829b 0x5403e80de82d7))) (q (q (w 0xb6415382d7028a 0x4c405f814d0576 0x28408b8085052a 0x5ac15c407d83ba) (w 0x45c15280650596 0x25401c824e8143 0xae4109826f0492 0xb2403282cb0582)) (q (w 0x16e02d826b017e 0x9bc157812300a5 0x2840a28213035e 0x19416582c10572) (w 0x16c07480bf0592 0x4c016405380fa 0x48c031805f000a 0x58404a81730072))))))) (q (q (q (q (q (q (w 0x36c14c80b7049a 0xabc09180e4800b 0x540028039835e 0xb2c16082b9054a) (w 0x16c0298085059a 0x282002c2c900fa 0x1f402d80bf0072 0x5940674005800a)) (q (w 0x81a002c1d3000a 0x1401cc0e102ce 0x784161400583b2 0x5140fe827f052e) (w 0x19416682c7032e 0x17406d82c50572 0x16e0cf82c280a7 0xb1c15c81450369))) (q (q (w 0x1e416182c5059a 0x2640748077017e 0x1406e829303ba 0x77403b805280bb) (w 0x17407582930596 0x540554053800a 0xb0c16382cb00ca 0x77408b82b9054a)) (q (w 0x16c163405380a6 0x17604f81ba80b7 0x1402980798526 0x1f60cf80fa80a7) (w 0xb0a029c1d900a5 0xb1c03281e3030a 0x14e0ef8052812b 0x77c00240a18172)))) (q (q (q (w 0x7dc16440058526 0x32c03e40ab854a 0x76415280150156 0xae416582c3028a) (w 0x77c0508053058e 0x14c02e800480a7 0x4c08e400583ba 0x10411d40138036)) (q (w 0x17a001c2310006 0x77c0018045009e 0x4e00980608007 0x89a00dc12b02bd) (w 0xb141668065032e 0x1060c2820f0412 0xaca022c1630405 0x22027c2bd02da))) (q (q (w 0x14e0018135032a 0x15c02980170035 0x76400181350012 0xc009401783be) (w 0x12c0044013804a 0xe0ef80130006 0x5c00181df0461 0x104163400383ba)) (q (w 0x52c0b840138586 0x6e0a582ca802f 0xb1404a82710349 0xb1c16682c90596) (w 0xb140c280ec804b 0xb3416580650586 0x106106820f058e 0x92029c0030541))))) (q (q (q (q (w 0x58c0b082090372 0x50402f81570322 0x6c06281d703b6 0x5d40b980530442) (w 0x5b415a402584ae 0x46c09f806280a7 0x6e4066828d0056 0x394012800302ea)) (q (w 0x14e02982be804b 0x15e15d816d0561 0xc14f816d0539 0x5d40a582e280bb) (w 0x960b98165004a 0x47c0a180130035 0x4e012812303b6 0x6e0128123058d))) (q (q (w 0xc015801900c1 0x9408f81be812b 0x5c40b080408143 0x94091811f0026) (w 0x4e11081d703b6 0x106015806d0129 0x10416580a10525 0xb0c16480b902ee)) (q (w 0x6c00982a1058a 0x88400181d703b6 0x4e17181d105c6 0x164175807f01b1) (w 0xb0c034810b054a 0x27c149801f03b6 0xb1c0dd82c90152 0x62c15782a1058a)))) (q (q (q (w 0x6e009800303ae 0x9400d81b10249 0x16402380188037 0xa4c015806100c6) (w 0x76c16181770142 0xb1416381d70592 0x6c09182cb0542 0x74400980250006)) (q (w 0x6e0b280128033 0x95a020c12f0545 0x6406740638032 0x45410e407f8036) (w 0x18c00d81cd020e 0x1fc00c8013004a 0x5b406280408027 0x14c15c804f00ae))) (q (q (w 0x594110401980ba 0x960eb82568037 0x640b8813d02b5 0x66012801b0442) (w 0x6400d801704ad 0x36403d8008802f 0xe00980030152 0x1c01982e901b1)) (q (w 0x17c030800b0006 0x94110801300b2 0x11c0044003802e 0x64401481030086) (w 0xae400180130326 0xc0098291056e 0xc10181670007 0x30c03380b28007)))))) (q (q (q (q (q (w 0x4e0018150800f 0x4e200bc0030275 0xc08740198006 0x96001810c8037) (w 0xb3a014c0030161 0xc07740338006 0x10e00182528083 0xa1a023c0030485)) (q (w 0xc145404f8006 0x15e001821480a7 0x34a02cc00301ad 0xc0a9405d8006) (w 0x1ee001815c80c7 0x22203fc00301c5 0xc13e40898006 0x28600180b6812b))) (q (q (w 0x22a04bc003012d 0xc03e408b8006 0x2a600180de80fb 0x5a001c0030009) (w 0x7341644005849a 0xabc00f808a802f 0x27c08f81230526 0x6e415c82a10132)) (q (w 0x7440e782c30376 0x86416640ab83a6 0x1cc04440b1858e 0x74c001407381fe) (w 0x7d409480128167 0x2460b080908027 0x2de0bc80f302f5 0xa1203ac075009d)))) (q (q (q (w 0x7b40cb82190066 0x32e12380528067 0xa6a043c1ad010d 0x6a2066c01500a2) (w 0x14a065c1f90196 0x160d580f5000a 0x14e0f581c70129 0x17204ac20b0165)) (q (w 0x7d4160405d814e 0x2b60568050819f 0xae015803105bd 0x2b4018c0150549) (w 0x2b404a80cc815b 0xb1c10d82ca812b 0x74c059c0b3015b 0xb2c10b82cc819b))) (q (q (w 0xabc13080cc81a7 0x21e0738086819b 0x20206bc19f02fd 0x54039408183f2) (w 0x1ce0d380ca802b 0x202065c1eb0455 0x86c03e4081834e 0x14e10b805280fb)) (q (w 0x2ea019c19d0065 0x34c00140d9803e 0x37e0b2820301bb 0x2b4066801f00f1) (w 0x94404840ad8006 0x61c08f822f02e6 0x3240694015802a 0x2b40668003002a))))) (q (q (q (q (w 0x5606f82c100f2 0x7603c80850039 0xb40708011006d 0x17c001800b01a6) (w 0x54024804b00c2 0x424152801d058a 0xe03c8085019a 0x2cc00180b901b9)) (q (w 0x314020400383a6 0x52406380548017 0x23c0c14011828e 0xfc01e8000802b) (w 0x4a402c40018186 0x7c04e808a803b 0x4c06a8074805b 0x4cc06b40378252))) (q (q (w 0x30c00380670152 0x86c021823d030a 0x3e40358182800f 0xce0e38032807b) (w 0x1d201fc1d50591 0x106053805d04e6 0xa82025c261055d 0x2ac06940558006)) (q (w 0x164101816700b3 0x16401c80b080b3 0xb6090802c80b3 0xb2202ec01f055d) (w 0x75c164405f83b2 0x1ae0e282c880cf 0x7fa03ac0590401 0x164014407980b2)))) (q (q (q (w 0x10e02c80428053 0x13a023c059008d 0x16402b404f80b2 0xd60de803480af) (w 0x18a042c1bd020d 0x16403d406380b2 0x1960de806480f7 0x4a045c059012d)) (q (w 0x164002401380b2 0x1ce02c8072800b 0x72005c0590015 0x16401b401d80b2) (w 0x10602c8040806f 0x22013c02700d9 0x9c03080230472 0x92c0234023809a))) (q (q (w 0x7c045402782fa 0x18c07b8070809b 0x5dc0348081029e 0x144018405981ce) (w 0xac01e80088063 0x41403982c48013 0xa92015c2c1055e 0x28c05380490452)) (q (w 0x48c02d80290026 0x5d4018811f0056 0xb0c00182a102c2 0x16a001c0cf0582) (w 0xa616181ab0096 0x5c201ec16502e1 0x73c01e803b0006 0x74c15081d10572)))))))) (q (q (q (q (q (w 0xe00b81e9017e 0x9e16080cf004d 0x3f40ac816f001d 0xb140cb8177031a) (w 0x9841488127058e 0x92c13482af0032 0x5a4023804f000a 0xec0138045059a)) (q (w 0xa8401880030286 0x74c16180290572 0xe00b81cf03a2 0xdc06580d10549) (w 0x59416081290026 0x28402380db04da 0xc165816900ca 0xb2a002c161059a))) (q (q (w 0xa4a005c0030016 0xb2a007c2af01b2 0x3a009c003028a 0x3e130809f023e) (w 0x2fc03e82c70372 0xc16580e901d6 0xfc06d80130586 0x5e02b8245000a)) (q (w 0xb0c0dc800f0375 0xa2412a80b6801f 0x624003819b017a 0x3c163807d032e) (w 0x17c150803f0586 0x15c12280470302 0x1e40e481cb00ea 0xb2c027826702c2)))) (q (q (q (w 0xb2c00b81450006 0x1e00282cd0006 0x47c04c805d0111 0xa4c03781b90376) (w 0x304000400f855e 0x2bc05a809b0042 0x8dc11e8087011a 0x3c16380d704ba)) (q (w 0xabc03480a301ea 0x404037829300d6 0x64c03b80fd02aa 0x7b416082c50322) (w 0xa84003811103de 0x1401f805f0586 0x616680030596 0x664049801100fd))) (q (q (w 0xa4a002c0030596 0x264157809f009a 0x1416381bb04c2 0x2840418047052e) (w 0xb0c029816900ca 0x77c0ed80670542 0xc16580010572 0xa4a000c161059a)) (q (w 0x98404f82af035e 0x6440898014800b 0xabc14982c50326 0xb1c0d081a3033a) (w 0x401480eb000a 0xb1408c8008800f 0x68c0ce82af0526 0x1c0dc82c70342))))) (q (q (q (q (w 0xb02003c0010052 0x1dc14882a5001a 0x68c16282af0526 0x2616680330342) (w 0x2416380050375 0x36c09b82790506 0x58416682cb000e 0xa84001803f00ca)) (q (w 0xa40ee81db0572 0x7416040018002 0x19415082b90522 0x7740ed82af058a) (w 0xa40d0819d007e 0xb2a003c0030596 0x2a004c003003a 0x19400182cb028a))) (q (q (w 0x2e00381690006 0x76c16180c50125 0x11c14b800b0572 0xc165816900ca) (w 0x31403e4007800e 0x2e00182cb0026 0xa44149802d055d 0x7b416082c500ee)) (q (w 0xae4005811103de 0x1c01f80670586 0x92003c055059a 0x3d4122808501fa) (w 0xb0c01480570056 0x402f81dd02d2 0x98415781b9023e 0x2e0968007058e)))) (q (q (q (w 0x2ec00f809f0525 0xabc0dd81b9023e 0xa4a006c057048a 0x9400f80f1002a) (w 0xd407e81930036 0xfc157811f010a 0x4400482c08023 0x34161803f00ca)) (q (w 0x40018057048a 0xb1c13081b90376 0x2c150812d000e 0x1dc07e800e8013) (w 0x7b416281910326 0xb1c13082cd0222 0x14004400b800e 0x2c00382c70376))) (q (q (w 0x260118292800b 0x1bc0208087054a 0xa840338193020a 0x8dc0ed82c303be) (w 0x164004400d8086 0x29c12f82a50582 0x704093802f014a 0x34162817700f6)) (q (w 0x13c0c0826d04d2 0xb0c0148065008e 0x77c0ed80670542 0xabc00580050572) (w 0xb1c0dd82610132 0xc1658001000e 0x39012a 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1761645 : (runProg 5 (evenMask 217) (s1761645,get4 s1761645 0) p1761645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h8 h12 h16 h95 h97 h111 h112 h114 h123 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u12 (R u8 Z782 8) 12) 16)
  have u14 := (R u16 (R u12 (R u8 Z788 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 Z794 8) 12) 16)
  have u18 := Z883
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u86 := (R u114 (R u82 Z912 82) 114)
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u78 := (R u114 (R Z3954 u14 14) 114)
  have u79 := (R u114 (R Z3974 u15 15) 114)
  have u17 := (R u114 Z4002 114)
  have u81 := (R u114 Z4004 114)
  have u96 := (R u114 (R Z4072 u32 32) 114)
  have u33 := (R u114 Z4088 114)
  have good : Claims4 f s1761645 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3201,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R Z1074 u81 81) u86 86),Z3880,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,Z1892,(R Z2620 u59 59)⟩,⟨⟨Z316,Z3331,Z316,Z316⟩,⟨(R (R (R Z1231 u72 72) u84 84) u86 86),(R u114 Z4043 114),(R (R (R Z1231 u72 72) u84 84) u86 86),(R (R (R Z1231 u72 72) u84 84) u86 86)⟩,(R u8 Z2021 8),(R u63 Z2814 63)⟩,⟨⟨(R u79 Z550 79),Z3620,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1398,(R u114 Z4126 114),Z1398,Z1398⟩,(R u123 Z2206 123),(R Z2934 u59 59)⟩,⟨⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z3826,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,(R u96 (R u78 Z1542 78) 96),Z2329,(R Z3092 u59 59)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u63 Z3235 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1153,Z3884,Z1153,Z1153⟩,Z1958,Z2664⟩,⟨⟨(R u79 Z344 79),Z3341,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z4064,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,Z2076,(R u63 Z2821 63)⟩,⟨⟨Z618,Z3716,Z618,Z618⟩,⟨(R u12 Z1414 12),(R u114 Z4148 114),(R u12 Z1414 12),(R u12 Z1414 12)⟩,(R u12 Z2243 12),Z2977⟩,⟨⟨Z935,Z3833,Z935,Z935⟩,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R u63 Z2394 63),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R u63 Z3245 63),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1158,Z4023,Z1158,Z1158⟩,Z1983,(R (R (R (R Z2747 u113 113) u118 118) u119 119) u125 125)⟩,⟨⟨(R u65 Z443 65),Z3539,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1364 u59 59),Z4111,(R Z1364 u59 59),(R Z1364 u59 59)⟩,Z2177,Z2859⟩,⟨⟨(R u79 Z656 79),Z3735,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1453,Z4155,Z1453,Z1453⟩,Z2299,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z1027,Z3859,Z1027,Z1027⟩,Z1746,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),(R u63 Z3128 63)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R u63 Z3266 63),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1182,Z4032,Z1182,Z1182⟩,(R (R Z2008 u111 111) u119 119),Z2767⟩,⟨⟨Z512,Z3572,Z512,Z512⟩,⟨(R u123 Z1377 123),(R u114 Z4117 114),(R u123 Z1377 123),(R u123 Z1377 123)⟩,(R Z2193 u59 59),(R (R (R (R Z2906 u116 116) u118 118) u119 119) u128 128)⟩,⟨⟨(R u79 Z660 79),Z3787,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1499 u95 95) u125 125),Z4165,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R (R Z2323 u111 111) u125 125),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z1065,Z3873,Z1065,Z1065⟩,Z1791,(R (R (R Z2513 u17 17) u33 33) u50 50),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z3224 u118 118) u122 122) u125 125) u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u18 Z1094 18),Z3881,(R u18 Z1094 18),(R u18 Z1094 18)⟩,Z1894,(R (R (R Z2643 u113 113) u116 116) u119 119)⟩,⟨⟨(R u79 Z340 79),Z3333,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1235,Z4053,Z1235,Z1235⟩,(R u112 Z2045 112),(R u63 Z2815 63)⟩,⟨⟨(R u79 Z551 79),Z3641,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1403,(R u114 Z4142 114),Z1403,Z1403⟩,Z2223,(R Z2935 u59 59)⟩,⟨⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z3827,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,(R u63 Z1566 63),(R u112 Z2358 112),(R Z3093 u59 59)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u63 Z3236 63),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1154,Z3885,Z1154,Z1154⟩,Z1969,Z2665⟩,⟨⟨(R u79 Z346 79),Z3488,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z4103,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R (R Z2114 u97 97) u106 106),(R u63 Z2823 63)⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z3719,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u96 Z1427 96),(R u114 Z4150 114),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u112 Z2255 112),Z2978⟩,⟨⟨Z962,Z3835,Z962,Z962⟩,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R u63 Z2396 63),(R u63 Z3125 63)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u63 Z3246 63),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u114 Z4027 114),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,Z1985,(R (R (R (R Z2748 u113 113) u118 118) u119 119) u125 125)⟩,⟨⟨(R u65 Z446 65),Z3540,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1366 u59 59),Z4112,(R Z1366 u59 59),(R Z1366 u59 59)⟩,Z2179,Z2880⟩,⟨⟨(R u79 Z657 79),Z3763,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1473,Z4159,Z1473,Z1473⟩,Z2300,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z1038,Z3860,Z1038,Z1038⟩,Z1754,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),(R u63 Z3135 63)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R u63 Z3269 63),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1186,Z4034,Z1186,Z1186⟩,(R (R Z2009 u111 111) u119 119),Z2768⟩,⟨⟨(R u12 Z522 12),Z3574,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u123 Z1387 123),Z4121,(R u123 Z1387 123),(R u123 Z1387 123)⟩,(R Z2195 u59 59),(R (R (R (R Z2907 u116 116) u118 118) u119 119) u128 128)⟩,⟨⟨Z664,Z3789,Z664,Z664⟩,⟨Z1500,Z4166,Z1500,Z1500⟩,(R (R Z2325 u111 111) u125 125),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z1069,Z3874,Z1069,Z1069⟩,(R (R Z1796 u97 97) u100 100),(R Z2615 u59 59),Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z3225 u118 118) u122 122) u125 125) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,Z3882,Z1129,Z1129⟩,(R (R Z1900 u97 97) u102 102),Z2652⟩,⟨⟨(R u79 Z341 79),Z3335,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1239,(R u114 Z4058 114),Z1239,Z1239⟩,(R (R (R Z2060 u72 72) u100 100) u102 102),(R u63 Z2817 63)⟩,⟨⟨(R u79 Z555 79),Z3684,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u12 Z1404 12),(R u114 Z4144 114),(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R u12 Z2233 12),(R (R (R Z2963 u113 113) u122 122) u125 125)⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3828,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,(R u63 Z1568 63),(R u112 (R u78 Z2359 78) 112),(R Z3094 u59 59)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u63 Z3239 63),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1155,Z3886,Z1155,Z1155⟩,Z1979,Z2721⟩,⟨⟨(R Z349 u72 72),Z3496,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1341,Z4104,Z1341,Z1341⟩,Z2170,(R u63 Z2824 63)⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z3722,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R u114 Z4152 114),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R (R (R Z2273 u76 76) u100 100) u106 106),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z3837,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R u63 Z2399 63),(R u63 Z3126 63)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u63 (R Z3247 u59 59) 63),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1180 u95 95) u119 119),Z4028,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,Z1988,(R (R (R Z2752 u113 113) u119 119) u125 125)⟩,⟨⟨(R u65 Z450 65),Z3542,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1367 u59 59),Z4113,(R Z1367 u59 59),(R Z1367 u59 59)⟩,Z2183,Z2881⟩,⟨⟨(R u79 Z658 79),Z3774,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1496 u95 95) u125 125),Z4161,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2307,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z1039,Z3861,Z1039,Z1039⟩,Z1763,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),(R u63 Z3136 63)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3317,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u8 Z1192 8),Z4038,(R u8 Z1192 8),(R u8 Z1192 8)⟩,(R (R Z2010 u111 111) u119 119),(R u63 Z2808 63)⟩,⟨⟨Z528,Z3579,Z528,Z528⟩,⟨(R Z1388 u95 95),Z4122,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u123 Z2199 123),Z2912⟩,⟨⟨(R (R u78 Z718 78) u80 80),Z3792,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,(R u96 (R u78 Z1529 78) 96),(R (R Z2326 u111 111) u125 125),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z3875,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,Z1852,(R Z2616 u59 59),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z3226 u122 122) u125 125) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1151,Z3883,Z1151,Z1151⟩,(R (R Z1901 u97 97) u102 102),Z2656⟩,⟨⟨(R u79 Z343 79),Z3339,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1248,Z4062,Z1248,Z1248⟩,Z2064,(R u63 Z2820 63)⟩,⟨⟨(R u79 Z556 79),Z3686,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u12 Z1410 12),(R u114 Z4146 114),(R u12 Z1410 12),(R u12 Z1410 12)⟩,(R u12 Z2239 12),Z2966⟩,⟨⟨Z926,Z3830,Z926,Z926⟩,(R u63 Z1571 63),(R u112 (R u78 Z2371 78) 112),(R Z3096 u59 59)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 Z3244 63),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1156,Z4017,Z1156,Z1156⟩,Z1982,Z2726⟩,⟨⟨(R u1 Z426 1),Z3538,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1363 u59 59),(R u114 Z4107 114),(R Z1363 u59 59),(R Z1363 u59 59)⟩,Z2171,(R u63 Z2826 63)⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z3733,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1447,Z4154,Z1447,Z1447⟩,Z2297,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z1023,Z3858,Z1023,Z1023⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u112 Z2472 112),(R u63 Z3127 63)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R u63 Z3265 63),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1181 u95 95) u119 119),Z4030,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,(R (R Z2005 u111 111) u119 119),Z2755⟩,⟨⟨(R (R (R (R Z509 u66 66) u76 76) u90 90) u106 106),Z3543,(R (R (R (R Z509 u66 66) u76 76) u90 90) u106 106),(R (R (R (R Z509 u66 66) u76 76) u90 90) u106 106)⟩,⟨(R u123 Z1376 123),Z4114,(R u123 Z1376 123),(R u123 Z1376 123)⟩,(R Z2191 u59 59),Z2884⟩,⟨⟨(R u79 Z659 79),Z3784,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1497 u95 95) u125 125),Z4162,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,Z2311,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z1064,Z3866,Z1064,Z1064⟩,Z1765,Z2499,(R u63 Z3137 63)⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3328,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u96 Z1217 96),Z4039,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2011,(R u63 Z2811 63)⟩,⟨⟨Z532,Z3596,Z532,Z532⟩,⟨Z1394,Z4123,Z1394,Z1394⟩,Z2205,(R Z2933 u59 59)⟩,⟨⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z3803,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,(R u96 Z1530 96),(R (R Z2328 u111 111) u125 125),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z3876,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,Z1866,(R Z2619 u59 59),Z3200⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1761645 ok1761645)
