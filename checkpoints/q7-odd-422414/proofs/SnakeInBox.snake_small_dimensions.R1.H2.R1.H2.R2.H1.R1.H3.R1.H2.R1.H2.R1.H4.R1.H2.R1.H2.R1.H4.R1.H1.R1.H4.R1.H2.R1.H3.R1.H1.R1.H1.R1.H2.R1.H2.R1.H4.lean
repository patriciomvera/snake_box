import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1968083 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 105565599039546) (lf 286727) (lf 286727)) (lf 15637749927) (lf 15906611405) (lf 136905574121656)) (node (node (lf 79174434898054) (lf 16107044965) (lf 79174434898054) (lf 79174434898054)) (lf 106114751783057) (lf 16711885013) (lf 3391803)) (node (lf 84626873552489231146975240) (lf 106115288703129) (lf 127558852821190) (lf 3408241)) (node (lf 53328528793617) (lf 581699) (lf 1657386792259289136) (lf 10469769244))) (node (node (node (lf 11208351879) (lf 12885688384) (lf 11208351879) (lf 11208351879)) (lf 102816082649227) (lf 62128917192781) (lf 3162371)) (node (node (lf 5570207763) (lf 138554169589866) (lf 5570207763) (lf 5570207763)) (lf 12550840499) (lf 53332555817045) (lf 3342661)) (node (lf 32437539397651) (lf 102816351084699) (lf 136904835915945) (lf 3416479)) (node (lf 105563922071696) (lf 1630279) (lf 13651113095330339110962) (lf 786462))) (node (node (node (lf 5033287691) (lf 16912449603) (lf 5033287691) (lf 5033287691)) (lf 12684992683) (lf 5973385299) (lf 3522833)) (node (lf 14161436819) (lf 7852236853) (lf 53332555800609) (lf 3293523)) (node (lf 102264984453258) (lf 68723839311917) (lf 130307900334251) (lf 9664462864)) (node (lf 827437) (lf 99135754527527676485877768) (lf 139104933028083) (lf 1335374))) (node (node (node (lf 95118293049483) (lf 16107044954) (lf 95118293049483) (lf 95118293049483)) (lf 96768768688270) (lf 1777875) (lf 3490079)) (node (lf 17044108140551) (lf 12349489302) (lf 827491) (lf 3539297)) (node (lf 8117414157133615890572) (lf 139101174472861) (lf 132507057873069) (lf 10201333784)) (node (lf 127005338443943) (lf 129206375243915) (lf 942183) (lf 16912449571)))) (node (node (node (node (lf 1335431) (lf 12483035194) (lf 1335431) (lf 1335431)) (lf 15637881001) (lf 43435743043599) (lf 1711436585663037532)) (node (node (lf 82209907429036952849072136) (lf 16643981413) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132504104607917) (lf 16711884953) (lf 3350935)) (node (lf 119307817394327) (lf 136902151184553) (lf 1908841) (lf 3539313)) (node (lf 53328528777233) (lf 598083) (lf 132506990739632) (lf 131951865233436))) (node (node (node (lf 13356032135) (lf 131954281152576) (lf 13356032135) (lf 13356032135)) (lf 6862972516324592599178) (lf 132505178546321) (lf 3260675)) (node (node (lf 3422773267) (lf 136355683172466) (lf 3422773267) (lf 3422773267)) (lf 133603213615283) (lf 68725718605853) (lf 3375433)) (node (lf 50029859659795) (lf 103366643761306) (lf 136904835670185) (lf 3383707)) (node (lf 417827) (lf 12027736542807803314182) (lf 133605898215603) (lf 15704342558))) (node (node (node (lf 10403029131) (lf 1876046) (lf 10403029131) (lf 10403029131)) (lf 11879686285) (lf 7852433429) (lf 3277079)) (node (lf 29139004497941) (lf 16443154611) (lf 12986944727638820388896) (lf 3391835)) (node (lf 85837127663781805736280076) (lf 106115557187757) (lf 129207784521898) (lf 131951059927056)) (node (lf 1417379) (lf 14564335817) (lf 139104664576181) (lf 1335392))) (node (node (node (lf 112711552966797) (lf 827488) (lf 112711552966797) (lf 112711552966797)) (lf 35737416605713) (lf 14564253847) (lf 3260709)) (node (lf 10268893319) (lf 35737953542169) (lf 1876195) (lf 3211625)) (node (lf 1288047087694594070) (lf 9298023808194401697964) (lf 139104396091597) (lf 131951596797976)) (node (lf 11745419399) (lf 6241755211) (lf 8121131065) (lf 1425475)))) (node (node (node (node (lf 89070240874630) (lf 128655343566906) (lf 89070240874630) (lf 89070240874630)) (lf 10994520700901422022666) (lf 1504245711217672206) (lf 139104664527069)) (node (node (lf 6493974569610265067656) (lf 128658296356966) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030800529) (lf 51133398278219) (lf 3506497)) (node (lf 119309428007061) (lf 1531963) (lf 66528037642313) (lf 3342709)) (node (lf 53330676293657) (lf 827477) (lf 1085497268139327664) (lf 286750))) (node (node (node (lf 9740205152083120300038) (lf 639043) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3288703019) (lf 1728595) (lf 3482023)) (node (lf 10134659219) (lf 133603213598867) (lf 105181121517887267174711324) (lf 3359055)) (node (lf 50031738707987) (lf 35738222026797) (lf 9150666052578913616040) (lf 9663963152)) (node (lf 1466531) (lf 126457260597382) (lf 1099011914909499570) (lf 16912449566))) (node (node (node (lf 11476787339) (lf 16241279054) (lf 11476787339) (lf 11476787339)) (lf 15906218125) (lf 14295916693) (lf 3375389)) (node (lf 86321931657363) (lf 16443220149) (lf 12986944727638820388896) (lf 3244381)) (node (lf 121508719763613) (lf 139100906021045) (lf 68726792478797) (lf 85772107743256)) (node (lf 1876137) (lf 15638012041) (lf 136905641074869) (lf 15704342563))) (node (node (node (lf 17043571204107) (lf 16107044960) (lf 17043571204107) (lf 17043571204107)) (lf 62126769446929) (lf 118761350283414) (lf 3244331)) (node (lf 1253401) (lf 12416622745) (lf 1892455) (lf 3457387)) (node (lf 18144022470681) (lf 1441187618913452064) (lf 9298240007368016167116) (lf 10469228572)) (node (lf 8486285992611741450374) (lf 7315628109) (lf 66528306077785) (lf 1425509)))) (node (node (node (node (lf 79187223900077411688054791) (lf 138550948364346) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 129204361732267) (lf 62127843434569) (lf 139104597409980)) (node (node (lf 7674638256168252833928) (lf 138553901154406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827363070096) (lf 1558296054712647706) (lf 3195205)) (node (lf 7969822190145161576584) (lf 1414163272302936090) (lf 136905372803303) (lf 3187075)) (node (lf 106113677893777) (lf 1745101) (lf 64329148424243) (lf 12885426206))) (node (node (node (lf 900812294652502150) (lf 15704342595) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288702989) (lf 16309199059) (lf 3457287)) (node (lf 12013723795) (lf 7852171315) (lf 121510263619740) (lf 3539279)) (node (lf 102814874558603) (lf 68723570860077) (lf 1630362445917470762) (lf 105562780467216)) (node (lf 368681) (lf 7047028807) (lf 68727597867093) (lf 12483584058))) (node (node (node (lf 13624500363) (lf 827482) (lf 13624500363) (lf 13624500363)) (lf 97318524477583) (lf 16443482325) (lf 3359007)) (node (lf 954862087250813074) (lf 12416606359) (lf 133606435250403) (lf 3440993)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 110016824868412175078228012) (lf 102264782405656)) (node (lf 1026919682631073954) (lf 58829174317131) (lf 9298262528114529304756) (lf 16241279011))) (node (node (node (lf 43432789794823) (lf 15435874405) (lf 43432789794823) (lf 43432789794823)) (lf 132503030849709) (lf 66526963769417) (lf 3162419)) (node (lf 48932092846103) (lf 16711688377) (lf 128108608643271) (lf 3244397)) (node (lf 18144022437905) (lf 106115490054320) (lf 1974385) (lf 102265050841116)) (node (lf 7046897705) (lf 13758980237) (lf 136905641238713) (lf 16107552880))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12482797626) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416589993) (lf 14832738445) (lf 136905573990584)) (node (node (lf 95667109314694) (lf 16108003440) (lf 95667109314694) (lf 95667109314694)) (lf 132504104607919) (lf 14564368537) (lf 3506491)) (node (lf 84628054144109948558278664) (lf 136902151184565) (lf 127558852821158) (lf 3457393)) (node (lf 53330676293663) (lf 614467) (lf 132507057856721) (lf 15369207836))) (node (node (node (lf 13355835527) (lf 15369502784) (lf 13355835527) (lf 13355835527)) (lf 129205167055019) (lf 62128917192721) (lf 3187075)) (node (node (lf 1812127763) (lf 133057014022256) (lf 1812127763) (lf 1812127763)) (lf 12148170899) (lf 53332555817037) (lf 3162439)) (node (lf 32437539397643) (lf 846779546229620890) (lf 128108608430249) (lf 3473789)) (node (lf 105563922038928) (lf 56630151028807) (lf 134706483716307) (lf 827422))) (node (node (node (lf 2885902347) (lf 737358) (lf 2885902347) (lf 2885902347)) (lf 11611234445) (lf 7852433491) (lf 3424531)) (node (lf 7748434236364146507923) (lf 12416622771) (lf 53332555735073) (lf 3342675)) (node (lf 1286173) (lf 68723839311901) (lf 129758144512202) (lf 15369109520)) (node (lf 827445) (lf 14027399367) (lf 136905641320661) (lf 737315))) (node (node (node (lf 112710479093899) (lf 16241279066) (lf 112710479093899) (lf 112710479093899)) (lf 96768768655502) (lf 14564352151) (lf 3522847)) (node (lf 1252013892092182534) (lf 12349390998) (lf 860261) (lf 3162467)) (node (lf 18144022454287) (lf 139100905971869) (lf 139104127639757) (lf 15369175064)) (node (lf 11342766215) (lf 13691871370) (lf 2039929) (lf 16912769148)))) (node (node (node (node (lf 1204363) (lf 12483076154) (lf 1204363) (lf 1204363)) (lf 15637749897) (lf 1504246261309063238) (lf 1711436585662906428)) (node (node (lf 114909770817679) (lf 16644874360) (lf 114909770817679) (lf 114909770817679)) (lf 132503030833297) (lf 136903762026649) (lf 3375425)) (node (lf 101715631349909) (lf 136902151184537) (lf 66528037642343) (lf 3391859)) (node (lf 53330676293661) (lf 696393) (lf 1085497268139327664) (lf 133051376877596))) (node (node (node (lf 13745036271623) (lf 133053792796736) (lf 13745036271623) (lf 13745036271623)) (lf 8633859947400709554314) (lf 114912656949392) (lf 3293443)) (node (node (lf 5570256915) (lf 138554706460786) (lf 5570256915) (lf 5570256915)) (lf 12550824083) (lf 68725987057749) (lf 3424585)) (node (lf 32437673615371) (lf 102816283967642) (lf 9150666052579048063144) (lf 83572547584016)) (node (lf 811043) (lf 15503794375) (lf 134156727894226) (lf 16107044894))) (node (node (node (lf 11476770955) (lf 15435874382) (lf 11476770955) (lf 11476770955)) (lf 15906250925) (lf 14564368595) (lf 3424537)) (node (lf 46731190542357) (lf 12685090997) (lf 1585320401323098144) (lf 3473755)) (node (lf 121506840682651) (lf 106115557187741) (lf 1941613) (lf 133050571571216)) (node (lf 1482915) (lf 15638077641) (lf 134706483601589) (lf 1335397))) (node (node (node (lf 918828891648401546) (lf 1876064) (lf 918828891648401546) (lf 918828891648401546)) (lf 62126769446957) (lf 1728711) (lf 3309861)) (node (lf 1253527) (lf 35737953443865) (lf 1908965) (lf 3342697)) (node (lf 1288047087694594062) (lf 1581121) (lf 139104396091565) (lf 133051108442136)) (node (lf 15503581351) (lf 6241787981) (lf 8121032793) (lf 1425486)))) (node (node (node (node (lf 1105927) (lf 131953878499386) (lf 1105927) (lf 1105927)) (lf 10994736873683535806474) (lf 1712209) (lf 139104664527037)) (node (node (lf 7674638247921714299016) (lf 131956831289446) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607889) (lf 51133398212635) (lf 3522881)) (node (lf 7969714099905612644488) (lf 33539064422427) (lf 66528037642281) (lf 3252619)) (node (lf 53330676293649) (lf 11953940565911115726914) (lf 1990771) (lf 1335326))) (node (node (node (lf 84122371432583) (lf 737347) (lf 84122371432583) (lf 84122371432583)) (lf 4094009387) (lf 63228026200147) (lf 3514795)) (node (lf 10403094675) (lf 8929061900174174208146) (lf 139103053717661) (lf 3408207)) (node (lf 50031738707979) (lf 35738222026781) (lf 1925227) (lf 10939924496)) (node (lf 1859747) (lf 1646665) (lf 133605831098546) (lf 1425443))) (node (node (node (lf 13624270987) (lf 16643981390) (lf 13624270987) (lf 13624270987)) (lf 8707709976289488486540) (lf 14832836821) (lf 3391773)) (node (lf 99516339658901) (lf 16443154581) (lf 1859683) (lf 3318163)) (node (lf 121506572181645) (lf 103916399599773) (lf 68726792478765) (lf 10200793112)) (node (lf 1482925) (lf 8560262142083443769480) (lf 139104664330421) (lf 15704809578))) (node (node (node (lf 43431850270727) (lf 16241279072) (lf 43431850270727) (lf 43431850270727)) (lf 11216124826914660876304) (lf 1777753) (lf 3309867)) (node (lf 48929945346069) (lf 16711622837) (lf 7047274595) (lf 3506539)) (node (lf 18144022470673) (lf 1441187618913386528) (lf 8855504637150434525356) (lf 10469269532)) (node (lf 1384489) (lf 14027432139) (lf 66527500640313) (lf 1876142)))) (node (node (node (node (lf 9597689991) (lf 12885450816) (lf 9597689991) (lf 9597689991)) (lf 102815948431499) (lf 62128917192783) (lf 139104597278908)) (node (node (lf 1204243) (lf 131957099724906) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 1558296054712582170) (lf 3227973)) (node (lf 1269787) (lf 1414162721943142426) (lf 132506789404873) (lf 3219847)) (node (lf 106113677861009) (lf 1876173) (lf 7718330451) (lf 548894))) (node (node (node (lf 1138699) (lf 16107044931) (lf 1138699) (lf 1138699)) (lf 7315267629) (lf 16309182611) (lf 3293449)) (node (lf 14161207443) (lf 4094107701) (lf 138553297895580) (lf 3211601)) (node (lf 85772310036618) (lf 68723570860061) (lf 1630362445917274154) (lf 9664225296)) (node (lf 434217) (lf 4899528713) (lf 68727597867061) (lf 12885426211))) (node (node (node (lf 9887797121271134789642) (lf 1876058) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 96218744414351) (lf 14832803989) (lf 3408159)) (node (lf 954862087519248530) (lf 12416508055) (lf 1053968771944571042) (lf 3473761)) (node (lf 8117414157133615939732) (lf 139101174472885) (lf 110016824881924623227781164) (lf 105563317338136)) (node (lf 1324114368224616482) (lf 58829979639883) (lf 9298276040562678857908) (lf 16241680498))) (node (node (node (lf 96216999387275) (lf 15436914790) (lf 96216999387275) (lf 96216999387275)) (lf 106114751783081) (lf 53332287234073) (lf 3309875)) (node (lf 31337759285257) (lf 12416524441) (lf 128108608643239) (lf 3309933)) (node (lf 35736342749209) (lf 106115490054304) (lf 1657386792527921232) (lf 105563585773596)) (node (lf 11879653543) (lf 14832771277) (lf 136905641107641) (lf 16241770610))))) (node (node (node (node (node (lf 1138823) (lf 12482887738) (lf 1138823) (lf 1138823)) (lf 15637815465) (lf 15906480269) (lf 136904768684216)) (node (node (lf 1187857) (lf 16241279077) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 16711885001) (lf 3522875)) (node (lf 84628054252200188107210760) (lf 136901614280857) (lf 127558852591782) (lf 3482023)) (node (lf 35736342732825) (lf 680003) (lf 132507057856689) (lf 126454307012636))) (node (node (node (lf 11208417415) (lf 126456722931776) (lf 11208417415) (lf 11208417415)) (lf 129204361715851) (lf 101553901283135817486237712) (lf 3195139)) (node (node (lf 3422740499) (lf 136355548954736) (lf 3422740499) (lf 3422740499)) (lf 16308936883) (lf 68725987057755) (lf 3211591)) (node (lf 50031738724379) (lf 103366643826858) (lf 136905372803273) (lf 3506557)) (node (lf 319523) (lf 43435608825863) (lf 134706483716275) (lf 1875998))) (node (node (node (lf 5033385995) (lf 786510) (lf 5033385995) (lf 5033385995)) (lf 15906218155) (lf 7852466261) (lf 3277077)) (node (lf 1220629) (lf 12685058227) (lf 53332287299617) (lf 3277145)) (node (lf 51131384569883) (lf 95509714816837451367415836) (lf 129758144512170) (lf 126453501706256)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 136905641320629) (lf 1335386))) (node (node (node (lf 95118293082253) (lf 16643981402) (lf 95118293082253) (lf 95118293082253)) (lf 96218677297294) (lf 1777863) (lf 3178789)) (node (lf 10268893331) (lf 11946737814) (lf 893029) (lf 3309923)) (node (lf 17044242358287) (lf 139100905906333) (lf 139104127639725) (lf 126454038577176)) (node (lf 15503532199) (lf 15705137290) (lf 8121131113) (lf 12483674170)))) (node (node (node (node (lf 1335435) (lf 15369453626) (lf 1335435) (lf 1335435)) (lf 1400875) (lf 1504246261309063182) (lf 1711436585126035516)) (node (node (lf 97317584773257) (lf 16912449637) (lf 97317584773257) (lf 97317584773257)) (lf 106114751733905) (lf 136903761928345) (lf 3408193)) (node (lf 119307817394325) (lf 136901614182553) (lf 62129454243913) (lf 3277173)) (node (lf 35736342700049) (lf 827465) (lf 132506990543024) (lf 136349911810076))) (node (node (node (lf 22541666164743) (lf 136352327729216) (lf 22541666164743) (lf 22541666164743)) (lf 8633913990596238000266) (lf 131955422757008) (lf 3326211)) (node (node (lf 5570453523) (lf 138555109113976) (lf 5570453523) (lf 5570453523)) (lf 16308986035) (lf 68725987057741) (lf 3162443)) (node (lf 50029859659787) (lf 1548349) (lf 8855486620552901755048) (lf 85771570872336)) (node (lf 1368227) (lf 127007083520135) (lf 134156727894194) (lf 16241279006))) (node (node (node (lf 13624254603) (lf 15704342606) (lf 13624254603) (lf 13624254603)) (lf 12684992653) (lf 14832804051) (lf 3522841)) (node (lf 10182981059645284720658) (lf 12416622741) (lf 1585320401323032608) (lf 3490139)) (node (lf 121508719730843) (lf 139101174472891) (lf 68727060930667) (lf 136349106503696)) (node (lf 1417385) (lf 14027399305) (lf 139104933028053) (lf 15435874339))) (node (node (node (lf 918828892453707914) (lf 15435874400) (lf 918828892453707914) (lf 918828892453707914)) (lf 35737416572945) (lf 1728663) (lf 3326245)) (node (lf 1237139) (lf 66524816023577) (lf 1941733) (lf 3359083)) (node (lf 1288047087694561294) (lf 35738222010417) (lf 132507057627309) (lf 136349643374616)) (node (lf 127005338427527) (lf 7315529805) (lf 8121032761) (lf 1425498)))) (node (node (node (node (lf 1543626759) (lf 133053390143546) (lf 1543626759) (lf 1543626759)) (lf 102816082665643) (lf 53331750412365) (lf 139104664395965)) (node (node (lf 7674638256168252850316) (lf 133056342933606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7084346957107568115856) (lf 50033349713947) (lf 3547567)) (node (lf 7969822190145161576596) (lf 1414163272303001642) (lf 62129453998121) (lf 3424633)) (node (lf 88521223381137) (lf 1679561) (lf 7852679267) (lf 1425438))) (node (node (node (lf 92919001391241) (lf 786499) (lf 92919001391241) (lf 92919001391241)) (lf 7315234859) (lf 63228026183699) (lf 3547567)) (node (lf 12013707411) (lf 1482805) (lf 139103053652125) (lf 3457359)) (node (lf 85231410240267290920763402) (lf 68723839311931) (lf 59930564976683) (lf 11678122000)) (node (lf 368675) (lf 5436416071) (lf 2007157) (lf 1425571))) (node (node (node (lf 11476885643) (lf 16912449614) (lf 11476885643) (lf 11476885643)) (lf 97318524510375) (lf 16443449557) (lf 3490077)) (node (lf 117108525703317) (lf 9002857885867424759956) (lf 106993846205060452603936802) (lf 3375457)) (node (lf 121508719730837) (lf 139100906021037) (lf 68727060930605) (lf 10939990040)) (node (lf 1876141) (lf 1663051) (lf 9298276040563618513076) (lf 16107044899))) (node (node (node (lf 43432789811215) (lf 16643981408) (lf 43432789811215) (lf 43432789811215)) (lf 106114751783085) (lf 66526963769429) (lf 3326251)) (node (lf 31337759301641) (lf 12953526441) (lf 7047274567) (lf 3539307)) (node (lf 35736342749213) (lf 1441187618644951072) (lf 9298226494919463764140) (lf 10940022812)) (node (lf 3825606697) (lf 14832738507) (lf 13872496542763149099064) (lf 15436464230)))) (node (node (node (node (lf 11208302727) (lf 12885540928) (lf 11208302727) (lf 11208302727)) (lf 129205167038635) (lf 53331750412305) (lf 139104060407996)) (node (node (lf 1543675923) (lf 133056611369066) (lf 1543675923) (lf 1543675923)) (lf 63225475784723) (lf 1558295504352788506) (lf 3260741)) (node (lf 32437673631771) (lf 103916399648939) (lf 132506789404841) (lf 3375485)) (node (lf 88521156264080) (lf 1876181) (lf 7718199347) (lf 639006))) (node (node (node (lf 1006739467) (lf 16241279043) (lf 1006739467) (lf 1006739467)) (lf 7315365933) (lf 133055135768722) (lf 3326221)) (node (lf 12013756563) (lf 3825639445) (lf 138553297830044) (lf 3162451)) (node (lf 102265051635858) (lf 35738221977629) (lf 1630361895557480490) (lf 9664315408)) (node (lf 827433) (lf 5973352521) (lf 112434528969722038816768052) (lf 12886237248))) (node (node (node (lf 86321394720907) (lf 15435874394) (lf 86321394720907) (lf 86321394720907)) (lf 792729753094504590) (lf 16443416725) (lf 3440927)) (node (lf 1237015) (lf 12013854871) (lf 1089997568963535010) (lf 3490145)) (node (lf 8117414157133615939724) (lf 106115557073053) (lf 139104396091627) (lf 10201186328)) (node (lf 11745435815) (lf 50033081278475) (lf 991347) (lf 16643981347))) (node (node (node (lf 96216999387271) (lf 15704342629) (lf 96216999387271) (lf 96216999387271)) (lf 97318524493969) (lf 66526963769369) (lf 3326259)) (node (lf 48932092846101) (lf 16711622825) (lf 128108608413863) (lf 3285391)) (node (lf 53328528793625) (lf 106115489988768) (lf 1657386792527921200) (lf 10469621788)) (node (lf 12416524455) (lf 15906513101) (lf 136904835801273) (lf 16644423800))))) (node (node (node (node (node (lf 1204359) (lf 12482986042) (lf 1204359) (lf 1204359)) (lf 12416524425) (lf 8707854109071898132620) (lf 2072701)) (node (node (lf 82209907356971112272592904) (lf 16242221170) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 106114751766673) (lf 14564270233) (lf 3326269)) (node (lf 88520954929301) (lf 106115288604825) (lf 127008761233574) (lf 3506545)) (node (lf 53328528777241) (lf 811075) (lf 132506990739664) (lf 128653330300956))) (node (node (node (lf 13355901063) (lf 128655746220096) (lf 13355901063) (lf 13355901063)) (lf 129205167022219) (lf 132505178579089) (lf 3227907)) (node (node (lf 5570224147) (lf 138554572243056) (lf 5570224147) (lf 5570224147)) (lf 102816485367955) (lf 53332555816989) (lf 3342663)) (node (lf 32437673615379) (lf 103366643826842) (lf 136905372803241) (lf 3539325)) (node (lf 352291) (lf 56630151012359) (lf 134706483585203) (lf 15435874334))) (node (node (node (lf 9597722763) (lf 827470) (lf 9597722763) (lf 9597722763)) (lf 12685025453) (lf 5973385237) (lf 3326229)) (node (lf 29138736029715) (lf 12148170901) (lf 1585320401323098192) (lf 3359067)) (node (lf 85837127663781805736280084) (lf 106115557187765) (lf 129758144315562) (lf 128652524994576)) (node (lf 1384611) (lf 15638012103) (lf 139104664576213) (lf 786467))) (node (node (node (lf 112710479126669) (lf 16912449626) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 1777815) (lf 3227941)) (node (lf 10268893331) (lf 1515577) (lf 958565) (lf 3342691)) (node (lf 10551681742394114621454) (lf 7084401006900703232156) (lf 130307900154029) (lf 128653061865496)) (node (lf 127004935774343) (lf 1679437) (lf 8121131097) (lf 12886327360)))) (node (node (node (node (lf 1335443) (lf 126456320278586) (lf 1335443) (lf 1335443)) (lf 58827831861259) (lf 1504246261309030414) (lf 14020088509751603462204)) (node (node (lf 114909770817673) (lf 16913309820) (lf 114909770817673) (lf 114909770817673)) (lf 132504104607913) (lf 1117012018828214424) (lf 3473729)) (node (lf 101715094446217) (lf 9150449853405299277976) (lf 62129454243881) (lf 3309941)) (node (lf 53328528744465) (lf 827469) (lf 132506722107568) (lf 138548935098396))) (node (node (node (lf 40133852209159) (lf 138551351017536) (lf 40133852209159) (lf 40133852209159)) (lf 1417261) (lf 131955422724240) (lf 3350935)) (node (lf 82814444134824463330082835) (lf 16308920467) (lf 68725987057693) (lf 3342667)) (node (lf 50031738740763) (lf 35738222026805) (lf 9150634525732254580904) (lf 9663922192)) (node (lf 1400995) (lf 15503777927) (lf 134156727763122) (lf 16643981342))) (node (node (node (lf 10403045515) (lf 16107044942) (lf 10403045515) (lf 10403045515)) (lf 15906349229) (lf 16443416787) (lf 3244315)) (node (lf 10182981059645553156114) (lf 16443187381) (lf 1585320401054597152) (lf 3539291)) (node (lf 121506840682645) (lf 103916399665309) (lf 62129722712141) (lf 138548129792016)) (node (lf 1482921) (lf 15638143177) (lf 139104933028021) (lf 15436374118))) (node (node (node (lf 1171471) (lf 15704342624) (lf 1171471) (lf 1171471)) (lf 62126769446953) (lf 1630359) (lf 3326247)) (node (lf 1237127) (lf 12953526453) (lf 2007269) (lf 3391851)) (node (lf 1318945) (lf 35738221944865) (lf 139104127393965) (lf 138548666662936)) (node (lf 15503515783) (lf 5436448781) (lf 8120901689) (lf 1425504)))) (node (node (node (node (lf 4764852231) (lf 136351925076026) (lf 4764852231) (lf 4764852231)) (lf 96218878664843) (lf 53331750412361) (lf 139104597410012)) (node (node (lf 7674638256168252850312) (lf 136354877866086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855301943827497320616) (lf 1558296054712647754) (lf 3178821)) (node (lf 7969822186296669536392) (lf 1414163272303001626) (lf 108807751456828358694338600) (lf 3449251)) (node (lf 106113677893785) (lf 1745097) (lf 7852679251) (lf 12482723870))) (node (node (node (lf 110511187435657) (lf 15435874371) (lf 110511187435657) (lf 110511187435657)) (lf 4094042157) (lf 12470512450370236071954) (lf 3383707)) (node (lf 10403111059) (lf 3825639475) (lf 138553297895628) (lf 3490127)) (node (lf 102814874558611) (lf 68723570860085) (lf 1630362445917470794) (lf 102264245534736)) (node (lf 434211) (lf 5973286983) (lf 68727597867123) (lf 12482723875))) (node (node (node (lf 13624369291) (lf 786522) (lf 13624369291) (lf 13624369291)) (lf 97318524510351) (lf 14564368533) (lf 3522845)) (node (lf 810733705035423890) (lf 12416606375) (lf 106994141352965631956762658) (lf 3408225)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 110016382146554406048989228) (lf 11678187544)) (node (lf 1876149) (lf 50033081294923) (lf 9150688575524852891828) (lf 16107462768))) (node (node (node (lf 43432789794827) (lf 16912449632) (lf 43432789794827) (lf 43432789794827)) (lf 97318524526737) (lf 53332287332377) (lf 3326257)) (node (lf 48929945346057) (lf 12953526425) (lf 6913024071) (lf 3178861)) (node (lf 53328528793629) (lf 106115557171377) (lf 9298240007367613317292) (lf 11678220316)) (node (lf 7046832169) (lf 15906480331) (lf 136905641238745) (lf 15704899690)))) (node (node (node (node (lf 10134610055) (lf 12885639232) (lf 10134610055) (lf 10134610055)) (lf 129204227498123) (lf 62127843434513) (lf 1139544861982818492)) (node (node (lf 1812111379) (lf 136355146301546) (lf 1812111379) (lf 1812111379)) (lf 11289920812058490978322) (lf 1810525) (lf 3293509)) (node (lf 50029859676187) (lf 103916399648923) (lf 136904835915977) (lf 3391869)) (node (lf 105563922071704) (lf 125358554317000) (lf 63228563054643) (lf 737310))) (node (node (node (lf 1812062219) (lf 16643981379) (lf 1812062219) (lf 1812062219)) (lf 11879686315) (lf 1744981) (lf 3457297)) (node (lf 14161240211) (lf 7852204085) (lf 53332555800657) (lf 3277139)) (node (lf 102265051635850) (lf 68723839311925) (lf 130307900334283) (lf 9664413712)) (node (lf 434221) (lf 7047159881) (lf 112434676557187076642734132) (lf 548899))) (node (node (node (lf 95117487743115) (lf 15704342618) (lf 95117487743115) (lf 95117487743115)) (lf 96768768688294) (lf 9003002018649834406036) (lf 3473695)) (node (lf 17044108140563) (lf 12349489318) (lf 1089999767986790562) (lf 3514795)) (node (lf 8117414155484147122316) (lf 139101174472877) (lf 132507057873101) (lf 10201284632)) (node (lf 96218610196615) (lf 99740291233316286277107722) (lf 991335) (lf 16644333688))) (node (node (node (lf 783705509597364358) (lf 15705350250) (lf 783705509597364358) (lf 783705509597364358)) (lf 132503030849705) (lf 12691900403601361141784) (lf 3359035)) (node (lf 48932092846089) (lf 16711622809) (lf 127008828350631) (lf 3375473)) (node (lf 35736342749201) (lf 106115221553312) (lf 1657386792527724592) (lf 10469720092)) (node (lf 11342766217) (lf 14027432077) (lf 136905574121688) (lf 16912859260))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9a457c4e50ab1 0x102a458c73504e2 0xf241cf48b38836 0x22de3948658916b) (w 0x11f43b248b98d16 0x22f6394868a9177 0x2294438847d0ed1 0x23060978168917f)) (q (w 0x21943d788170306 0x1a4e31a86929187 0x22ec43648c586ea 0x18cc34848bb912e) (w 0x1c52463c66106ea 0x136428047158e2e 0x232e243839e9193 0x1b52466c183099d))) (q (q (w 0x23460b688cf916e 0x1b54469c7290cfd 0x224c211874491ab 0x1a7c369866a91af) (w 0x236e1c988d9838a 0xb8246ec193099d 0xb9c17048df83fa 0x238e100853091c3)) (q (w 0xe7a472c7290dfd 0x18d43314407880e 0x1a6c38986f88cc7 0x9922acc3930ab2) (w 0x7a417148e78446 0x129c3c440e981d2 0x37417048e990c2 0x23b6097816a91d7)))) (q (q (q (w 0x5fc3a048ef8306 0x17cc2c048f18306 0x1b5437f8375099e 0xac400845f38d16) (w 0x136442e48f38362 0x23d62ee85df10c6 0xa7c33287190cf1 0xb3c2ed4679838a)) (q (w 0x7600e803891ef 0x98447cc0530a8d 0x904122861891f7 0x23fe469868a91fb) (w 0x60c19a8371062a 0x240e2ae85869203 0x1464482c1eb0a05 0x20a43f38825120f))) (q (q (w 0x12243024909905a 0x24362e085ae9217 0x5b2487c55d0a85 0x762488c3731172) (w 0x1c8436b49138602 0x245e26689158e3e 0x1b7248cc6370e39 0x2476348891b8dbe)) (q (w 0x24861b9891f899a 0xdfa35ac7050d69 0x1b7c35b4923851e 0x249646784cc8d6f) (w 0x1c84346416782ce 0x1ca436349278e3e 0x1a0a495c6d51253 0x1c84340492d8c66))))) (q (q (q (q (w 0x1b32497c65b0d03 0x1f14008492d925a 0x24c6494871c8f8b 0x42499c7e30021) (w 0x1f2400847bd8f7a 0x1ee63dc80108f93 0x71432286fd0cd1 0xc1c48940cd819a)) (q (w 0x232e24188ca8c8b 0x4f2489c1eb04bd 0xc5a09ec13f0016 0x13bc30b413f8536) (w 0x239432c493589da 0x24de10b82608cb3 0xd7c49cc27506f9 0x24f60f582e49277))) (q (q (w 0x198249fc7210e3d 0x122430146618c66 0x250e10081d89283 0x24863cc89210f41) (w 0x18ce31986dd0999 0xe4a4a2c27503b1 0x13bc30c49478d2e 0x1f8c0ec494989da)) (q (w 0x18bc33647e3911e 0xaf446c462f838a 0x13c132466d8726 0x2f416b801111b3) (w 0x252e10a8329064a 0x25124a6c5c10c05 0x8fc192494584f6 0x250a4a7c34906f2)))) (q (q (q (w 0x180c30284ef0b8a 0x13bc2d64943835a 0xc924a9c4e912a3 0xdca4aac32700aa) (w 0x88c12f4957923a 0x256e111854692b3 0x257641685dd1055 0x16b24afc28306f1)) (q (w 0x246435849618b82 0x258e26c85449233 0x1ac24b2c1eb04c5 0x25a636a89678e52) (w 0x1c84364496b881e 0x25be35a865e92db 0x14742824971881e 0xa241be497383c2))) (q (q (w 0x6b40d882de92eb 0x251416282de92ef 0x14124a2c97703d6 0x7ac132497783d6) (w 0xcd4199878e92f3 0x203c199878492f7 0x1e2c199881492fb 0x1ddc1a187fe92ff)) (q (w 0x260e463816c9303 0x88446cc8d90651 0x261e3da8010930b 0x36a3e0c7c10021) (w 0x13bc2d54989858e 0x884130498b89d2 0x12d41b2815e931b 0x7c60d681f0931f)))))) (q (q (q (q (q (w 0x16342c483cb0a5d 0x13ac27786009323 0xf241e7858e9327 0x265e3188702932b) (w 0x1e0443b84a910ad 0x90412785469333 0x267639486ec9337 0x1bb61b888bd0dd9)) (q (w 0xa524cfc2ab064d 0x249c1b842958406 0x268e27685749343 0x269616182cb064d) (w 0xdc44d3c8ff062d 0x26ae38c86209353 0x19960e280030cca 0x1632385c7210e15))) (q (q (w 0x188400149ad84ce 0x24fc38046218c46 0x26be11f822c8c47 0x183231ac6350d09) (w 0x13a426e46858a96 0x234c38e44dd8366 0x15402b85489363 0x14402985489367)) (q (w 0x1ac647286b0936b 0x18c434748e58b02 0x157430b46318e06 0x26e638286f0936f) (w 0x26ee120824704c1 0x1bba4dec1fb04c1 0xbd41bc46ef8e42 0x270622c861c937f)))) (q (q (q (w 0x1af634b87190d79 0x186a356c7190d59 0x22c43fc49c3869a 0x271e2a6860c938b) (w 0x7c24e4c54d0afd 0x114c1cf49cb91be 0x1634102852e939b 0x91c1b349cf8b0e)) (q (w 0x274e2a589ac93a3 0xe7a4eac1cd061d 0xb3c2ec49d7889a 0x17fa4ecc5ff0c0a) (w 0x14b24edc5090b6a 0x27762ff86030412 0x9924efc2050c09 0x272c17249e1844a))) (q (q (w 0x1d563aa801093c7 0x27961bf82cb06f9 0x18de31b871d0c19 0xe4c00189ab0d2d) (w 0x185416885da8d2f 0x71e0e380109357 0xcaa4f3c2ad05c9 0x115430b49e9855a)) (q (w 0x27b631a831693d7 0x132a26dc4e909b5 0xe6425e495792ae 0x108c26744bb8976) (w 0x27be36f8706897b 0xb2c10e81fd03b1 0xc9c19582e105ca 0x11642d549f1855a))))) (q (q (q (q (w 0x269e4d3837293e7 0x27d629484850bfd 0x27de2ff82090c05 0x424fcc28104c1) (w 0x16ca4fdc0ed01de 0xa8c17049fd855a 0x2806390865a93ff 0x280e1eb83dd0d2d)) (q (w 0xc62502c4d90b55 0x93c0ec492f925e 0x180c4fb86170596 0x28261a18370940f) (w 0x1b1a2bac4010ae9 0x162231bc4970c6e 0x25a42634a0b851e 0x14da506c41b081a))) (q (q (w 0x14642c74a0f8a9a 0x284e0cb837a9423 0x2304500ca010d91 0x126a50ac12f0936) (w 0x15d250bc3db023e 0x28662c785870496 0x1bc450dc7050d95 0x1bc61ed853d092e)) (q (w 0x26542c4856d073d 0xb241688324943b 0x288646784ce943f 0x1d420e8a2382d6) (w 0x289e08e8168944b 0x26404a801b0071 0x28ae252849a9453 0x132a4dec9bd04c9)))) (q (q (q (w 0x28be24c8a2d9256 0x15f236ec9ef0db9 0xab42d649ef84de 0x144e28989ee9463) (w 0x14c24f7c5650bb5 0x170c0ec8a338ac2 0x180c5194a358b96 0x112c15282d703b2)) (q (w 0xe7c51a85ab0b5a 0x286c24e4a338402 0x1f942bd812f0e06 0x1e543f789f10836) (w 0x1fcc3da843108da 0x27bc0ec47038fda 0x1c0c2d585b30592 0xe5c28d851f0ff2))) (q (q (w 0x141c28482011466 0x13643f987b50a02 0x27c43f247038a96 0x1ca43638a2b025e) (w 0x1ffc25286090e3a 0x1fbc1cf85b50b8e 0xeac23787950b56 0x1fac3f6870308d6)) (q (w 0xf541f080570a96 0x1fcc3da85490a8a 0x25a4205470389b2 0xcb419449ef899e) (w 0x286e240847093e3 0x2774161856103b1 0x5a2519c60313ee 0x28cc2d74a379442))))))) (q (q (q (q (q (q (w 0x15ea519c5c30902 0x28145194a398836 0x89c4f44a338b86 0x28f62ef87f49477) (w 0x1ed43f98a330ffa 0x28fe28e85029467 0x7642bb8a4183ca 0x16ac10f85cb0b8e)) (q (w 0x1fcc3da84d90e06 0x105c26747038732 0x1c0e3818a329487 0x1ff2522c41b0ff1) (w 0x29262e18a478bbe 0x8a2525c6d70995 0x16cc2a488f3048a 0x293e1d88470949b))) (q (q (w 0x29242d74a5193f6 0x293426c87f5055e 0x29263da87030022 0x1ed4526c2af0021) (w 0x1c0c524853f0b66 0x1c0e1ab87768a7f 0x292625284a70ffe 0xe4a529c2fb05c5)) (q (w 0x4543ab46a18d42 0x15dc0f38a3e94ab 0xa428141e783b2 0x79c0e68a350a02) (w 0x13642d585cb0b8e 0x1ed429f8a330732 0x3ac3ab41e78fe6 0x249e493860c8a7f)))) (q (q (q (w 0x28ce19a819106e2 0x23ca51ac4130999 0x104c2054a3f844e 0x1916322837e94af) (w 0x296637086931411 0xc5a52dc1830fcd 0x1b742634a5d8676 0xc943f24a5f8af6)) (q (w 0x298e358857a94c3 0x1812532c41b1166 0x131c533c50908e6 0x29a63f5841b0af6) (w 0x1812013c02705c5 0x1c045344a6b85fa 0xbf438f87210dae 0x16ac2da85db0c12))) (q (q (w 0x1fcc3da81d90ffe 0x11cc2848a5e94d3 0x291c4ee82fd0c02 0x29a42d287eb0836) (w 0x152c3da82a503b2 0x157c3fa87f90ace 0xe7c2b187ff094a 0x22c2534c7f303ce)) (q (w 0x76410383090132 0x99c3fe85c50c0a 0x5bc23985090a16 0x1334263857b0afe) (w 0x1b5c38087eb0836 0x16d4304871f0e42 0x1ed42528a690b5e 0x10142b383fd0a96))))) (q (q (q (q (w 0x1ffc2af87f50ff2 0x1fcc0f3839f0ac6 0xb8401281f0840f 0x81c3f7470185be) (w 0x106c52f42078fda 0x29a60f285028e3f 0x7642ed8a6d8a42 0x13642d585b30592)) (q (w 0xe7c2b18567040e 0x79e3f987b503ce 0x2982103c92b0999 0x1d5a530c32d066a) (w 0xbf40ec4a6f85fe 0x159c2d385c505c2 0x11b4230839f13ba 0x1ed42ef87fd0872))) (q (q (w 0x29c63fa81e70fe6 0x5bc0c1837d0fcd 0x29d610182e294e7 0x1cd43ab82930c89) (w 0x60c0c0817d0fce 0x19163f987b502de 0x157c53bc439073d 0x79c3f98a7114f3)) (q (w 0x29ee05d82e094e3 0x148428181fd0c09 0xe7c2b381d894fb 0x180c53fc44f0b8a) (w 0x1c7a540c4d914fa 0x11ac28087eb0a12 0x13640f3854b094a 0xa942d6471f94e2)))) (q (q (q (w 0x281c30d4a838b8a 0x17041cf844b089a 0x159c53b4a078ac6 0x29fc2d682c303b2) (w 0x1c7c2398a7d1502 0x1fb450387ff0fde 0x13640f387f30f6a 0xe4a38fc7f914e2)) (q (w 0x188c304469b8d36 0x17ac2f38a078af6 0x1404471850694ef 0x29f6284857a91c7) (w 0x1c7c471846b03cd 0x1c7e3f98a7109b2 0x1c7a538c5190bfd 0x79e0f387f314f2))) (q (q (w 0x185a38fc12f0fc9 0x17ec1704a798b82 0xc6a540c5af14ff 0xa6c51f87e5025e) (w 0x1e541d884711502 0x11c2542c20d0fda 0xab44f38a810052 0xb8417c87e6950f)) (q (w 0xc6c18c829b066a 0x2a1454387e5025e 0x2a1610687ed0f2a 0xec401482ff05c5) (w 0x11cc0be84710eae 0x1ca436a84c7099a 0x12943ca8a850cfe 0xb7a33fc7ed0fde)))))) (q (q (q (q (q (w 0x16940ec82fd1286 0x27ec4ee821f0b8a 0x150c2a3867f08ce 0x106c0f387f30f6a) (w 0x2a163fc87ef0fd6 0x294400882af1501 0xe842384a5193f6 0x1acc26388b308e6)) (q (w 0x1b2439487210daa 0x1f94097849b0d8e 0xf844fd8a51150e 0x1ed42528a8507aa) (w 0x1fac20d87ed0f2a 0xc52364c7f90fde 0x1f94263820d11aa 0xa6c15684730a8e))) (q (q (w 0x277424f83f5065a 0x170453c86190b5e 0x79c3f986c90ffe 0x1fe43f787eb0836) (w 0x1cd2364c7f3073e 0x80429647298326 0x182a528c60511ab 0xa942d74a818b6a)) (q (w 0x4bc24d4a858b8a 0x1a7e34f8392950f 0x16ac2d982c90bb5 0x1fd43648a469513) (w 0x2a2e213858c8d93 0x266c2c3852703b1 0x18641fa83fb058a 0x2a362e08a790b5e)))) (q (q (q (w 0x1d420689690999 0x2a4620e8181151f 0xa2c2a3873507aa 0x163429381d9047e) (w 0x2a4e3f987b50b0e 0x27ec0b382270e3d 0x19fc0c0807501ba 0xfcc21385470e6a)) (q (w 0x12945428a930826 0xe7c3648a8d0ffe 0x1fac3da87f303ce 0x1f920b3c7ef0f2a) (w 0x1b26097811f0e06 0x59e3fa8167148d 0x133a35ec6bd0725 0x59c3f6470392d6))) (q (q (w 0x1f9c149873482cf 0x1b324b5c1830302 0x141f146cd8dbe 0x286c33f83b10a8e) (w 0x1294549841305b2 0x1fcc4ee839903ce 0x180c16187950fde 0x59c2e185af0902)) (q (w 0xec450d467f8fd6 0x62c50a800501ba 0x1f941ea83e30fce 0xd544cd835f0eee) (w 0x29e430c849f0966 0x1e543f7839903ce 0x16bc30182c303b2 0x59c2e1848113ee))))) (q (q (q (q (w 0x1ffa0b3c7f30f6a 0x1b1a0b3c1670cfe 0x1fb233fc371117a 0x35422f416782ce) (w 0x22f652c84ca8d8f 0x150c4fdc05907c5 0xbb429f4a598a8a 0x185c3ff453f8fce)) (q (w 0x11c2546c49f094a 0x291a549c3a101ba 0xde20b3c7f502ce 0x9041144a478412) (w 0xe644fd4a95863a 0x79c26c854312c6 0x26c430549fb82ce 0x1f9c19a83151363))) (q (q (w 0x8fc10e83790fca 0x1ed429085f903b2 0xa6c2da820d0fe6 0xa45264a978592) (w 0x129454b85010a06 0x16ac30e87ff1512 0x258c2d98059152a 0x1fb41fa87ef0f6a)) (q (w 0x150c3f989fb073e 0x59e0b381e709b2 0x5aa3dac5190b0d 0xe8420749fb80ea) (w 0xb8401282de949b 0x2a5e4b8816a952b 0xbe43014a9980ea 0x760ff801c9537)))) (q (q (q (w 0x136a0ffc0b51311 0x6c415944db8366 0x175e27785d68567 0x137a2ecc4ef0bb1) (w 0x6bc11444df8366 0x8b60d7822c8453 0x1752115c1af0455 0x13bc47b45d589de)) (q (w 0x176e27785da91ef 0x14aa2b9c4ed0ae5 0x13ac296452b89d6 0x14c627585308a5b) (w 0x15c22bbc4ed0aed 0x13ac297457189da 0x26261b589c48a5f 0x26aa4d7c1af135d))) (q (q (w 0x69c10949ab88b2 0xea61c083a88427 0x145a1efc38307bd 0x139c2df451789c6) (w 0x16f627385bc8b7f 0x156a14fc1a9053d 0x13942ab455b89ca 0x10de1c284368aaf)) (q (w 0x76a108c1a70421 0x6ac26b41a5834a 0x13560d584d483b7 0x19e226bc069131d) (w 0xddc4a241a98352 0x25161c18a028cf3 0xa4a5c1c91295 0x18b4001462b8c56)))))))) (q (q (q (q (q (q (q (w 0x189631280028c5b 0xa313c6270005 0x18e400c40038c52 0x2be32180ae8033) (w 0x712314c6670389 0x19ac0e246398cd2 0x190e34c8392838b 0xf021c9c69d0725)) (q (w 0x1aa41e046678d56 0x194e39086528783 0x2ba325c7170c95 0x1c5c33340af8e2e) (w 0x18fe382863e8ccf 0x195200cc7050031 0x1a5432046558dbe 0x193634a864c8c83))) (q (q (w 0x1b8a32bc6950cad 0x1c6435146698e32 0x189638d86248cd7 0x189a321c71b0c85) (w 0x1c4c31446278e26 0x1a56389869a8c53 0x18e2001c6fd0005 0x1bf41c946398dfa)) (q (w 0x18ee369863a8727 0x18aa34cc6d30d81 0x1b4c34f462b8da6 0x18f6344863c8d37) (w 0x19ba323c6890c8d 0x1a2433a466f8d12 0x19de34486768ceb 0x1a1a33ec6890cf9)))) (q (q (q (w 0x1a2431646878d12 0x6b60d680108c5b 0x420e5c1cb0021 0x6bc00841b38366) (w 0x6c60d88010835f 0x420e4c1c90021 0x1e4c00846898f96 0x1a7e3e780108d3b)) (q (w 0x42351c7db0021 0x1dd400846a98fae 0x1b063ef80108d57 0x42369c7d30021) (w 0x240ec40118e66 0x3600681d88013 0x76a007c00f03b1 0xe1c26a41d9870e))) (q (q (w 0x76627081d883b7 0x137a0edc4e103b5 0x13bc4d544d589d2 0x13860c08a2489bf) (w 0x163a36fc96d0d65 0x268c12581cd0a5e 0x49452e46e3939e 0x3400481b08dfb)) (q (w 0x1c4e09287768e0b 0x4ea38bc4010b19 0x8aa38cc32700aa 0x8ae19583270482) (w 0x183a38dc3130a75 0x24fc18c849b0a6a 0x273a29ac68112da 0x11344f9460f8ad2))))) (q (q (q (q (w 0x16b422785b28e43 0x1dd64b7816a8e67 0x92c4d147938822 0x15ca3e5c5870b1e) (w 0x1f4e30d87cf849e 0x126a3ebc3410c5d 0x12a4092860d1262 0x170c53847db8676)) (q (w 0x263e1ae837c8fbf 0xdca4d5c4d311c5 0x176c2d74927924e 0x76431686e6938b) (w 0x280e196860c93e7 0x261a512c62d0d85 0x2976006800f0012 0xa6c54ec4310b5d))) (q (q (w 0xb840f2830e953f 0x1dd42064aa193ce 0x1dd2551c0750eeb 0x5aa552c075083e) (w 0x2862553c8b700de 0xa6c4704aa98a32 0x152c133892691c3 0x249e28c85870b1e)) (q (w 0x261a555c6ef0a6d 0x261a556c0ed01de 0x10d44a24aaf875e 0x2ace1d0840a9563) (w 0x102a55ac69306e1 0x15341ed86091232 0x2ade2ee87fc9233 0x18da555caab0d65)))) (q (q (q (w 0x163231bc54d07b6 0x17843fa4ab98a96 0x15ec358840a9577 0x1ddc22e815a957b) (w 0x46c364811f0c36 0x2b061228576957f 0xbb452a4ac38a92 0x29563f382e70a7e)) (q (w 0x2b1630b854b0af5 0x23aa563c0210359 0x157452c48eb8536 0x155c34d86fa9593) (w 0x15ea37dc23d0aaf 0x26c437e4acb8a9a 0x26c6254859d0b2e 0x185a37ec6350df9))) (q (q (w 0x2b362e687d38fa6 0x180a567c5610b11 0x1602568c2e70b6a 0x1872569c3750c62) (w 0xbdc5094ad585a2 0x186c0f387ce95af 0xe7c2e3849f151a 0x5c51247cf8fe6)) (q (w 0x103410780ab086e 0x102c3f284970936 0x134c15683db0a7a 0x59c2d585af0fee) (w 0x259c494899d0872 0x171c3e784c70daa 0x1fa43f9839f087e 0x1fe420d87fb0f66)))))) (q (q (q (q (q (w 0x27bc5498a36841f 0xbdc1bd4a258836 0x5f43f3875706c2 0x1b245124a938306) (w 0x152c30b861d0b46 0x238c4ce84d30a6e 0x27bc26783a10daa 0x106c3f987951526)) (q (w 0x129c3bb83db0ff2 0x1fb43fe8a3d093e 0xea41c5843693df 0x2ac31686a70d86) (w 0x125c24d8017007e 0x259c49486c39166 0x27bc2638a0d0daa 0x1fec3d987e907b6))) (q (q (w 0x13c43f687f90836 0x2aba4f7c7fd147a 0x10ec2a188e307c2 0x1fdc0f3816709b2) (w 0x1ff43f98a3d13de 0x1fac3f6820f0ff6 0x27be3648794841f 0x1ca41b94a258936)) (q (w 0x16242c38267084e 0xd9411485448e53 0x18743bb85a31492 0x292624f84a7151a) (w 0x14f429b82350ab5 0xd8439487e6846b 0x127c2b4861d065a 0x23722adc4a70eee)))) (q (q (q (w 0x109c34887351236 0x2972394c5870e52 0x104c39448dd8fe6 0x1f9c46e851d0b0e) (w 0x1724196836106ca 0x127c2b48a8d0c3a 0x2ad2394c4a70eee 0x1d5c37a819105da)) (q (w 0x134c06a85370fce 0x117c2a5832d06c2 0x10e4546861b0b56 0x1ddc394839f0b8e) (w 0x29763f9849f094e 0x1f9c557c18b12ad 0x99c12388dd06b6 0x161c2c687770a3a))) (q (q (w 0x18641fd84b5065a 0x289256cc5690c2e 0x289626386d51252 0x163428e824711b9) (w 0x289651284130b0e 0x1b544948a170f29 0x1cd40c5841d0992 0x2374144828b0fce)) (q (w 0x161c2c687770a3a 0x289430e83fb096a 0xf6c2b48ad90b92 0x2b76512861895b7) (w 0x105435ec6bd086d 0x126c26380ab082e 0x1bcc366891b092e 0xa9456e854b0a6e))))) (q (q (q (q (w 0x10e42d585af09a6 0x2b6c1cf843f0b8e 0xf6c2ef87f514ba 0x1fec3f487f10fe6) (w 0x168c1f0854295b7 0x26da524ca8d1492 0x13642d189cf07f6 0x18742e48a2495bb)) (q (w 0xfcc1fa89cf136e 0x292456e854307aa 0x79c0b38439073e 0x1ff43f98adb0fee) (w 0xf6c24b4a258ff6 0x1fac512820e95b7 0xea2107c7ff0fda 0x10344598a25802e))) (q (q (w 0x246c2634add8836 0x16344b5879495bf 0x131c265841315c3 0x1fbc2ee820e95c7) (w 0x18b4353420f8ffa 0x10d401f8ae5802e 0x126c459840d15ba 0xe7a573c41b092e)) (q (w 0x1874574c4b3096a 0x1ddc3f3836115d7 0x2bb63f981770306 0x285c55f84b30eed) (w 0x29541698618957f 0x1f9c1b98375065a 0xa44149828b11ba 0x10742c6873504ce)))) (q (q (q (w 0x1dda52ac4cd0826 0x1fcc08f86c915d6 0x2bbe24d87950d93 0x24a42388431092d) (w 0x2af407586ff0742 0x1fdc1ed85eb0af6 0x11f43ab854b03ce 0xf5424b4abd8836)) (q (w 0x59c26c84310a86 0x1fdc1ed8aee95e3 0x2bb43ca4af395e2 0x25b436b84cd15db) (w 0x177c3fa8af315eb 0x2af63f6841b157a 0x1bcc3668abf0935 0x16ac26987950a6e))) (q (q (w 0xe7c1ed85c70872 0x152c0f385690fee 0x2bb452a4abf8fe6 0x1b3c4b686930dae) (w 0x2afc2ef87f515e6 0x1fb43f58abd0ff2 0x1ffc55b87fb0ffa 0x2af6123861c94ab)) (q (w 0x177c2f58a6315b9 0x152c0f387f707b6 0x29240b34a6388f2 0x2afe3fd87cf1493) (w 0x2b741b886930d71 0x1fdc1ed85df0bde 0xcb41b087e7157e 0x1fec3fc8a630c3a))))))) (q (q (q (q (q (q (w 0x1ddc25f84c1093e 0x128c32186a5094e 0x11e423a87e90fe2 0x171c21c86c6957f) (w 0x29262b48a488d8f 0x156c29f820b0231 0x2374196837105ce 0x1f9c1b28a8d0b92)) (q (w 0x127c2b4861d06c2 0x28922adc4a70eee 0x259c206840b0bbe 0x1fdc1ed855b0d16) (w 0x2afc363839f1492 0x129c32187770d4a 0x127c25184c1097e 0x1d5c55b87fb14aa))) (q (q (w 0x83c23c847508fa 0x1fbc3f487f10fe6 0x1ffc3f687eb0ffa 0x1a9c055862c841f) (w 0x1b1e02180170ab7 0x2b7445984970936 0x14441ed853b141a 0x152c0f38a5f0fee)) (q (w 0x292620d87b30fd2 0x259c2ef87f515e6 0x1fec36a899d1252 0x11cc20d84c70bba) (w 0x1ffc3fe87f90fde 0x2b740ec8aaa94ab 0x190c34d86a50dca 0x26744d585369557)))) (q (q (q (w 0x15ec53286ff0742 0x177c3fa8aab0a22 0x152c0f387f707b6 0x1ff43f487f10fe6) (w 0x26ae3fd87f90836 0x3ac56ec1e514a5 0x17241b28a3d11ba 0x123c4d58a8d0c3a)) (q (w 0x2adc3fd87cf0732 0x128c25084a70eee 0x1ff43f78a55093e 0x27aa3e7c7ff0fd6) (w 0x119428249ab88a6 0xb1446e851d03ca 0x186c2ef85af0fea 0xe7c2e384530896))) (q (q (w 0x1ff43f985690ad6 0x1b544948aee93d7 0x2372576c4c714ab 0x1cd41488af78516) (w 0x2bb4209841d0b1a 0x11840b387f707b6 0x177c3fa8ad90b92 0x26ac1cf84730ffa)) (q (w 0x2adc3fd87f313d6 0x1f3c3ff87eb0fde 0x14da4f5c7ed041e 0x134c0c882ed0dda) (w 0x1fcc46585ab0eae 0xcb41b087e70ddb 0xf6c2e3844b0c36 0x79c2b487f7073e))))) (q (q (q (q (w 0x1fac3fe87f30a96 0x2b663ff87fb0fda 0x26ac1cf87291479 0x1ddc55b87fb15b2) (w 0x1f3c4f5849f094e 0x1fbc3f9820f08e6 0x83e3ff87ed0ffa 0x103420586a51449)) (q (w 0x1f3e23c84bf0c86 0x238a4f5c19106e1 0x177c3fa84d908d6 0x1fdc2ee87fb02ce) (w 0x140251ec7fd0fe6 0x1e5256cc3ab0a36 0xa4c1be46458c8a 0x1f9c39a877706c2))) (q (q (w 0x5bc0c8818f030e 0x2bee1d5850095f3 0x5bc0bb8a930eed 0x246c26687951527) (w 0x152c2f5857b0e0e 0x5bc1034afd8836 0x1fec3ff820f15e6 0x136452c4aff956e)) (q (w 0x24a424b83db0fee 0x1e5454984cd0daa 0xe541d584710862 0x177c3fa80eb15fe) (w 0x1fec23987ff15fa 0x1ff423e8757156e 0x296257ec7f90836 0x136451e8b01872a)))) (q (q (q (w 0x1fd42a5854d0fee 0x1ff457e85df14ee 0x1fe420d8ab70ff6 0x2bf626c8ad8947b) (w 0x161a581c0ab086d 0x16221e1c3c70786 0x79a582c58d0796 0x294c46e4b0795fa)) (q (w 0x16bc23882a509fe 0xe7c2e384390b56 0x3ac3f985690ad6 0x10dc34c86e494a7) (w 0x125c29b80ab03b2 0x1c74494899d1456 0xbc417046998c12 0x11c40f285a911ba))) (q (q (w 0x146c56c83ab0a0a 0x1a643ff856b14a6 0x152c58387f707b6 0x294e07587f50ff6) (w 0x261c1d781ef0a0d 0x29640b383e10876 0x2c2626c8afd0a86 0x99c14983750fcd)) (q (w 0x163439a86931617 0x104c262841d0d9e 0x1fec3ff8aff15e6 0x179c52987f50bde) (w 0x11f43ab8a3d0bbe 0x2adc23987fd08ea 0x28ac581849695e7 0x1034512840a95ff)))))) (q (q (q (q (q (w 0x16345858734944b 0x289420984c5083a 0x1b3c36586930d6a 0xe4c35286bf15fe) (w 0x1fc434c85510c86 0x12e2262c3db0fd2 0x186417b829506ca 0x168c21482e10c2e)) (q (w 0x2b6423885870b52 0xe5c1e18b050a36 0x13143ff8af3072a 0x3ac5298b090fee) (w 0x177c2f785e70fea 0x1fec23a847908e6 0x1ff423e8757156e 0x99c1ba4295947a))) (q (q (w 0x22cc3638a24947b 0x14ec50684970936 0x142446487f707b6 0x292452f83b30756) (w 0x106c3d987e90a96 0x2c0457846c78fea 0x1b0c5064a4989b2 0x1b1c52487f707b6)) (q (w 0x1fd44b38929133a 0x106c26385df0daa 0x1fec3fe87b30fd2 0x163a361c295156e) (w 0x15a43ff46c78526 0x10fc221839f0c12 0x2c22524c54b0fe6 0x2ac4f94a53960e)))) (q (q (q (w 0x125c29b803f002e 0x2674205840d0936 0x131c36a89671252 0x134c54449f387b6) (w 0x1c742b4899d0a6e 0x1af421f8a49073e 0x126c24b80ab0862 0x1fec3f487f10fe6)) (q (w 0x16e4304443f8a96 0x5bc372820f0d36 0x1c7429b84cb03b2 0x25b449489b90dae) (w 0x1fa43f8843f0d96 0x1fd452987f70ffa 0x191221fc54b0ff6 0x246c26587cb0ad6))) (q (q (w 0x146c26985370de6 0x105421f839515b2 0x152c4f98413082e 0xf6c14a87b30fd2) (w 0x177c3fa8a530fee 0x1fec36187f90ffa 0xe2c512443f956e 0x189435f86a5086e)) (q (w 0xfc00b80ab0006 0x102c206849b092e 0x131c36a89671252 0x14fc15282e08717) (w 0xa4c2fa88dd05ce 0x1634284851d0516 0x1b6438a87fd0b0e 0x2ac35e844315c6))))) (q (q (q (q (w 0x1fa43f8849b092e 0x1fec52987f707b6 0x2b8426586d51252 0x105c20a841d0e6a) (w 0xf6c21f838b0826 0x177c3fa8a530fee 0x1fa414a86c30ff2 0x2adc3fd87fd0f66)) (q (w 0x10fe26c8542852b 0x1f3c1ea83db0fee 0x128c3f487f10fea 0x34c08945b98942) (w 0x148c1e8819511ba 0x27ec2b288c90e6a 0x1e541ed84930fee 0x1bfc33189670f9e))) (q (q (w 0x298c2bd83ab0e12 0x1ddc25287ff0a96 0x12fc2608473094e 0x190c352847d0eae) (w 0x128c3f487f108f2 0x1ffa260c7f50942 0x18722fac4a5157e 0x11c4218849d13de)) (q (w 0x22bc1ed85f50756 0x1bfc2bd85810476 0x16e4359896712da 0x1ffc24f87f90982) (w 0x1fec25f8473094a 0x1fc423c86950df2 0x1fd425084a30fd2 0x1acc37782348983)))) (q (q (q (w 0x294c3fb83db0f9e 0x76407584c10af2 0x1b942ef85eb0fea 0x1a5434d87570df2) (w 0x1fa43f8847908fa 0x128c55b87fb0ffa 0x8d614a84a1094a 0x1154260c4390b55)) (q (w 0x2b6452e839f0b73 0x1fdc1ed853709a6 0x1ca43f9854b160e 0x14122fac4a50ffe) (w 0x1b961d586c383ca 0x462260c5c70981 0x1d5c2438195006e 0xb9c3f3853f05da))) (q (q (w 0x99c14987e706ea 0x1bb2243c51b0b1e 0x66430d87e7065a 0xe7c10785c70872) (w 0x130c39a848714ba 0x127c3f98413083a 0x1ffc39484a70eee 0x294c3fb83db094a)) (q (w 0x17d437a86930a96 0xa5411a85df0fea 0x121e3fe8ab70ff6 0x246c2438645099d) (w 0x8d42b585f50de6 0x1fd414a84a50ffe 0x2adc3fd87fd0bbe 0xe7c28e86e4890f))))))))) (q (q (q (q (q (q (q (q (w 0xd941b185c711ba 0x1ca4243861d151a 0x129c3bb849f0fe6 0x1fec14a84a50ffe) (w 0x177c3fa8235156e 0x1bfc53e44878ffa 0x28943fb89671192 0x106c3fa87fb1556)) (q (w 0x1fa43f886430d4a 0x14fe2e485ac8987 0x148c46e85f5854a 0x1fdc26c88c90aca) (w 0xecc1d584c307b6 0x130e2a587f50ff6 0x246c267816f041d 0x2aac288857b0e0e))) (q (q (w 0x130c0f387f707b6 0x1fec3f487f10a96 0x1ffc25084a3156e 0x177c11a8295094a) (w 0x121c3fc841b0ffa 0x79429185048987 0xeac1b2836311ba 0x1d5a288c61d0fea)) (q (w 0xdc445882ed032a 0x1f9c370869306e6 0x5bc1968361099e 0x127c3fe820f0c3a) (w 0x129c3bb84a50ffe 0x1fe420d84c30a22 0x1ddc11a85df090e 0x127c25284a70ffe)))) (q (q (q (w 0x102a107c7fd052a 0xdf211ac3eb07d2 0x29cc3ca42958332 0x121e1b188dc87d7) (w 0x12c634a86d10961 0xf7a261c3590019 0x106207840b0082 0x14461f883e90a6d)) (q (w 0x132a322c62f0dd5 0x1b9630586d1922a 0x1bae1b8891d0995 0x1fb2376c5e50c11) (w 0x7fc08b420f841e 0x141c1e3850283ff 0x1c1e1a683288deb 0x296238ac333155d))) (q (q (w 0x1f3e26c843f07ea 0x240a3fec92502d1 0x18621e4c3c9079e 0x4e419448b18b46) (w 0x261c4f9c22713df 0x22c64588a589493 0xd24529c21d0651 0x83e10787ee94bb)) (q (w 0x240c52c851b09b9 0xab416f4a638aba 0x2aae317871094fb 0x37c07080770cc9) (w 0x5ac11b833d04de 0x198c1b8837502d2 0x1004560433d8d26 0x1802332c5430a92))))) (q (q (q (q (w 0xdc430582e70b6a 0x1b8436b8693127e 0x249e4938413099a 0x2abe31486710425) (w 0x15fa493c519124d 0xde255bc40d0d62 0xb0c1594abf85f2 0x1cd2560c2e505c6)) (q (w 0x11cc3014ae18522 0x2bc6173837495c7 0x161c1018af70855 0x14941cf4af38b12) (w 0x1214240839e95ef 0x2bee28f8afa95ff 0xe7a578c69315e1 0xdfa245c48d0916))) (q (q (w 0x11644ec448d8616 0x22d2580c51914e2 0x276245ac45307f6 0x2762581c3970a4a) (w 0x17643014b078a3e 0x91c10188dc9613 0x18742c485cf0c0a 0x2c2e2ae89b70a32)) (q (w 0x2c362b2899b0c39 0x1f9a587c563073d 0x80c1ba88dd0512 0x2c461738b0504ce) (w 0x3de04480f702d9 0xdca589c33506e1 0x17dc5624b15866a 0xbcc3004ac58a12)))) (q (q (q (w 0xd4430d4b178b9e 0x14242804b198b9e 0x261e4cf89869637 0x3b44cfc2ab05c9) (w 0x2c7e17e88dc963b 0x17441cc8af30ac2 0x29c458189d90c0a 0x2c0e10787f30a32)) (q (w 0xb8c22784fd08e1 0xbfc07586050c06 0x18244ed857a9643 0x1b5c49f86db132e) (w 0x3742188a1a93b7 0x292250dc1690932 0x182c07780ed065a 0x2926218859708e2))) (q (q (w 0x1744591c2f30c05 0x1f941a98a52964b 0x47c3bb812f11ba 0x148427c8a1b0236) (w 0x19410e82529437 0xdd44c487e504ce 0x1f9c19683351302 0xbf417c860b11ba)) (q (w 0x17fc30285b505ce 0x1e543ff8b251436 0x2604583839e9303 0x1fb410787f314b2) (w 0x1ddc52487e49303 0x22cc08f812f0742 0x259c25284970936 0x1b5c49f86d51252)))))) (q (q (q (q (q (w 0x37421884709313 0xc9a50dc1690932 0x2374524c34f0542 0x4bc3bb87e5043a) (w 0x13e450d811b023e 0x26241ea85470a86 0x26041cc89d90a42 0x24a449f89db0a96)) (q (w 0x1b5436b86930cc6 0x12943f984cd0dc2 0x1e5410787f90836 0x26063fd87ff0fda) (w 0x284c4c4c2d10bb1 0x1ddc17f8b210c06 0x60c0bb87570fce 0x1e54581898102fa))) (q (q (w 0x1fec55d820f0fde 0x284e1b2861c9303 0x24745884a538aca 0x1cd43f38193099a) (w 0x2bcc46e84290512 0x173c101841307f6 0x16242c3849f0c0a 0x1574585851914e2)) (q (w 0x121a581c20f0fde 0x29aa243c61b13ee 0x173c46e8b078a42 0x129c3bb8a53090e) (w 0x2c5c58f4487893e 0x15942bd85090c0a 0xcf43bb4b0b8a96 0x1fcc1cf86c9096a)))) (q (q (q (w 0x18743d987e90fe2 0xcf63498371065a 0xeac57384951435 0x1f9a588c4f10766) (w 0x173417382f9067a 0x13e407185ff0c0a 0xf5400185430c92 0x286c24d807700f2)) (q (w 0x2c44364816902d6 0x198c3d987e9086a 0x1b5449489670dc2 0x133436d89971616) (w 0x1fb424387951526 0x1fe43f7841b0ff6 0xe10789811606 0x2c5c071c21d11b9))) (q (q (w 0xf5428f87e50a8e 0x126424b86c9025e 0x265c5858b070006 0x133436a86db1252) (w 0x106c24387951526 0x1fbc3f68b030ff2 0x462001c981041e 0xc55d4119806a)) (q (w 0x14a446e40038ff6 0x121e4ce8a0e867b 0x15ec50386ff0b2a 0x14643fc841b0a9a) (w 0x83c28485e10fea 0x12943fb83db0ff6 0x104c31945298fda 0x18242c787250b2b))))) (q (q (q (q (w 0x15c62a585710496 0x106c2a689db0999 0x6442b88af30ff2 0xbe446e87570fce) (w 0x16d42e88b0705fe 0x18143fa83970732 0x1fcc2f089d90bfe 0x12943fb87fb041e)) (q (w 0x1fbc3ff85290fda 0xd9446e45718006 0x1c7c3ca463386c6 0x83424e811b0652) (w 0x267429b853b0b36 0x152c2bd86ff1252 0x106c3fd87f707b6 0x1ddc319861d0ff2))) (q (q (w 0x1464284849f094e 0x1fec2f087f50a42 0x259c4948ae68c93 0x15ec52f86ff076e) (w 0xede20d83db14ca 0x1c7e359896d15dd 0xedc2a58af515dd 0x147c3fc841b0c92)) (q (w 0x14242f087f50a32 0xf6c3fd87b30fd2 0x1fbc3f680030fee 0x2aca1dbc20f0ae2) (w 0x19262c385010826 0xe7c4c0c56f0c39 0x2c1c31988dd15f6 0x17fc3fa85cd0b9e)))) (q (q (q (w 0x127c25387770bc2 0x13543f687fb0fe6 0x83c2b887ef0006 0x1c7c32449d9876e) (w 0x173c58388dd0ade 0x1fcc2ff85cd073e 0x106c52a84cc8c93 0x15bc0c886490ff2)) (q (w 0xe7c46e87570fce 0x2bec58382ff05f2 0x17fc30285cd0b9e 0x1fdc1ed84d50fe6) (w 0x15c43f787ed0006 0x2aec4ec83b7041e 0x10cc55840038ff6 0x5941b68104876f))) (q (q (w 0xde43ca87e702c6 0x165c1dd860b065a 0x28ac24b840b15ce 0x19343d987e9141a) (w 0x1b5449489670dc2 0x106c26386d7127e 0xb8a082c267094a 0x119c2a1836d89f6)) (q (w 0x265c2c0810507aa 0x131c52f86db0a96 0x14a428c87f90836 0x13c423985090bfa) (w 0x12243ab87ed094a 0x416001820f0ff6 0x1f9423482a105c1 0x255c19a82f30a02))))))) (q (q (q (q (q (q (w 0x99c14888dd09aa 0x161c2c7828b0abe 0x6443f98aff08e6 0x12243ab86c70fce) (w 0x10743fc87350777 0x261a27dc4130836 0x1f94305832d13e6 0x4bc08d85970eee)) (q (w 0x125c26a81ef023e 0x140428287951456 0x1b5449487fb08ca 0x129426386d7127e) (w 0x1454333452988e6 0x1a54314802f074a 0xcdc10986710c4e 0x1824305831b0aaa))) (q (q (w 0x10cc21a859d092a 0x1ecc3f487f10b2e 0x255a017c3dd07b6 0xa8446e43a5866a) (w 0x2ab417182e103ca 0x280a219c227043a 0x12562a383290a96 0x87421982f311b9)) (q (w 0x1f942a585470867 0xf542cb802f0c12 0x1252017c3db0fee 0x46c09787e50866) (w 0x1fe421383ba8867 0x12644fd802f0e6a 0x1e540f2817d0866 0xf6c3fb84650a0a)))) (q (q (q (w 0x24a449f852907aa 0x1b5c36c86630c6a 0x13ec26386e10daa 0x12241f38757020a) (w 0x1fb43f984a515fe 0x83c00184730ff6 0x127c2008aec805f 0x133c36d8997158a)) (q (w 0x11cc28c87f90836 0x41624287f315fe 0x127c2538a530eed 0x10ce495849a8777) (w 0x237436483bb0996 0x141426a81e50ac6 0x2a4c0828b170a02 0x11cc3f684650f2a))) (q (q (w 0x2bfc3f7802f0ffe 0xc10784850fe6 0xdb62fe836c820b 0x90c45a80830125) (w 0x2374586823f043e 0x141400e81e503de 0x138439a836d162e 0x119423387950d92)) (q (w 0x1fdc2b185430a8e 0x122408283d507b6 0x1fb43f98aff090a 0xbc3ff800308e6) (w 0x1fec55d820f0fde 0xbe23081668007 0x29fc2d64083879e 0x83c242802e820b))))) (q (q (q (q (w 0x87c19e402f8006 0x11b45568167150a 0x59c1e38470843f 0xbcc07187e4867b) (w 0x126417089f7025e 0xcf421885a90b46 0x1632071c795043e 0x28ec556436d8826)) (q (w 0x46c097833d0fca 0x125624b849b0862 0x60c3ab848d0fcd 0x1334133816f02fa) (w 0x25b44cb86d70b02 0x14243ca84950d96 0x2a2c39a44958836 0x1034266807512d6))) (q (q (w 0x14562e28b2289f7 0xb8426682f914b5 0xcf44b685a90dae 0x151c10f80e30f2a) (w 0x106c24a83d50a86 0x16341458734843f 0x13ea19ec413083a 0x1b2c4b686b50dae)) (q (w 0x81a27dc497092b 0x266c11f80e314e6 0x13ec1ea85430a8e 0x10e41cf833d0f2a) (w 0x149446e81670862 0x1fcc10f87f90a4e 0xfac26640e38a2a 0x92c127841b13b6)))) (q (q (q (w 0xe5429285770ff2 0x1294071854b03ce 0x83c001802f0ffe 0x87e4d0860a83cf) (w 0xfae156821d0649 0x87c19683350fca 0x1f9c46e87570322 0xb9c17c82fd05fe)) (q (w 0x17fc30285b50b8a 0xc10784a503ce 0x1fbc3f687ff005e 0x1f943898a2e805f) (w 0x10c41aa8191096a 0x1f9c53c8619151a 0x158c0b3875711ba 0x122458b82fd05f2))) (q (q (w 0x20c3008aff090a 0x20e2e087f308e6 0x23742b283bb01c5 0x20c4fb85ff0a2a) (w 0xbc3f685c10fde 0x2912017c20f0006 0x1fa43fa838b0a32 0x153452f40838f66)) (q (w 0x118c17040e38836 0x136c23085aa82cf 0x164c04181e789e2 0x12942fb83db0006) (w 0xeee10787f708e6 0x17143708af10c01 0xa440c888dd0996 0x163c3f382670516)))))) (q (q (q (q (q (w 0x10743fc87350d8e 0x1fa41c584130836 0x83c00185930f66 0x13cc24386d48a53) (w 0x121e20d80e3098e 0x99c3f381910749 0x11cc3f98a1d0512 0x13dc189853c89e7)) (q (w 0x24fc205849b0c16 0x1b5c4b38929133a 0x12941ed84c70daa 0x1074570858e8627) (w 0x13cc46e83130826 0x27f42d587e50b6a 0x12040018461150a 0x1d5c29484870ff2))) (q (q (w 0x11cc252820f0912 0xcd433f431387b6 0x1f9c24b87e50322 0x13ce1458590890f) (w 0x14a427884db0625 0xf6c10784890eae 0xeec25284730fee 0xeee19a89268627)) (q (w 0x1fbc01783130ffd 0x186c31987768627 0x14842aac49f094e 0x133a041c7f50106) (w 0x1f9c0c88371123a 0x1fe419683610836 0x129c394861b0eee 0x180429482e7093e)))) (q (q (q (w 0x1d5c0f387f50106 0x164c3f98aff0912 0x170423987f707b6 0x186a041c003041e) (w 0x20c18941e7849e 0x1d5a041c02f0fde 0xbe421882ad090e 0x16ac2d682e705fe)) (q (w 0x129410780030c06 0x126c0b187948627 0x1bfc4b38929081a 0x15344ed857b099a) (w 0x58e25283db0836 0x1e5409784951455 0x121e25289fd0fca 0x121c21884fb0f29))) (q (q (w 0xe7c2b684a5067a 0x145446e83130b86 0x1464293852509b6 0xc3f981630ff2) (w 0x14243fb83db041e 0x24a422084968627 0x13d4263871d0d32 0x58c48c89db0c12)) (q (w 0x12941ed841b0a9a 0xc342b688dc82c7 0x104c3ab87cb0b0e 0x1ecc3f4838b0a52) (w 0xf6c0018593041e 0xc363ff84a50fee 0x11dc34c854b0989 0xf6c001859308f6))))) (q (q (q (q (w 0x17141868a6f094a 0x58c3fc860505ce 0x1ffc18985ff0b6a 0x83c00185930fee) (w 0x1ad427b8a56861b 0x8fc36586f10b22 0x298424b820d048a 0x1f944fe82ad0862)) (q (w 0x1f9c0c8821f066a 0xbfc17c88dd0eae 0xc3427884db05fa 0x171417381630ff2) (w 0x164c2ff86050b6a 0x1fdc1ed820f0006 0x58e3ff8313094a 0x15ec196854b0c31))) (q (q (w 0x1b6c349899706e2 0x1f9c0c884cd0dc2 0xb9c17f82f90eae 0x17fc28486030836) (w 0xc3610780030b82 0x1b3c57c832d1569 0x125c3ab87e70c32 0x10c417f82f90ad2)) (q (w 0x136c26085ab073e 0xc343fc85190a4a 0x17fc3fb83db0fe6 0x58c2e0860305ce) (w 0x27dc2aa820f0006 0xc04181630b82 0x1fb401787ef041e 0xbe48d84ce8007)))) (q (q (q (w 0x2b2a041c2ad064d 0xaa42d741638836 0x266c194420f8b8a 0x194048430d843a) (w 0xcf62b586188627 0xe2e1cf856914f1 0x14b2243c34906f1 0x157c1cf4495840a)) (q (w 0x13ee2b28618898b 0x1632136c26d0c5d 0x1332294c5610516 0x2b341cf455591a2) (w 0x18ce36e857e8ae3 0x18ba324c3970971 0x6a2333c26b04de 0xbe41bd4671856e))) (q (q (w 0x1a6c38785bc8cff 0x1a661fa89cc8d2b 0x1a52363caab0b79 0x16aa160c2c1088a) (w 0x1822364c4390b86 0x279a160c60d0582 0xe7a36cc2ad1396 0xf262ae83c91356)) (q (w 0x163a387c8c50dc1 0xfd44eb47138406 0x1ca6106853c8e3f 0x133a39ac29b0b59) (w 0x10f23abc57b0dba 0xf3c471444b8896 0xbf430047778a02 0x1f961cc85728f67)))))))) (q (q (q (q (q (q (q (w 0x12f43f8c6dd0b01 0x23cc19347f38846 0x1fde49683188feb 0x126a001c0030fd5) (w 0x173c30147eb9252 0x23162e7861a8fff 0x1812468c8b50bfd 0x92c30c49198612)) (q (w 0x25ae22a85d8925b 0x18cc25e49878c02 0x83429c44bd8846 0x26ae09284989343) (w 0x2ee01280bb0359 0xca21d2c4a50749 0x28406649cb8442 0x8e407e8447057a))) (q (q (w 0x5240a3849903ea 0x195c494837106e6 0xccc37086d50d26 0xfbc223866c819b) (w 0x5240a381f50472 0x111e25788bc8473 0x103a336c2230655 0x247c58a48bd92ce)) (q (w 0x13642a449cd894a 0x2766140826293af 0x1baa318c6311391 0x18b24f9c47d05da) (w 0x182a501c1270256 0xafe19f8371057e 0x18aa503c0e108fd 0x1c52506c129025a)))) (q (q (q (w 0xba41b84715894e 0xb141954a1b865e 0x9a41364a1d8652 0xa0c12f426d8d42) (w 0x29162538a2e9477 0x98a52ac4d31635 0x4bc2704a5780fa 0x2986142826094b7)) (q (w 0x131a532c2230651 0x982537c12f0866 0xb1430d4a7384f2 0x98c4d78264951b) (w 0x2a4e1428262935f 0x125a555c1e10a05 0xf8a556c4cb1256 0x2ac62a4854507ee))) (q (q (w 0xdfa559c9690819 0xdea55ac28d060e 0x2aee1ac83018602 0xc9a4c7c287131d) (w 0xd641bd4ac58562 0x57405981609597 0x82c1e88a288167 0x1364561420b8132)) (q (w 0x17142d64a29887e 0x17c43044ac38552 0x2b360f0825e8be3 0x2b8619480bd0649) (w 0x1aa573c401139d 0x2bb60ac815b049a 0x1dc2577c11f02d5 0x9e44c841898312))))) (q (q (q (q (w 0xfcc2154af1839a 0x2bd605c81b095e7 0x18c613886311629 0x99257cc1eb05c5) (w 0x1622581c1af035a 0x1b742684b0b848a 0x100425c44d19392 0x222a588c61b0c32)) (q (w 0xa242434b1b9326 0x262630a8988963f 0x141a590c24f0aed 0x140a593c0210046) (w 0x26542624b298a32 0x2cae2e08a30898b 0x2cb62a283f70a91 0x1cdc3cb841f1531))) (q (q (w 0x107c2c04b2f900a 0x1d5e20d87569663 0x106c559cab3099d 0x1e640c087389667) (w 0x12bc2654b359042 0x2ce62b08544966f 0xca259dc41b0819 0x2c8659685451642)) (q (w 0x2cf63a582811055 0x221c00680090d45 0x9ec13a8008967f 0x9ec13a8b3e9683) (w 0x9ec13a87049687 0x97c120822c968b 0x3400487b8968f 0x1b7c2064b49901a)))) (q (q (q (w 0x97a5a6c49b1697 0x3400481af035a 0x97c0278ac6969f 0x3c5a44ac784c2) (w 0x2d4611081ae9693 0x2d3a5a9cae1158d 0x2d4c1944b4f801e 0x2d3c5aac21516a7)) (q (w 0x3434e4b578f4a 0x1e9400787a50012 0x3400787bc96b3 0x2b1a5adc8230012) (w 0x1ccc47b4b5d84f2 0xff44d148f78b5a 0x207a4d1c5890b1e 0x9041934b5f87b6))) (q (q (w 0x13642814b618656 0x2d96165832496c7 0x2d9e10181fd04bd 0x26ba4e0c9c10bad) (w 0x2bc25b4c2650432 0x15942a24b6b8ad6 0xb0c5b24b6d8432 0x80c0fe825c96cb)) (q (w 0x17564e085d496df 0x270620e8423109d 0x2dc625284a70f1d 0x2dce3c6847d0ea1) (w 0x2dd6432847d0ebd 0x1de25bbc2c305c9 0x16225bcc809094e 0x1b9c0ec4b7b8aba)))))) (q (q (q (q (q (w 0xf6c2054b7d8c5e 0x2e061ed840c96ff 0x225c1c1e905c9 0x219a5c2c3030612) (w 0x2dc65b8877f095e 0x1b25c3c5c10c31 0xffe048809707fe 0x15ca342c93f0d09)) (q (w 0x88c5584b898802 0x2e3611185489717 0x266254ec5b51539 0xc241bf499996e2) (w 0x2b1405f85ae971f 0x2e462a687a8958b 0x2e2630c8b890c35 0x12f623e818f0979))) (q (q (w 0x2e4e59381ed04c5 0x98a0efc1df14ad 0x2bd45cac01f004a 0x2e6617182df172f) (w 0x116457483fb0971 0x91430e88fd1737 0x86459c4b9d8482 0x180c1e788d4973f)) (q (w 0xe5c52848d58c02 0x294646a85d908aa 0x10b62168395085d 0xc9a215c3990855) (w 0xb241688a1f00aa 0x914125825e885f 0x2e8620d84cc943f 0x2d9c13180510459)))) (q (q (q (w 0x2e8e10181fd039a 0x2e96145829116b1 0xde25d3c5a509b9 0x2b544db4ba9869a) (w 0x9e43ca49b78aba 0x2eae2b58b0515ab 0x2e6e30c8b9b0c39 0xaf4050859d0351)) (q (w 0xdc40a3831703ea 0x1a4c32b8635145e 0x133449086e1019a 0x1e8c3c884a7024a) (w 0x2863cc87a10316 0x1e7a066c5190b11 0xd7c3cb87710142 0x2e6c196835506ca))) (q (q (w 0x15ac11787a50826 0x28456a858c8143 0x1862050cbab0ad6 0x1eb215ec5cf06a2) (w 0x136c56189218bc2 0x12e42298a710f4e 0x1e942c7852515d2 0x157458c84010b9e)) (q (w 0x160c4684ad5857a 0x1c3c26545838f4a 0xc0c3a987990322 0x1804239848b05ce) (w 0x127c2e787a50bfe 0x2b5413385850f42 0x2c6415e84010b06 0x149c53542bd8b9e))))) (q (q (q (q (w 0x22d429387128917 0x18442c345838f4a 0x122c45a85830c02 0x1eca2c1c5270f4a) (w 0x119c17147138a4e 0x1eb42f087a703ca 0x29ac38985c10bf6 0xaf4389cb590a4e)) (q (w 0x1ece2e78b22857b 0x2482468c48b16b2 0x15a457f492194f2 0x1e9c3d2892114d7) (w 0x26b438a49218a32 0x15a430c835b0f32 0x114c3cf8771073e 0x1e844908ae9116a))) (q (q (w 0x149c29285f716b2 0x11cc15e87970f4a 0xb2c30042bd91a2 0x2c5c2c18b588e2b) (w 0xc243004583857a 0x173c38a861e9243 0xaf42c1871314d6 0x126a15ec7a511a2)) (q (w 0x10a41cf458387b6 0x1c561e785308e27 0x2322468c4a50f3d 0x2d624d6c3cf078a) (w 0x13642d585c503ca 0x140c0f0879495ab 0x2c8e29085029633 0x1e5256acad516b2)))) (q (q (q (w 0x2d625d5c549044a 0x152451482451482 0x1dc2514c4d9087e 0x1f6c128824f02be) (w 0x2eb63d8854b0aee 0x16415783af0d39 0xebc21d869c975f 0x1645d785b31763)) (q (w 0xab43cb4baf89b2 0x15145ac8b39175a 0x2cb41cf87330e42 0x2c6259cc4d90f4a) (w 0x2ce40e685770a3a 0x13042d585cb08ba 0x1e7c1f180570872 0x151459683ab073e))) (q (q (w 0x13643d283d5175e 0x16ac2e58a289633 0x13641cc84390982 0x136458c8baa8b97) (w 0x172c5878a889453 0x10fc26c87a51762 0x172e1d58a291632 0x136421f824515a9)) (q (w 0x28fc1144ad58b96 0x1484281802903c2 0x28fe2e584d916b2 0xa458cc2af0d39) (w 0x1bf435c4b398a06 0x1e840af88b30ee2 0xe8434e80bd016a 0x17e4013829b0f3a))))))) (q (q (q (q (q (w 0x8743cb8b3909fa 0x1ed43d58a3f0482 0xfd41fb83f90f3e 0x2cb456a83d507e6) (w 0x17142e187a5073e 0x9e26c85b30b96 0x16cc01383ad1631 0x9e3d884d91762)) (q (w 0x13640138bb10b55 0x159447e8962804f 0x16b41528a6d16b2 0x9a1d6c4d90b82) (w 0x9e2e583ad1452 0x1e521d6c49f0c39 0x1364013850703d6 0xfde48b860a804f))) (q (q (w 0xd9430f43f9895e 0xbe416f45cb95d2 0x1e5617c86048dfb 0x245e13d82f506fd) (w 0xb242d380c10565 0x28fe1ed88a09453 0xde256ac2c905bd 0x97a58cc27506be)) (q (w 0x2e41594b3980a2 0x26aa5d5c2e305be 0x1ec25d6c4310d9a 0xb445ac8b1907f2) (w 0x23ea1fcc5b5065a 0x2ce413148fb844a 0x2ebe202806a9673 0x56c0b0861d0092)))) (q (q (q (w 0x1e9c01387ac9763 0x13125d9c5df0bba 0x18144d1860108aa 0xca41108af488ab) (w 0x64c3d044c5864e 0xb52478c8f10e5e 0x182c062829b0b6a 0x1a0449f8147062e)) (q (w 0xe7a062c33b0ca6 0x11644c445d38ba6 0x15d627685749313 0x2aea478c8f11669) (w 0x66c55a4abb832e 0x1c160078704966b 0x29ca5b5c1d516d5 0x3bc5c14bb58432))) (q (q (w 0x2a264c58a889707 0x1a5235ec3850d79 0x264c46a469589ce 0x172e0ea85ca91ab) (w 0x2bc2158c2b11589 0xcec4d84ac583aa 0x298e1ca8a629363 0x2d224f9c19113e5)) (q (w 0x176c2d64af1901a 0x7a45604b498e66 0x2ee61a1821e976f 0x132a5ddc23d11b5) (w 0xd6c1bc4bbd9236 0x10743a74bbf85de 0x9141164bc190aa 0xde25e1c25f1672))))) (q (q (q (q (w 0x2f1e5a78bc585de 0x2f2617a82ef169d 0xf8a5e5c3db0fb5 0x13b452c4bcd87e6) (w 0x13a45e8c39b179f 0x13ac276858897a7 0x7ac0ee899097ab 0x2f6600f82e297af)) (q (w 0x7225edc1eb11a9 0xa941578b5b042e 0x2f7e2a6853897bb 0x2b1a5f0cbdb05c5) (w 0x1bd42984be380aa 0xe844bb4be58a06 0x2fa61ad8b5897cf 0x15142a180590451))) (q (q (w 0x8a6322851680b3 0x6b2322c45d01b1 0xb443004beb83d2 0x1d0420f884497db) (w 0x180416482e097df 0x1514596857697e3 0x2fd60078b0297e7 0x9d413d8b41001a)) (q (w 0x3400786c09683 0x14f25fbc88b0012 0x2dc09d4bf987b6 0x2ff610c825e97f7) (w 0x2ffe1a48347169d 0x26fa600c0b7064d 0x3ac17049bf851e 0x301615688f69807)))) (q (q (w 0x301e2b585d50679 0x2f22604c2450649 0x3c0d94bc989d2 0x302e2748009001a) (w 0x6b2606c2a10e09 0x9d42434c0f801e 0x229c2db88a29823 0x305613d83789827)) (q (w 0x3843164c178612 0x271c31189c89833 0xca41a98c0c8c47 0x1f41324c1b8656) (w 0xa1c1468c0c983b 0x183f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,174),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,128450951049373550557331463),(14,109962371203209),(19,133606435250206),(23,1932097572362125344),(32,827043686533867342118183862342),(44,8707921672960638042284),(65,133603280773274),(80,139104395567134),(87,127242468005662085500534803),(89,8117414157133615882380),(93,116009685147786),(98,69289822828910869351608530264234631194),(102,1121528814205984944),(113,309519165923820841466545766479),(116,101166815060103),(123,47525417885100442990887960881211252750),(130,9187573047676185755798),(140,65288783422205408773849233),(158,12483526811),(159,1414228693312036890),(177,111225787599529900205940815),(179,119311173091506),(196,702614870398582801),(210,161635054714919),(212,34458075442046894512341010),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(226,14905419600110310195234),(227,92918531571846),(228,95117554827398),(229,99515601338502),(236,194621209362531),(237,194620672491619),(239,792729753027223687),(243,1139544862049927341),(248,1035923583082487942),(255,534854176828931903333271257224),(259,1562802403186180128),(261,70427603630808318149271692),(263,1121529911972421813),(264,1342104577746755594),(265,1342130966025822218),(271,37783211921949166198521888),(276,2434149150677748454006948261855266),(277,8633918497494601515146),(278,1053944578930204810),(282,1504253408134668358),(284,212523165492200682788326650029407069528578917757329434),(310,16617053857906804223007045228454756369),(330,869298093987963025),(335,1378164161628233746),(344,1099011912359174291),(345,1089973376486105234),(350,1139547611097038878),(351,114859759342597481028821024),(352,517249969341432039186687935647780430217282),(384,869298094323531929),(390,1058456975657246874),(393,53199119357155448965939336),(414,1139544862318100653),(438,132506990280785),(453,626472924476876542457211945160),(457,14794739153262386675778),(466,309514329630174497402702397472),(468,1468229558448218118),(470,139104060145757),(475,2332724719933924086383570313297926),(477,5050916748228279694518374927654944),(480,124523196739434889154707464),(481,132506990485703),(484,9335137998015148269772),(495,12175328519691929477130),(501,1094503914685292717),(507,37783211944482009084559392),(508,333508791041749035210866800737594751827997),(511,435806883542358030672054009992),(515,584376615431939793531317059724),(533,117112015749264),(534,16107839632),(535,134702725243019),(537,1589821252104175642),(539,1522279351851835410),(543,1094504467595583690),(547,37782510927659966457446429),(549,133055471313042),(554,5111783787106310499644423416447148),(579,869297544769175725),(581,136905372663977),(582,1121502421899804825),(586,1080992019110232241),(600,2515266406971510306941989988876316),(605,16913244316),(606,36574175493945280184918033),(608,139104530219221),(609,68915893012521213693763723),(610,6936818041062713122950),(616,2535581007247682056356713288040480),(618,16242262243),(619,9334975834338937225364),(621,15705358563),(622,16242229475),(623,136355885326525),(624,3579064710499651502097),(633,8892393620597372199057),(637,1139544861915447469),(648,1630361895557636173),(649,13577348635934797078569),(650,136905506881717),(651,13282196222757367775272),(660,1085496716772614289),(661,1117024664621465768),(662,1080992019110232232),(663,1117020816129196200),(664,1117024664621220008),(666,8458074324795364698291946002014234),(671,1139544311555596466),(682,29319845686869884500361230),(683,2271899778577775247328590166507564),(684,2515288693821595292415957181939756),(685,98832748210268439733944326),(696,626472924366164552817562976456),(697,1080994218401956012),(698,1135037413930541228),(699,1135039063399170220),(705,12765628834750780792858),(714,1932159145617358880),(732,133605831155925),(734,13724918087124272185396),(735,13724936103172250435636),(741,9335151509361906786461),(745,9335156008563756302517),(746,9150688575525389566132),(747,1117027414004367540),(748,1135041812513849524),(749,1135043461982617780),(760,114852565094403134571905113),(761,1020099166546597742856454406176),(762,139104530219189),(775,626472622171585122908373622984),(784,14351864145614343323654),(785,37783101309053563100954672),(786,14499438098204019736582),(787,14647012050793696149510),(788,14647165183078376472610),(789,14942159955973048975366),(790,15089733908562725388294),(791,15089887040847405711394),(792,309519165923712737481087778833),(793,1589832798117167152),(794,3547451),(795,309519165923766794971811274812),(796,14794739135668052885538),(797,3318025),(798,3350797),(799,3481873),(800,3547409),(801,14499591248083033849922),(802,1103480874954039442),(803,3350805),(804,121509726724252),(805,3449113),(806,3547417),(809,3416349),(810,3514653),(811,3547421),(812,3023135),(816,3514655),(817,3547423),(818,9298240006267967611082),(819,123616834470152191827386402),(820,3187043),(821,3187015),(822,1058448728716075162),(823,3350823),(824,34458075464564892649193490),(826,3350827),(827,3350833),(828,8523422688884410425519),(830,3350835),(831,136902151209120),(832,3416379),(834,1878131345130750012),(835,3350845),(836,80273610948709),(841,3547457),(842,297140974714950986839901093940),(843,2028448957264014187361744988487686),(844,1026942225639629000),(845,14942313105852063088706),(846,80273610948638),(847,1035908187906162790),(848,15052993570294320398402),(849,1089951383434608754),(852,1080944184179867760),(853,702641815480746012),(854,3187019),(856,3023183),(858,3481935),(859,3514703),(862,34458075586179676921987090),(864,1116972981198831736),(865,127558852591785),(867,2434178864865468816020628893401122),(868,136905506963669),(870,3514715),(872,1715924790516842528),(873,1053922586415644778),(876,8966153550553152667782),(878,3023201),(879,2842959),(881,5111781311226121239412233716990152),(882,37783211944482009621430304),(885,29319845722916825407619104),(886,14020088512500382638172),(887,3416427),(888,32342381650910976496230442),(890,127008761258150),(893,2271899778577775247328590166507581),(894,136902151127206),(896,1035929081311772840),(897,29319698112943135964528654),(898,1026919683100868776),(899,1139516821147566234),(901,3416435),(903,1589806406348177440),(905,8892357580805304320145),(906,1117024664621359272),(907,1085489020191482032),(908,6936818042713121456274),(909,109411771653769707727052827),(911,1026942225236975816),(912,133605831188693),(916,1630397080533745738),(921,133605831123122),(922,134156727894067),(938,684627416971264024),(939,34156139369260888915304480),(954,24181431311140196295327758),(955,74962256293719262833090758),(969,23879015370781403396653070),(970,136904768684225),(985,139104932790453),(986,1121528814205984976),(988,837749804301860922),(990,864771402066083904),(992,80273610948686),(994,80273610948698),(996,80273610948704),(997,9298244509318241714380),(999,1094504467595583709),(1001,9335151511563212128460),(1003,1012672734756945604285477224482),(1005,4612172457219889520669),(1007,9187573055923462799573),(1009,1135006073687965820),(1010,1080994218402029740),(1013,1860037229746405402),(1016,1589832797848731696),(1017,34155991763778151360233489),(1018,8965964399367460831366),(1019,1562782060006162458),(1022,29319845686869884500394006),(1023,1139547609419415733),(1111,13429788191944845393964),(1112,76473524271223836979593404),(1113,12322934001327489499206),(1114,125359158403281),(1115,3383583),(1116,2629919),(1117,1117019161626460249),(1118,1860030631871299598),(1119,1117024659184681049),(1120,10551947470165694996502),(1121,86447346525242053827764246),(1122,1139547609687883957),(1123,1292568830941724704),(1124,1094503917638443206),(1125,125358889861273),(1126,12986944725439260139551),(1127,2892063),(1128,68725987057694),(1129,3383611),(1130,9187577558973266985127),(1131,8855473062466563088465),(1132,6936818041063786987659),(1133,2028448957264014187371642338213922),(1134,98967724851368),(1135,97867877638294),(1136,10066796595),(1137,74962256293719262832951494),(1138,1508768004556062768),(1139,1058448728514674830),(1140,1080949679992873053),(1141,12348448791),(1142,10551947470165694996494),(1143,86441775180659589822799886),(1144,12886081569),(1145,1094477525801844870),(1146,129207850967130),(1147,9298276039463032791218),(1148,1062978716085379211),(1149,1062978716488294539),(1150,139104596893867),(1151,2629947),(1152,309514328670813196232205615135),(1153,1139543212648366288),(1154,127558852821167),(1155,1121528813870399663),(1156,8338793078423387160640),(1157,136904768422041),(1158,1139547611231568050),(1159,1139543212648317130),(1160,19647258394216945615552526),(1161,127005405601962),(1162,3121505),(1163,106114617516192),(1164,1121523865061171369),(1165,3514721),(1166,2892097),(1167,1445708812874547232),(1168,1121530463204679849),(1169,1085473625417785504),(1170,1292586425543950368),(1171,5050916748228279694518374927663136),(1172,3383643),(1173,2892123),(1174,1139544858761240749),(1175,1292566082363932698),(1176,3121499),(1177,1134987379708313724),(1178,16980418780),(1179,792729753295634571),(1180,869298093920985248),(1181,1139516820342284448),(1182,127005539819670),(1183,3416445),(1184,136905573728409),(1185,9187573042176412975271),(1186,2028466290842674116885172300431366),(1187,14315123807345938333762),(1188,16980418748),(1189,6936818046561680728198),(1190,1139547611231617208),(1191,869297544769192109),(1192,133606032556210),(1193,16309330098),(1194,103366643826827),(1195,29319845722916825407553568),(1196,1058448728581857446),(1197,1062978718233223343),(1198,136355683762240),(1199,1085473625686343855),(1200,1139547611231699122),(1201,1094504467595583658),(1202,127005405601934),(1203,3383631),(1204,2892111),(1205,1135041812513890484),(1206,3416411),(1207,2744607),(1208,1292577078822617102),(1209,1085494517078286505),(1210,1085473625686253728),(1211,127558852591791),(1212,127005338452110),(1213,1134992872366907451),(1214,8486340029205837258813),(1215,8929061886975671803965),(1216,1139531665762648237),(1217,19647110820264355939139598),(1218,846779546028261515),(1219,76171514204269013099806900),(1220,134706416558269),(1221,16309330130),(1222,842269899086741643),(1223,869289846577012881),(1224,74962293209726508034556072),(1225,16711983288),(1226,132505715417264),(1227,3481969),(1228,16912711773),(1229,129206173802669),(1230,3383659),(1231,102815478497427),(1232,1630397080600928354),(1233,9298244509318241452204),(1234,102816753819802),(1235,19647258443766438262210586),(1236,19647258443769736931311642),(1237,12765561280206010277917),(1238,1094503917571219657),(1239,8633913992245169733770),(1240,4612203982417885093917),(1241,129207784136843),(1242,129207784038539),(1243,1139543212648267957),(1244,3481963),(1245,103915594293390),(1246,96218677321870),(1247,132504104698025),(1248,131947905556497),(1249,1139544860908855483),(1250,76171477315273469722001586),(1251,14020088508102268911676),(1252,13577366650333239574576),(1253,846779546028163211),(1254,309514329630138468605683433504),(1255,74962293209726508034818248),(1256,7084401006900703273116),(1257,132505110683697),(1258,9150449853405299318936),(1259,1094503917571096746),(1260,869290946491195534),(1261,874060931337305936670510252112),(1262,75264635363109006095352008),(1263,1121515066820534441),(1264,1058442130840731787),(1265,1035925782508257414),(1266,106115020226720),(1267,133603213492374),(1268,133603213525146),(1269,11806353092076122865689),(1270,1950091627960090650),(1271,846779545692643467),(1272,102815746965565),(1273,4464548965583463874585),(1274,136905573867689),(1275,136905573990569),(1276,869290946759630990),(1277,10551893412126692425745),(1278,133605831098555),(1279,101167217688723),(1280,2842911),(1281,123615100291544634567647238),(1282,1099011915513651410),(1283,851739018086828855079337123847),(1284,11806479192865420607517),(1285,1085497268139204777),(1286,122407096840658888262115334),(1287,13356005721448725102666),(1288,1121528813870252208),(1289,1139540462862180509),(1290,27808651491856696322809878),(1291,104576031414278396255133725),(1292,76171219020335037466517712),(1293,11806208973589042167833),(1294,102816485294234),(1295,130303873360038),(1296,1292586425275514912),(1297,29319698112917294823981070),(1298,100957333674368742474727496),(1299,10551803340134145040406),(1300,134704335896755),(1301,12765709902292852490266),(1302,1562802403186245664),(1303,29319845736440270149648410),(1304,134156727894203),(1305,309517654397557380915957006361),(1306,1585381974309830688),(1307,29319698112917294823981078),(1308,13577312604388730871887),(1309,1085473624813813926),(1310,1441249191900151840),(1311,9298212923638247186507),(1312,132506655146153),(1313,12986944725439193096224),(1314,29319808829438021958082586),(1315,1049444828667314345),(1316,102816485187738),(1317,1873550777474809888),(1318,1504311682318065678),(1319,8486475166888049688710),(1320,5111783787408652626005323712725159),(1321,1139539913106366621),(1322,127006881423459),(1323,792729752825897095),(1324,129758144512204),(1325,29319808829436374502596625),(1326,1058452027854921882),(1327,34156139369260889183813712),(1328,1085463728873414798),(1329,9335142504913780211913),(1330,1058449279075868826),(1331,136901546549337),(1332,127558852821161),(1333,9335174030111306186969),(1334,136904701657257),(1335,240188176272918691969226989599),(1336,1121530463808970968),(1337,1085463729074946190),(1338,97318121816214),(1339,37783396483989137116569680),(1340,1139547611231781084),(1341,116010826219667),(1342,133603213639846),(1343,1121531011953737878),(1344,1711502556964552764),(1345,136905506963637),(1346,136905506832565),(1347,12765561280205473407007),(1348,9298276039463033012434),(1349,1085497266327126161),(1350,1139544860908757171),(1351,240188175867049786649616834577),(1352,3579082724901046706193),(1353,1085463728604979342),(1354,12349489287),(1355,24181431293125797785845774),(1356,24181431293125797785845777),(1357,136905573990593),(1358,133602609111123),(1359,134156726722611),(1360,5030639290387257434693756911812758),(1361,24181431311140196295327761),(1362,34155069322960886986653713),(1363,1860065263333138458),(1364,623997044324487282064988283088),(1365,1044962122311000233),(1366,29319845736440270149992480),(1367,262473513392650549699564290058),(1368,129207784259722),(1369,29319698112943136232964110),(1370,869287647553724561),(1371,34156139261164601313984526),(1372,132505111232621),(1373,106115020071065),(1374,1139540462862213293),(1375,136902151209136),(1376,1089973375546343570),(1377,1121529913046163637),(1378,9150670557827942441133),(1379,792729753094414482),(1380,1139543212648317132),(1381,869295895300276381),(1382,1040428282691272873),(1383,1085496718383251629),(1384,136903694131257),(1385,34155991687204313848217632),(1386,134702523916454),(1387,106115489833113),(1388,132506655146185),(1389,12765628834750780817487),(1390,127004935659670),(1391,1932097572630626384),(1392,103366643761299),(1393,136905573728345),(1394,98832305488410670100766730),(1395,614091105752709613889171071176),(1396,1139536064882999453),(1397,9335115476166841434269),(1398,544755278406032920444406988938),(1399,10551947455322220896270),(1400,837768498281513018),(1401,114912589840528),(1402,98416425255046),(1403,9187564044325960188108),(1404,127005942472854),(1405,136904701657289),(1406,1094507216374653129),(1407,136904500256972),(1408,623997044361412295409798979800),(1409,788210208669253766),(1410,132506990485680),(1411,136904701575337),(1412,76171514204260216671240372),(1413,1085495065357689003),(1414,1139539913106604205),(1415,9335119983616638746824),(1416,1139544860371943580),(1417,11806479192865622130720),(1418,11806479192865622065184),(1419,139104932921525),(1420,1139516820946280621),(1421,15369437304),(1422,12550717587),(1423,1085473625619234989),(1424,76171182131347188388020378),(1425,1121523315976249510),(1426,136903694917813),(1427,127008760782983),(1428,1121528813870399654),(1429,1139547611231699131),(1430,129207784546474),(1431,56220363783318729667117082),(1432,13577312602188029493265),(1433,34155733468823776722681870),(1434,106114214731921),(1435,12987070831177165439005),(1436,96768768655499),(1437,12322934001327489499150),(1438,8929021365024385925136),(1439,8929034874177625145458),(1440,8412584591307564245134),(1441,73147133340642768407642226),(1442,68915892971992665942253714),(1443,70729134154481968390389898),(1444,9298276039463032750258),(1445,1562793056464879630),(1446,27808651518889292021841934),(1447,8412526042313250930856),(1448,842269349062525062),(1449,846779546095444138),(1450,846779546095444141),(1451,56826413414915840278855710),(1452,98967590600734),(1453,864790096045736000),(1454,8892118868581959295122),(1455,864749957629435968),(1456,102816283992218),(1457,1094503917638443174),(1458,102816753819818),(1459,101716571013289),(1460,6862977020473640075402),(1461,9335169526511208620205),(1462,1139539913509036205),(1463,833262149740863630),(1464,138548934877277),(1465,9150287705671201398812),(1466,1116976276981891161),(1467,101716973633686),(1468,837755298839748666),(1469,1139543212648366256),(1470,282281160255261575416230772770),(1471,12322906976431257542726),(1472,12322906976431257542670),(1473,11946811527),(1474,9187505475537685807239),(1475,1139547611231781052),(1476,9335151511563211866284),(1477,1058470169796796554),(1478,1058470170803527855),(1479,1121502421899878560),(1480,1053911039865626654),(1481,1040455770549117063),(1482,96768768532615),(1483,806241102067851402),(1484,828759100204826762),(1485,9335115476167445512380),(1486,9335079436924461883563),(1487,1085496717980590253),(1488,12987016787981905813536),(1489,1053944579802652841),(1490,1085466478122246174),(1491,134705611301043),(1492,1139516821147680944),(1493,1089973376754548902),(1494,15828256725347812728861),(1495,1067447679351627914),(1496,626464157735231702525732356240),(1497,15771574302),(1498,1085496714558021774),(1499,8929061897423448850567),(1500,37783211921949165929889821),(1501,18112759891526742782501747786997104674),(1502,1932097572630626336),(1503,139101174407344),(1504,1134986279256858705),(1505,8744810635517526139046),(1506,106115490029744),(1507,68915893008019813559533736),(1508,8375691105908857102508),(1509,37782916841612276182507549),(1510,14027415690),(1511,129207986045132),(1512,15772459234),(1513,1925349),(1514,16175112368),(1515,74962293209725405033259175),(1516,101166210998407),(1517,9187577558970179903655),(1518,601696894136758918143689146432),(1519,13356005721448725102634),(1520,9187577558970179903638),(1521,792729752087707787),(1522,9150666051479267508390),(1523,127558852403271),(1524,9334921799940508549150),(1525,96218475806858),(1526,1121523863249158325),(1527,79172421288017),(1528,1121523862913589398),(1529,9298240006267967209642),(1530,564555066033151200969620537478),(1531,1116991675178483832),(1532,13355924648408021327914),(1533,85772310077578),(1534,1058442681200779430),(1535,68915893012529460567990440),(1536,846779546229465235),(1537,12349489305),(1538,9298276039463032807609),(1539,76473708765689468830515373),(1540,1067456478330634413),(1541,124806650757288),(1542,1026923531391565992),(1543,68915413320611904489603206),(1544,869297544769167533),(1545,9298249016208954138736),(1546,869298094524981417),(1547,1121502422705234089),(1548,1012654900665982928595003260938),(1549,8412557564211637756058),(1550,788223404419457159),(1551,8412584595155989176465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968083,get4 s1968083 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968083 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8a610c2ad0649 0x941704c23826e 0x1a82612c2ad14fa 0x175430c4c278cce) (w 0x30ae02789789853 0x2e2461487e50bad 0x136c1d785048baf 0x2f660108bd88fcb)) (q (w 0x176615682a10bb1 0x30b6195804f1375 0xc92617c1e904c9 0x91c59c4c2d985a) (w 0x30ce4da88e69863 0x175e2eb824b1851 0x2fce5f9824b0a89 0xb7a614c0ed05c1))) (q (q (w 0x7946064c3583d6 0x182a61bc2e105c6 0x1e5254ec499153a 0x30e62938987930e) (w 0x181261dc0270f51 0x141261ec60112d6 0x119c237860505b6 0x2d9c6054c3f8a32)) (q (w 0xc0c6054c4196ca 0x302a490c6011242 0xc9a621c2f305fa 0x3c3aa4c4586a2) (w 0x1d8c0048763001a 0x3400486d28eab 0xb8a623c87f001e 0x2cc2624c2fb03ba)))) (q (q (q (w 0x197c54c899709ea 0x1d420f88ed025e 0x313610a8ae09897 0x313e0078009035d) (w 0xbd45a4cc0b1691 0x243e04c5185f2 0x314e424800f001a 0x1dfa62ac2a305bd)) (q (w 0x5ac4768c57823a 0x316e4af800298b3 0x6b40d78a3b11b9 0x2c6c007800d0012) (w 0x316c1ad835f0bc6 0x18043098a0a91bb 0x184e46e8c5b0a4e 0x215a46ec5c10c01))) (q (q (w 0x315a505c84507b6 0xf6c50a4a3b825e 0x31761a6832498af 0x97a62fcbd5169d) (w 0x2ce43dc4c61841a 0x184e17c861298c7 0x3400780090f91 0x56c024806a98cb)) (q (w 0xa0c001406b82c2 0x31a62ee887498cf 0x31ae092812f0ee1 0xa636c11f0ef1) (w 0x5f43a04c6f9786 0x340084c7182f2 0x31964358c648023 0x3400780090d3d))))) (q (q (q (q (w 0xd6c1bd4c7390f6 0x2cfe0078b3e98eb 0x14fa63bc2250005 0x91c12f453f8552) (w 0xc5c021821298f3 0x10142bb4c7b862a 0x24662908918880b 0xb442178c010359)) (q (w 0xb3c16f82e1004a 0x19f438840258592 0xae615c829f0b7a 0x182c26585b515c5) (w 0x13bc27585fe885f 0x2b8e10182968cfb 0x16ba600c28106f9 0xa1c1be4c7d855a))) (q (q (w 0x27560e989d498ff 0x287a3fbc7f70935 0x2fc5634c8183d6 0x321634989ea9907) (w 0x1f5a643c2ed13d5 0x259c59d47d7867e 0x12b425586a09913 0x1cd62da87349917)) (q (w 0x2eaa23cc4791485 0x16ec5be4a438b26 0x17c426345bb8b6e 0x2df61108c2c8be3) (w 0x1562616c6670d4d 0x894130455987e2 0x323e25284cc991b 0xea2648c62d1915)))) (q (q (q (w 0x2ef2649c62d0d4e 0x182c10f87250bde 0x17a42f386ea843f 0xa6c480421f843e) (w 0x1bae28c86008bd3 0xdca480c1e11645 0x268a4e9c60d13a6 0x982591c0cd048a)) (q (w 0x8344fc4bbd84ce 0x24fc4b68a9c93f3 0x32560378262953b 0x1a5a647c423191d) (w 0x112404e8015077a 0x133430583ef007a 0x51c0b581690996 0x198448d871d0292))) (q (q (w 0xc5c34188d30caa 0x5619d811d095e 0x1ff201ec2810529 0x257a04ec12f094a) (w 0xdd20a4c2c50586 0x2c145744295923e 0xeb21f7c56b0c3a 0x246c2bf84cd0a96)) (q (w 0xeb63478691132e 0x27ec224ca01142d 0x26ec553868a8cab 0x2a9e25389aa8d2f) (w 0x1b8264bc11d062d 0x170430d49ed93da 0x2654200839e9933 0x15742c64c9b8b1a)))))) (q (q (q (q (q (w 0x326e2298c9a993b 0x4fc252812f1539 0x1a344698c9f825e 0xf6c5434ca18d16) (w 0x3296142858c9947 0x151a653c2190a8d 0x2bda654c23f0496 0x15b62c6858f0ada)) (q (w 0x15b4213c4270e25 0xc5405486708e27 0x105c20540a98632 0x1abc35083df0746) (w 0x19c606e88c087bf 0x2be416f8b39172d 0xb2452846af83d6 0x23ac18b4af791aa))) (q (q (w 0x1a2c45b88d31182 0x1862475c12f06e6 0x2e625cbc2cf0596 0x32ae0ee8b999672) (w 0x32b659c822d04bd 0x1252657cb051735 0x12564a688dd079e 0x173c29683cf0c05)) (q (w 0x8245344b17962e 0x146c214858e94d3 0xb1416582de9963 0x32d610485889967) (w 0x32a265bc1dd1755 0x11542c44cb980a6 0x22b4252886488ab 0x2ebe5d7815e9977)))) (q (q (q (w 0x27ba65ec1e91731 0x6b417249ef8442 0x30340078009001a 0x33061228328997f) (w 0x8540014cc3849e 0x196c49f842e998b 0xa217c8b70daa 0x9940014cc784be)) (q (w 0x332e252860a9993 0x3072666c5670a8d 0x91c0664c1d8446 0x8746664ccf849e) (w 0x1cf420d8748999b 0x148428249c19382 0x5440a5832699a3 0x129420e884299a7))) (q (q (w 0x163a66ac4cb099e 0x98266bc5270522 0x336e10a8cd984ee 0x28f266ec07b04c1) (w 0x7741314a3d85ce 0x29d41314cdf84fa 0x346274ce183ba 0x25844fb8c0a989f)) (q (w 0x3409d4ce38b82 0xd540064ce5801e 0xbc465f4ce792aa 0xd546044ce985f6) (w 0xd4401286189813 0x33a667482e0804b 0x151259fc887167d 0x3302675cc0b189e))))) (q (q (q (q (w 0x32bc2b64cc186aa 0xca419e823f0b9a 0xb7a19ec3551982 0x24006856d835a) (w 0xe7425c89349983 0x1b745d04ced8736 0x33c61ed879299df 0x1b765d086dd1471)) (q (w 0x1fc620d87f11741 0x1cfa515c3db1455 0x1ec2679c74f094a 0xd0c45348d191a2) (w 0x313c1954cf58f12 0x21642584cf78e0a 0x11262248aee8963 0x33e66278ce50655))) (q (q (w 0x2eaa67dc66315dd 0x1c146714cfd83ca 0x33fe28c860499c7 0x182430583ed0df5) (w 0x32741458cea87db 0x86c19446fb8aba 0x14003813a9a03 0x16562ca86909a07)) (q (w 0x3416661821d0a89 0x31160068c0d1889 0x340267cc70519f1 0x3c0084d0186a6) (w 0x1c0a040118012 0xcb41294d07800a 0x2b3e1458ace9a13 0x26061b284b51301)))) (q (q (q (w 0x18144a682011755 0x33063828cc09a17 0xec22b6c1b10ad9 0x34361f18471000a) (w 0x462687c5dd10a1 0xab4674411985f6 0x15941b28b8699d3 0xbc41528c029a23)) (q (w 0xe041c187929a27 0x255454a81ae9a2b 0x17643014a95864a 0x189c32781348bb3) (w 0xf6c3c340ab8156 0xfac67441358efa 0x126c1db84988c4f 0x193e2af8a8a876f))) (q (q (w 0x213a545c4a51131 0x2292674c84d0a9a 0x3c3554d179742 0x2bc268cc00d0012) (w 0x1e9a68dc36506c6 0x1aa268ec7af0bbe 0x347e0068009001e 0x236a690c18b0ef9)) (q (w 0x348e3ea88811076 0x34961b4824d02b1 0x1662a2824100b1 0x1802693c24f0a89) (w 0x5dc3bd4d298b4a 0x34b6253877a9a57 0x1822697c4a7142d 0x4e43de4d319262))))))) (q (q (q (q (q (q (w 0x34d611f8c4e9a67 0xd7c6034d37840a 0x5dc67d86ce980f 0x47c5524cfb9a5e) (w 0xd6c6054d3987b6 0x24945774d3b86be 0x6043964d3d894e 0xd6c5fb4d3f82ee)) (q (w 0xd6c5c44d4186be 0x23b43d84d4383a6 0x1c145a44d459032 0x351e1a383009693) (w 0x3302180c35b0601 0x7fc6014cc1801e 0x62439741ff81d6 0x5dc51341899a7e))) (q (q (w 0x1a16342858c9a93 0x313a6a5c1810e79 0x2f466058ab117a2 0x2e226a6c1730f01) (w 0x31fa6a7c1d30b92 0x255409d4c7f8692 0x6444144d51864e 0x5f43ad4d538ed2)) (q (w 0x6443a94d558306 0x243e24d578306 0x1d526acc00f001a 0x6040be872b050e) (w 0x148446e8baa9ab7 0x5dc3a84d5d83ca 0x61c3b84d5f82fa 0x347a6afcd5f0ea6)))) (q (q (q (w 0x11f44294d1f9106 0x216c6ac4d618eba 0x358e23e88169ab3 0x10743a6847d0e55) (w 0x359626584cd1ac2 0x3de331864101ed 0x25246068c4f18b9 0x35a63a180109acf)) (q (w 0x10fe4eb8245087d 0x275e3b7847d1159 0x229a6b1cd630eb1 0x2f026b5c8a10a52) (w 0x35b626784cb094a 0x35b46b284a513ad 0xa340cc8b8e9adb 0xc601881029adf))) (q (q (w 0x3584081c41b117d 0x35ce26584cd1ae3 0x63e0c0818f0ea5 0x63c397817d0e55) (w 0x248e17a8922831f 0x1e226bac5dd167d 0x2eaa6bbc769030e 0x33a43064d799966)) (q (w 0x116c06c4d7b90aa 0x270222dc15702ba 0x1c12143c2870512 0xd646ac4d7d9636) (w 0x74c6034d7f86ba 0x36061a483ea980f 0x33526c1c01f13cd 0x35b4679886716ea))))) (q (q (q (q (w 0x35144334cd59aca 0xbbc3828c509a8b 0x2064097886698a3 0x36161fd84b69adb) (w 0x361e1ae806102bd 0x205a4c7c199131d 0x6ca6c4c80f0bbe 0x2f126c5c0ed01de)) (q (w 0x35d45fb4d8d86b2 0x17742ef88949b1f 0x130e1ae84c29b23 0x22a26c9c5df0e99) (w 0x17743a64d958bc2 0x214420e874a9b2f 0x22b400a878c9b33 0x205c41f87dd1112))) (q (q (w 0x36762ee88a29b37 0x225a67ec1cf19f9 0x367e6c88d959b2a 0x22926d0c4eb0a01) (w 0xf3c5844d9d9b3a 0xa844c3852d072e 0x30e24c3c2f90e02 0x214a584c2f5039e)) (q (w 0x17844494c399a1e 0x21426d1c8a31a1f 0x278a6d2c84b0bc2 0x303a4f1c7050012) (w 0x2e22607c00d0012 0x118c2d5492d925a 0x13ea231c5c1129a 0x170446a44fb86be)))) (q (q (q (w 0x36a62ef880e9b4f 0xb7c38081fb06f1 0x2de65bc88068e03 0xb8417181fb1819) (w 0x36ae1a689491752 0x268a4f1c2f513c5 0x268e0e6828f0a3a 0x34fc3a18abb0021)) (q (w 0x47c40340118302 0x27fa69fc7790e87 0x23043bf40e581ca 0x81428149ff944e) (w 0x1e0c68c4dad83ca 0x3466113856c8f07 0x218243dc5df10f5 0x177c4324daf938e))) (q (q (w 0x177c44f4db190ba 0x2541e680389b67 0xd744ba40398122 0x10161288404879b) (w 0x346a4bac1391a01 0x184c6034d0186ae 0x2e760ea8b9c980f 0x35525f8c2f317e1)) (q (w 0x184c5844d1b9ab6 0x26465ea89909613 0x155a114c4e30451 0x6ac2dd455789ca) (w 0x156627285588b77 0x342a19ec1d50679 0x20cc2584d0b85fa 0x356e17e8d5c8963)))))) (q (q (q (q (q (w 0x520b9c1731a71 0x754389401582ee 0x29464c98a508e27 0xfba57bc99315ed) (w 0x5e407b43ef83aa 0x11565ea845481ef 0x342a2ddc4e70b75 0x73c6ad4d0b839e)) (q (w 0x326e5ea8c9a9a73 0x111a389c28b0e25 0x5dc69e44478316 0xfbe1b283ee9a7b) (w 0x10aa6adc41d0819 0x129c396442b872e 0x9146274d5d8e7e 0x29160928a449b6b))) (q (q (w 0x1d1263ac2ef18e9 0x36aa6dbc74d0bbe 0x278e1a6894913c6 0x36ae3d581710f11) (w 0x36e61a48347167d 0x30841be823f1acd 0x25626b3cc75069a 0xaac0d8495983ba)) (q (w 0x36f60f58be49b77 0xa6dfc5df18e5 0xbd46c74dc18d5e 0x19e4177837a9b1f) (w 0x9ec6de84e91816 0x35343d04dc384ea 0x317a6a6c1890e82 0x248c001828313ca)))) (q (q (q (w 0x371625284ca98bf 0x24e26e3c5df1131 0x2ce45a3493986ba 0x2d1e6e181eb06fa) (w 0x1e026d5cdab0ed1 0x1ec12e4dc382e2 0x143c28688da84bb 0x236e2ef88928a1f)) (q (w 0x21d26e4cb730f01 0x8641304d9b9b36 0xc5c54f89aa9b97 0x32da4d5c8d31252) (w 0x9d41bc4cb7839e 0x24e40014dcd86ba 0x374649c8c729b9f 0x1aba6e9c06f11d9))) (q (q (w 0x37566de82f51b5a 0x325a6ebc0c50cb5 0x9ec3574dd98676 0x2ce46c54ddb85ea) (w 0x2b2e1778aca9bbb 0x2a22338c6630ce1 0x142c3ab4ddf8e42 0x378e17a8b4e9bc3)) (q (w 0x21d26f2c27b06fd 0x37a64368de78bbe 0x1c1246dc8db1149 0x24ac2c14deb9632) (w 0x37b609284a71742 0x3bc07682db18c5 0x175c17a8d6698c7 0x31d41a6837d06f6))))) (q (q (q (q (w 0x37be1558c288baf 0x37c616f82550649 0x37c26f9c215189d 0xa845a24df1981a) (w 0x7ac16f86af0556 0x37de47d88109beb 0x30a26fcc1dd1671 0x1ec6464dfb855e)) (q (w 0x9841218038991b 0x35546ab87989bfb 0x37fe2ef88ba9aaf 0x38060d98c050ad9) (w 0x1b4625286d11995 0x380e17280c11581 0x3112702c5df1049 0x29f2703c32906aa))) (q (q (w 0x13c67281dd16de 0x3084195835106aa 0x31125b7c2ad0442 0x34ca10dce070436) (w 0x1e640bb877b026e 0xc9c15581ae988b 0x34ac3cc4ce58652 0xdd42f685809a57)) (q (w 0x34ce1338ac68bdb 0x55a703c4390b5d 0x177c34f4e09832a 0x34b6696881e9c17) (w 0x38360c581830ee1 0x60c3ce4d2b9a56 0x60c3d34e0f903a 0x384e2ef8e11904a)))) (q (q (q (w 0x4dc70ac1830d39 0x1ef2622cd2b188a 0xccc4f94e159c2a 0x38664f48d9e9c2f) (w 0x1604198832f0a1d 0x1a2c32f899706e6 0x26ac345432f916e 0x1b7e36f8b7e8a1f)) (q (w 0x14ea70dc2791ab1 0x298270ec20d0a96 0x177c42e4e1f80f6 0x183e307839e9c43) (w 0x1294711c335043d 0x37e613f8df89c4b 0x9fc713c1dd04bd 0x2b162b08ac49c53))) (q (q (w 0x1b924e5c9cb19c9 0x30453d45b78b6e 0x2a361648a8c94f7 0x177c4128e231131) (w 0x68c0354e239b12 0x388c545885c80d7 0x2fc2d94e2b8bbe 0x160c3ce4e2d817a)) (q (w 0x60c5ad4e2f8f52 0x34ac09c8c449c63 0x38ce39084b6988b 0x38d63d281831045) (w 0x38de3408335193d 0x1a0c1b888e1062d 0x301461248e18d22 0x9941018df29c73)))))))) (q (q (q (q (q (q (q (w 0x171c7034df384c6 0x2d0449b800c8b8f 0x381e06c815e926f 0xabc71dc43b0b65) (w 0x1f2c27586e29c7b 0x7fe17f81fe8dc7 0x1f2e27584ed0b0d 0x1dda71fc3c70761)) (q (w 0x29a467e47779b42 0x31861338c609b43 0x1c84544871f0cc9 0x48409186209c83) (w 0x1d240c687688243 0x6365c2837a8247 0x160a5c2c2610005 0x160c43346df8dbe))) (q (q (w 0x217a721c8a110aa 0x390c24c8daf9b5e 0x1632722c93f12da 0x7d431c4e479786) (w 0xafc11884e70d7e 0x182c2218437162a 0x15345e5423186e2 0x207c413881d105e)) (q (w 0x8c221bc8290ef6 0x39143464639815a 0x2f2e59c80028d7f 0xa724c93d0761) (w 0x12624ecc06f13b2 0x1d43a74e4b825e 0x177c4254e4d881a 0x28047254e4f90a6)))) (q (q (q (w 0xcd44f94e519182 0x1d1c20e89cc9ca7 0x361272ac86f104e 0x10ac25b4e578856) (w 0x1ebc72987529cb3 0xa729c7a10f32 0x31c43d04e5b84f2 0x21120c7c18f0ec2)) (q (w 0x60c4134c719c1e 0x60c40f4e0f90de 0x397e14280029cbb 0x1b7a730c4010b1a) (w 0x2940d446df825e 0xc5c0fa826b056e 0x18d458a83711182 0x35ec39386930cc6))) (q (q (w 0x210c40e812f066a 0x6a63ce8847109e 0xcd45438931138d 0x215c4378a0b0f42) (w 0x238215bc82110e2 0x24c606e88478d9a 0x1ea272ece5d0f3d 0x27e40014e0f9c1e)) (q (w 0x1d04476853b00de 0x1b2c55286631372 0x1534543812f0d9e 0x215c4378a0b0f42) (w 0x2ad43f149f990e2 0x1dbc3a78abb131e 0x398e4948582956b 0x1dec3ad81710f31))))) (q (q (q (q (w 0x399e0bd87509ccb 0xf6c092833b0fed 0x39a66338c9a8fef 0x39ae41381910ecd) (w 0xe94414841b09a1 0x110c2a986c6874b 0x18340fa87d51102 0xafc58989c71996)) (q (w 0x153438d4e6d866a 0xe947368829138e 0x1a4c2c183db092e 0x1b544ce89290dc2) (w 0xe9626586d7127e 0x39b640f83351b5d 0x106c56fcadf0e49 0x6a2737c8611cda))) (q (q (w 0x1e620d4c85518e2 0xf6c1d28a871c4a 0x389626586d51252 0xcd418c80a70461) (w 0x209c09788c11c96 0x24fc71287a90fa2 0x1a4c33186351252 0x132c37086d50dae)) (q (w 0x106c56f89c68463 0x2b7e19a81830f56 0x20a43cc841b14dd 0x8c470783db15be) (w 0xc0c42942319cde 0x15f414385e518a6 0xdf4101826709a2 0x35ec304832d06f6)))) (q (q (q (w 0x1b6c36b8997127e 0x213c42a8ce90996 0x99c55f4287909a 0x123c4cb857f0afb) (w 0x6640cb86db1382 0x127c14384cb02a2 0x12dc1ca84bb08e6 0x213c42a8ce908a6)) (q (w 0xd41468098850f 0x1d744c78abb18a6 0x5bc0c0817d0e7a 0xfec25d879d050e) (w 0xa1e22984b70806 0xa364308ca30f55 0x24a41ed871b0b05 0x15f44e4471b933a))) (q (q (w 0x265c0a881991382 0x13a45e7457d8db6 0x2b7e09f8a9c94df 0x2f3e1ca8397096d) (w 0xcd4422821f10a5 0x24a45438e529947 0x2d2434583db1a26 0x99c13c8b151caa)) (q (w 0x2aa428e8ca31c8e 0x23c4188849f03d6 0x1a32651c7cb1432 0x2c545ac8c651c6e) (w 0x99c10282790a2a 0x12dc200858d139e 0x2f3c65184db0e42 0x395c47887cb1432)))))) (q (q (q (q (q (w 0x28042c14ca38006 0x1ce409789fb1c1f 0x328c40e8799104e 0x274a651c8f1093e) (w 0x1b8436b8693127e 0x1cfc19a841d099a 0x274e4218857103e 0x127c72b88f11946)) (q (w 0xa140f58e469947 0x6ba712c3110006 0x97c59c84710046 0x1abc0f582d904c6) (w 0x16bc1578003050a 0xfec25b844d08b2 0xfec7304e259c4a 0x389426d8721096e))) (q (q (w 0xabc0d74ca39946 0x39561728e2580fa 0x1f3c26c84011c65 0x99c34286d69cc3) (w 0x1cbc20e89cd099a 0x1a1619a87a10f3a 0x116431a813f0b5d 0x183425b8727089a)) (q (w 0x4fe24f854b0802 0x1a2c34688d315bd 0x16341338b1515bf 0x395c342812f027e) (w 0x2d22342c335093e 0x3ac08c8ac51a26 0x1e947298003032a 0x1c1403e8bb48233)))) (q (q (q (w 0x16bc4fb82af0362 0x323425b844d08b2 0x193e28a82850c9e 0x1634293856116b1) (w 0xb9c5894e538b1e 0x1b8422c86930c06 0x104c1fd84cd096e 0x46428a8ba51ca6)) (q (w 0x1a1425d849f0f42 0x2e965cc80028233 0x26441048e538402 0x2c4a738ce5f0b12) (w 0xa6c173831711fe 0x113422c85af0c06 0x397c2c683fb096e 0x464097813f1ce2))) (q (q (w 0xcd46518e610d0a 0xc3d2864e8233 0x23c46518e611a3a 0x193c001413f8232) (w 0x21b42ef88750c9f 0x23c409f818310d6 0x4666518e610232 0x4fe20e892513f5)) (q (w 0x1a162ef864f1059 0x208c24f813f0e72 0x39844128821103a 0x4643cc812f1946) (w 0x1e9434288f08f4b 0x398408c8823104a 0x395c4e941199946 0x46442b8e5d093e))))) (q (q (q (q (w 0xa441458d588d0b 0x1c5e1fd87168f4b 0x310c58985950a51 0x1164390860305ce) (w 0x14543d28717096e 0xcd410f88650d0a 0x46442b881f1cba 0x160a08ccca3093e)) (q (w 0x4bc4378c571262 0x391c0cc8e588b2b 0x1a160f5837d0e2e 0x361247fc4d31bbd) (w 0xf32498caa90fbe 0x12dc628842b0116 0x1c5c3578e4704c6 0xc14181eb17aa))) (q (q (w 0x274e4d184bb0622 0x2b9a1e6c3cd18bd 0x12dc1cd8ae787f6 0x274c26d872118a3) (w 0x319c38b49d3979e 0x24c426d8721096e 0x274e08c89d30cfa 0x257a651c5df10d9)) (q (w 0x12dc0a887211792 0xa0c562871718be 0x398408c84bb0006 0x32a438b49d393a6) (w 0xbe462d4ac587ea 0x12ec4e983cd02a2 0x2e452741198232 0xa0c34249d3800e)))) (q (q (q (w 0x82a342c4bb0006 0xa4c0cc8591091a 0x1236201840107f6 0x164645689651c55) (w 0x24c438b84db1c65 0x1bc00182850b22 0x390c36786631a8a 0x4fc3a7888f0622)) (q (w 0x219c097882f0306 0x127c43b88550f62 0x177c32788ac8b23 0x1d3c2c88e611132) (w 0x127c4178183027e 0x4bc42a888f10ee 0x164608c88670f62 0x268c1ac835d1691))) (q (q (w 0xc442ef88990d0a 0x193e456888f0976 0x193c342ce611b8d 0x193e2c88119115a) (w 0x12dc2468bc11c99 0x1b2c26d86b50e42 0x2284721893107b6 0x223c43b84bb093e)) (q (w 0x84a498c86710aa 0x2b418d83170466 0x110435089450cea 0x392c26483dd07ae) (w 0x1a044b686d5150e 0xe9c1d1865b116e 0x2f043a78a9913f6 0x215444688410fc2))))))) (q (q (q (q (q (q (w 0x116454d4213825e 0x1d3c0c082128993 0x226426484b7091a 0x193c49885331cc2) (w 0x219c3d8812f0b22 0x127c25d811910ee 0xc5c39a860a8233 0x1236702882c8427)) (q (w 0x29da2c8c5930351 0x1eac3d7854d0836 0x1b5c68b464f8f52 0x193c71b8183043e) (w 0xcd42c882b70462 0x8c22c8c49f0b26 0x209c20d854d14ee 0x20744108829105a))) (q (q (w 0x16462c9849f0b22 0x1c8c4cb85eb02c5 0x39b4432885f1cde 0x164442b884310c2) (w 0x1bb22c8c119093e 0x358436b8a5f127e 0x6640cb89c119aa 0x393c0018b4702de)) (q (w 0x2114674884f10a6 0x5bc0cb8d728ddb 0x24a400186d5168e 0xc44438828d1126) (w 0x5bc5a380028e6b 0x210618889f910da 0x246c543864f098d 0x193e38e87251252)))) (q (q (q (w 0x18242f285e701c5 0x1534420841b0c9e 0x1bb41ed85df0e6a 0xee411440e38622) (w 0x58c4e484f503ee 0x271c4cb83370672 0x2a1c36f864f0d96 0x1ebc3ee88a50836)) (q (w 0x1bb41ed80e310ea 0x4fc3a340e38622 0x22445a3816f0332 0x1ea42ef812f0006) (w 0x1bb4071886f113e 0x464188849f0976 0x1d445e40e38b22 0x2e8439f83a10daa))) (q (q (w 0x14c40b7819912ee 0xc6ed8b470f3e 0x215c20d85df10ba 0x218443284bb179e) (w 0x127c2c880e31086 0x38aa071c1190622 0xc442ef886d1c22 0x60c36b8ba08b23)) (q (w 0x229441687af1c6e 0x39842c8887510a6 0x16460718119093e 0x5bc0cc813f0e89) (w 0x2b2c48b8dd08bcb 0x179643680030bca 0x5bc0cc813f0e99 0x245c49c8b488c9f))))) (q (q (q (q (w 0x222c001864f1596 0x4bc2f285df10ea 0x12ec7308e4f1a3a 0x1646071849f0b22) (w 0x1bd4327c1eb0005 0x23d42ef885d1c82 0x3882376c86510b6 0x38c2c888651cc2)) (q (w 0x16461df822881c7 0x391418c8639062d 0x2e8437086d70c6a 0x1af231ccba1122a) (w 0x125c2668735882e 0x1a2c34889291236 0xafc0fa86c69083 0x11144208b13162a))) (q (q (w 0x15442a983db074a 0x1cd22a8c60d0c16 0x125c2668441082a 0x1c7439289291236) (w 0xe961ed83a50aa2 0x131c0b181f70b21 0x106c36a86ff1392 0x209c410854d0e36)) (q (w 0xce43dd881d1052 0xc5a0fbc335066e 0x23041d28635014a 0x38dc0c186cf0cb6) (w 0x22043d5828d025e 0x20a4052c5930faa 0x60c56f8638874b 0x226c41387a9025e)))) (q (q (q (w 0x29522a8c5930fa2 0x2dfc29b81630742 0x1c8c4b3899d132e 0x271c2a6841b0e3a) (w 0x15441d2855387b6 0x39840fb82b70352 0x4642c9849f09e2 0x160a0d4c0e30bc6)) (q (w 0x2520fbc54d1a62 0x1d740ca811502a6 0x37407c873d0826 0x1334173826700de) (w 0x23bc46084cb191e 0x196c36b8b13162a 0xcd40978e3715be 0x213c40e879d18e2))) (q (q (w 0x38420a9c49f108a 0x2e845bf853709ee 0x1c744ed8967133a 0x2944e3854d0836) (w 0x178c15b855107b6 0x65617f8c02814b 0x1e845d083a59aae 0x169418c812f0f56)) (q (w 0x246c2a38665041a 0x1c9420083f50c6a 0x116430584b70e4e 0x12ec0a980a50b6a) (w 0x127c08c80e30352 0x14de33e89dc814b 0x2f3c0d480e3014a 0xa6c1d240a58232)))))) (q (q (q (q (q (w 0x18d448d83171742 0x16d430587270e4a 0x20840978537093e 0x38c05288290f32) (w 0x12ec0a98bcf0352 0xf9c34a40a58232 0x7dc22284b70746 0x209c11887210dbe)) (q (w 0x206c2c9849f09b6 0x2084414841b104a 0x2e821d2c799025e 0x24a436a81951aaa) (w 0x127c2188a291c96 0x362c23844458622 0x16945c182250762 0x11142a385430006))) (q (q (w 0x116425b840107ea 0x208408c8829179e 0xcdc3cc83a50a6e 0x2f3c0a980a5066a) (w 0x178c08c81a90976 0x1a0464f40a581c6 0x82a0d4c65b02a7 0x16aa105c3fb0806)) (q (w 0x323a19bc5ff09f2 0x1c9439e891b0302 0x33a46298609131e 0xe96422884f0f3a) (w 0x1d1a201cb910f55 0x100c097813f0b06 0x1b5c494893f0c12 0x27e44e084cd0daa)))) (q (q (q (w 0x2d62201c16f0332 0x7dc68f44459b9e 0x11140978dcf188e 0x17141d28403088b) (w 0x12ec7308a9b0b6a 0x29408c849f1232 0x276c64744f981c6 0x213c674873d1382)) (q (w 0xe946b78d4b108a 0x2e3a1d2c8450f3a 0x11142a8c30913be 0x14dc2da83a50806) (w 0x37417c82e0874b 0xd74654837c888b 0x1c046e6894286bb 0x16460a882f90dfa))) (q (q (w 0x16442a8835d19d5 0xfd41d285430b4a 0x13241cf85c50802 0x13e425d8bcf0a6e) (w 0x29433e8119093e 0x39745d040a581c6 0x398473687251236 0x2184421849f10ae)) (q (w 0x151a1aec0a50232 0xfda1d2c0a9041a 0x106c29b8e5d0b6a 0xcd41ae8bcf10ae) (w 0x210c071849f103e 0xd7608c80a510c2 0x1e7c181830b1a35 0x2e840b7837d06f6))))) (q (q (q (q (w 0x35fc42f854d13b6 0xd7424f89191cc2 0x215c20d84bb01c6 0x46405288611086) (w 0x198c222816c8607 0x1e7c39f86e100ea 0xc2e0b78199099a 0x2e9c2be866510bd)) (q (w 0x127c0b7830b099a 0xc2e43088430836 0xc2c2a88dcf1ab1 0x14dc25b85c507ea) (w 0x2f3c42b83030992 0x38c052835d0976 0x81c54340a58232 0x81e1ed80e38306))) (q (q (w 0x39843d8841b1142 0x219c42a849f10ee 0x46405288a7105e 0xc2e5c180028607) (w 0x293a1aec2711895 0x169400184311706 0x22b43328e4b0a6e 0x177c06e88a11252)) (q (w 0x1ff41ea83db0daa 0x4bc0c180e3099a 0x2f3c43b87b10836 0x127c41783031132) (w 0x215408c88a710ce 0x5f455a4303814a 0x2e8403a83f782de 0x24a435a86d5081a)))) (q (q (q (w 0x228472183db0d96 0x111642a841b10ce 0x5bc0cc813f0e9d 0x154428a87e28993) (w 0x177c3a788ad131e 0xfda27cc4c9027e 0x398444c84f90302 0x21dc3d8812f088a)) (q (w 0x219c45383030976 0x127c08c80a510aa 0x4660ba8e66814b 0xada181c87b1115) (w 0x2be400142318462 0x38dc0c18a4a856f 0xfde41688750f5e 0x1e746388e371495))) (q (q (w 0x384c1888e2289f3 0x27aa1fbc3f71946 0x13e440e455185ce 0x1ea227cc8451086) (w 0x8ec1d2459195b6 0x24fc589860d03ea 0x1b5c27386930c6a 0x132c4ab86e50dc2)) (q (w 0x11cc1fa8401066a 0x319c14343a5893e 0x18d464f832d157e 0x5f426586e10dae) (w 0x11cc24f875d0f3a 0x210c20d8860850f 0x9e46898c0a8c73 0x13e41188c9b12e6))))))))) (q (q (q (q (q (q (q (q (w 0x11942398593093e 0x123c001898b116a 0x118454484db179e 0x3792332c0a508a6) (w 0x24e46058307860e 0x1bb234ac1971576 0x19947308ae707ee 0x123c54480030d2a)) (q (w 0x262c25d8473093e 0x114c25b8bcf08c2 0x17dc2d543f7814a 0x262c554858709b6) (w 0x164c11884f88ccb 0x211414388428463 0xa36146889a850f 0xada27cc3db141d))) (q (q (w 0xcb46d746c785f2 0x15f4133893f06fa 0x106c26584d10dae 0x217c3cf886102fa) (w 0x134624f875f10ae 0xc2018b4506fd 0x38f454182f90b6a 0x1b1c26d85ab020a)) (q (w 0xa1c25d846709a2 0x12dc20086650462 0x11844c588b508a6 0xfdc244849f08e6) (w 0xa946754105814a 0x32a42fb85270b5e 0x262c45a8c9b0b0e 0xb845d38be08463)))) (q (q (q (w 0x2c4c17382878006 0xcd40bd812f15be 0x215c41087610f42 0x86462182e08807) (w 0x4bc18d80030536 0x1b8440f87990c6a 0x100c6ab84cb074a 0x11cc2c9849f0462)) (q (w 0x39841fb848908ce 0x4142a3820d0a86 0x2f3c230898b0d32 0x29422984b70802) (w 0xa1e17c82868463 0x39842a182311cd2 0x1a6420083f7020a 0x262c5e784b7116a))) (q (q (w 0x294229846108ce 0x60c5168a86820b 0x22841ed87b10463 0x20bc43b886710aa) (w 0x11cc24f88ad0d0a 0x1ec21d2c105014a 0x24a44338e43025e 0x1dbc0c884cb0daa)) (q (w 0xfde24f84730912 0xc670821919d5 0x151c5428d4500de 0x198c1fb846108ce) (w 0x1dbc0c884cb0dc2 0x127c41783a50912 0x1a6443b84730622 0x1004082888f179e))))) (q (q (q (q (w 0xe960528453096e 0x118400186951511 0x114c5e784bb091e 0x11121fbc3a5014a) (w 0x19943d888a7025e 0x1004433849f08c2 0x13241e682868807 0x150c43387b1025e)) (q (w 0xfdc2018e6108ce 0x12dc34c8401074a 0x22d425d8bcf10ee 0x114c082888f10aa) (w 0x1e32052c49f014a 0x4164be83330bbe 0x374143c31111c2 0x22421e6c6cd074b))) (q (q (w 0xf3462b43f79b66 0x39ac43743cd8b06 0x1dec6f688288807 0x2a9c3be4445904e) (w 0x1652264c8451086 0x20843c087a10666 0x227c70b876689a3 0x1b5449485830f0e)) (q (w 0x5d43d0457d9ae6 0x165669588210f02 0x21bc5058a870f41 0x164672585908ccb) (w 0x3162268c4d11089 0x314c3308279192a 0x3ac0f58c4911c2 0x27cc3ae80031a26)))) (q (q (q (w 0x214c3be879d0666 0x3ac4704685903a 0x160c4f986cd0ea6 0x1e643d787a90666) (w 0x2e7234acc6b0ee2 0x391c12f8b4f1962 0x7ac1428c490d8f 0x1d9c0018d1301d6)) (q (w 0x227c3a3833313e6 0x391a366c3110f0e 0x2be434981eb147a 0x37436780030826) (w 0xf6c62b858301c6 0x31ac09f83110d9a 0x1bc0f58a928d9b 0x1dec39c8cfb0006))) (q (q (w 0x1a5409f86cd104e 0x33b424f84d10d0a 0xdc2342cc6b014a 0xb9c2d2850f8a1e) (w 0x7ac57c8dbd05ca 0x1d7400180eb1892 0x214c3be833313e6 0x186234acc6b103a)) (q (w 0x169464088fd18f2 0x7ac6de8c0b05ca 0xc68980eb1892 0x1b342be84448d9b) (w 0x127c34284d10d2a 0x393a222cc6b014a 0x347424683f7079a 0xf3624f8c6b088a)))))) (q (q (q (q (q (w 0x1cba222c2851961 0x19c423844d18516 0x28bc26584310dc2 0x146c4bb457d825e) (w 0x15f46b080030d9a 0x1e747278ae90756 0x19c624f88451092 0x7ac17285a90a0d)) (q (w 0x37400183ab08e2 0x2ba42ef8c5710da 0x21ac43a886f0f42 0x25dc0014685893e) (w 0x1b7e1d5851b0d2b 0x13ac4c5846b0a01 0x30b451246ed89d2 0x259c4cb8a1b0bda))) (q (q (w 0x1b5436d87530d26 0x106c5d086cd0dc2 0x1e443d487ab07b6 0x13c43cc87af0f46) (w 0x1f4443e89448e03 0x2a1c03c8441014e 0x1ff44768e4b0b06 0x1b5420d86631252)) (q (w 0x1b346b988bf0dc2 0x1b7c380812f0afa 0x1bb457483b30756 0x29e3388685093e) (w 0x2dac00680091605 0x1bc67088db0f96 0x106c33188ed0006 0x38c06e86cf0826)))) (q (q (q (w 0x4bc1ed8c570b06 0x12341fb85f51c7a 0x1a1405384db1a3a 0x29424f83cd0ce2) (w 0x1b7e1428b04814f 0x1c0606880e70225 0x111636684450005 0x177c0bd886d0ec2)) (q (w 0x21d441087a115d2 0x1c6e2ca88f110d6 0x1c8e68e81830919 0x38d46ab8ae9088a) (w 0x29c47885950e36 0x1e9436340a7814a 0x344c42d86cd03d6 0x388400180eb1892))) (q (q (w 0x4fc4f9873f0ebe 0xc443bf8a3b0666 0x11163cf885710ca 0xc3578d4f061d) (w 0x1fc44f98267065a 0x148c36688610ebe 0xeac34a85090a36 0x111457485df10ba)) (q (w 0x219440f88571cba 0x127c053885b1086 0xc4408240a7814a 0x146e2ae8b04820b) (w 0x136420084c10971 0x29465185238f9e 0x8042fa8c648d8f 0xeac2b286f51192))))) (q (q (q (q (w 0x17d605287cf09b2 0x21d43638ae91946 0x1b1e05380a510d6 0x1eaa324c3950c91) (w 0x27b238dc79d0836 0x171c266832d0536 0x273c25c84131736 0x192424f855d15ce)) (q (w 0x3ac48d82868e6b 0x27cc44987651742 0xe92143c1050bbe 0x106c5d087fd1236) (w 0x28ec39a8287114a 0x148c2468e4f1a3a 0xa1e052849f19da 0x392c4218a3910c1))) (q (q (w 0x1b5436d8929132e 0x1c1416381171ae6 0x14241e8843108da 0x28142d6820105ae) (w 0x159430886f51192 0x9c57e83ab0a96 0xe7c24f87cf09b2 0xa1c25a8a6f0966)) (q (w 0xe9605280a70d8e 0x28541ea8c770a8d 0x211a39ac0dd1b16 0x10c44588e4b065a) (w 0xf0c52c873508e2 0x15f21e1c12f0aba 0x11bc07587fd0206 0x302a081c12f01ba)))) (q (q (q (w 0x186410c857d8b92 0x302a39aca590a8e 0x16ac2d787a5854a 0x1cd639a85650c22) (w 0xc037843119c2 0x23844778e4b065a 0x246c1ea86631252 0x2e8407186e10daa)) (q (w 0xf0c08188db0836 0x19c42468d1d025e 0x29bc259839f093e 0x29c3638287096a) (w 0xe946d883a5014a 0xf0e03d8e14874b 0x1c8a36fc55d0dbd 0x355c00186df0d9a))) (q (q (w 0x12cc537839f0d8e 0xe944788595096a 0x143a053c0a5014e 0x20843c08c6b0666) (w 0x24321d2c59510ae 0x11c2259c46d05b2 0x164440f4337866e 0x1a4c49483710992)) (q (w 0x270426686e10daa 0xcb41b382470416 0x10c422684b91622 0x145417f819f066e) (w 0x17fc24f8519074a 0x253425982e70b82 0x1c5a105c5950622 0x2c441618705048e))))))) (q (q (q (q (q (q (w 0x14dc26085ad0972 0x2534324820b09b6 0x82e2e089f70cfa 0xd9447e892d198d) (w 0x16b416b82c30e0a 0x2ba4292851f09b6 0x25344fb867d0416 0x29405385c10bfe)) (q (w 0xfd438f8d0c8417 0x2e1c5cb8ceb1336 0x192429185370aba 0x17044fb867d129a) (w 0x344428a8ce2866f 0x27dc259820b066e 0x29c2e0894d0cfa 0x2cd43c140a7814a))) (q (q (w 0x63a105c3011276 0x35cc180c16f1802 0xa3c144857c874b 0x157428d8a590c32) (w 0x287c5cd8e468513 0x376c0f58d3b0e0a 0x12e439085c709b6 0x33b41418bbf0e2e)) (q (w 0x29418880030c92 0x13266358316851f 0x34ec5bd82f51ca5 0x29642158b9b0526) (w 0x2b9c2ae89cf0972 0x294676828f0a46 0x276462c428f8c92 0x1d04149c66303d6)))) (q (q (q (w 0x177c0b986cf10da 0x1e0443887a10cca 0x5ce43a886f108a 0x98c01481eb0761) (w 0x37403784711682 0x10c471789ff18b2 0x1b5433189290932 0xc040b98d730dc2)) (q (w 0x10ae6358ced1a9e 0x1e843b0817102e5 0x4d424d41718f02 0x35cc36a89291356) (w 0xcb430a81711abe 0x127c63586490856 0x31246f582e0826b 0x5c607582f71a26))) (q (q (w 0x1b8442e82930e7d 0x35cc51d85df09c2 0x215c3cf8b751abe 0x5c409a884310ca) (w 0x4d60018ced093e 0x2e0c13182a51689 0x11c41d880070052 0x316424c806f0862)) (q (w 0x1b8436a86631252 0x35cc7278d1d0206 0x127c0b88de91abe 0x4d4291864919da) (w 0x31ac05280a7051e 0x4d42918db10006 0x4d605380a5051e 0x2efc5ea83ef169d))))) (q (q (q (q (w 0x5ce1b089bf0506 0x12d4537828915d1 0x5cc001428986c2 0x5ce09a80a7014a) (w 0x4c459d8ae51449 0x177c1ed8b7f0266 0x1ebc3c887a91c5e 0x4c620d8591070a)) (q (w 0x160c23883ab07ed 0xecc098812f0206 0xa34218898b15d2 0x1b544b389290b22) (w 0xc043388685074a 0x4d41b08ad7093e 0xc0528173014e 0x17d42ef85e48207))) (q (q (w 0x21d442287a1025e 0x12d45378ae9093e 0x13646ea4133814a 0x179409f8d92851f) (w 0xa3c7278d1d025e 0x127c180803d0266 0xc052836115ae 0x29c09a81030267)) (q (w 0x177c1d4410382e6 0x49c07086250d4a 0x27ec0b6840f0256 0x198c4b3873f00ea) (w 0xc37086d5007a 0x106c263817d0766 0x1e7c5ba875f15d2 0x210c432885710c2)))) (q (q (q (w 0x40c41987c310b6 0x4d41b08ad702e6 0x40e05280a7093e 0x29c08185c11535) (w 0x348440e40a7814a 0x4d653783c88207 0x132c0b9c91b11c1 0x177c34a886c8527)) (q (w 0xf3c1e283c990ea 0x1a5472743ef95d2 0x177c34a885c8857 0x2ba41e783c50a1f) (w 0x148c1438de88a37 0xf362ca80a5079a 0x207c42b82870889 0x127c2ca83cd1086))) (q (q (w 0xf3c1e44287814a 0x14140fd87a48793 0x92c2d585af09b6 0x22d464d85870c22) (w 0x25dc1fb43cd9316 0x4c409785830006 0xecc1e6842b051a 0x1b544948967079e)) (q (w 0xf242398d570996 0xa1c57484b51196 0x29c23284611316 0x1cd2098c49f014a) (w 0x23840018ce1065a 0x23bc09783d500de 0x26b42468d1d0462 0x1b8448d86630262)))))) (q (q (q (q (q (w 0x127c1e48d570996 0x2ba4233846508e6 0x29414384b51196 0x4c605384611316) (w 0xf3c098850f10c9 0x11944c5828715d2 0x4c605380a508c2 0xa143cc671329)) (q (w 0x1924247828d82e2 0x29c098886b08a6 0x29c43583ef014a 0xe6c14643c9814a) (w 0x29432484b9091e 0xa3609880a708a6 0xd844a4828715d1 0x29c14680a50262))) (q (q (w 0xf6c09787ea850f 0xfdc7278d1d0daa 0xa1c00183a512ee 0x2ba446583cf078a) (w 0xa3425a83611292 0x29409880a7093e 0x4d409942878792 0x294143828d096a)) (q (w 0xa32098c131014e 0x294053885b0a36 0x16ba098c13110ca 0xc5c14d813388c2) (w 0x4942c186cf0c6a 0x1704422886f0f02 0x40c20d8d52826b 0x1262081c4cb098e)))) (q (q (q (w 0x18d463584c9153e 0xa1e36a89290dc2 0xa1c26d87b50205 0x122423984610b56) (w 0x4d425c840107f6 0x17042298b11065a 0x127c05280a70262 0x136c2318be0826b)) (q (w 0x136c2908920851b 0x118448685ab0e0a 0x4d43098d4306be 0x114c58884b90736) (w 0x29c09880a50b82 0x12e41fd8c9a826b 0x1dfc0c3895704ce 0xcb442b849f08e6))) (q (q (w 0x2942e084531622 0x29c09884890ebe 0x1abc14643a5903e 0x27ac17383a50006) (w 0x132c13386e10d26 0x11cc24f881f12ae 0x17042298b11065a 0x1d7c3bf8187014a)) (q (w 0x4c409a88570912 0x118c171428d814e 0x2374290820109b6 0x350c1af8d590612) (w 0x2c4409a828d0c26 0x4c42e080a708a6 0x32143674135814a 0xcb41b084971046))))) (q (q (q (q (w 0x252421882e707b6 0x262c4c9887f0ec6 0x2ba4435885b1092 0x1224052849f026a) (w 0x4d60538131090a 0xc642d78bad0d05 0x266c632820d058a 0x170448185270a8e)) (q (w 0xf02146c125065a 0x1a8420c83a30a1a 0xdcc1b8866701f6 0x324065828d10e2) (w 0x26ac3458651028e 0x21b44108125030a 0x1f1c42287610f02 0x17042398869106a))) (q (q (w 0x4ca065c32d0912 0x150c4cd8c0b058a 0x3ee2e089030a4e 0x32c07d82870205) (w 0xcb424485c108e6 0x12546d38ba48197 0x13ec3098c650612 0xa1c26540fb8b82)) (q (w 0x32c1ad80fb1abe 0xcb424485c108e6 0x369c65983668197 0x1a4c4f582e71336) (w 0x207c1d281030dc2 0x1d7c19684730622 0xfd406588570912 0x12e41f383fb0802)))) (q (q (q (w 0x148c2e084531622 0x4c424f80a5026a 0x4840a340fb814e 0x18a402080c9074e) (w 0x22bc37b86f90d5a 0x142451c87f10476 0x237432b8967132e 0xc2437086d50db6)) (q (w 0x356420d8ba103e6 0x184c27d835b10c2 0x1dfc42e818701f6 0x1f0c42188570ebe) (w 0xcb4065883310b2 0xf9c1fd840107ea 0x127c29184b91622 0x2942e084530c0e))) (q (q (w 0x14cc05381310912 0x29bc5744041826a 0x121409a8041096a 0x10605280a70262) (w 0x1e5c39b811f0ca9 0x29640288110ef2 0x4643a981850ee1 0xbb43af40a79cca)) (q (w 0xaa410a87048193 0x54466983290197 0x107454740fb8296 0x1cdc40483db0207) (w 0x3ec40288110f2e 0x395c3e58a190a3a 0x1fd2090c16f093e 0x1cc055413193de)))))))) (q (q (q (q (q (q (w 0x103424b8583007e 0x133436a89671252 0x3952039c3db083a 0x97c1318b3918c6) (w 0x2ae14281eb0d5e 0x127c3cb81030e6e 0x4ce40883db1012 0x202409981830f2d)) (q (w 0x4ce02088051002 0x32e19480cb064d 0x38044ea82211881 0x29f407680eb180a) (w 0xab40f58b8305ca 0x2aa20c2c133026b 0x61672b81850f96 0x2b1a0c3c1ed14ad))) (q (q (w 0x7ce09c8137035e 0xc740d7843b0b5d 0xa360f08acd1672 0x2fdc5ad821f18c9) (w 0x127c26f828d0fc6 0x4c41a9834f065a 0x15d406682a983e6 0x61c0f9813106a6)) (q (w 0x12ec0998185050a 0x2d3c71a8c64830b 0x15d406684df051a 0x7cc098834f06a6) (w 0x6144788285030e 0x4d2099c4bb0266 0x201c42d8e571552 0xcb449341858082)))) (q (q (q (w 0x61c0f982a90262 0x207c72e8185050a 0x4cc433880710ae 0xc25d8041093e) (w 0x616707816a8267 0x279a115c8f30455 0x6ba146c1ef01de 0x30840418055026e)) (q (w 0x1c845e78c508553 0x1ca184c13309b6 0xa1439b81930206 0xf6c25b88090e2e) (w 0x201440888031002 0x50c020849f0f6e 0x4cc26d87210976 0x340408b0280e7))) (q (q (w 0x9e41428009001e 0x12dc1cd871704fe 0x136c39080731586 0x1ce00183090266) (w 0x161c38b85271c35 0x12dc3f6840107f6 0x1cc4038db11586 0x10409984db0e42)) (q (w 0x263c090893880e7 0x1f7c0a489a31692 0x1c8422985af09b6 0x1c5c25b844d08b2) (w 0xc020828317aa 0xdf2081c4bb00e6 0x268c001828301f6 0x1c5c25b40fb8696))))) (q (q (q (q (w 0x136c39087ed0506 0x40c403885b01f6 0x1ce25d80730082 0x13e430485130b75) (w 0x24a44cb89b90e3a 0x18dc24b83410d96 0x58a07dc54d07b6 0x246c37f871d0be2)) (q (w 0x106c2a686f3133a 0x40c47f84f88207 0x205c07d84311012 0x204440c88011026) (w 0x3ee278849f100a 0x4c4090c1370365 0x4d407d413393de 0x3ee02080730006))) (q (q (w 0x7940a1c46d13cd 0xdbc4e4430998fa 0x267448d86ff1742 0x1bfa1b7c41b0de6) (w 0x8444e480431cc6 0x76437386750cce 0xcfc1b78a0f0a76 0x154c2a6841b0682)) (q (w 0x2004409880907b6 0x2014408880b1032 0x302a021c4f10f6e 0x7c2908265042a) (w 0xebc0f684710a0a 0x88406181b2867f 0x14142d28b6708de 0x78429089f70c0a)))) (q (q (q (w 0x5340aa83531816 0x4ce107833f0266 0x21544268ce90a71 0x226c2018ba082ab) (w 0x1b540aa86f110de 0x1b2c49483051372 0x83410a84991816 0x134c19383250236)) (q (w 0xd3c1a98c0a82ab 0x168c4fb860302aa 0x127c09984310b52 0x5560f08cd08267) (w 0x302c1a982151841 0x1184232820f02aa 0x127c2c980430266 0xebc0f685068267))) (q (q (w 0x4dc0d78324841f 0x4c64f7813111e6 0x5341a9890119ed 0x12dc1cd820f0262) (w 0x10c09987211586 0x1cc0208593093e 0x482021c4bb01f6 0x10c00140fb8272)) (q (w 0x310c0f282de8087 0xa341544121855a 0xc164ba800c8267 0x4d640381350fd9) (w 0x142451c8e5d19dd 0x4c41d781ed0a0a 0x97c26989a0867f 0x99c0f08901133a)))))) (q (q (q (q (q (w 0x36bc3118d590e3a 0xcfc196834f06a6 0x218420d885f0a9a 0x201c09a88570fda) (w 0x127c021884310ce 0x10e03984bb0082 0x19d43dc803b0421 0x2a2410786e70876)) (q (w 0x134c0ec82330e42 0x154c0818a0f0a76 0x205c40483db0a9a 0x201440888191026) (w 0x4d62788593093e 0x1414298827b148d 0xd2c09883af03da 0x1cc5e78003026a))) (q (q (w 0x4d625d80430082 0x14e413d820d16a5 0x83c3f284d30a62 0x1fb41a5813103da) (w 0x15345e788570206 0x201c42f886110ca 0x127c09a884310ce 0x10c03984bb0082)) (q (w 0xf45488736826b 0xf6c2a9832d0f2e 0x206440988090006 0x6320ecc8051022) (w 0x1bb4065814b1272 0x32e1a58c170262 0x52e24f81d90006 0x52c40380cb0fd9)))) (q (q (q (w 0x12ec0208043026a 0x38e4098404380e6 0x12ec02184db1b12 0x137c51840cb8082) (w 0x32c001413189b6 0x1040218d890262 0x22cc27b84f88197 0x2e8436a8967133a)) (q (w 0x127c40087970306 0x204c402881107b6 0x245a098c8091032 0x37345788c1702a2) (w 0x4c417c8a830006 0x97a098c4db101e 0x2d441954135840a 0xab45c182a9029a))) (q (q (w 0x4c471e80030297 0x10425d80730196 0x52a039c04309b6 0x1cc40384bb1c7a) (w 0x1fb402184db0082 0x39846c4404380e6 0x2d4a039c0410086 0x32e1b88267065a)) (q (w 0x4c620083f512b5 0x52e226845918f9 0x1cc0218131096e 0xe7425b40738006) (w 0x116429b414d8736 0x5345e784b715fe 0x145b4800282a3 0xb6423883b10046))))) (q (q (q (q (w 0x116430185af05ae 0x2bc456284b7089a 0x1045e785150916 0x150c2938c0a831b) (w 0x10045628587150a 0x1a6457f88b508c2 0x39845e78073031a 0x15b20a6c14d0086)) (q (w 0x362c6fd82e303d2 0xc10c82251886 0x10041fa85430a8e 0x3984039814d02a2) (w 0x37bc68c414d8086 0x151c6668c43184a 0x12dc20083f50a86 0x10c039814d0296))) (q (q (w 0x1dec22488268087 0x1d4138898280e7 0x32e0658374829b 0x54643a81830f5d) (w 0x6361a6871918b9 0x150a0ecc43b0b4e 0x130425c83f50802 0x14fc2a08b9683c3)) (q (w 0x3624055881283db 0xc49486d51742 0x20443cb80a5142e 0x20043bc818b100a) (w 0x104403849f1012 0x36240558002814b 0x20243cb8a910e6e 0x1dc03c855a8157)))) (q (q (q (w 0x2cec5128583092e 0x1b542ef89671252 0x2ac409841b1742 0x200c3db87970306) (w 0x20441ed8801102e 0x29457483b31012 0x127c4068807100a 0x125a052c0430082)) (q (w 0x3082055c3db1696 0x33e20c5c08300aa 0xc13c8c35172e 0x1c5c30785870a3a) (w 0x10041fd814b055a 0x11bc6c588e28423 0x8ce0f58b6f13ce 0x255467386150611))) (q (q (w 0xab45504309855a 0x94184822b17f6 0x33b414686cd0466 0x52c25c84010c92) (w 0x20c0c5813a8457 0x136c71e8a3109be 0x192425c82110456 0x2940a5804319da)) (w 0xd5c18582a88423 0x10c05282ad0422 0x8462918d88814b 0x8ae02080a50086))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,174),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,477896845173195353846318374943),(10,2535548817783202240660741470543901),(12,128450951049373550557331463),(14,109962371203209),(18,139104060137653),(19,133606435250206),(23,1932097572362125344),(24,381160117260342301880228378392609048100870),(28,435805674616520401644369838214),(30,869298093920854161),(32,16309264443),(33,16913424605),(44,8707921672960839467182),(53,4462635250374772020399927075176592),(57,38883813485617791311710777597212483598),(65,133603280773274),(78,309514329630138465305336471574),(80,139104395567134),(82,1117026313955942592),(83,105563586494497),(84,6368958896100940945220405467365416),(85,32342160285473544417697806),(87,127242468005662085500534803),(89,8117414157133615882380),(93,116009685147786),(98,69289822828910869351608530264234631194),(100,684613669854126137),(101,96720965439677298989531168),(102,1121528814205984944),(113,240188176272882659873069162527),(114,101167217713299),(116,101166815060103),(123,1072082975572320985181528924174),(125,1022419930287661190),(129,898782251917670068164460511311),(130,9150620974240502358075),(140,702645109115854879),(144,75264598429086810010648745),(145,8855121781696299016225),(152,1058467422225785007),(153,1094501715662037149),(154,1049434931854647462),(158,12483526811),(159,29319845682366284873023505),(161,133604824277158),(164,1085473625216540847),(165,133605495578811),(166,279798327561762279809043578897),(168,136347495440417),(169,1032515439619671655611281924127),(170,1121523314097250473),(177,111225787599529900205940815),(179,119311173091506),(184,9335147001363763159193),(185,106693237896980102620905498),(194,264946977058585738679398121486),(195,1040428282691068039),(196,85771571437601),(197,133603280773259),(198,9334921798841399476370),(199,10201727009),(202,16711565465),(210,161635054714919),(212,710651029405472784137509625887),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(226,14905419600110310195234),(227,92918531571846),(228,95117554827398),(229,99515601338502),(236,76473598089712133861761180),(237,194620672491619),(239,792729753027223687),(240,9335147005214268825756),(243,1139544862049927341),(246,76473524266693847328137387),(248,1035923583082487942),(249,6899875013319594303622),(251,309520072839559989372977274906),(255,9187451442785571512456),(259,2170458015767001618024977735835679),(261,626455997006279912467534585884),(263,127008761045127),(264,626472622245394613351581188154),(265,7708093149182888012823166202634266),(269,9335079424827686338699),(271,37783396411922745173442592),(276,297137347494716228791800496162),(277,9150679556778309927068),(278,1053944578930204810),(280,240188176272918688670088126495),(282,1504253408134668358),(284,212523165492200682788326650029407069528578917757329434),(302,6494042137350181625995),(310,16617053857906804223007045228454756369),(323,874059421176295198406792937531),(324,76473524293741835787444381),(326,133606166454407),(327,74962367014719950362779823),(329,3042601628723912698225827109928986),(330,29319845686888028120154144),(335,1378164161628233746),(340,1094478076094685318),(344,1099011912359174291),(345,1089973376486105234),(347,15503655062),(348,4427745561524495081490),(350,1139547611097038878),(351,114859759342597481028821024),(352,517249969341432039186687935647780430217282),(384,869298093920813089),(385,16644882661),(386,8412557569709195894923),(387,869290946692645017),(390,1058456975657246874),(393,53199119357155448965939336),(407,26216945751939740300780551935304179265296927047712),(411,626472924476849517010888130710),(414,9335174030107950293146),(430,2292167328366708820805541968470033),(438,132506990280785),(453,626472924476876542457211945160),(457,14794739153262386675778),(468,1468229558448218118),(470,794833976715789493584905240608),(475,57491443542417847953778846112267059206),(477,5050916748228279694518374927654944),(481,475421870977296535680889659425),(495,4549806655356813774617112663118893514687528970),(501,1094503914685292717),(502,517249969260297448407461202620828797698114),(507,136355147202666),(508,333508791041749035210866800737594751827997),(511,435806883542358030672054009992),(514,138554573168781),(515,584376615431939793531317059724),(531,1085492868750647441),(534,16107839632),(535,710652844971044110869247524896),(537,1589821252104175642),(539,76171182126824894981734459),(543,1094503917571096749),(547,4612122915974116999197),(548,264946977058585738679398146062),(549,133055471313042),(554,76171514199765411257778348),(557,465519862336850895076083253388),(561,9335174031210079256727),(572,12987052816778052313120),(579,869297544769175725),(581,136905372663977),(582,136354878455872),(600,37480131907821365445066780),(601,1139547611231363223),(605,16913244316),(606,36574175493945280184918033),(608,139104530219221),(609,8412584596254762442891),(610,6936818041062713122950),(616,1085464828585426960),(618,16242262243),(619,9334975834338937225364),(621,15705358563),(622,16242229475),(624,3579064710499651502097),(633,8892393620597372199057),(636,109412398870107956041179215),(648,1630361895557636173),(650,136905506881717),(651,13282196222757367775272),(657,9335147005214604370076),(660,1085496716772614289),(661,1117024664621465768),(662,1080992019110232232),(663,1117020816129196200),(664,1117024664621220008),(666,8458074324795364698291946002014234),(667,9187577558973267247304),(680,11806749426435853090841),(681,4685546137609459657245335354990652),(682,29319845686869884500361230),(683,277331515939597768003812868140),(684,307042076882487431396084695084),(694,101164868780166),(696,626472924366164552817562976456),(697,1080994218401956012),(699,1135039063399170220),(705,12765628834750780792858),(714,12886179873),(731,309521584070576447957808676896),(732,133605831155925),(734,13724918087124272185396),(735,13724936103172250435636),(741,9335151509361906786461),(745,9335156008563756302517),(746,9150688575525389566132),(747,76473708756678421620678816),(748,76171514087164425658630323),(749,1135043461982617780),(756,443220316574990212290379595807),(758,911220587444230069240163860512),(761,1020099166546597742856454406176),(777,139104932995265),(784,14351864145614343323654),(787,73450914538227447536754838),(789,14942159955973048975366),(790,15089733908562725388294),(791,15089887040847405711394),(792,309519165923712737481087778833),(793,1589832798117167152),(794,3547451),(795,309519165923766794971811274812),(796,131947905630289),(797,3318025),(798,3350797),(799,3481873),(800,3547409),(801,14499591248083033849922),(802,1103480874954039442),(803,3350805),(804,14832705692),(805,3449113),(806,3547417),(807,1892519),(809,3416349),(811,3547421),(812,3023135),(816,3514655),(817,3547423),(819,123616834470152191827386402),(820,3187043),(821,3187015),(822,1058448728716075162),(823,3350823),(827,3350833),(828,8523422688884410425519),(830,16711983320),(831,136902151209120),(832,3416379),(835,3350845),(836,80273610948709),(841,3547457),(842,15571148998),(843,97023270681558898174058522),(844,1026942225639629000),(845,14942313105852063088706),(846,80273610948638),(847,1035908187906162790),(848,15052993570294320398402),(849,1089951383434608754),(852,1080944184179867760),(853,702641815480746012),(855,127005942481071),(856,3023183),(858,3481935),(859,3514703),(862,34458075586179676921987090),(863,794833676403340906399672008730),(864,1116972981198831736),(865,127558852591785),(868,136905506963669),(870,9335169527611391795353),(872,37783211944481459865616416),(873,1053922586415644778),(876,8966153550553152667782),(878,34156139369260889183739936),(881,623996742093032377856596476104),(882,37783211944482009621430304),(885,1121530463808970936),(886,16309346533),(887,3416427),(890,127008761258150),(893,626470506330030850226552897681),(894,136902151127206),(896,7969714102104837218440),(897,29319698112943135964528654),(898,1026919683100868776),(899,1139516821147566234),(901,3416435),(903,1589806406348177440),(905,1121528812594897041),(906,1117024664621359272),(907,132505983885488),(909,131947905556510),(916,1630397080533745738),(921,133605831123122),(929,837701418608730139),(938,810742502202212376),(939,34156139369260888915304480),(954,24181431311140196295327758),(955,9150666051479267909830),(961,810742502202245148),(969,23879015370781403396653070),(970,136904768684225),(985,139104932790453),(986,1121528814205984976),(988,837749804301860922),(990,864771402066083904),(992,80273610948686),(994,80273610948698),(996,80273610948704),(999,1094504467595583709),(1001,9335151511563212128460),(1003,123617277192009961460531234),(1005,4612172457219889520669),(1007,9187573055923462799573),(1009,1135006073687965820),(1016,34155991763780352463994912),(1017,34155991763778151360233489),(1019,309517351981630540618521722909),(1022,29319845686869884500394006),(1023,1139547609419415733),(1113,12322934001327489499206),(1114,125359158403281),(1115,3383583),(1116,2629919),(1117,1117019161626460249),(1119,1117024659184681049),(1120,10551947470165694996502),(1121,86447346525242053827764246),(1122,1139547609687883957),(1123,1292568830941724704),(1124,1094503917638443206),(1125,125358889861273),(1126,12986944725439260139551),(1127,2892063),(1128,138544975421470),(1129,3383611),(1130,9187577558973266985127),(1131,8855473062466563088465),(1132,6936818041063786987659),(1133,136355549855856),(1134,1139547611231748280),(1135,97867877638294),(1136,129360597014754399646646298),(1138,1508768004556062768),(1139,1058448728514674830),(1140,1080949679992873053),(1141,455589439917763151975300726815),(1142,10551947470165694996494),(1143,86441775180659589822799886),(1144,12886081569),(1146,129207850967130),(1147,9298276039463032791218),(1148,1062978716085379211),(1149,1062978716488294539),(1150,139104596893867),(1152,1121523315976298665),(1153,1139543212648366288),(1154,127558852821167),(1155,1121528813870399663),(1156,8338793078423387160640),(1157,136904768422041),(1159,1139543212648317130),(1160,19647258394216945615552526),(1161,127005405601962),(1163,106114617516192),(1165,3514721),(1166,2892097),(1167,1445708812874547232),(1169,132504104542368),(1170,1292586425543950368),(1171,5050916748228279694518374927663136),(1172,3383643),(1173,2892123),(1175,1292566082363932698),(1177,1134987379708313724),(1178,16980418780),(1179,68915892971990466314748043),(1180,869290946961080477),(1181,1139516820342284448),(1182,127005539819670),(1183,3416445),(1184,136905573728409),(1187,14315123807345938333762),(1188,16980418748),(1189,6936818046561680728198),(1190,1139547611231617208),(1191,869297544769192109),(1192,133606032556210),(1193,16309330098),(1196,1058448728581857449),(1198,136355683762240),(1199,1085473625686343855),(1200,1139547611231699122),(1201,1094504467595583658),(1202,127005405601934),(1203,3383631),(1204,2892111),(1205,1135041812513890484),(1206,3416411),(1207,2744607),(1208,1292577078822617102),(1209,1085494517078286505),(1211,127558852591791),(1212,127005338452110),(1213,1134992872366907451),(1215,8929061886975671803965),(1216,139101979648157),(1217,19647110820264355939139598),(1218,846779546028261515),(1219,5111783787408652625986082460516520),(1220,134706416558269),(1221,16309330130),(1222,842269899086741643),(1223,106114483200145),(1224,9150670557827942449320),(1225,16711983288),(1227,3481969),(1228,16912711773),(1229,129206173802669),(1230,3383659),(1231,102815478497427),(1234,102816753819802),(1235,19647258443766438262210586),(1236,19647258443769736931311642),(1239,8633913992245169733770),(1240,4612203982417885093917),(1241,129207784136843),(1242,129207784038539),(1243,1139543212648267957),(1244,3481963),(1245,103915594293390),(1246,96218677321870),(1248,131951059804241),(1249,1139544860908855483),(1250,76171477315273469722001586),(1252,13577366650333239574576),(1253,846779546028163206),(1254,309514329630138468605683433504),(1256,7084401006900703273116),(1257,8486475166888049926291),(1258,1116998273120706712),(1259,9298275989428407902297),(1264,1058442130840731787),(1265,626467180234315744826432520342),(1266,106115020226720),(1267,133603213492374),(1268,133603213525146),(1269,11806353092076122865689),(1270,1589803657770450970),(1271,846779546028187787),(1272,102815746965565),(1273,4464548965583463874585),(1274,136905573867689),(1275,136905573990569),(1277,10551893412126692425745),(1278,133605831098555),(1279,10552240204141474078742),(1280,2842911),(1281,123615100291544634567647238),(1283,851739018086828855079337123847),(1284,11806479192865420607517),(1286,122407096840658888262115334),(1288,1121528813870252208),(1289,1139540462862180509),(1291,104576031414278396255133725),(1293,11806208973589042167833),(1294,102816485294234),(1295,130303873360038),(1296,1292586425275514912),(1297,29319698112917294823981070),(1299,10551803340134145040406),(1300,134704335896755),(1301,104576695564622343550132250),(1304,134156727894203),(1305,309517654397557380915957006361),(1306,1585381974309830688),(1307,29319698112917294823981078),(1308,13577312604388730871887),(1309,85765866643483),(1311,9298212923638247186507),(1312,132506655146153),(1313,837770697841623155),(1314,29319808829438023770046493),(1316,102816485187738),(1318,1504311682318065678),(1319,8486475166888049688710),(1320,623997044361407791257462669479),(1321,1139539913106366621),(1324,129758144512204),(1325,29319808829436374502596625),(1326,1058452027854921882),(1328,1085463728873414798),(1329,9335142504913780211913),(1330,1058449279075868826),(1331,136901546549337),(1332,127008761127081),(1333,9335174030111306186969),(1334,136904701657257),(1335,15772459212),(1336,1121530463808970968),(1337,1085463729074946190),(1338,97318121816214),(1340,1139547611231781084),(1341,14161477779),(1342,133603213639846),(1343,1121531011953737878),(1344,1711502556964552764),(1346,136905506832565),(1347,12765561280205473407007),(1348,9298276039463033012434),(1349,9298194897145512566875),(1350,139102986346675),(1352,3579082724901046706193),(1353,1085463728604979342),(1354,846779546632339602),(1355,24181431293125797785845774),(1357,136905573990593),(1358,1032515441575152628765896966170),(1361,24181431311140196295327761),(1362,34155069322960886986653713),(1363,12765583798204147130397),(1365,1044962122311000233),(1366,29319845736440270149992480),(1367,262473513392650549699564290058),(1368,129207784259722),(1369,29319698112943136232964110),(1371,34156139261164601313984526),(1372,132505111232621),(1373,106115020071065),(1374,1139540462862213293),(1375,136902151209136),(1376,1089973375546343570),(1379,792729753094414482),(1380,1139543212648317132),(1381,106115020095645),(1382,1040428282691272873),(1383,1085496718383227025),(1384,136903694131257),(1385,34155991687204313848217632),(1386,134702523916454),(1388,132506655146185),(1390,127004935659670),(1392,103366643761299),(1393,8855301948225745174700),(1396,1139536064882999453),(1397,9335115476166841434269),(1398,544755278406032920444406988938),(1399,10551947455322220896270),(1400,837768498281513018),(1401,114912589840528),(1402,98416425255046),(1403,623997044361407791257462661287),(1404,127005942472854),(1405,136904701657289),(1406,1094507216374653129),(1407,136904500256972),(1408,623997044361412295409798979800),(1410,132506990485680),(1411,136904701575337),(1412,1121529364297031849),(1413,1085495065357689003),(1414,1139539913106604205),(1415,9335119983616638746824),(1416,1139544860371943580),(1417,11806479192865622130720),(1418,11806479192865622065184),(1419,76473745650164369412497576),(1420,1139516820946280621),(1421,15369437304),(1422,12550717587),(1423,1085473625619234989),(1424,76171182131347188388020378),(1425,623997044324487282614945054891),(1426,136903694917813),(1427,127008760782983),(1428,1121528813870399654),(1429,1139547611231699131),(1430,129207784546474),(1431,56220363783318729667117082),(1432,13577312602188029493265),(1433,34155733468823776722681870),(1434,106114214731921),(1435,12987070831177165439005),(1436,96768768655499),(1437,12322934001327489499150),(1438,8929021365024385925136),(1439,1089970077414260850),(1440,8412584591307564245134),(1441,73147133340642768407642226),(1442,68915892971992665942253714),(1444,76171477315282263801692328),(1446,27808651518889292021841934),(1447,8412526042313250930856),(1449,846779546095444138),(1450,846779546095444141),(1451,56826413414915840278855710),(1452,98967590600734),(1453,864790096045736000),(1454,8892118868581959295122),(1455,864749957629435968),(1456,102816283992218),(1457,1094503917638443174),(1458,102816753819818),(1459,101716571013289),(1460,6862977020473640075402),(1462,1139539913509036205),(1464,138548934877277),(1465,9150287705671201398812),(1466,1116976276981891161),(1467,101716973633686),(1468,102265051127866),(1470,842270998598623371),(1471,12322906976431257542726),(1472,12322906976431257542670),(1473,11946811527),(1474,11812552846),(1475,1139547611231781052),(1476,9335151511563211866284),(1477,1058470169796796554),(1478,1058470170803527855),(1479,1121502421899878560),(1481,1040455770549117063),(1482,96768768532615),(1483,139104060121269),(1484,101166882349222),(1487,1085496717980590253),(1488,12987016787981905813536),(1489,1053944579802652841),(1492,1139516821147680944),(1493,1089973376754548902),(1495,4807475826508591366795195292188810),(1496,626464157735231702525732356240),(1497,15771574302),(1498,1085496714558021774),(1499,8929061897423448850567),(1500,37783211921949165929889821),(1501,18112759891526742782501747786997104674),(1502,96218677100593),(1503,139101174407344),(1504,1134986279256858705),(1505,8744810635517526139046),(1506,106115490029744),(1507,68915893008019813559533736),(1509,11812520075),(1510,14027415690),(1511,16913244361),(1512,1058444880022667402),(1513,1925349),(1514,16175112368),(1515,74962293209725405033259175),(1516,12349202567),(1517,9187577558970179903655),(1518,601696894136758918143689146432),(1519,13356005721448725102634),(1520,9187577558970179903638),(1521,792729752087707787),(1522,9150666051479267508390),(1523,127558852403271),(1524,9334921799940508549150),(1525,96218475806858),(1526,1121523863249158325),(1527,79172421288017),(1528,136904768397462),(1529,9298240006267967250602),(1530,564555066033151200969620537478),(1531,1116991675178483832),(1532,13355924648408021327914),(1533,85772310077578),(1534,1058442681200779430),(1535,68915893012529460567990440),(1536,869298093920878737),(1537,12349489305),(1538,9298276039463032807609),(1539,1139543762806513837),(1540,1139541010403442861),(1541,124806650757288),(1542,1026923531391565992),(1543,1026919682631073959),(1544,869297544769167533),(1545,9298249016208954138736),(1546,869298094524981417),(1547,1121502422705234089),(1548,1012654900665982928595003260938),(1549,8412557564211637756058),(1550,8670811983992216232071),(1551,8412584595155989176465),(1552,133603280773290),(1553,6936818042713054355603),(1554,133603213639815),(1555,18777373889419200718953653516160606242),(1556,12349489299),(1557,1040427732599791755),(1559,96218677100679),(1560,851276548451647627),(1561,8670987630975357599883),(1562,127005942497455),(1563,8523422685585539956886),(1564,16644980814),(1565,133606165790750),(1566,9298280542513306992820),(1567,136905372786839),(1568,8375664084311025746090),(1569,136904432885932),(1570,7084391982655930638369),(1571,1053941280395296874),(1572,96218610081942),(1573,2292167328366708793777896890294289),(1574,846779546028318867),(1575,1026919682631098536),(1577,98967590600782),(1578,101167217819795),(1579,264946977058585753522872246294),(1580,10552240204141474078734),(1582,1139516821147631786),(1583,132504104566944),(1584,96218407903275),(1586,98967590600800),(1588,16643940448),(1589,85768014356507),(1590,6862891406993494630427),(1591,1067481767030948006),(1593,1035926881885814886),(1594,139101174407328),(1597,94911671576630870917136428),(1598,134156727763131),(1599,869297544030847121),(1600,130307631472813),(1601,950356290143862939),(1603,11806461196059701379097),(1604,15237519564973598654478),(1605,123315045737123898500644930),(1606,1058442681200550027),(1608,20771215915288153484462596383238602758),(1609,252561531298705554139634548742),(1610,96768768655375),(1611,11584825526706189361181),(1612,1139547611231649980),(1614,1139543212648169648),(1616,794830952076878642830650073119),(1617,15436030048),(1618,1085497266528444561),(1619,1062978718233125037),(1620,129206173704365),(1621,101166882349225),(1622,8633913992795529773222),(1623,76473450484243693716340912),(1625,12685058214),(1626,1085497264984948905),(1627,1089973376754507945),(1628,1058443230822129803),(1629,1135043453593067613),(1630,101166882349191),(1631,8412557569709464420502),(1632,1026921882191233192),(1633,130304678666394),(1634,12550774955),(1635,11812552870),(1636,11409866894),(1637,14020088509750865256508),(1639,1121528813870096557),(1641,995398333932773533),(1642,106394770402076797124223008),(1643,1121528812326428817),(1644,788225053955334286),(1645,842269349196734606),(1646,792729753094332555),(1647,96218610016398),(1648,96218610057358),(1649,626472924476817989062301679784),(1650,846779544618745990),(1652,1080992561818869838),(1654,16980418716),(1656,264946674384368444856428871694),(1657,1134986277444886544),(1658,9298239962829606625341),(1660,8412557569709464420508),(1661,32342344752912628957028366),(1662,1089998115900424361),(1663,1121528813870317752),(1664,1139514620849135674),(1665,10470252679),(1666,1058470169796780186),(1667,12483518599),(1668,8707655931444491026493),(1669,1139547609419432105),(1671,131956831314032),(1672,9335174031210683146397),(1673,16308936857),(1674,2914887322415409610766),(1676,8670811988940354109574),(1678,16644882462),(1679,1080962878159519856),(1681,594245071879327059109264850984),(1682,41875144472763757057525538908229812372),(1683,1058470169930997930),(1684,9187573050975391776947),(1685,105563586043937),(1686,864776896872423488),(1687,104576031436796394391986205),(1689,788223403681267761),(1690,1026919682966642856),(1691,1049464069583937707),(1692,1139547610426065065),(1694,3579078221848289452046),(1695,837755296490446875),(1696,9335169500120178032760),(1697,9335151511563211907253),(1698,10552672619530864033806),(1699,869297544567718041),(1700,10551974491763392094230),(1702,10470162465),(1703,9335147007963584495797),(1704,846779546229506194),(1706,864774697848676383),(1707,105563317608481),(1708,98967590600794),(1709,12322861933837510909966),(1710,702640713217318928),(1711,85772108308513),(1712,1116976276981882958),(1713,9150422813660022513722),(1714,106394622395774242019573792),(1715,9335146982121906962592),(1716,810742502202146832),(1717,76170001260458759630487658),(1718,1135009369000501275),(1720,9150666008039900520529),(1721,106394622792095407274688544),(1722,1089970077414260857),(1723,8855139800492855271457),(1724,1089975026156241062),(1725,114857251103395480815124540),(1726,6789212565475876470904),(1728,1094503915020837037),(1729,1094477524929470599),(1731,66498041301226114029617291),(1732,136354878406714),(1733,15234949258),(1734,106115020226717),(1735,9150675037785049956524),(1736,16242229369),(1738,136355684073592),(1739,136349106462736),(1740,1089950282312065105),(1741,623996740063539188493866762271),(1742,136355684155504),(1743,16644980966),(1744,1089998118584795305),(1745,133057014972528),(1746,16242229326),(1748,126456320434234),(1749,1080949682677350433),(1750,127008761061545),(1752,16644882522),(1754,1067478468093370536),(1755,136354878062608),(1756,8929093430319905046642),(1757,102816350814342),(1758,9150666051479267565736),(1759,1035926881885814905),(1760,15503655088),(1761,702614320642777113),(1762,12987070831177367224352),(1763,138553901154425),(1764,1116978479696125980),(1765,1058442681200779406),(1766,869295894897729693),(1769,10552181674940316254239),(1771,47689867897405986416921665534679031834),(1772,11585118260681968443421),(1773,127006546452649),(1774,1022413884181758103),(1776,299615645646426783814875996192),(1777,68915892994511213767811244),(1779,16643842144),(1780,16644882528),(1782,279806791223248854758038175773),(1783,12550865043),(1784,564557484327566336142544830632),(1785,68915671633582329186009230),(1786,8523422688884276265135),(1787,71333486338788292274503738),(1788,132502896582795),(1789,16308961427),(1790,3570137421548684402711922130141318),(1791,1117019161626615897),(1793,1089987120783999126),(1795,4462655056206179551408873255616652),(1796,56825306493165181198278796),(1797,1035908187906162809),(1798,85768417058849),(1802,7084207325725359611937),(1804,1117019163975827610),(1806,1630433368712503370),(1807,1085463728873414795),(1808,15436030042),(1810,73448848264191063148847242),(1811,96768768688297),(1812,132502896591017),(1814,133605830647955),(1815,12766200791903456444442),(1816,58035080944080237218766879),(1818,125906967076897),(1819,1032515439619671655611617468447),(1821,133605830836371),(1822,16309305491),(1823,128108541304966),(1825,12766281934764289785882),(1828,7379593943677947527302),(1829,12765561280206010277919),(1831,16644882510),(1832,27808651527885493341773846),(1837,16174686381),(1839,16174686353),(1846,940906974040006873023993561147)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968083 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204c6b185090ead 0x2bf436688c90a96 0x201402183ab0f9e 0x2ba46c480411012) (w 0x20243cb81830456 0x10c020880d1002 0xd541f5422b814a 0x279c0f186d88467)) (q (w 0x941138cf91b16 0x10041fa81310a8e 0x33b40f085230972 0x9602182330296) (w 0x189c0f181ed061d 0x30840778c2513ce 0x12d41ab8a6f0552 0x10c052822b004a))) (q (q (w 0x1de41b0803c814b 0x132c36a89291a5e 0x5c43ac8d6302fa 0x1e5c54880030e6e) (w 0x203424f83db1012 0x844408403d900a 0x2940218807007a 0xa3c6c441318082)) (q (w 0x204400181310512 0x10c0208807007a 0x123c238403d814a 0x267c17b84db09fe) (w 0x7646f780ed1c7a 0xab45888649031a 0x359a098c34d0296 0x4c466985d71246)))) (q (q (q (w 0xf41568043014a 0x31d407789e28263 0x9466981330552 0x31740988d810446) (w 0x29401e82ad069a 0x36d42c640258086 0x11cc1428a610a2a 0x2e8426584131026)) (q (w 0x1bc36a8cdf099a 0x285c67d80031252 0x1e5c5488737101a 0x2aa01ec80507b6) (w 0x24c20d843100de 0x944125881308e2 0xf1c1e883cb170e 0x34042598ce30a4a))) (q (q (w 0x27d44a685150bfe 0x1de425a8ae915fe 0x60c5488737007a 0x20441ed88090f2e) (w 0x10c01285c1093e 0x20044028807101a 0x1454578403d8082 0x34445748aff13ea)) (q (w 0x24e40685c1096a 0x23ec45a8d8b066d 0x7840128285193a 0x203400180430aba) (w 0x10402180250126 0x266c5428366814b 0x114c34c84611622 0x4fc39b80a50a6e))))) (q (q (q (q (w 0x148c3cb8e0d023e 0x24c3bc88090c92 0x201c4028801007a 0x1704020849f101a) (w 0x302a01ec043004a 0x62c1a883550242 0x10ec595828d0366 0x2532049c5c118fa)) (q (w 0x136c1198c4302ce 0x2cac1568c7d0126 0x23ec26d40938b82 0x376c13d84631b16) (w 0xd7c0018af117c2 0x2bfc2008b8706b6 0xf417c86131536 0x942e08093101a))) (q (q (w 0x6ba012c0410086 0xf61728b8301da 0x26a2020cd9b0f5d 0x2be417282e70536) (w 0x7c132404383d6 0x24e15582dd0362 0x2612052c01f185d 0x33ec42540ab9862)) (q (w 0x21b43c2885d0f4e 0x24fc6bd412180de 0x14cc5778cfb0cb6 0x27f4641832a8263) (w 0xdb40984133855a 0x1e2c3d688731a7a 0x266409085e110c6 0x93c196826100de)))) (q (q (q (w 0x97c0f584db0266 0xd4c2ca83550a66 0x21ca090c36b16a6 0x4c643188511a5e) (w 0x29841428e1d0b19 0x13345d084131146 0xc43983db094e 0x2bbc4fd806f0e96)) (q (w 0x24a433189b90daa 0x5d409886cf0d96 0x4c64288863023e 0xa099c203167d) (w 0x2e120a5c06f1be6 0x24d41c5416780de 0x62e1528d7c82e3 0x117c2d880b501ad))) (q (q (w 0x6362e189f681af 0x201440884490ef1 0x230463641d9900e 0x1d40b641e182d2) (w 0x15fc11e822883db 0x129c43142118b02 0x8ce1a1860a8457 0x218a144c2d30c05)) (q (w 0x9c4488428f894a 0x57c3c5430980ea 0x11dc23d86a08617 0x23b445c8b12866f) (w 0xb9c1338dc0867f 0x180a1a0c37306e2 0x141a1a7c2f315aa 0x256426a436789aa)))))) (q (q (q (q (q (w 0x2754606820314d2 0xdb60f58af905ca 0x30a21b7c66111c1 0xf44302438b8546) (w 0xe9622086bc8737 0x1bfc26683f10afd 0x2cfa1d3c4210daa 0x18bc45585cf045e)) (q (w 0xba417587d70c06 0x22141ba837305ce 0x128c26643c18fb2 0xf0423f43c5882a) (w 0x22141c986a10d8a 0xf062f18473107a 0x9e465e81f31395 0x20543c58b251982))) (q (q (w 0x17344558b150686 0x14941e083e7073e 0xb9c19686050c06 0x11cc443837506e6) (w 0x1b14503862083e7 0xf140968393128e 0x5ac051885110c6 0x1a4445b891b02da)) (q (w 0x22140c181f30d16 0x1eb443987d9107a 0x672051c5e30006 0x22c14d81f39806) (w 0x93c3c5858d002a 0x205459f89bb1b9a 0x22ac6dc82d106fe 0xbe454d895f0506)))) (q (q (q (w 0x2214051882b0c26 0x11cc43987d9107a 0x218a051c0030f5a 0x85445b881511de) (w 0x9e41ba825f0d16 0xb0c4158b3f0306 0x3ac17182e505ee 0x7ac23e85ef0ed6)) (q (w 0x21cc0518d9f1152 0x1d2a051c0030f5a 0x864211825f04ee 0x20ac59f818315a6) (w 0xb8c17282f70586 0x17ac26a876b01d6 0x36f40f5847d0bde 0x1eb44398d9f1152))) (q (q (w 0x106c42843c19146 0xe9c5dd857e878f 0x22dc17482eb132e 0x5b44c189110cbe) (w 0x2c6459f43a78306 0x2be41e4caf70592 0xc075819505c6 0xf2417043cb85f2)) (q (w 0xbe400182e315f2 0x265c1e385808793 0xf2406e816d0cbe 0x21cc1e5876b02fa) (w 0x1e542848a9b0af2 0x14243f943c79056 0x19fc164816f0c02 0x99c59e86791756))))) (q (q (q (q (w 0x7ac3578df505be 0xbe44398003110e 0x119c1e443cb9056 0xf2c242852d0c02) (w 0x20ac17c857908e6 0x2ea465b8b3e8797 0x2e621e6c0031632 0x3b45a183cd14a2)) (q (w 0xf221e6c2f90006 0xbe400182e303ba 0xf345a186ae8793 0xf2407682f90006) (w 0x1d442843c99536 0x2afc1338b3d078e 0x1eb41e481cf05a2 0x20ac54d85790006))) (q (q (w 0xc7412e819c878f 0x4241a580ef15ea 0x32dc60b82e305be 0xf2c0ee827b171e) (w 0x20ac00182f9078e 0x20541e08a5a8213 0x1abc6fa8267167a 0x367c6ed8579110e)) (q (w 0x218c42888730006 0x976084882b0f5a 0xbbc59f827517f9 0x376c5f284d504ba) (w 0x15e40848d9f03d6 0x612084c82b0006 0x227440a84a5025e 0x301c10c82151156)))) (q (q (q (w 0x1bc3b58b3f02fa 0xbbc42888630f5a 0x1abc12f826305ee 0xa0c6cf81eb1bb6) (w 0x21cc00181091146 0x119c170417d9056 0x2cfc16881491536 0xa0c55f8b090482)) (q (w 0xbe400181091146 0x6b212ec82b02fa 0x300c614819d1c3e 0xa0c1bf83590292) (w 0x12240ce434b83d2 0x24fc30585b51536 0x104c04584cd0dae 0x93c3c5858d0456))) (q (q (w 0x9841a58b3f1b9a 0x36e40b78d7904ba 0x2afc1bf88ab065a 0x5f417c86131612) (w 0xc08488a30506 0x274a084c8731056 0x20438983970902 0x5f6170800b14f6)) (q (w 0x42468281211139 0x5f456382b30243 0x2cfc0f484dd05c2 0x5f6357826103ba) (w 0x180c3c5864502b1 0x1334239849f0456 0x1b546cc81a3099e 0x2b1c45b8e1f008e))))))) (q (q (q (q (q (q (w 0x3ac076816d035a 0x1eb40c1817d01ba 0x7a4084836b10e6 0x28a0bec26100de) (w 0xe8c23b83e904da 0x356c20784cf099a 0x197c45b86b50daa 0x374075816d0ed6)) (q (w 0x21cc3ec883d110a 0x28e3d688950212 0x68c08e81570f15 0x180c239848909c2) (w 0x303416482c7102a 0x214405182e1058a 0x1eb43a588f11b32 0x6b45638e1f008e))) (q (q (w 0x4241b58873110e 0x1bc0f481dd0d5e 0x5f415a81d304c2 0xa4a0bec17d0716) (w 0x1e2c4bf822b023a 0x11cc57f871702be 0xb1416482c70c06 0x60c40a888705ba)) (q (w 0xc2a12ec8730212 0xcd437287170456 0xb4c2e888ab073e 0x14942da82d10b9e) (w 0x221c23386050c06 0x21cc0848183102a 0x4746eb8d4884db 0x1c5c0af878b0456)))) (q (q (q (w 0xb4c2e888ab073e 0x180c29282d10b9e 0x37413684730c0a 0x1eb40c1825d05c2) (w 0x8840258055102a 0x21cc443838b035a 0x9760be81e90212 0x187c3c580151155)) (q (w 0x274c45a85f702be 0x2f405a829b0f5a 0x20540d68c2914f6 0x85c582858d0b12) (w 0x36d410a82430482 0x7a40be825d167e 0x20f4442888703ba 0x5635788730fb2))) (q (q (w 0x2f640bec0ed0d45 0x541318b3905c6 0x22407f84ce802b 0x9c40a6863f0daa) (w 0x3664428865f116e 0x1bc03d816d0e96 0x14420a6c10910e6 0xcba11ac23509ee)) (q (w 0x133411a83370cce 0x22dc37786b50daa 0x106c23b865b0cbe 0x102c27a8a38846b) (w 0x1bcc4ce86b70dfe 0x1a842a783d90a76 0x5b40b480791406 0x11dc23d841b046a))))) (q (q (q (q (w 0x1f6441e888510a2 0x228c44a810910e6 0x181211ac2b5041a 0x4bc431425d88d2) (w 0x214420d8a3704db 0x205444e8b3f046a 0x9841108225042e 0x1a8c0a68b3903ba)) (q (w 0xdac6ab80ef01da 0x3ac3b588730212 0x228c06e86af0f5a 0xb2446a4235802a) (w 0x54185c2b30527 0x1abc11a82e105c6 0x3032197c98d0016 0xc2c26e88870242))) (q (q (w 0x2c1978051009e 0x77435782e1002a 0x2cea090c23505c6 0xf6c477830b92de) (w 0x21445588863113a 0x424439806f04b6 0x205400a88a309ba 0x7a409081ad1bde)) (q (w 0xcbe357823505c6 0x1874431849f040d 0x21cc428841b15ee 0xb8417188a30212) (w 0x36d410c889d102a 0x2cfc19782611376 0x4840d68def0546 0x7a40ee8015110e)))) (q (q (q (w 0x1abc11a82e105c6 0x3bc0be40158f5a 0x33fc23489768243 0x11a41a7417d8a32) (w 0xacc26a8507040f 0x5344bc8221044a 0x7ac16f817d1146 0x21cc08487ad0306)) (q (w 0x484075876b0016 0x27c018414d81ba 0x14340e2862b0c76 0xaec1758079047a) (w 0x5b40f6857f0b02 0x19344cb837306ea 0x1b8436d86930cc6 0x106c0c18a37119a))) (q (q (w 0x174144815e8063 0xcb40a2811b0f16 0x198c59f837302d2 0x1c2424f82770d26) (w 0x1d42c087f10e96 0x18141d38509040a 0xc4239847708f6 0x1f6441e88850836)) (q (w 0x1eb40c1801504ce 0xec42888730212 0x37409080eb0ed6 0x28a018c14d112a) (w 0x366459f8075056a 0xa1413c827f0e96 0x21440a680311146 0x4243d68183002a)))))) (q (q (q (q (q (w 0x2ba40b0403190e6 0x2c544bf88ab00c6 0x2054084888706e6 0x246c6cc84ce813f) (w 0x2bfc0d1809f0d22 0x149430184730912 0xb2416282c70d46 0x2cfc606838b17e2)) (q (w 0xdac443828504f2 0x4243d6818304ce 0x7a40ee82e110e6 0x27e018801505c6) (w 0xb8457c829305c5 0x133a051c09f0062 0x265c48d858114ce 0x1e2a0a2c68f0d22))) (q (q (w 0x26cc09c889d0262 0x2c1598af70436 0x28c26e82e1110e 0x2be404f82e303ba) (w 0x4c608487ad0062 0x122408b839b15d1 0x2c540af81a31156 0x2d440a897f02ae)) (q (w 0x4c40d68def017a 0x1d2c211814506e6 0x2cfc13b82470492 0x7a404f88a30146) (w 0xc417182e103ba 0x5413387ad0306 0x4241b58873110e 0x106c4b888ec802b)))) (q (q (q (w 0xe8442888630f5a 0x2bfc5b4847100de 0x64417e8b3f110e 0x42443982ff0ed6) (w 0xb6416b8e03102a 0x274a018c01505e6 0x3342c48b050bfa 0x1eb204fc2790ad6)) (q (w 0x1a2c4698317023a 0x135c3c5897f13d6 0x2d404f88a30062 0xb5c1598e03017a) (w 0x424439829b05b2 0xbf41798b3f05ce 0x205400a82ff0ed6 0x27e09082e48063))) (q (q (w 0x9e42b58caf0b19 0xf6c2a1889c8147 0x127c20d80e307aa 0x187442888630f5a) (w 0x137440a810910e6 0x2cfc0f580a31146 0x221c00a82fd05e6 0xf6c18588ec8263)) (q (w 0x214443187ad028b 0x1594130889d00de 0x1dac0c881311b6a 0x2054084887305fe) (w 0xbcc59f80a31146 0x4c6443801505fa 0x5363a584230759 0x4c4133827706ea))))) (q (q (q (q (w 0xbfc3b5819105ce 0x28c451810910e6 0x5417e82f3167e 0xc6018809f110e) (w 0x218c63585831139 0x1374558822b10a2 0x1e2c120881503d6 0xbf41798b3f06ca)) (q (w 0xcb44f5868b1252 0xb9c17f876b0062 0x97c0848873002a 0x2cfc01882470482) (w 0xc600a82fd05e6 0x1d2a04fc3ad06e9 0x99c138826100fa 0x228c428841b013e))) (q (q (w 0xca46268b5d0d46 0xb9c018821506aa 0x64417e82f3167e 0x21cc00a82ff0ed6) (w 0xd544a540318212 0xbf41798b3f000a 0x34cc04f40a3802a 0xb9c5ae88a30836)) (q (w 0x21cc17f876b0322 0xc410b800b0212 0x5417e82f3167e 0x116c3c5409f90a2) (w 0x11c6cc81a31a7a 0xdac439806f00f6 0x5417f82f30212 0x228a098c7ad0016)))) (q (q (q (w 0x9e413b8375029a 0xbcc59f82e704ce 0xbfc3b5819105fa 0x5360848873002a) (w 0x85c130813110c5 0x5417e82f3167e 0x27e018809f029a 0x1eb4098c11d02d5)) (q (w 0x1a2c45b89bb00de 0xcb41b289eb0f16 0xc40518815013e 0xbf41798b3f05ce) (w 0x5417f876b0322 0x228a018c10910e6 0x1d2a04fc42314e6 0x85c439809f19b2))) (q (q (w 0x5417e82f3167e 0x64414784cc813f 0xc4455810910e6 0x27c00a82ff0ed6) (w 0x28e5de8374813f 0xb9c04f86e10d26 0x21cc17f876b0322 0xbcc59f82170212)) (q (w 0x116a04fc01505fa 0x28241b8878b065a 0x424439876b0322 0x38423d8c90829b) (w 0x7b426784cd01be 0x1a2c34888b71236 0x21446cc87ad029a 0x13c023874b0346)))))))) (q (q (q (q (q (q (q (w 0x2c01d809f00f6 0xdac3ec883d110a 0x1dac0c882f305ce 0x424439801505fe) (w 0x18b204fc0311156 0x11ec645814d81be 0x13340b5816d008a 0x36643d6840d099e)) (q (w 0x2214009807d10a2 0x21cc0c887d9107a 0x259c45b806f0212 0x5f6348891b0d16) (w 0x103464580450c59 0x2ae41604045899a 0x12fc20d84151146 0x221423d80450826))) (q (q (w 0x6442f187d9107a 0x21cc00a82ff0ed6 0x8ae01888ab0212 0x384115828f0995) (w 0x21443d6816b02da 0xbf41798b3f04ee 0x1bc08488730322 0x24fc3458967116e)) (q (w 0x26c348891b0d1a 0xc4455817d0d46 0x27c00a82ff0ed6 0xbfc3b5817d0102) (w 0x27c01888ab002a 0x5f61558c228137 0x5f4351802104bd 0x1e2c40a832d042a)))) (q (q (q (w 0x2824589837104ce 0x2cfc173809b06ea 0x1dac0c882fd05e6 0x424439801505fe) (w 0x26e04f80311156 0x21cc428828f1741 0x5417f876b0322 0xc4455810910e6)) (q (w 0x228c05186911236 0xbcc59f82e714e6 0xbfc3b5819105fa 0x26c0848873002a) (w 0xc6413687ac8137 0xcd4589868b11a6 0x26c1068215102a 0x2cfc17380311156))) (q (q (w 0x1dac0c882fd05e6 0x424439801505fe 0xc61018cb6802b 0x355c3b582ed1305) (w 0x2be406e80eb0f5a 0x22a4084836b10e6 0x97c133897900de 0x26e00a8d9f03d6)) (q (w 0x3ac3d68d571305 0x4241b5887301ba 0x1a442f5802e813f 0x64c211837515a6) (w 0x9e413b88a30e96 0xb9410182c3167e 0x99c04d82e7013e 0x21cc4bc825f00de))))) (q (q (q (q (w 0x367c0f588a90212 0x8fc099402f802a 0x57c57488aa8137 0x1bd44bf8335013f) (w 0x135418a80b5017a 0x90c12088151582 0x42444382150432 0xb9414d802f041a)) (q (w 0x28e00a8d9f03d6 0x104c20d858b1145 0x11f42a084cf10a2 0x29a4104876b09aa) (w 0x246c0518b3f05f6 0x21cc345869111a6 0xb94161809b1152 0x546cf81eb05c6))) (q (q (w 0x2bac455409b805e 0x25fc2a083ab1626 0xdb426a8977102a 0x221c17d8a690412) (w 0xdc4196802f06d6 0x7ac17182e70136 0x28e08480151b3e 0x2d405e86f5013d)) (q (w 0x2b044bf84d51626 0x85410c8243102a 0xdc419680a3167e 0xbc08488870136) (w 0xb8c17282c305ce 0x26e00a8d9f03d6 0x21cc04d81830f59 0xa143a5409b8212)))) (q (q (q (w 0x260c6de885100ea 0xc426a826705da 0x2ce43d6876b1aae 0x4840758221044a) (w 0x7ac017809b01ba 0x21cc00a8d9f1152 0x1baa00ac10906d6 0x1152017c2f315aa)) (q (w 0xbf4245858914d6 0x1fea04dc1cd0a4e 0x1734538409f802a 0x1ed41258a108147) (w 0x4ce0fc82288243 0x44e08988b50131 0x2f8a0bec3fd0a8d 0x88c4de41918016))) (q (q (w 0x8a620d870283f3 0x992115c47d0995 0xb74606825f1972 0x3bc3de42358442) (w 0x7a415581ac84db 0x141a144c2e305c2 0x9fc001428f83d6 0xb06165861a8527)) (q (w 0x262176c5cf0c06 0x1eba04cc247049a 0x280424e424d857a 0xc561fa83e28617) (w 0xcbe006800917e9 0x2c2c539434b976a 0x904627436d84f2 0xe6e30182cb13ee)))))) (q (q (q (q (q (w 0x284a1d1c20d02cd 0x173438943a78ad6 0x23b21d6c56b0b96 0x31ca185c12f0616) (w 0x178443943c18bc2 0x78440343c790da 0xfcc52c41e193fe 0x9e45aa43c98a86)) (q (w 0xf3617e8caa8797 0xc921f3c2230195 0x86466c43e986ae 0xfbe5a0826287d7) (w 0x16ba1f8c6930681 0x349a1fac2d1058a 0xbd460a44038432 0x10646f883788833))) (q (q (w 0x75c1a384219822 0xf9e1f38002868f 0x25e03e8033012d 0x163a215c3db1521) (w 0x2de40ec44458a3a 0x1e7c6f687a88893 0x1e743cb87a10f56 0xb2c5f6444d8ee2)) (q (w 0xd2413a8b5288a7 0x29342824455842a 0x108e21184cc88b3 0x126a22dc41b099d) (w 0x173c5c4445f894e 0x25ac67f446383a6 0x80c69a447f8dd6 0x117a242c37d06f6)))) (q (q (q (w 0x30846d1445f824a 0x236a259c1eb092b 0x88c10a8c4f08c6 0x7ac0ee88830966) (w 0xd441aa8d1e88c7 0xb821a8c1dd08c6 0x220c6068d1f0596 0x1a5c504446383ba)) (q (w 0x1eac0ba82e105ce 0xd44453811b063e 0xd4c3c483491052 0x27a46d1417588c6) (w 0x118c1208175063f 0x20c6d1417583d6 0x1aa21a4c17503d6 0x12ca09cc1370272))) (q (q (w 0x1252231c175042a 0x304c5dc44b380aa 0x36ac41482b1114a 0xbc417782cf05e6) (w 0xa243c488a705ce 0x12cc35488610952 0x7740f584631a3e 0x1e240ba8351114e)) (q (w 0x4e60f483490272 0x91c68f417585c6 0xa26165825f16ce 0x23640ba82210272) (w 0x378a158c1390442 0xaac5a28b9908aa 0xd2644181390542 0xd4609c89e71b39))))) (q (q (q (q (w 0x368c231cb2712f1 0x347c10a89e709aa 0xa840ba835105fa 0x4e415882ab0d52) (w 0xf9c45c89fa8967 0x1d2409187ab0236 0x12cc60e828914ca 0xbf468f8215109e)) (q (w 0x5d4173835105fe 0xa8435483491052 0xb9415881390556 0x80c59c41238272) (w 0x4e401e8b668273 0x347c09182db05b2 0x99403d82988273 0xac611081759672))) (q (q (w 0x72c110804f0645 0xb6416d801f163a 0xac2191c2cb0246 0xf41324349839e) (w 0x4e417783230692 0x4e609182d905b6 0x4e410a82890649 0x4e609182db05b2)) (q (w 0x7ac46d428985be 0xab46ce42898512 0x13c04942898512 0x1aa2049c2dd04ca) (w 0x48c16dc0ed01de 0xd261688bda8647 0x368c583846902a9 0x4e41448a7d0246)))) (q (q (q (w 0x91c3578da28247 0x29f44418123181a 0xc8c4c2813905be 0x884027831e8247) (w 0xc7e09181eb0646 0xc7e18f898d0645 0xc7c12383491a3d 0x48c0ee82890272)) (q (w 0x7ac1918221092a 0x2a1c3bc41238246 0x208209cc7710efe 0x15ac4c842899aaa) (w 0x9fc566431f839a 0xd265ff8bc68647 0x27a1a3c2ef068d 0x25a426743518bc2))) (q (q (w 0x3274102890287cf 0x12ce0298bcc892b 0x133209bc13702ad 0x2d1412f44b78c66) (w 0x77417180b906d2 0x30f205cc9930e0a 0x77405c82ad026a 0x1d1205cc9930e0a)) (q (w 0x1d5c3d041358612 0xc7405c80028613 0x7341028ba906f2 0x12e63ca82d90542) (w 0x12e43828c110005 0x12e616c89930542 0x29742348367130d 0x307c03f804f0e0e))))))) (q (q (q (q (q (q (w 0x121c6088b1f047e 0xb7415082ad0e0a 0x12e416c8993003e 0x2ea418e80b880ff) (w 0x734001827b182e 0x1fe16c82a100fe 0xab461e82051671 0x2e616e82d90542)) (q (w 0x11fc15882470989 0x7e027801f0d5e 0x14b41cb83cf0bb1 0xb6415082ad187a) (w 0x9e44c987048563 0x2e400f82b104be 0xb7416c82a1055a 0x1c1200fc07f0442))) (q (q (w 0x38a412f80b984f2 0x3bc6dd42b18542 0xf3e60f837e86cf 0x1d843d0817b0511) (w 0x63c1e7817b9aae 0xfcc0be428982de 0xf3e11082b082fb 0xd9c16c89930006)) (q (w 0x4d43d343f385ba 0x4d66d28351104a 0xd9c11082dd04c9 0x2404196813488d3) (w 0x7c03d821b1396 0x1354234804f00fe 0x264c1b3800501ba 0xab41f9812305b2)))) (q (q (q (w 0x11bc0aa84dc803f 0xb7415682351866 0x1fe16c899306ce 0xb644c98289003d) (w 0x113c21e401f80fe 0x3ac00f800280ff 0x4d622b80d8803f 0x1eaa10dc46f0a0d)) (q (w 0x33d41b942358612 0x1fc30142899052 0x23443d0407f8896 0x27045f788708613) (w 0x5bc04888f086cf 0x89c4d98b208123 0x1402f8038844f 0xbf42938c3c80bf))) (q (q (w 0xb8c61b8af687e7 0xab438282fd07e6 0xa1f9c01f0542 0x1064001443d88aa) (w 0xa841a689490e0a 0x1774445434d887a 0xab400184211686 0xaae1bc82a10556)) (q (w 0x108659f85dd1af9 0xab4210827b1c4d 0xaac18e80030542 0xa841568d8f087a) (w 0x2c6c1f942ab887a 0xd3415585e305f2 0x77466042ab887a 0xd1e4a78003068e))))) (q (q (q (q (w 0xaac37e85e31636 0xd1c16f434d85f2 0x28c46ba43478556 0x75c27784e907e7) (w 0xd1c4a7888b03a2 0x222a1a3c34d0556 0x13a427781d507e6 0xd1c17a82ef069a)) (q (w 0x313c1bb8324869b 0xbd417784550692 0xaac1a3834d0006 0xb2461a8d908557) (w 0xd1e30c85c9172e 0xd1c1a4c0250ba9 0x2e621a3c6190c3a 0x9ee13d81dd05ea))) (q (q (w 0xbd65a783771981 0xd841ad827b19da 0xbd21a3c34706be 0x13b41af835b04f6) (w 0x35a425e875485eb 0xa0c14082f71a3e 0xd365a78cc104ce 0x152c1bbc9c1096d)) (q (w 0x2efc140826702de 0xd1c17a895f18ea 0xbbc16f8a8d093e 0x1bc4e0855487e7) (w 0xfcc3d582db13c2 0x3745df828102de 0xb246a18c7505c6 0x127c1a382f512be)))) (q (q (q (w 0xb6e17782df151a 0x2c416a8611175d 0x394170819d016e 0x3642058c56d0546) (w 0xb6c0f585631a9e 0x10641a682ef12be 0xd1c17a84ed0a96 0x1340af81f287e7)) (q (w 0xb4c26e85491366 0x672026c61b0b92 0x184416a814f020e 0xdda026c2e1009a) (w 0x15cc0268a8d093e 0x7ac133816f07e6 0x7a44af82550162 0xbbc5df828105b6))) (q (q (w 0x152c20c834d18ea 0x236c1a382f509da 0xbbc4af82db03d6 0x10642a584ed069a) (w 0x361a026c34705ea 0x16b4399861101b2 0x74c00581911b22 0x9d40ce856509b6)) (q (w 0x91413080811276 0x378440240b184ea 0x41e40788131ac6 0x382c26d8e3d1b21) (w 0x7a413080b100f6 0x159412282f705ae 0x2c6413a8a1f1902 0x2882026c347009a)))))) (q (q (q (q (q (w 0x33ec20d816b16ea 0x263c3c68853023a 0x13d411440b180de 0xf6c552414f8eae) (w 0x214c0a78b75025e 0x1bc3d780b10e9a 0x229444b889f04c2 0x15ac6408565048a)) (q (w 0x9d415588170a96 0x2c6417b893b02de 0xd2430c40b1809a 0xd7c058861d03a6) (w 0x3740b487ae8163 0x62c6ca41f382de 0x198c0f982e115f2 0x22943a684230dc2))) (q (q (w 0x2efc0b7895f0502 0x10645fb8c7505de 0x35020c5c0b1009a 0x17246cf41f384f6) (w 0x127c546861b186a 0x10645fb82ef0316 0x2c602680b103e6 0x205c058812f0f5d)) (q (w 0x134432804d0556 0x245c49c8bf6809b 0x4fc42940b19596 0x6643a687af025e) (w 0x219425280b102de 0x13445682ab102e 0x110c2cc82b88163 0x129452286e5015a)))) (q (q (q (w 0x1b5c1e2418b8676 0x26c445483a5153a 0xcec2528889015a 0x1db2056c29b024a) (w 0xb840a382f701e6 0x394436780dd0cae 0x300a079c125154e 0x2b4429414785ee)) (q (w 0x3cc0a3876d08f6 0x12943d780410536 0x205c3c688ad0676 0x62c4f640ad8556) (w 0x22b419d80ad166e 0xaac40b878d024a 0x2b40bb87ae815b 0x13443280b10f1a))) (q (q (w 0xdfc1408188815b 0x2c66af816f05ee 0x317c6058dbd1b7d 0x2c4079cacb1272) (w 0x496001816f122e 0x3ce001891701e5 0x2d64097813f18a5 0x7ac6c841479ad2)) (q (w 0x10c45a782631316 0x23b4725828100de 0x1b843318b59028e 0x11f426586d51252) (w 0x241418141478eaa 0x51c17b8cc109d6 0x2bc43f18c0b094a 0x344c084414784f6))))) (q (q (q (q (w 0x2b41b5818b8bba 0x2be41528d9083e7 0xbbc46080dd05c2 0xae626586e10cc6) (w 0x347408482a51869 0xbbc1b582b90bba 0xa043578dfe8213 0x4bc6b0813f0e56)) (q (w 0x2b4084847d0ea6 0x4940a381f305de 0xaac001804d015a 0x4bc27088548213) (w 0x6644eb87b10e9e 0x12944cc80f31576 0x2b409281470212 0x4261558003009a))) (q (q (w 0x142c1148be7101d 0x201459880750a12 0x257c39b82671026 0x3cc1ac819906f2) (w 0x1b6c4cb814705de 0x42440c84a50996 0xc02680ad024a 0x3740f040f38556)) (q (w 0xbbc15582a505c2 0x7cc2ee881483e7 0x1b84331814701e6 0x42440c84a50996) (w 0xc02680ad024a 0xaac08487970556 0x3cc0c58d6281e7 0x4941b581470212)))) (q (q (q (w 0xaac001804d015a 0x2042158df681e7 0x66c12789bb0e6e 0x3a41bf83790f2e) (w 0x9d46b1880505ee 0x1341558819094a 0x34bc6fb80808213 0x1de40cd824f1376)) (q (w 0x3a46e6837f06f2 0x1e5c402827505ee 0x32042b08106828f 0xf5410c85470a96) (w 0x47c697849b1022 0x97c0f58da8820f 0x1cdc21588110432 0x51c0838779131e))) (q (q (w 0x41e13a88050f2e 0xb5c10c84db11ed 0x74c1f7826103d6 0x41a0a3c27503aa) (w 0x42426586d51252 0x2b40928819094a 0xaac00180f3009a 0x7ac0a38d90820f)) (q (w 0x2b44dd83ef06f2 0x9d40ea81d3009a 0x103423e83e68213 0x1e741ed87530826) (w 0x32043d482f70b1a 0x9d468e8bb30d5e 0x320430488988317 0x104c2f3858d0a96))))))))) (q (q (q (q (q (q (q (q (w 0x24fc36a84cd0996 0x62c476865b116e 0x1d920c5c5df04ea 0x2f7a0cdc8d70336) (w 0x275c3b381f3841a 0xbdc12f84d3117e 0x1abc0f58dbd087e 0x132c1ea847d0336)) (q (w 0x1bbc36a8a87099a 0x23b432d88b712da 0x542ef827504f6 0x424037818b0bba) (w 0x7ca0cdc04d015a 0x97c269879d0206 0x2ecc0f58dbd0f52 0x66c3d88d1d0f56))) (q (q (w 0x13413d80ad0316 0x40e084806f04ea 0x65c45b86d519a9 0x12944cc8d45131e) (w 0x1bc02682ab0206 0x2a7432d41038212 0x543d3889911da 0x17742ef81eb05ae)) (q (w 0x31ac196824104be 0x24e41bf837d16e2 0x41c084806f0206 0x13409280f304ea) (w 0x11c2079c003015a 0xebc06c845108ae 0xabc08d81c902be 0xf462c816b05b2)))) (q (q (q (w 0x1abc0e9879f004a 0x97c12182411672 0x1b84331880703d6 0xdf4037816f0996) (w 0x51c12f8b750482 0x388435781eb05ee 0x40e13a85dd002a 0x2c60b789390161)) (q (w 0xaac02681030159 0x11c409a815e8207 0xb942d480071a0e 0x2045ca8b270046) (w 0x177400a8999131e 0x2e64120824305ee 0x7ac1f78b3904be 0x127c13a81d503a6))) (q (q (w 0x2b407981031c42 0x40e1558015809a 0x133442a841b114d 0x16d44cc860b020f) (w 0x2664266410997b6 0x424127858d0826 0x22dc36a865b127e 0x2c64058832d1b9a)) (q (w 0x2afc120825f05f2 0x1ec2081c10304ea 0x42640c878f0262 0x496209858d0e35) (w 0xfe41a882870f3d 0x4c43d38125099a 0xcb46e68275039a 0x12bc4dd806f049e))))) (q (q (q (q (w 0x1e5c5778806824b 0x26ec0378109024a 0x1dc2084cb191b9a 0x1bc084877918b2) (w 0x97c0f58dcd1376 0xbe455f82410162 0x2c608182750556 0xfbc130824517ad)) (q (w 0xaac05880148207 0x2c65408bda802b 0x22e04581950339 0x22c2c689990161) (w 0x1a0449f8dd90536 0x1e8403781310cb6 0x26ec43b878102de 0xdfc5cc832d049e))) (q (q (w 0xbe455f8b191b9a 0xaac00a880904ea 0x97c0f58ca28117 0x22c43a82750482) (w 0x2fe442240b1802a 0x215c476865b0dde 0x83410c87a110de 0xfbc12f84d300de)) (q (w 0x5bc6f481eb1b7a 0x7340e980b106fa 0x54404827503aa 0x40a058c08b0556) (w 0x40e13a81d503a6 0xc0443783db0ee9 0x90410c82f7108a 0x163412f8b990826)))) (q (q (q (w 0x1bc13a81d517ae 0x4bc04580b10206 0x1e8415580151012 0x215c2ef886d1902) (w 0x5600a808b10ea 0x21b46f384671535 0xb141688c3505c2 0x5413d8c6505de)) (q (w 0x215c62588448117 0xa9461a886d0f42 0xf1c058c16f10e2 0x230442b410384ce) (w 0x86c2a384d48213 0x9940528af500a6 0x215c097831b041a 0x1e84084865b0d02))) (q (q (w 0x30d457c829b01ba 0x1d04058810303d6 0xdec133828102de 0xbbc045895f178a) (w 0x202400a827b18ca 0x25dc436408b8556 0x103c2bd850909ea 0x1d04422807517de)) (q (w 0x37e46c68c648163 0x21c2081c0150506 0x6743e481030162 0x3b423780eb01de) (w 0x1ad44cb808b0a96 0x5bc06e81090cbe 0x22e15588090f42 0x278415284d51b79)))))) (q (q (q (q (q (w 0xbbc0f58c35069e 0x2ec1fa83c68163 0xc64106826100f6 0x474513865b0d02) (w 0x1abc5cc8781065a 0x22c140819906f2 0xaac404816f0f42 0x5413d8c6505de)) (q (w 0x23546f4408b81ba 0xdec65982d10cf2 0xbbc4358c5f06fe 0x2ee00a827b18ca) (w 0xb8457c82a5078d 0x319417780bb0116 0x367a045c01504f6 0x52416482a517c2))) (q (q (w 0x2ee17782e115f2 0x22c05680f31c41 0x426252842a8207 0x40c2368a8506a1) (w 0x119c3d9411d8176 0x1e9c04e885c824b 0x474407889911ae 0xa0c1408103024a)) (q (w 0x2ec06e808b0556 0x2dd42db409d82de 0x2b4079886710c6 0x3ac4cc83f51536) (w 0xd64168846d08ce 0x2745df8379065a 0x5bc05d82ef0116 0x2b607580ba813b)))) (q (q (q (w 0x13c5e7804702bd 0x72c02685310162 0x119c0778977069e 0xb1c056819d08de) (w 0x19e462a82830502 0x2740f586af186a 0x75c0e7808b0176 0x2354081404785de)) (q (w 0xdec65982d10cf2 0xbbc0238c5f06fe 0x3302023c01503ae 0x178c17c8b1b04f6) (w 0x3cc13d8d58809b 0x11c0458015009a 0x2df45fd40158006 0xa023c003127a))) (q (q (w 0x107c207404d84ee 0x7f44d28c4e8117 0x2b649e8002813b 0x2c61da83b90af5) (w 0x2ee5a781dd1959 0xb8a079c1dd0005 0x9142c6401f803e 0x4760f480028207)) (q (w 0x2542010c0211b05 0x27a4120809d1816 0x20c16581fd055a 0x20e15682e105ca) (w 0x17ca00fc01f05bd 0xbf400f409d916e 0x13b46da412583c6 0x51e08e81ac826b))))) (q (q (q (q (w 0x3920a4c5c10b55 0x12a43fb40e585e2 0x17e0e6805e8317 0x7fa0ccc4950df5) (w 0x60409f419b8912 0x6760d38aae827f 0x24a060c0c113a5 0x74404d40938642)) (q (w 0x78e0e68dfc8137 0x8642b088f914e5 0x7f633e839a83e7 0x78a0ffc2f3162d) (w 0x12942a941e384ee 0x9ee1338c948453 0x11e423a83d90961 0xaae05d80028507))) (q (q (w 0xae624e859f17f1 0xb1e0378dcb0005 0x13b444380250c2d 0x2f4c00642c989de) (w 0x17743d742d197a2 0xb6e51d874285ab 0x2bb2177c3db100d 0x3b40e442f58346)) (q (w 0x7643cb42f781de 0x1df46e4845a83b3 0xccc64c87890f02 0x1abc26d42f9865a) (w 0x11b413382e70b66 0x23841b983710536 0x165401282f9062e 0x34b403942f9802a)))) (q (q (q (w 0x1ce40f8821103a 0x390c109834109b5 0x1cc17c899912f6 0x25b449f868b0daa) (w 0x196c45b86610d02 0x11342248a3b18b2 0xbe600180150b2a 0x152c06680c910c9)) (q (w 0x18341338a9d09b6 0xdcc1b8829b0426 0x24fc34583171c86 0x196c45b868112da) (w 0x7644bd8a3b18b2 0x5403940c98232 0x357c6e187608233 0x3264cc80c90232))) (q (q (w 0x152c0018ca50e5d 0x2d343ed8413083a 0x1dc43cb8c6b07b6 0x1e7c3d087a90f62) (w 0x3264cc80c90f3a 0x4663d0822b0f5d 0x76653c856b0579 0x113449486d50232)) (q (w 0x1ea41ed831108be 0x1e843b884a70f3a 0x7643d542138f3e 0x4663d08ba10232) (w 0x14243cc855111b9 0x1eac3cb8a391386 0x93c19682bd050e 0x170453c8c990a96))))))) (q (q (q (q (q (q (w 0x1b843498771094e 0x27a20ecc6db132e 0x8ae29d811b041a 0x30ec717844d07b6) (w 0x8d428587a7004e 0x1e843b884a70f3a 0x1ebc4ce89290f3e 0x543cc40278f56)) (q (w 0x8d630e832d190e 0x38bc1ed822b0f2d 0x9c2ae87a90426 0x1ebc23e82350a96) (w 0x1a4c494899d03b2 0x1e7408c86e10daa 0x1e7c3d08771094e 0x1e641a1821e804f))) (q (q (w 0x46625387af002a 0xa1c2308c7d0f2d 0x1b4417385b50c06 0x1e842538dc5088e) (w 0x543cc83430f3e 0x2b4411941d98ee2 0x1b5c349893f1412 0x170c06b42138dc2)) (q (w 0x14a438984db0872 0x249c245872f16b2 0x13343d58413083a 0x11cc28a82131742) (w 0x543cc834303b2 0x1ec408c84a70f3a 0x1dc46af8025004e 0x9e3a9879f0f42)))) (q (q (q (w 0x35e5c589b503f1 0x2e7c168851d1555 0x76626c8dbd0233 0x9e42c68bcd0a8d) (w 0x7ce2b0821903e6 0x7e619a8ca11629 0x1bc209810304c1 0x196c36b88ed099a)) (q (w 0x6a4477410384f2 0x89c5c541a9866a 0x87e5f982608427 0x34dc2c34227936a) (w 0x2cb42af83c90b1a 0x46608c80028457 0x15dc0e681d90005 0x296426086c90232))) (q (q (w 0x26d45c241198732 0x15dc12582451562 0x7661cc8a590982 0xb64119c02308e1) (w 0x37e41318b99035e 0xc13f8e2903ba 0x1ccc08c80c10872 0x158416885b9072e)) (q (w 0x3061cc8a5903b2 0x4660b7815b014d 0x13346b984130dc5 0x12941ed823083b3) (w 0x177c71088bb1132 0x76429a86d6846b 0x22b4252812f066a 0xfdc6c4823510ca))))) (q (q (q (q (w 0x355c68e848d1c9e 0xa400289ae83b3 0x3ac23883b10046 0xab46f481d90006) (w 0x16e41cc8397002a 0x16ac2da87330d92 0xa626080c10872 0x2ce45f282791691)) (q (w 0x3ac0f581b115ba 0x1ccc260839d1c7a 0xa4001820f0d92 0x766032815e8183) (w 0x50409e804902c1 0x8d6692815a8093 0x2ce457c8205061d 0x24140f581b10436))) (q (q (w 0x30471e8003041e 0xa601487330d92 0xa2060c1971271 0x1ddc2384029802a) (w 0x1f4c1cf85a70756 0x11c2122c6ed004a 0x2b32143c5ab0bee 0x32a15ecaab040a)) (q (w 0x302430e40cb842a 0x273439f431186aa 0xc5e39b87390e9e 0x1e5c3d889cd0f31) (w 0x11b4056433b8f3e 0x7e440240ad8b66 0x27ca1a1c843108a 0x193c2834347894a)))) (q (q (q (w 0x79c30b434988d6 0x2f9416e824483cf 0x7342b5856f0aca 0x91c4898002848b) (w 0x1704122861d0482 0x11bc1714245804a 0xd3628185070bf2 0xd4623284fd0c09)) (q (w 0xb5c1a882870a01 0xa1e2d5834d05ba 0x29a40f2821b05c5 0xa1c2ed82450e0a) (w 0x16ac05686ed0052 0x24bc62c40ad8692 0x91c66342459476 0x47c0fb42878482))) (q (q (w 0x206440888130ef2 0x29620fbc805100e 0x20a21a4c067080a 0x229c43088130352) (w 0x18240838876869b 0x196c45b893f0daa 0x316469f816a820f 0x126c17e8db086a3)) (q (w 0x77407782db05c6 0xf5416881af0272 0x15142a18219044a 0x196c083896d0a96) (w 0x86410f41078426 0x3740378ce105a2 0x9c08381e106a2 0xc1098e3d015a)))))) (q (q (q (q (q (w 0x4e64d98140820f 0xda2083c999020d 0xd240af421f8806 0x41a16dc2350346) (w 0x9406c82db0232 0x87c71e81390052 0x41e00a80030426 0x864113c2271561)) (q (w 0x3ac1a4cc4905a2 0xa083c003020e 0x233c6b243498692 0x1bc03e8de906a2) (w 0xb440d78ce113ee 0x9c1138219044a 0x87c16d81191332 0x2b41098139002a))) (q (q (w 0xd2406c8461004a 0x16ac21d802908da 0x41e00181070b6a 0xd4208cc97b0489) (w 0x1ac66a8027119e 0x1f406c818f1bd2 0x26c5cc81af05f6 0x38f40568029004a)) (q (w 0x5410f8df91c52 0x774131806f01ae 0x1584168800304fe 0x41c5e9822b14b2) (w 0x26e0fd8a7480d7 0x7440e68a7d0555 0x301415540d780d6 0x41e0e881cd05fa)))) (q (q (q (w 0x27f209cc34d10e1 0x81406b41438286 0x16cc54482d90c0a 0x3cc014846708da) (w 0x26c08382e281af 0x35e03580f301ae 0x2ce413180230391 0x1c142fd84710006)) (q (w 0xa44c585ab1512 0xb8c17280d71c7a 0x1f417a82f881e7 0x98c0e4814100de) (w 0xc00a80251672 0x19f41ca80d90e0a 0x2b4014853705fe 0xb8c06b8e3d00d6))) (q (q (w 0x50c0798a2908c2 0xf4c203410785ca 0x90c00d842d03aa 0xf940d8807d045a) (w 0x2ce4131825f1786 0x11ac083852b0006 0xa401280f308c2 0x35c71e806b015a)) (q (w 0x264200dc2e50286 0x57c06440f398de 0x50403782410486 0xc59c826304be) (w 0x1c1407982ff01b2 0xa4012801b17aa 0x35c71e806b015a 0x6e17182e50286))))) (q (q (q (q (w 0x2d645ad8e3503f1 0x1f8c5788d5918ca 0x58417c40f38e0a 0x99413b806f0346) (w 0x5401280d90006 0x396c11f82470492 0x13e0278140820f 0x1041a8809d00e5)) (q (w 0x42c0af409d8676 0x4e4027809d02ba 0x1bc47889c10676 0xbfc13282771bd2) (w 0x8fc72d81070006 0x99c0798249048e 0xb94171829b0036 0x1ac0568029004a))) (q (q (w 0x50c06b8e3d002a 0x1540278cc88037 0x2bb204ec15f0282 0x18403481a30282) (w 0xa1c04e406180ca 0x50c00a802500c2 0x262c3828e3d01b2 0xa423685b301ae)) (q (w 0xbe2034c01b01d6 0x85c132409d8192 0x27403780c9935e 0x16cc38280690006) (w 0x6c075846d1316 0x6e06b806b0286 0x1a616e846d0b65 0x28ec1ba897b0d7d)))) (q (q (q (w 0x9840fb8267086e 0x7a40d6821714e6 0x16d41738003002a 0x16b41708c0f0862) (w 0x35c71e89530b66 0x16544cc801b00d2 0x2740378027002a 0x17b4246410780d6)) (q (w 0x99c34989970512 0x98437086db1382 0x78c10b8d6514e6 0x72618187048287) (w 0x1040f4856d0286 0x28a43018de90006 0x67c2ca899908c2 0xa6c04e806f002a))) (q (q (w 0x25ec4d3404185ae 0x7dc13384371476 0x1ee20a1ca7304c2 0x1f143e086d30316) (w 0x83410b86ab1266 0xc00a81e90286 0x262c2d587050b6a 0x1bc083829b0082)) (q (w 0x1ac0568027013a 0x266400d80d71c7a 0x293a020c0150b2a 0x122448583d10b4e) (w 0x176c17f819b032a 0x7a403480ad0052 0x18da04ec01b0006 0x2bc46ac8c5312f6)))))))) (q (q (q (q (w 0x2f7468f8c470fc6 0x163c66e8015042e 0x23401b808f0a5e 0x45408b89410342) (w 0x6b416b843108c2 0x7a404e85ad0b56 0x266406d80410006 0x5403580ad0052)) (q (w 0x6c03480d71c7a 0x1d44e48d448083 0x393c1fb8663132e 0x133437086db11b6) (w 0x23c44e083170676 0x37a413380f304ee 0x23e10b81c8811b 0x229a04ec4a51c41))) (q (q (w 0x226443388191896 0xcec65d809d10aa 0x23c44e08317011a 0x99c079827714e6) (w 0xc2a046cde904c2 0x219c40c88a107b6 0x347204ec8550f62 0x393c6c483db0616)) (q (w 0x6a441340db9b62 0x3ce3d4885f1022 0x1ec478809d01b6 0x37a4047808d00de) (w 0x6b416b84311282 0x1ac05685ad0b56 0x7a406b80151c7a 0x11c2035c01b0006)))) (q (q (w 0x122448585a71c7e 0x1ac2ed82ff032a 0x2b4014800303d2 0x26ea035c01b00d2) (w 0x2360b08235009e 0x9840af82170281 0x6a43dc408f9376 0x24cc3e2869d0f7a)) (q (w 0x276037807b0f92 0x23e0308277011d 0x36e33e84611315 0x2340d1809d011d) (w 0xc00a806103d2 0x9406d8c0f00c3 0x364020801b01ae 0x23671e802900d6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,174),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,477896845173195353846318374943),(10,193),(12,128450951049373550557331463),(13,1135040711928217766),(14,109962371203209),(15,136901748523174),(16,133603213303943),(18,1990877),(19,133601133002782),(20,133605831123124),(23,1121528813870031014),(24,1089973376284745897),(28,435805674616520401644369838214),(30,801736952416354442),(32,9298253512116362707100),(33,571981194188769816107741872154),(34,2158003661430264906565246617357488003359393888857611157510),(35,8523238033052277112987),(36,66497856892333821424468114),(38,11879686289),(39,102264984453263),(44,8707921672960839467182),(47,53199119357152700186869899),(48,343045005619268618896747920456612131799186),(52,133605830746263),(53,9298253512116362707097),(57,70729244699776839577755662),(63,1121529362283692178),(65,133603213394070),(69,12322933991431280402446),(70,9298280543062660169908),(72,7084342435913606955041),(73,842271548354289815),(75,62870636662092568835793031),(76,7674696810111240904840),(77,11879653526),(78,5111768917014615960156137508167814),(79,1982578),(80,139104395567134),(81,9335174030110903435477),(82,96218677174407),(83,105563586494497),(84,6368958896100940945220405467365416),(85,842269349196906635),(86,133606166773940),(87,127242468005662085500534803),(88,1657386792527667271),(89,8117414157133615882380),(92,72846193157825370428661928),(93,70730573000521916825854124),(96,869290946961055897),(98,69289822828910869351608530264234631194),(100,8633913992245639692430),(101,96720965439678948256972832),(102,1121528814205984944),(107,1135040711928217769),(113,240188176272882659873069162527),(114,12147957907),(116,101166815060103),(121,601709588337529731969444487182),(123,1072082975572320985181528924174),(125,1022419930287661190),(129,69124744274861408814234298845747216415),(130,9150620974240502358075),(132,37782879903088132489469969),(137,37887480728195765903539943364824760456),(140,623968930305139094139120640014),(142,1368199),(144,1121528813870252205),(145,131953946124400),(146,136901748400263),(152,10551803340134145040398),(153,297137347494716231541116469282),(154,130304208887976),(155,56826413324833400558870668),(156,623995230898675196042659749902),(158,12483526811),(159,3579082724898160984081),(162,2292177233700854618177848735948814),(163,11208376458),(164,1139547611231699154),(165,8412557572458780344335),(166,1012654900665982928595003195398),(167,279807093676091713846755196942),(168,136347495440417),(169,1032515439619671655611281924127),(170,1121523314097250473),(177,111225787599529900205940815),(179,11812552719),(184,76473745663681218024734920),(185,106693237896980102620905498),(186,594269253753459172555980325003),(189,12886147105),(190,129206643695786),(194,264946977058585738679398121486),(195,1040428282691068039),(196,85771571437601),(198,1121529912375287977),(199,10201727009),(200,96768768565387),(202,16711565465),(204,76473450479740094021795985),(206,32040223802813787805122570),(210,161635054714919),(212,601676641603635984366515249166),(214,91819019944070),(215,94018043199622),(216,98416089710726),(217,124804368777350),(226,14905419600110310195234),(227,92918531571846),(229,99515601338502),(236,66497856833785376934101137),(237,194620672491619),(239,792729753027223687),(240,10552375365456609140758),(241,52896887902249042893193350),(243,139104597278893),(246,10551893412126692392977),(248,1035923583082487942),(249,132506923163821),(252,4928935048016985983930494062166047),(254,1121530462130905259),(255,9335174029561080225960),(259,1121505720770281623),(261,626455997006279912467534585884),(263,127008761045127),(264,500915584819723041118006952914951292125218),(269,127008760971415),(276,571966081251154743316013768764),(277,8892389114799929794740),(278,1053944578930204810),(280,240188176272918688670088126495),(281,972892978300444807),(284,212523165492200682788326650029407069528578917757329434),(294,1139543208419590174),(302,1121523863920246935),(310,864774151382057024),(317,96218407903247),(321,3925099955102126352651086023681452453753258012),(326,133606166454407),(327,127008761233583),(329,16174686377),(330,29319845686888028120154144),(335,1378164161628233746),(340,1094478076094685318),(341,8634103149477773050028),(344,72846193189350567685996710),(345,1089973376486105234),(347,15503655062),(348,60154584807748857885839356254906302490),(350,1040455770481967273),(351,114859759342597481028821024),(352,1139544860908789941),(355,129204428840975),(356,16980418674),(360,129204697268392),(362,16643940382),(374,1139547609688113333),(375,837728359865212986),(379,11611070602),(380,73451099032688680804483086),(384,869298093920813089),(386,8412557569709195894923),(387,869290946692645017),(388,16912195614),(390,1058456975657246874),(392,1139531664554606765),(393,53199119357155448965939336),(394,14832722058),(395,5111642645315670244126901104017424),(399,9335169526511208628397),(401,1085494515534741673),(407,8412526041763293757582),(411,123314123386405014953541657),(413,623979815101798849317039243294),(414,9335174030107950293146),(415,309512515282083774287235506190),(416,1441278878714134560),(417,601695078755344228793270403103),(419,37783396411922195417628697),(421,72846451628415734097707150),(422,5111768931521947205981473100521486),(423,136903694655654),(424,10552375365456609140750),(430,2292167328366708820805541968470033),(435,16107307089),(438,1085495065290580110),(439,86745961873338721238253594),(453,12349513875),(457,14794739153262386675778),(465,11811512335),(467,1139543211641249949),(468,1468229558448218118),(470,76473745654651475627057297),(475,57491443542417847953778846112267059206),(477,5050916748228279694518374927654944),(480,1035926881885814899),(481,475421870977296535680889659425),(482,12986944727088460570656),(485,1085470876840091821),(486,136901010251945),(487,72846193189350567685963915),(495,4549806655356813774617112663118893514687528970),(500,1139513522008703133),(501,1058442131310518414),(502,517249969260297448407461202620828797698114),(504,1950185636607000608),(506,133604757184693),(507,136355147202666),(511,435806883542358030672054009992),(529,12987016787981905428497),(531,1085492868750647441),(535,710652844971044110869247524896),(537,1589821252104175642),(546,1085494517749383337),(548,70729023338844656528252942),(550,8855491099958440099870),(553,136904768463029),(556,100953866267494516076961806),(557,12987016787981637378080),(561,1040455770481967239),(578,8412584595705812050080),(581,136905372663977),(582,136354878455872),(601,14027415695),(605,16913244316),(609,8412584596254762442891),(610,6936818041062713122950),(616,1085464828585426960),(618,16242262243),(621,15705358563),(622,16242229475),(624,3579064710499651502097),(633,8892393620597372199057),(636,109412398870107956041179215),(650,136905506881717),(651,13282196222757367775272),(660,1085496716772614289),(683,277331515939597768003812868140),(684,307042076882487431396084695084),(694,101164868780166),(696,626472924366164552817562976456),(705,12765628834750780792858),(714,12886179873),(734,13724918087124272185396),(735,13724936103172250435636),(741,9335151509361906786461),(745,9335156008563756302517),(746,9150688575525389566132),(749,1135043461982617780),(756,443220316574990212290379595807),(784,14351864145614343323654),(789,14942159955973048975366),(790,15089733908562725388294),(791,15089887040847405711394),(792,309519165923712737481087778833),(794,3547451),(796,131947905630289),(798,3350797),(799,3481873),(800,3547409),(801,14499591248083033849922),(803,3350805),(805,3449113),(809,3416349),(812,3023135),(816,3514655),(817,3547423),(820,3187043),(821,3187015),(822,1058448728716075162),(823,3350823),(827,3350833),(832,3416379),(835,3350845),(836,80273610948709),(841,3547457),(842,15571148998),(845,14942313105852063088706),(847,1035908187906162790),(855,127005942481071),(856,3023183),(858,3481935),(859,3514703),(864,1116972981198831736),(865,127558852591785),(878,34156139369260889183739936),(887,3416427),(896,7969714102104837218440),(898,1026919683100868776),(901,3416435),(903,1589806406348177440),(905,1121528812594897041),(906,1117024664621359272),(909,131947905556510),(916,1630397080533745738),(938,810742502202212376),(954,24181431311140196295327758),(961,810742502202245148),(969,23879015370781403396653070),(985,139104932790453),(986,1121528814205984976),(990,864771402066083904),(1003,123617277192009961460531234),(1007,9187573055923462799573),(1009,1135006073687965820),(1016,34155991763780352463994912),(1022,29319845686869884500394006),(1023,1139547609419415733),(1113,12322934001327489499206),(1115,3383583),(1117,1117019161626460249),(1120,10551947470165694996502),(1121,86447346525242053827764246),(1122,1139547609687883957),(1123,1292568830941724704),(1125,125358889861273),(1126,12986944725439260139551),(1128,138544975421470),(1129,3383611),(1133,136355549855856),(1135,97867877638294),(1136,129360597014754399646646298),(1138,1508768004556062768),(1139,1058448728514674830),(1140,1080949679992873053),(1141,455589439917763151975300726815),(1142,10551947470165694996494),(1144,12886081569),(1146,129207850967130),(1149,1062978716488294539),(1150,139104596893867),(1152,1121523315976298665),(1154,127558852821167),(1155,1121528813870399663),(1156,8338793078423387160640),(1157,136904768422041),(1159,1139543212648317130),(1160,19647258394216945615552526),(1161,127005405601962),(1165,3514721),(1166,2892097),(1167,1445708812874547232),(1170,1292586425543950368),(1172,3383643),(1173,2892123),(1179,68915892971990466314748043),(1181,1139516820342284448),(1182,127005539819670),(1183,3416445),(1184,136905573728409),(1187,14315123807345938333762),(1189,6936818046561680728198),(1196,1058448728581857449),(1198,136355683762240),(1200,1139547611231699122),(1201,1094504467595583658),(1202,127005405601934),(1203,3383631),(1206,3416411),(1209,1085494517078286505),(1211,127558852591791),(1212,127005338452110),(1213,1134992872366907451),(1216,139101979648157),(1220,134706416558269),(1224,9150670557827942449320),(1227,3481969),(1228,16912711773),(1229,129206173802669),(1230,3383659),(1239,8633913992245169733770),(1241,129207784136843),(1243,1139543212648267957),(1245,103915594293390),(1248,131951059804241),(1250,76171477315273469722001586),(1254,309514329630138468605683433504),(1256,7084401006900703273116),(1258,1116998273120706712),(1259,9298275989428407902297),(1266,106115020226720),(1267,133603213492374),(1268,133603213525146),(1271,846779546028187787),(1272,102815746965565),(1273,4464548965583463874585),(1274,136905573867689),(1277,10551893412126692425745),(1278,133605831098555),(1286,122407096840658888262115334),(1288,1121528813870252208),(1293,11806208973589042167833),(1294,102816485294234),(1295,130303873360038),(1297,29319698112917294823981070),(1301,104576695564622343550132250),(1304,134156727894203),(1305,309517654397557380915957006361),(1306,1585381974309830688),(1307,29319698112917294823981078),(1308,13577312604388730871887),(1309,85765866643483),(1311,9298212923638247186507),(1312,132506655146153),(1313,837770697841623155),(1316,102816485187738),(1319,8486475166888049688710),(1321,1139539913106366621),(1324,129758144512204),(1328,1085463728873414798),(1329,9335142504913780211913),(1332,127008761127081),(1334,136904701657257),(1336,1121530463808970968),(1340,1139547611231781084),(1341,14161477779),(1342,133603213639846),(1343,1121531011953737878),(1346,136905506832565),(1349,9298194897145512566875),(1352,3579082724901046706193),(1353,1085463728604979342),(1354,846779546632339602),(1355,24181431293125797785845774),(1361,24181431311140196295327761),(1366,29319845736440270149992480),(1369,29319698112943136232964110),(1371,34156139261164601313984526),(1373,106115020071065),(1374,1139540462862213293),(1376,1089973375546343570),(1380,1139543212648317132),(1383,1085496718383227025),(1385,34155991687204313848217632),(1388,132506655146185),(1392,103366643761299),(1393,8855301948225745174700),(1396,1139536064882999453),(1399,10551947455322220896270),(1400,837768498281513018),(1401,114912589840528),(1402,98416425255046),(1403,623997044361407791257462661287),(1404,127005942472854),(1405,136904701657289),(1407,136904500256972),(1408,623997044361412295409798979800),(1411,136904701575337),(1414,1139539913106604205),(1415,9335119983616638746824),(1417,11806479192865622130720),(1418,11806479192865622065184),(1422,12550717587),(1425,623997044324487282614945054891),(1428,1121528813870399654),(1430,129207784546474),(1431,56220363783318729667117082),(1432,13577312602188029493265),(1433,34155733468823776722681870),(1434,106114214731921),(1436,96768768655499),(1437,12322934001327489499150),(1447,8412526042313250930856),(1450,846779546095444141),(1451,56826413414915840278855710),(1452,98967590600734),(1453,864790096045736000),(1455,864749957629435968),(1456,102816283992218),(1457,1094503917638443174),(1458,102816753819818),(1459,101716571013289),(1460,6862977020473640075402),(1462,1139539913509036205),(1465,9150287705671201398812),(1466,1116976276981891161),(1467,101716973633686),(1470,842270998598623371),(1471,12322906976431257542726),(1472,12322906976431257542670),(1473,11946811527),(1474,11812552846),(1478,1058470170803527855),(1481,1040455770549117063),(1482,96768768532615),(1483,139104060121269),(1484,101166882349222),(1488,12987016787981905813536),(1489,1053944579802652841),(1496,626464157735231702525732356240),(1499,8929061897423448850567),(1504,1134986279256858705),(1505,8744810635517526139046),(1509,11812520075),(1516,12349202567),(1518,601696894136758918143689146432),(1520,9187577558970179903638),(1524,9334921799940508549150),(1525,96218475806858),(1527,79172421288017),(1528,136904768397462),(1529,9298240006267967250602),(1531,1116991675178483832),(1532,13355924648408021327914),(1533,85772310077578),(1534,1058442681200779430),(1536,869298093920878737),(1537,12349489305),(1541,124806650757288),(1542,1026923531391565992),(1543,1026919682631073959),(1548,1012654900665982928595003260938),(1549,8412557564211637756058),(1555,18777373889419200718953653516160606242),(1557,1040427732599791755),(1562,127005942497455),(1563,8523422685585539956886),(1564,16644980814),(1565,133606165790750),(1566,9298280542513306992820),(1567,136905372786839),(1568,8375664084311025746090),(1569,136904432885932),(1570,7084391982655930638369),(1572,96218610081942),(1573,2292167328366708793777896890294289),(1574,846779546028318867),(1575,1026919682631098536),(1577,98967590600782),(1579,264946977058585753522872246294),(1584,96218407903275),(1586,98967590600800),(1588,16643940448),(1591,1067481767030948006),(1593,1035926881885814886),(1597,94911671576630870917136428),(1599,869297544030847121),(1600,130307631472813),(1604,15237519564973598654478),(1606,1058442681200550027),(1609,252561531298705554139634548742),(1610,96768768655375),(1611,11584825526706189361181),(1612,1139547611231649980),(1619,1062978718233125037),(1620,129206173704365),(1621,101166882349225),(1626,1085497264984948905),(1629,1135043453593067613),(1631,8412557569709464420502),(1632,1026921882191233192),(1633,130304678666394),(1634,12550774955),(1637,14020088509750865256508),(1639,1121528813870096557),(1642,106394770402076797124223008),(1643,1121528812326428817),(1645,842269349196734606),(1647,96218610016398),(1648,96218610057358),(1650,846779544618745990),(1652,1080992561818869838),(1656,264946674384368444856428871694),(1657,1134986277444886544),(1660,8412557569709464420508),(1662,1089998115900424361),(1663,1121528813870317752),(1665,10470252679),(1668,8707655931444491026493),(1669,1139547609419432105),(1671,131956831314032),(1673,16308936857),(1674,2914887322415409610766),(1676,8670811988940354109574),(1678,16644882462),(1679,1080962878159519856),(1681,594245071879327059109264850984),(1684,9187573050975391776947),(1685,105563586043937),(1687,104576031436796394391986205),(1690,1026919682966642856),(1692,1139547610426065065),(1694,3579078221848289452046),(1695,837755296490446875),(1699,869297544567718041),(1702,10470162465),(1704,846779546229506194),(1707,105563317608481),(1708,98967590600794),(1709,12322861933837510909966),(1710,702640713217318928),(1712,1116976276981882958),(1713,9150422813660022513722),(1716,810742502202146832),(1717,76170001260458759630487658),(1718,1135009369000501275),(1720,9150666008039900520529),(1721,106394622792095407274688544),(1723,8855139800492855271457),(1724,1089975026156241062),(1732,136354878406714),(1733,15234949258),(1739,136349106462736),(1743,16644980966),(1744,1089998118584795305),(1746,16242229326),(1750,127008761061545),(1752,16644882522),(1755,136354878062608),(1757,102816350814342),(1762,12987070831177367224352),(1763,138553901154425),(1769,10552181674940316254239),(1774,1022413884181758103),(1780,16644882528),(1783,12550865043),(1785,68915671633582329186009230),(1789,16308961427),(1793,1089987120783999126),(1795,4462655056206179551408873255616652),(1796,56825306493165181198278796),(1802,7084207325725359611937),(1804,1117019163975827610),(1808,15436030042),(1810,73448848264191063148847242),(1812,132502896591017),(1814,133605830647955),(1816,58035080944080237218766879),(1819,1032515439619671655611617468447),(1821,133605830836371),(1822,16309305491),(1823,128108541304966),(1828,7379593943677947527302),(1831,16644882510),(1837,16174686381),(1839,16174686353),(1846,940906974040006873023993561147)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1968083 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d6c5fb8335068d 0x1f8c3aa8af11ab2 0x3640468de900c2 0xa4012804100d6) (w 0x35c00a8e3d015a 0xc140a340418036 0x340c5be81f080c3 0x13bc60780610276)) (q (w 0x10451882ad0106 0x38f406b801b00d2 0x38b4027401b815a 0x1c00580808083) (w 0x36405a8e3a80c3 0x20e51f886680d7 0x15ac72d8a791321 0x6c0568025039a))) (q (q (w 0x23e0978db0811b 0x164c164808d0555 0xc3c66040b58036 0x3ac17240d7802a) (w 0x35e607870501ae 0x6c16480b50526 0x1c1205ac08d0b26 0x25842e0817113ea)) (q (w 0xa4012808d016a 0x2362c9801b0592 0x362468e88eb1b61 0x9f4133818f091a) (w 0x5400180bb1746 0x3ac62440b5839a 0x4146c440d98006 0x9f40d18bb1091a)))) (q (q (q (w 0x2d419680030176 0x6c16480ad004a 0x1ac0e680150b26 0x342a05ac02901b2) (w 0x2d40a480bb88c2 0x93c38240b58036 0x36e4b08c9914f2 0x1cc1a88a3b06dd)) (q (w 0x97c03780690892 0x1654001844d04c2 0xcb41b282470482 0x23c4704107802a) (w 0x2e84141845a811f 0x210c43088651676 0x23b4098885710be 0x23c33086b71236))) (q (q (w 0x5bc0ae8594822f 0x207c0a2881c8263 0x45c4148821104e 0x10468e8d890262) (w 0x45e5c2801500de 0x187412581351709 0x36c06b808d020e 0x6c16480b5004a)) (q (w 0x57c17c413b8b26 0x1874128802900d6 0x36c06b808d020e 0x6c16480b5004a) (w 0x1ae020806f0b26 0x4bc7278cf107ed 0x169c23883a11b62 0x574086810b1806))))) (q (q (q (q (w 0x540988d1d02be 0x414039410d804a 0x3624098806b021a 0x5403780411a3a) (w 0x94412581170c36 0x35c083861d026a 0x164c16480b501b6 0x2b400d8607011a)) (q (w 0x31ba020c13b004a 0x1874125804100d2 0x2d406d80d7020e 0x164c00d82c9004a) (w 0x5444164041811a 0x1ae1158ac880d3 0x23603780dd19c1 0x198c6e940b58006))) (q (q (w 0xc37080dd19c2 0x4bc45d84cf146e 0x347471085df0836 0x355c46d8d891c9e) (w 0x28da06bc0151bd2 0x2d620d814f016a 0x15fc50d83c5184d 0x22dc4cb868b0daa)) (q (w 0x23b2082c41b0cbe 0xc08288c3011a 0x4bc1d980b508ee 0x20b4452876d073e) (w 0x225c41f888910ca 0x1f743d78853102e 0x3646f48d5701ae 0x29642a5856505a2)))) (q (q (q (w 0x3382035c01500d6 0x3bc24785a70466 0xb440e380d91706 0x150c02c824107c2) (w 0x2cb42b1861d0c2e 0x9471e806b072a 0xb2402080ad0052 0x36a014c01b0b26)) (q (w 0x9401481490176 0xa62c9801b0592 0x106c3ba40419462 0x169c46f89e680b3) (w 0x106014846d0082 0x10602089fd0051 0x1c1462783e919f1 0x1ac156831080d7))) (q (q (w 0x6c16480290082 0x2a8a00dc0250b26 0x2114438874117de 0x211443783db0f42) (w 0x2a8c679402990ae 0x10cc26640418612 0x11c2020c3db0082 0x16bc1d885db14fe)) (q (w 0x2fec21d83950732 0x340c02b81b307c6 0x136419283531336 0x2d840128311043a) (w 0x15e00d8c0b055a 0x2d8414680fb008d 0x15c26d8c0b055a 0x120c4e240478036)))))) (q (q (q (q (q (w 0xe8c5fc405788c2 0x1b544b3899d1ab6 0x1cbc1ed841d099a 0x1e743cf8c3b0612) (w 0x32641278a7880d7 0x21541a1881c811b 0x18c417740ad8f3a 0x4e4079854d156e)) (q (w 0x2b44e0831700ea 0x4bc01440b591e2 0x102014c8571012 0x200440f8827025e) (w 0x10445040bb91e2 0x2ec05a88671ada 0x23c405680291382 0x1e8438d833a8053))) (q (q (w 0x9e413b88f10052 0x1ac3d0402984ce 0x201471b881c8083 0x1d044e0831680d7) (w 0x35b40418058816b 0x13e4035405990aa 0x2e8436a86d7133a 0x2ee4038811094a)) (q (w 0xc3578c811579 0x21d42ef886d01af 0x136a06dc08d13aa 0x2344ea80ef81ae) (w 0x129c11840f3804a 0x294c24683d50f0a 0x3bc04684d9161a 0x2344ea847d0bbe)))) (q (q (q (w 0x35c207dc02501b6 0x91c11880e3063e 0xf543c6861d094e 0x13645868a530aca) (w 0x275407d882d01de 0x36e01280db011a 0x275406d80d71b11 0x388206dc025011a)) (q (w 0x275406d886501ae 0x347206dc025011a 0x2344ea80db01ae 0x13643b240d7804a) (w 0x35c3b680f30bbe 0xb1a046c025011a 0x1dbc0d481f904ce 0x1d843ad875f0eb2))) (q (q (w 0xc13b874e81af 0x106c6b540db80ea 0x36c3ba84131782 0x36e133812f03f2) (w 0x27ec00182770e81 0x21dc58a868b116e 0x36e133812f01b6 0x7cc13b8a910169)) (q (w 0x20844178003094a 0x99c65483d501b6 0x2e841a640db8a66 0x20bc00184a503e6) (w 0x156408240e39042 0x116c5d0847b08ee 0xa077c8b70daa 0x3bc09c80f383e6))))) (q (q (q (q (w 0x8bc0d487e1111a 0x23b40978d150a66 0xec0ce40ef858e 0xc6401dc1f51b16) (w 0xcd458a833f11c2 0x286c077886910ee 0x1a0434586d501c6 0x23b432d88b70cc2)) (q (w 0x14cc11780db058e 0x5ec04684db01ae 0x3e40b440e3825e 0x196c36b84cb06e2) (w 0x1ac25283350d1a 0x38c4228855103a 0x23426d80d7025e 0x14a439b406b82f6))) (q (q (w 0x2e84209841d1026 0x9bc2c040e3899a 0x283420781c509ea 0x1cda077c0e102ca) (w 0x7b407dc2c704ee 0x3ec0b5410582da 0x106c08280ef027e 0xafc00181f31026)) (q (w 0x198c4b38997127e 0x1b5436d86d70d26 0x203c25280e30dc2 0x200c40588191002) (w 0x1ac40488050f6e 0x23426d80d7045e 0x13439f406b82f6 0x5ac4fd804d858e)))) (q (q (q (w 0x286c01d8b1481c7 0x1a2c47083191626 0x196c45b86610d02 0x136c299822f01c6) (w 0xee19a884310b2 0x18bc25684ab07bd 0x2c5417381f5085e 0x1ad43458b131436)) (q (w 0x38e19a865f116e 0xb1c31580e102d9 0x2c540fa8267038a 0x31ea077c22f1626) (w 0x18ac339867b053e 0x13207dc16d01c2 0x234c07d404d80ea 0x14cc11780ef0d16))) (q (q (w 0x11ec02240ef866a 0x1f0c430863908b6 0x3cc42188591066 0x1a2c34889671236) (w 0x5b407080ef1436 0x49c09580e3009a 0x23d442e88650076 0x210c4338807103e)) (q (w 0x215c3e1883310b2 0x14cc117859300d6 0x5ec04684db01ae 0xf542218aac8077) (w 0x83438885470b7a 0xcea022c0a90c5e 0x180c239804503ea 0x183417385b50a96))))))) (q (q (q (q (q (q (w 0x24fc58982bf0c16 0x1b8436b86930c6a 0x1e7c3d18791099a 0x1e5c3cc87b1066a) (w 0x14a439740458f5e 0x114209871b083a 0x1e643a9833513e6 0x1e843d883090f2e)) (q (w 0x164c26d803b0f3a 0xee046817b045e 0x27cc3d583bb0f5d 0x1d4c61d83350452) (w 0x1ec418487970f32 0x5ec3ce879f0f42 0x54c0818002808b 0x13619a83bb10ca))) (q (q (w 0x99c03789650005 0x1c9a035c1f90352 0x1340358e6d07e2 0x32540c2404d866a) (w 0xc09781eb0052 0x13440f881d104e 0xf417385e8809b 0x2ce412f8b99041a)) (q (w 0x1f7a035c1eb0052 0xa054c7130902 0x134252881f00d6 0x204c0548736809b) (w 0x204440b80bb0212 0x134c0268807100a 0x164453404d89b2 0xa413180cd00de)))) (q (q (q (w 0x22b40018c8103d6 0x1aba026c4d9009a 0x178c4ea80030052 0x11426c817b009a) (w 0x7ac0148ddc809b 0x4bc19a80030086 0x215c43b88091042 0xec26c8045009a)) (q (w 0x112201dc17b011a 0x4440af80730232 0x1f409884710082 0x8341218241075e) (w 0xa459c825f0362 0xabc037804f0c2e 0x2be406485a50b52 0x136464081eb127a))) (q (q (w 0x3ac00184d3004a 0x15c1cb8a4e8053 0xabc2d781950bb6 0xec01480eb0876) (w 0x6c6058047002a 0x19844768db08083 0x1360758195011e 0x2704476840f1085)) (q (w 0x37a41d086610d6e 0xb5c4a08471011e 0x232c02685a50b52 0x6cc04e88fb0ace) (w 0x9840f4806f0082 0x7cc07584e904be 0xc01484db0432 0x6c60580150076))))) (q (q (q (q (w 0x3224430404d808e 0x36c345807510ae 0x2b41b980b507aa 0x1341338ca904ee) (w 0xc01484db03e6 0x302c02380150076 0x16945f0404d8036 0x3ac001819505fe)) (q (w 0x13619a804c809f 0x1a44568817105a 0x136c0f9804f0f5e 0x5401d80030052) (w 0x15e00d8c0b008e 0x13c246804d1b11 0xc01484db03e6 0x302c02380150076))) (q (q (w 0x9dc646404d8036 0x1eac138872e80b3 0x371a035c33b0f32 0x23c44e0806b009a) (w 0xc01484db03e6 0x302c02380150076 0x97a02bc0570036 0x15c13b805917d6)) (q (w 0x13c10c82af1bd2 0xc01484db03e6 0x6c60580150076 0x13443b404f808e) (w 0x16447880570f42 0x13c5c180410366 0xec01484db0006 0x6c6058047002a)))) (q (q (q (w 0x43c08580988083 0x12cc0d680810186 0xb9412389bb11f6 0x4f430e82e11706) (w 0x294c2b285a50b46 0x136c02081e7161a 0xec00180eb0052 0x946058047002a)) (q (w 0x389412f40298036 0x77466f8d8b05ca 0xee014827d0036 0x1c02020c27d03bd) (w 0x12040c640479196 0x9f4646803a809b 0x27d4587403b8052 0x942e08a79009a))) (q (q (w 0x136014801b09d2 0x7744ac820314f9 0x21c41ae8808809f 0x2114410886d0e82) (w 0x15e47887a110ae 0x138444c804d1175 0x4bc00d84d91896 0x21540268e4e80b3)) (q (w 0x6c26c89cd00b2 0x814694404d84e2 0x73462183cd05be 0x13468e405983ba) (w 0x6c26c8db11b6e 0x6c26c88db11e2 0x1642468d8906ce 0xa406c804f00ae)))))) (q (q (q (q (q (w 0xee01d801b09b2 0x38a45cc85411969 0xa401d827f03ba 0xaaa01dc0030036) (w 0x734274809b13ce 0x6c01d84db03ca 0x8145e5404d8052 0x1342378d8b0a0a)) (q (w 0xec26d802903ca 0x1194302401b8036 0x129442a402982aa 0x6e00a801a8077) (w 0x24f4167846d0b5d 0xc00d82a5186a 0x21d42ef886d009b 0x16bc2308514809f))) (q (q (w 0xa94027801b0b8a 0x1240ad404f8036 0xee01d88428093 0xb2c172811d0551) (w 0x6c152846d05c2 0xdd448e8d7280af 0x72c6468267050a 0x344c0bd80031706)) (q (w 0x16b426d82e70876 0xa9423682e1059e 0x5400d84610a2a 0x2a2c47a4059809e) (w 0x32ec035c4db0bbe 0xb2c30d85ad00b2 0xa9423682e1059e 0x6c2308515004a)))) (q (q (q (w 0x145400a848d009e 0x13402cc01b08c2 0x1160228d1c80e7 0x15c02480730345) (w 0xb3421d8d13002a 0xa9423682e10596 0x5ca02bc0250036 0x3354246897b1476)) (q (w 0x354402680591b12 0xb2c30d8057004e 0x10ec28a82e1059e 0x13c012846108da) (w 0x6c689817b054a 0x198c0f04027802a 0x68c66a80490dc2 0x47c062404982f6))) (q (q (w 0x2dcc5ba8d6313ae 0x196c45b86d50996 0x155a02bc99903c2 0x18241c284410672) (w 0x126466583c518ae 0x358c6b089d70af2 0x132c6b983bd16ea 0x196c49f896d0ffa)) (q (w 0x1660b488b70daa 0x16465d804d00d5 0x15c02e815f0236 0x3746c580450092) (w 0x17246fd82e1152a 0x16cc2da82cf05a6 0x9c1fa85af150a 0x541528d1302f6))))) (q (q (q (q (w 0x6e012801b009e 0x1522012c27f0171 0x15b2013c543026a 0x11617880e501d2) (w 0x8e2024c22502e9 0x9fc655404d877a 0x9dc13e8b58809f 0x1f4019831280af)) (q (w 0x1662f087a68067 0x34fa035c0530629 0x79400f40739476 0x23e1048504811b) (w 0x132a04cc2cf0581 0xdcc1b884cd009a 0x22dc329868b0daa 0x367a026c3330cb6))) (q (q (w 0xff4508409d8036 0x10d464940a9819a 0x160c24b8017007e 0x259c4948b810816) (w 0x824606401787b6 0xfe27582e305ca 0x3422056c007176d 0x2d61ba837104ce)) (q (w 0x7a410a827904bd 0x303c6058b288173 0x1bc12c84588177 0x3163588b308187) (w 0x69c0d58bf90fa1 0x1ed412a817c8193 0x24f2054c55f0152 0x53419b40d78586)))) (q (q (q (w 0x38e28c8b2281b7 0x39610281fb0a09 0x2d6a077c2471881 0xc8c13c8c3516ca) (w 0x97c00a88230562 0x3bc19240f383d6 0x3be0f5825f186a 0x1414206850911c9)) (q (w 0xf5439c8023083e 0x91c65482771296 0x1bc4118203181a 0x207412f826711ce) (w 0x88c079882903d6 0x7c4ae40f3802a 0x540f582ad01e6 0x2944d987bc81e7))) (q (q (w 0x24f433680ef016e 0x29600a822301e6 0xa642c2846f12ed 0x24f400a85471952) (w 0x30d45b381eb04be 0x2de4bc805300f6 0x2cc4077c5090185 0x5405b87bc81e7)) (q (w 0xf205bc93d01da 0x2e0c05b822503d6 0x2e4c1048bdc816f 0x7ac00a86af04be) (w 0x2d6c125896281f7 0xa9407d82051a6a 0x544118b6309b2 0x257207dc0b703d6)))))))) (q (q (q (q (q (q (q (w 0x2f6457a8049005e 0x1c1415182c31582 0x3ec05b81eb1046 0xaca081c015014a) (w 0x40c0e9827700c2 0x3ec01880b712f2 0x9b45604103814a 0x40c1128d350546)) (q (w 0x7ac00a88230062 0x29607d80b7014a 0x86438282fd12b9 0x294357825f0586) (w 0x7ac41180b701f6 0x1042052c0150fce 0x294413881d16be 0x543f3828f0742))) (q (q (w 0x1bfc0b1882e816f 0x2dc4b386191042 0x17742fc8909103a 0x2f0c116824112ba) (w 0x1bc12b80510d5e 0x27c41381eb09e2 0x29426a89050a12 0x81a028c0150fce)) (q (w 0x29426a828f03d6 0x7b205bc0150fce 0x2dc4ae40fb82f2 0x26bc69a800b1582) (w 0x208c6d0805104c6 0x1f9c05284d503d6 0x36b45ca4051802a 0xc84606803f098a)))) (q (q (q (w 0x208c0288215063a 0x29426a890503d6 0x257201fc0150fce 0x2ce401e4051802a) (w 0x7ac41182f31a6a 0x135401f8c3514d2 0x14400a87e7014a 0x1ce4062808a807f)) (q (w 0x1ef403d808b903a 0x1442f1890901da 0xe84482850909e2 0x29426a8463051e) (w 0x97c133897900de 0x543f381eb007e 0x9dc045882880a3 0x24f41618b5b004a))) (q (q (w 0x1bc133805115f2 0xfc4bc825f057a 0x241414785090742 0x1f9c0f5882309aa) (w 0x9600d8015014a 0x251a01fc5dd0ed9 0x1ffa028c4a10946 0x25e46cf408b95fe)) (q (w 0x30ac04e40a593d2 0xd9c0bf8ad2816f 0xac43a68509114a 0x1f428287af05ce) (w 0x1b040118bd91706 0x9412f8267163a 0x274445897903d6 0x252a05bc0b70047))))) (q (q (q (q (w 0x26c57c8bf7048e 0x265c35a80f2818b 0x31406e816d0cbe 0xf3c15088a5083e) (w 0x1bc0f580051116 0x1ec3a6817f04ce 0x97c19580250f5e 0x2dc42980a503d6)) (q (w 0x1605b8e190046 0x1ec36040238446 0x95c5c940a580fa 0x146cf8221035e) (w 0x6ba011c02309aa 0x8c00282210042 0x2c72010c08500c2 0x1d34052800504b6))) (q (q (w 0x6c04f40058042 0x8601288248037 0x9dc13e8e3100ad 0x9f413b832e8047) (w 0x107449281ec80af 0x27e2c984d480c3 0x2c02052c59309b9 0x164c53140b78b26)) (q (w 0x3b62c98ac0818b 0x1752079c5931311 0x164c57b41038b26 0x41e2c98d9e820b) (w 0x30e2084c5931b49 0x164c6bc410b8b26 0x43e2c98cfc821b 0xc2088c5931c05)))) (q (q (q (w 0x164c61e40318b26 0x1fe2c9807e822f 0xae2056c5930159 0x15a42e9411987b6) (w 0x4760eb861d0c36 0x572093c25b0079 0x7fa059c0b30282 0x351c67c412b839e)) (q (w 0x13ca09acb3518fe 0x15ac1d685250852 0xd8418080028273 0x4f61838b588277) (w 0x5ea053c015014d 0x3192053c0a70276 0x300449d830706b6 0x4ee0b781770fde))) (q (q (w 0x5bc09d820b0005 0x24ec1838be88277 0x165409d80031802 0x29e6a680a702de) (w 0x2ea09dc2851421 0x9e467f8a71059e 0x1ac30e414184fe 0x1b41ca801c8287)) (q (w 0x98c0f1803907fe 0x7c087401d830e 0xe614b8ae303f6 0x13ac27489050781) (w 0xc0eb81d503a2 0x43e261806d8036 0x232a0a2c06d073d 0x1b4007414780da)))))) (q (q (q (q (q (w 0x36036800c801f 0x2da004c06d0011 0x1b457f40b780da 0x53603685708293) (w 0x1c120a7c06d15d1 0x1b45a7415180da 0x5560368c0c82a7 0x30da0adc06d1835)) (q (w 0x1b465f415d80da 0x586036819882bf 0x37ca0b1c06d189d 0x1b449b417180da) (w 0x5d6036830482e7 0x52a0bbc06d0695 0x1b4213414b80da 0x44e036811282f3))) (q (q (w 0x12120bec06d065d 0x1b469a417f80da 0x2ee03680ba830b 0x22a02bc06d00ad) (w 0x1b409a408b80da 0x11e0368046826b 0x4f2036c06d0281 0x3060cb80c11576)) (q (w 0x325a09ec561194d 0x178441b41418666 0x31842c041878036 0x259c37786ff0a7a) (w 0x20c4459841b0d66 0x177441f8b291076 0x20d41c383830702 0x27c482850903d6)))) (q (q (q (w 0x61c3f4801b0a66 0xdd413d816c8317 0x1cea0c6c6930cc6 0x63e037883b1526) (w 0x20c420888b300ea 0x20d41c183810d72 0x61c3f481eb0f36 0x22cc20e818e832b)) (q (w 0xe0c1c0840b0822 0x4cc20d8580831f 0xcc41ba82b51076 0x99c0c28a9306e6) (w 0x98c39d88030062 0x1bc03a897911ce 0x1e6c0c183890f7e 0x62c41c84f11036))) (q (q (w 0x259c37f81950d26 0x61c0f5818f0bba 0x6c00a88350fd2 0x5441338bfc831f) (w 0xb9c16182fd06ea 0x5b406e893d15f2 0x6c2ee883f031e 0x5440d879b0306)) (q (w 0x61c3f481eb106a 0x198c349818b1072 0x38220c3c831032a 0x82025c0550096) (w 0x5aa010c01b0bc2 0x306202ac077025a 0x15a0c5c18701be 0x63e0378167143a))))) (q (q (q (q (w 0x65629082fd022d 0x204a0cbc8c702d5 0x24c4f841238246 0x1a2c16f82e306e6) (w 0x5ac0cb88b705ce 0x239c12f806f04ce 0x24e0f580250446 0x64e0c9870f0845)) (q (w 0x820ccc1230ff1 0x2d635c8693016a 0xa4405d84531189 0x66e0908a110a32) (w 0x58a09dc13b0005 0xc0c78cdb19be 0x18c703418f80de 0x52424084b506ae))) (q (q (w 0x1a7c1008605022e 0xbf4092801f1bde 0x56a031ca4901b2 0x29240318c73198a) (w 0x4bc08f880f0f0a 0x46c08387a710ba 0x49628f869480c7 0x6764748d770995)) (q (w 0x686252891f1625 0x68e0b480550315 0xe4a0d3c1870c59 0x61c34d41a9830e) (w 0x6b60c389468357 0x18820d7c1870c85 0x61c2ac41b1830e 0x71e0c383ec8367)))) (q (q (q (w 0x1320e4c187066d 0x61c00b404d830e 0x1460c38050802f 0x18206dc18701b5) (w 0x128c0e440618302 0x9720c0c8cd099a 0x1e4a0c3cbf105e6 0xba041c0831ada)) (q (w 0x2fcc12f402f83d6 0x66609781988397 0x1aec03880770849 0x128c02881af0362) (w 0x1f41e140718942 0x25c02e8e1480fb 0x34ac6ab816f012a 0x9a03ec8f100fa))) (q (q (w 0x46c0b540279816 0x127c30e8308812f 0x1074268871a83a3 0x33840be41d58f3a) (w 0x25dc061846f030e 0x1e9c3d780150072 0x1fc42f085dd0a12 0x1e7400d87ab0e36)) (q (w 0x1b544b382670f42 0x45c2338bf08073 0x1ebc1268cff0a32 0x6c2f085dd0f4e) (w 0x543cc837505ce 0x1b84349803904ce 0x1c6c72f872e8073 0x1e7401c84cd083a))))))) (q (q (q (q (q (q (w 0x28408b40398f42 0xada050c1d30a32 0x142430280c388ce 0x1ebc05087ab0fe2) (w 0x6c2f085dd0f4e 0x28617387a10f3a 0x1e9c05083750049 0x133437086930bc2)) (q (w 0x1e8400d803903aa 0x92c0e8403984ce 0x7ec08640a1848e 0xd5c1b18b590406) (w 0x11bc2828058821b 0x2d6404d81fb040a 0x231416a41178036 0x1dc4050810d022e))) (q (q (w 0x6c3d0879f094e 0xe601c8309093e 0xd8c46284b50115 0xaec1df81328117) (w 0x1b541b9837508b6 0x2bec0a640a18d16 0x17e4281410d813e 0x2d6410c88fd013e)) (q (w 0x7ac35782fd05e6 0x17743d387af1226 0xe400d80030bc2 0x4ce161803c822f) (w 0x244c0f586af044a 0x1abc59c8132829b 0x17843d3891303d6 0xb52099c0390036)))) (q (q (q (w 0x13e00d804f05fa 0x17743d389070f5d 0x5f60f9809f0bc2 0x13c0be813316b1) (w 0x1e5a027c0030036 0xcb419a82f316ae 0x1ebc1a086af079a 0x17842ee86930f4e)) (q (w 0x1eac5d080030dc2 0x6c00a8799009e 0x1e8446880390f3a 0x22a01cc1170f62) (w 0x814014404f8132 0x91c19440298406 0x2a404f408b847e 0x11940a485050a02))) (q (q (w 0x1b628c801b00da 0x86c04cc0d715f1 0x1bc0cb40a983d6 0x290c0c282e712f2) (w 0x35e0f5803104ce 0xf208bc0491b15 0x7ac10a822102aa 0xbc0a941339226)) (q (w 0x424085806d079a 0x4720a4c1f30036 0x42a08ec363029e 0x52404f8109120e) (w 0xd544e841498036 0x23f42e586191226 0x5560f58a1f002a 0x28cc40280ab1b75))))) (q (q (q (q (w 0x55442a803b19d2 0xb9c17f85f90eba 0x86c6298af9127a 0x2bec48089050152) (w 0x42c422809f041e 0x6c084802503d6 0x2db410c81ca82fb 0x7ac48080a905a2)) (q (w 0xec1738192830f 0x362c30e873d15f2 0x14c133824704ee 0x25e4489854700d6) (w 0x7ac4228219143e 0xa408b403b804a 0x14e62186af15f2 0x7ac0be81870076))) (q (q (w 0x6c084810b002a 0x54029403b909e 0x6c05281eb013e 0x362c072804880a7) (w 0x543578af908de 0x6c05281eb013e 0x290c05582f68093 0x1ae0e9801b05c6)) (q (w 0xee00181490075 0x2ae5218467069d 0x6c2072cb7705c5 0x13c63941098252) (w 0x66c3c283a719ae 0x45e04f8ad88217 0x47600d89b7023a 0x5265fb82910889)))) (q (q (q (w 0x1e3408383a7023a 0x6c2ee85e10216 0x226409d88ac820f 0x6c2ee85e1020e) (w 0x294c4c0810c820f 0xbf4046410b8036 0x13c68f408d9a72 0x674453810b011a)) (q (w 0x6c2ee88a51a1e 0x23408e80ba809f 0x35746798745074e 0x129c02781071b2e) (w 0x3c42658dc5093e 0x2ea027c01b0bc2 0x48461f8bf10136 0xeda04dca110a32))) (q (q (w 0x5a403c80df00e2 0x1f34031807182d6 0x41a06fc4170bc2 0x43624f84a5094e) (w 0x2bbc08ec079076d 0x31408b4121823e 0x1e344568107029e 0x31604d801b0bba)) (q (w 0x205c2cd872902b5 0x160c1188aad0236 0x27c44f8a4107b6 0x292440b41078bba) (w 0x5aa08bc11b025e 0x45c0a4411d823a 0x1e340838529023a 0x1f743a6810d0242)))))) (q (q (q (q (q (w 0x177401d80390136 0x41e00a80210036 0x1c2086c1990071 0x41c3ea810d082e) (w 0x198c494899d01be 0x105c02786e10daa 0xec01c801b0826 0x26402b8262809f)) (q (w 0x1bc06e800303d6 0x1b843318a2302d2 0x343c0868071899e 0x37e00d80390e92) (w 0x2ec22e8ccf03b1 0x122c53880a3016e 0x30fc0bc8bf10902 0x28e00d809b0a32))) (q (q (w 0xc34013851d0d85 0x2e041d083d5113e 0x205c0c7840f081a 0x46c01d80a3022e) (w 0x652051c039025e 0x87407140b7811a 0x2ec0ad808b067a 0x365c39b8a49016e)) (q (w 0x46c09780630146 0x6c2ee85e10072 0xbc1b680ba8147 0x17846cb87450a32) (w 0x22445158898805f 0x38e63981770272 0xa6c150831b101d 0x83407182f305c2)))) (q (q (q (w 0xbc0388a61013a 0x1bc06e800319c2 0xe40518a2302d2 0x198c00d85e10076) (w 0x24a44b386e10c6a 0x203a017c4cf0daa 0x16741ea8b8d0282 0x126424d88910006)) (q (w 0x18c3c284a71a5e 0x332071c5e1014a 0x2dc0af828b1986 0x1e3428c8c3f17e2) (w 0x1c408d811f00e6 0x1b5449480e30bba 0x8426786e10c6a 0x6c01c803b002a))) (q (q (w 0x2bcc09e8002820f 0xecc3a380b71ad2 0x30fc0908d2f17e2 0x3574396809b0a32) (w 0x38c0838d970e62 0x18d449480df005e 0x133c37086d50cc6 0xec01c801b009e)) (q (w 0x2cba017c0150042 0x102400180930282 0x126424d87470b3a 0x47c5778d2f00e2) (w 0x18d4331841b094e 0x116c36a89290dc2 0x8745c08786809f 0xa8405b8163031e))))) (q (q (q (q (w 0x46c03983270652 0x1cb41a08071065a 0x1b84349841b0f1a 0x1ce22d86d512ce) (w 0x5d40f7832d19c9 0x29b428383411492 0x24e04f889f1022 0x57c0ae81e5011d)) (q (w 0x14a047ca49061a 0xc2a185470432 0x1a9c1d480b10a96 0x23c3db88170316) (w 0x3841ea83a10126 0x2ccc2078b8101ba 0x6c2ee85e102da 0x106c2bc80150042))) (q (q (w 0x265c36a89670d26 0x1b8433180550db6 0x4bc08d803b08b6 0x12405440538072) (w 0x98c173827700ae 0x59400181eb031a 0xe4038805300de 0x106c2bc80150042)) (q (w 0x12601d845b0dc2 0xc05b81850265 0x4bc39b8a490652 0xd041968d970236) (w 0x177402780730092 0x54010801b0072 0xec22d86e10d26 0x25e40c282628093)))) (q (q (q (w 0xc04c8ce103d6 0x288c0b4806f01ba 0x198c20d80390092 0x12601d845b0dc2) (w 0x224410681190635 0x2d541f58167101e 0x1bc63980571376 0x414170404f8006)) (q (w 0x13c179812b01ca 0x1bc06e800319c2 0x1d140318a2302d2 0x24a44ce8049013a) (w 0x1b8436a86630c6a 0xbc2bc845b0836 0x6c2f0803b0072 0xdd407a8088805f))) (q (q (w 0x25dc28c830e8093 0x48c4b98af90132 0xe8402482710006 0x259c030840f01ba) (w 0x1b5424986930c82 0x2acc09780630dc2 0x107403a84e1099e 0x3c401d8039005e)) (q (w 0x54010801b0bc2 0x2e44b98c0a805f 0x2041d7820f015a 0x7ac04c82631672) (w 0x18c06e80030246 0x27ec07d88ed04ce 0x6c2f0866301ee 0xe401d8075010a))))))))) (q (q (q (q (q (q (q (w 0x21c134805a8093 0x197c015863f0112 0x18f433589fb0752 0x6041ee81ad0926) (w 0x356c20783c5099a 0x1d469e86b90dc2 0x9c4024402b883a 0x107403a802b01ee)) (q (w 0x6c2f0803b0072 0x11ec23b80150042 0x6dc1a2402b805e 0x128c0e480db0d0e) (w 0x6b2024c0e1094a 0x10341d483d70cd6 0x133436a8967081e 0xdd41b8826b0092))) (q (q (w 0x23b40b680e101f2 0x11dc349866300aa 0x12620d8d3d08f6 0x9ac28b81b31471) (w 0x8f4050404f84de 0x13c1b985810afe 0xea445b80010d16 0x124c33586e902d6)) (q (w 0x13340d681af094a 0x103c2068b81078a 0x12435c86e10e12 0x620d847b08ee) (w 0x1c245bf81b30afd 0x23041a240498d72 0xdcc1ba82e901f2 0x12602486930cc6)))) (q (q (q (w 0x4a42c0865902d1 0x6e40c581a70a2e 0x1ba41d48049036a 0x7240d7866b0d0e) (w 0x129425384a300a2 0x1dc20d847b08ee 0x842024c00100f2 0xba417586050fba)) (q (w 0x265c1b9837505ce 0x1b8436d85090d26 0x11cc02484cd0fe2 0xeda024c41b08f6) (w 0x1972027c4cd1256 0x10d414e80c7015e 0x36c0d8862f02d2 0x13c25180510392))) (q (q (w 0x98c0f587cd00c6 0x124133826f04d6 0x1bc03b80790006 0x17742f0841b0002) (w 0x243c448400188f6 0x12605288931132 0x3f461a829b015d 0x98c133837505ce)) (q (w 0x2dfc1ea804903d6 0x25b435a868b093a 0x196c32e865f116e 0x36c0d88169086a) (w 0x129403780770006 0x2a5c23d80510946 0x13c0968108809f 0x11ec028866b0752))))) (q (q (q (q (w 0x16fc14d85a0809f 0xc17382e9186a 0x5340134053832e 0x244c104809f0432) (w 0x6c4bb828f0d5e 0x12402982670006 0xf54248849303b6 0x103c2068b810742)) (q (w 0x196c32f870b0d6a 0x13c03c80e102da 0x8400085dd0bc2 0x6c01c803b002a) (w 0x1c340288669094a 0x11dc23d84a30352 0xbb405d4027805e 0x1f343ee808d0272))) (q (q (w 0x1f843ea87310ee6 0x127c25284a7004e 0xac23985dd0bc2 0x54010802f0002) (w 0x9e00d80390076 0x33fc1798acf0f05 0x1e343c385190916 0x48408680a30e5a)) (q (w 0x17742f08017023a 0x4015847b08e6 0xec00a8021005e 0x1b84331801b0072) (w 0x133436a892912ce 0x2b3c05d4017804e 0x14642458cff05e6 0x1f5439887dd0192)))) (q (q (q (w 0xac23985dd002e 0x54010802f0002 0x267400d80390076 0x5e01384cd0daa) (w 0x5c3e680630239 0x1b8436a86631252 0xec01c8027099a 0xbc23d801b0bc2)) (q (w 0xf540e38048802f 0x12642c1849b0b2e 0x68c32d896d127e 0x358a013c5e100c6) (w 0x151c5cb838b1a32 0x3142ae8161009a 0x26c3a6889f13ae 0x8400d85dd01e2))) (q (q (w 0xc6c4094049802a 0x15942a3820d043a 0x229c58387b305a2 0x71c02488a51136) (w 0x4c2cb859d07aa 0xedc24c85830936 0x196c340896d127e 0xac23985dd0346)) (q (w 0x10540e480270826 0x840008017097e 0xbc23b847b002a 0x4e00d80390076) (w 0x6ec174827306e9 0xa143a64049837e 0x25dc35781230a32 0x244411d860c809b)))))) (q (q (q (q (q (w 0x1a2c15f87d7038a 0x5b432d893f116e 0xbac0168100809f 0x191c15f80cf009e) (w 0x1974325865b127e 0xb60b688b70d16 0xdc411b80490689 0xe8400c404986ea)) (q (w 0x3fc00181a5009a 0xb402482e705d6 0x5b432f88b70d16 0x47c0c581a700f2) (w 0x4c097812d0252 0xac2ee85e1004e 0xe400a80210002 0x11dc0d584bf0036))) (q (q (w 0x1a1c33b866f08f6 0xec00b84150392 0x26c3ee4013805e 0x104c00987d50f9a) (w 0x840178001002e 0x178401d8039002a 0x50a000c01b0bba 0x244c4bc8547048e)) (q (w 0x4e2b280030432 0x24140aa85f900d5 0x5e57d81d303d6 0x2194009809f0006) (w 0x42f0885d0bba 0x30c3d940138036 0x2340098d5905e6 0x443285e110ba)))) (q (q (q (w 0x201a009c01b0bba 0x2ce4106803d0bd2 0x7ac01289130266 0x2d40778ad28033) (w 0x924430863912f2 0x64133806d030a 0x7ac640806b05ce 0xe40e981cd0006)) (q (w 0x542ee88650076 0x6c2f0885d004a 0x4e000801310ce 0x6617982fd1ab1) (w 0x7ac57c801f0155 0x9e001801f8036 0x217443280130032 0x6c2ee85e10002))) (q (q (w 0x3400486888003 0x9a006c0b7001e 0x21e42ee888905e6 0x4e00d80010bc2) (w 0x21e42ee80271111 0x6600d80010bc2 0x244c20d826715a5 0x27c0f982191102)) (q (w 0x641738003002e 0x3401284e30076 0x21e42ee88890026 0x3600d80010bc2) (w 0x348c48d8a350135 0x129430486dd0e4a 0x21e4444800d111a 0x70c1c6839110b2))))) (q (q (q (q (w 0x13941c781c1037a 0x177400084e709c6 0x601d801b0bc2 0x3600182ff003d) (w 0x33424f82670529 0x333c2b584130c3a 0x1d5417380250136 0x401382fd05e6)) (q (w 0xeac0924013801a 0xbcc3aa810b029e 0x4009802705fa 0x17c00e4019801a) (w 0x1bc001872b00ae 0x129c08f8d3d027e 0x106c00c819f0ea2 0xec01c80130ed2))) (q (q (w 0xbcc3aa875f002a 0x34000802705fa 0x1d6434980ca8027 0x2e840d086e10006) (w 0xa00cc4a50836 0x333c1dd87590796 0x1dbc25280190ed2 0xbcc17e87550026)) (q (w 0x343af802705ce 0x4e000803b004a 0x1fa00cc5e10ec9 0x122471f847114f6) (w 0x3ac17f80e91216 0x6c00980190006 0x6604e80138002 0x86408186190105)))) (q (q (q (w 0x1bc489832d066a 0xe845b480d70086 0x205c238800b025e 0xec01c811101da) (w 0x54464081eb004a 0x3ac04c80d9127a 0x6c2ee88650006 0x740028170803b)) (q (w 0x7ac57c80990bba 0xc009801b0032 0x7cc04f400581d6 0x25dc14781510e2a) (w 0x119404e893d0132 0xc07580d9000a 0xfa002c0130036 0x14000801b0026))) (q (q (w 0x21d4179801e8003 0x31942f085dd10da 0x400d803104ee 0x86404f8016800b) (w 0x1bc19f8c6510ee 0xf3413182e705e6 0x21d40f5801f1226 0x20842f085dd10da)) (q (w 0x6c01c8857002a 0x7c43a40138002 0x177400bc2e710da 0x1d0403a81970bc2) (w 0x4bc0098267000a 0x215c40480151042 0x400d80390076 0x4cc00140058006))))))) (q (q (q (q (q (w 0x21d400280b70027 0x6c2f0886d0bba 0x73c00940198002 0x6c2f0886d0032) (w 0x5a009c001000a 0x1a2c2ee83750bc2 0x4c133801b116e 0x400a88210006)) (q (w 0x52c04b808a802f 0x7c01482f318ca 0x6c2f0886d03d6 0xc00980050072) (w 0x6c63480170002 0x540bd40018002 0x21b40068874800b 0x400285e10bba))) (q (q (w 0x9d4478400d8036 0x3114193401384ee 0x1c0b78d47054e 0x4dc0338046802f) (w 0x1654478803501a2 0x313400b817f02c6 0x34000816f15c2 0xcc00440178006)) (q (w 0x23c470a80230082 0x26001816f0b2a 0x340008045002a 0x353200bc0170006) (w 0x5c4f78595026a 0x5e001800102de 0x4c0c480110181 0x5bc183837d0502)))) (q (q (q (w 0x23c402280228023 0x3400080030022 0x9940f580588027 0x6c009804b00f6) (w 0x23c42ca802301a6 0x400680030022 0x4c0c180208027 0x400680030022)) (q (w 0x6602280028027 0x19c0a98035008d 0x23c42ca816f00ca 0x4400c80090026) (w 0x76000800d0006 0x1c0a38e4908e1 0xdc70480bd017e 0x34400980e70226))) (q (q (w 0x5c00e80b311e2 0x165400c800902de 0x400680030022 0x94c0938094800f) (w 0x3c003840107f6 0x2cc08980bd006a 0x39c068801d1c12 0x16540b780190012)) (q (w 0x34001801111e2 0x1e0098001002e 0xfec01b80d50289 0x1f404881570262) (w 0x2c02e807b0322 0x16544788013000e 0x34000816f0022 0x177403440078006))))) (q (q (q (w 0x3cc13081fd0017 0x23c403d801b000e 0x2a007c0030002 0x3c01182cb0c06) (w 0xc006800111e2 0x3e00d800701e6 0x43a008c0a70975 0x12240054013860e)) (q (w 0x44009800f0017 0xc000816f0036 0x34c0b1400f800e 0x2441308159006a) (w 0x17403d816f0322 0x300a008c59511e2 0x4401182c50596 0x4478807b1376))) (q (q (w 0x3c0038003001a 0x1ec4f28172801f 0xc1c0098d4d0502 0xc000816f001e) (w 0xb146014003800e 0x2c08a4007800e 0x1c00480e701a2 0x542ca800302de)) (q (w 0xe000801b001a 0x1a2003c5dd0035 0x54001800705fe 0x80050002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h59 h91 h95 h97 h107 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have good : Claims4 f s1968083 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z4050,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z1000 82),(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4145,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1216,(R u107 Z2252 107),Z3591⟩,⟨Z586,Z1432,(R (R Z2641 u119 119) u123 123),Z3827⟩,⟨Z786,(R u34 (R u1 Z1663 1) 34),(R (R Z2884 u55 55) u64 64),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4070 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1063,Z2025,Z3317⟩,⟨⟨(R u1 Z415 1),Z4161,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u91 Z1262 91),Z2330,Z3641⟩,⟨Z624,Z1490,Z2682,Z3875⟩,⟨(R (R Z827 u79 79) u112 112),Z1746,(R Z2937 u61 61),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4101,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1107 82),(R u34 Z2119 34),Z3399⟩,⟨(R u65 Z452 65),(R u18 Z1306 18),Z2448,Z3704⟩,⟨(R (R Z670 u79 79) u109 109),Z1515,Z2733,(R Z3909 u112 112)⟩,⟨(R u18 Z896 18),Z1824,Z2992,(R Z3994 u103 103)⟩⟩,⟨⟨⟨Z281,(R Z4129 u109 109),Z281,Z281⟩,(R (R Z1179 u95 95) u119 119),(R u111 (R u107 Z2197 107) 111),Z3465⟩,⟨Z517,(R (R (R u91 Z1390 91) u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3764⟩,⟨Z723,Z1542,Z2783,(R Z3931 u112 112)⟩,⟨Z950,Z1888,(R u63 (R u59 Z3029 59) 63),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4056 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1011 82),Z1971,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z378,Z4149,Z378,Z378⟩,Z1223,(R u107 Z2259 107),Z3613⟩,⟨Z598,Z1438,Z2647,Z3832⟩,⟨Z792,(R u34 Z1714 34),(R (R Z2907 u119 119) u128 128),Z3957⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4075,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1070,Z2056,Z3323⟩,⟨⟨(R u1 Z423 1),Z4165,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1268,Z2339,Z3652⟩,⟨Z631,(R (R Z1497 u95 95) u125 125),Z2693,Z3881⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1770 u43 43),Z2958,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4107 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1114 82),(R u34 Z2137 34),Z3427⟩,⟨Z471,(R u82 Z1323 82),(R Z2457 u47 47),Z3735⟩,⟨Z695,Z1528,(R (R Z2752 u119 119) u125 125),Z3914⟩,⟨(R u82 Z902 82),(R u98 Z1836 98),Z2998,(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z293,(R Z4133 u112 112),Z293,Z293⟩,Z1196,(R u107 Z2205 107),Z3493⟩,⟨(R u91 Z546 91),Z1406,(R u98 (R u82 Z2577 82) 98),Z3794⟩,⟨(R (R Z747 u31 31) u47 47),Z1548,Z2793,Z3936⟩,⟨(R u91 Z960 91),(R u34 Z1910 34),(R u59 Z3075 59),(R Z4020 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4060,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1044 u23 23),(R (R Z1984 u47 47) u55 55),Z3220⟩,⟨⟨Z400,Z4153,Z400,Z400⟩,Z1227,Z2281,Z3618⟩,⟨Z607,Z1447,Z2664,Z3849⟩,⟨Z796,(R u34 Z1726 34),(R Z2911 u128 128),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4079 u103 103),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1077 18),Z2064,Z3335⟩,⟨(R u65 Z434 65),Z1280,Z2354,Z3680⟩,⟨Z637,Z1502,Z2699,Z3898⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1795 u97 97) u103 103),(R Z2962 u123 123),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4111 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1121 82),(R u98 Z2152 98),Z3451⟩,⟨Z486,(R u82 Z1332 82),(R Z2461 u64 64),Z3745⟩,⟨Z713,Z1533,Z2761,Z3918⟩,⟨(R u82 Z909 82),(R u98 Z1841 98),Z3007,Z4007⟩⟩,⟨⟨⟨Z302,(R Z4137 u112 112),Z302,Z302⟩,Z1202,(R (R u107 Z2220 107) u123 123),Z3521⟩,⟨Z565,(R u91 Z1423 91),Z2594,Z3806⟩,⟨Z778,(R (R Z1629 u31 31) u64 64),Z2800,(R Z3940 u79 79)⟩,⟨Z966,(R u34 Z1922 34),Z3085,(R Z4026 u23 23)⟩⟩⟩,⟨⟨⟨⟨Z113,Z4064,Z113,Z113⟩,Z1053,Z2017,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z405,Z4157,Z405,Z405⟩,Z1234,(R (R Z2299 u47 47) u61 61),Z3633⟩,⟨Z616,(R (R Z1471 u31 31) u61 61),Z2678,Z3866⟩,⟨Z817,(R u98 Z1739 98),Z2922,(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4093,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1088 18),(R u107 Z2093 107),Z3345⟩,⟨(R u65 Z446 65),(R u18 Z1297 18),(R (R Z2377 u109 109) u112 112),Z3688⟩,⟨Z652,Z1509,(R (R Z2722 u55 55) u61 61),Z3903⟩,⟨(R u18 Z890 18),(R u34 Z1802 34),Z2977,Z3986⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4125 u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1161,(R u98 Z2160 98),Z3460⟩,⟨(R Z509 u66 66),(R u91 Z1370 91),Z2525,Z3760⟩,⟨Z719,Z1538,Z2778,Z3924⟩,⟨(R u82 (R Z916 u66 66) 82),Z1855,Z3016,Z4011⟩⟩,⟨⟨⟨Z318,Z4141,Z318,Z318⟩,Z1212,Z2240,Z3553⟩,⟨Z575,(R u91 Z1427 91),Z2623,Z3813⟩,⟨Z782,(R (R Z1654 u95 95) u128 128),Z2859,Z3945⟩,⟨(R u18 Z985 18),(R u98 Z1938 98),Z3112,(R Z4030 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4051,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1007 82),(R u98 Z1949 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4146,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1217,(R u107 Z2253 107),Z3595⟩,⟨Z587,Z1433,(R (R Z2642 u119 119) u123 123),Z3829⟩,⟨Z787,(R u34 (R u1 Z1666 1) 34),Z2897,Z3954⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4072,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1064,Z2031,Z3318⟩,⟨⟨(R u1 Z417 1),Z4162,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u91 Z1264 91),Z2331,Z3642⟩,⟨Z626,(R Z1494 u95 95),Z2683,Z3877⟩,⟨(R (R Z828 u79 79) u112 112),Z1752,Z2946,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4104 u103 103) u109 109),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1108 82),(R u34 Z2125 34),Z3405⟩,⟨Z455,(R u82 Z1316 82),Z2450,Z3706⟩,⟨Z671,Z1516,(R (R Z2747 u119 119) u125 125),Z3911⟩,⟨(R u18 Z898 18),(R u98 Z1826 98),Z2994,(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z282,(R Z4130 u109 109),Z282,Z282⟩,(R (R Z1180 u95 95) u119 119),(R u107 Z2200 107),Z3467⟩,⟨(R (R Z536 u27 27) u43 43),(R (R (R u91 Z1392 91) u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3765⟩,⟨Z726,Z1545,Z2787,Z3933⟩,⟨(R u91 Z951 91),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3071,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4057,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1012 82),(R (R Z1979 u47 47) u55 55),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z388,Z4150,Z388,Z388⟩,Z1224,Z2265,Z3614⟩,⟨Z603,Z1439,Z2652,Z3835⟩,⟨Z793,(R u34 Z1720 34),(R Z2908 u119 119),Z3958⟩⟩,⟨⟨⟨Z146,Z4076,Z146,Z146⟩,Z1072,(R (R Z2059 u103 103) u112 112),Z3325⟩,⟨⟨(R u1 Z424 1),Z4166,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u91 Z1273 91),Z2341,Z3654⟩,⟨Z632,(R (R Z1499 u95 95) u125 125),Z2695,Z3895⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z1780 107),(R (R Z2959 u123 123) u125 125),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4108 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1115 82),(R u98 Z2145 98),Z3434⟩,⟨Z472,(R u82 Z1325 82),(R (R Z2458 u47 47) u64 64),Z3738⟩,⟨Z701,Z1529,Z2753,Z3915⟩,⟨(R u82 Z903 82),(R u98 Z1837 98),Z3001,Z4003⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4134 u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1197,(R u111 (R u107 Z2207 107) 111),Z3495⟩,⟨(R u107 (R u91 Z548 91) 107),Z1411,(R u98 (R u82 Z2583 82) 98),Z3800⟩,⟨(R (R Z748 u31 31) u47 47),Z1606,Z2794,Z3937⟩,⟨(R u91 Z961 91),(R u34 Z1916 34),(R u59 Z3079 59),(R (R Z4022 u23 23) u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4061,Z88,Z88⟩,(R Z1046 u23 23),Z2011,Z3221⟩,⟨⟨Z402,Z4154,Z402,Z402⟩,Z1228,Z2285,Z3619⟩,⟨Z613,Z1455,Z2665,Z3854⟩,⟨Z797,(R u34 (R Z1729 u2 2) 34),Z2912,(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z172,(R Z4083 u109 109),Z172,Z172⟩,(R u18 Z1081 18),Z2070,Z3337⟩,⟨(R u65 Z437 65),Z1286,Z2374,Z3682⟩,⟨Z638,Z1503,Z2700,Z3899⟩,⟨(R u82 (R u65 Z866 65) 82),Z1799,(R (R Z2964 u123 123) u125 125),(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4112 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1126,(R u98 Z2154 98),Z3452⟩,⟨Z497,(R u82 Z1334 82),Z2488,Z3756⟩,⟨Z715,Z1534,Z2762,(R Z3919 u79 79)⟩,⟨(R u82 Z910 82),Z1850,Z3010,Z4008⟩⟩,⟨⟨⟨Z307,(R Z4138 u112 112),Z307,Z307⟩,(R Z1205 u23 23),Z2223,Z3524⟩,⟨Z569,(R u91 Z1424 91),(R u59 Z2596 59),Z3808⟩,⟨Z779,(R (R Z1630 u31 31) u64 64),Z2802,Z3941⟩,⟨Z970,(R u98 Z1932 98),Z3091,(R Z4027 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4065,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1057,Z2019,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z406,Z4158,Z406,Z406⟩,Z1235,(R (R Z2300 u47 47) u61 61),Z3635⟩,⟨Z618,(R (R Z1473 u31 31) u61 61),Z2679,Z3868⟩,⟨Z820,(R u98 Z1740 98),(R u59 Z2926 59),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z194,Z4095,Z194,Z194⟩,(R u18 Z1089 18),(R u107 Z2106 107),Z3357⟩,⟨(R u65 Z447 65),(R u18 Z1299 18),(R (R Z2378 u109 109) u112 112),Z3690⟩,⟨(R (R Z666 u79 79) u109 109),Z1510,(R (R Z2724 u55 55) u61 61),Z3904⟩,⟨(R u18 Z891 18),(R u34 Z1803 34),Z2978,Z3987⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4126 u109 109),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1167,(R u98 Z2161 98),Z3462⟩,⟨(R Z510 u66 66),(R u91 Z1375 91),(R Z2537 u97 97),Z3761⟩,⟨Z720,Z1539,Z2779,Z3925⟩,⟨(R (R Z939 u23 23) u27 27),Z1866,Z3017,Z4012⟩⟩,⟨⟨⟨Z329,Z4142,Z329,Z329⟩,Z1213,Z2241,Z3560⟩,⟨Z579,(R u91 Z1428 91),Z2624,Z3816⟩,⟨Z783,(R (R Z1655 u95 95) u128 128),(R (R Z2880 u55 55) u64 64),Z3946⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),Z3113,(R Z4031 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4053 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1009 82),(R u98 Z1950 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z353,Z4147,Z353,Z353⟩,Z1218,(R u107 Z2257 107),Z3596⟩,⟨Z590,Z1436,(R (R Z2645 u119 119) u123 123),Z3830⟩,⟨Z789,(R u34 (R u1 Z1668 1) 34),Z2898,Z3955⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4073,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1065,Z2034,Z3319⟩,⟨⟨(R u1 Z420 1),Z4163,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u91 Z1265 91),Z2332,Z3644⟩,⟨Z628,(R (R Z1495 u95 95) u125 125),Z2690,Z3878⟩,⟨(R u18 (R u1 Z833 1) 18),Z1753,Z2947,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4105 u103 103) u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1109 82),(R u34 Z2131 34),Z3417⟩,⟨Z459,(R u82 Z1319 82),Z2453,Z3729⟩,⟨Z681,Z1525,(R (R Z2748 u119 119) u125 125),Z3912⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),Z2995,(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z287,(R Z4131 u109 109),Z287,Z287⟩,(R (R Z1181 u95 95) u119 119),(R u111 (R u107 Z2201 107) 111),Z3488⟩,⟨(R u91 Z541 91),(R (R (R u91 Z1393 91) u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3773⟩,⟨Z735,Z1546,Z2788,Z3934⟩,⟨(R u91 Z952 91),(R (R (R Z1904 u97 97) u103 103) u109 109),(R u59 Z3073 59),(R Z4018 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4058,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1023,(R (R Z1982 u47 47) u55 55),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z396,Z4151,Z396,Z396⟩,Z1225,Z2269,Z3615⟩,⟨Z604,Z1440,Z2653,Z3847⟩,⟨Z794,(R u34 Z1721 34),(R (R Z2909 u119 119) u128 128),Z3959⟩⟩,⟨⟨⟨Z149,Z4077,Z149,Z149⟩,Z1074,(R (R Z2061 u103 103) u112 112),Z3327⟩,⟨⟨(R u1 Z426 1),Z4167,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u91 Z1274 91),Z2343,Z3661⟩,⟨Z633,Z1500,Z2696,Z3896⟩,⟨(R u82 (R u65 Z859 65) 82),Z1782,(R (R Z2960 u123 123) u125 125),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4109 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1119 82),(R u98 Z2148 98),Z3439⟩,⟨(R Z483 u2 2),(R u82 Z1328 82),(R (R Z2459 u47 47) u64 64),Z3739⟩,⟨Z707,Z1530,Z2755,Z3916⟩,⟨(R u82 Z906 82),(R u98 Z1838 98),Z3003,Z4005⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4135 u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1199,(R u111 (R u107 Z2209 107) 111),Z3496⟩,⟨(R u107 (R u91 Z554 91) 107),Z1413,(R u98 (R u82 Z2586 82) 98),Z3801⟩,⟨(R (R Z749 u31 31) u47 47),Z1617,Z2795,Z3938⟩,⟨Z962,(R u34 Z1917 34),(R u59 Z3080 59),(R (R Z4024 u23 23) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4062,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1051,Z2013,Z3222⟩,⟨⟨Z403,Z4155,Z403,Z403⟩,Z1229,Z2294,Z3620⟩,⟨Z614,(R (R Z1469 u31 31) u61 61),Z2666,Z3860⟩,⟨Z814,(R u98 Z1735 98),(R u59 Z2914 59),(R (R Z3963 u23 23) u79 79)⟩⟩,⟨⟨⟨Z184,(R Z4085 u112 112),Z184,Z184⟩,(R u18 Z1083 18),Z2083,Z3339⟩,⟨(R u65 Z440 65),Z1288,Z2375,Z3684⟩,⟨Z639,Z1504,Z2710,(R Z3900 u23 23)⟩,⟨(R u18 Z886 18),(R u34 Z1800 34),Z2965,(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4113 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1156,(R u98 Z2157 98),Z3456⟩,⟨Z498,Z1337,Z2511,Z3758⟩,⟨Z716,Z1535,Z2768,Z3921⟩,⟨(R u82 Z912 82),Z1852,Z3013,Z4009⟩⟩,⟨⟨⟨Z309,(R Z4139 u112 112),Z309,Z309⟩,Z1210,Z2235,Z3525⟩,⟨Z573,(R u91 Z1425 91),(R u59 Z2602 59),Z3809⟩,⟨Z780,(R (R Z1631 u31 31) u64 64),Z2804,Z3942⟩,⟨(R u18 Z981 18),(R u98 Z1936 98),(R Z3097 u64 64),(R Z4028 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4067 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1058,Z2020,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4159,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1245,(R (R Z2302 u47 47) u61 61),Z3637⟩,⟨Z621,Z1478,Z2680,Z3873⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1742 98),(R u59 Z2928 59),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4097,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1094 18),(R (R Z2115 u97 97) u109 109),Z3380⟩,⟨(R u65 Z449 65),(R u18 Z1302 18),(R (R Z2379 u109 109) u112 112),Z3697⟩,⟨(R (R Z667 u79 79) u109 109),Z1512,(R (R Z2726 u55 55) u61 61),(R Z3906 u103 103)⟩,⟨(R u18 Z893 18),(R u34 Z1810 34),Z2989,Z3988⟩⟩,⟨⟨⟨Z275,(R Z4127 u109 109),Z275,Z275⟩,(R Z1176 u95 95),(R u98 Z2163 98),Z3463⟩,⟨Z512,(R u91 Z1381 91),(R Z2538 u97 97),Z3762⟩,⟨Z721,Z1540,Z2781,(R Z3928 u103 103)⟩,⟨(R u91 Z948 91),Z1867,(R u63 (R u59 Z3019 59) 63),Z4013⟩⟩,⟨⟨⟨Z332,Z4143,Z332,Z332⟩,Z1214,Z2242,Z3561⟩,⟨Z581,(R u91 Z1429 91),Z2630,Z3823⟩,⟨Z784,(R (R Z1656 u95 95) u128 128),(R (R Z2881 u55 55) u64 64),(R Z3949 u103 103)⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),Z3117,(R Z4032 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4055 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1010 82),Z1955,Z3177⟩,⟨⟨Z375,Z4148,Z375,Z375⟩,Z1222,(R u107 Z2258 107),Z3604⟩,⟨Z592,Z1437,(R (R Z2646 u119 119) u123 123),Z3831⟩,⟨Z790,(R u34 (R u1 Z1669 1) 34),(R (R Z2906 u119 119) u128 128),Z3956⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4074,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1069,Z2053,Z3321⟩,⟨⟨(R u1 Z421 1),Z4164,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1267,Z2333,Z3651⟩,⟨Z630,(R (R Z1496 u95 95) u125 125),Z2691,Z3879⟩,⟨(R u18 (R u1 Z836 1) 18),Z1765,Z2948,(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4106 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1113 82),(R u34 Z2132 34),Z3420⟩,⟨Z462,(R u82 Z1322 82),(R (R Z2456 u47 47) u64 64),Z3733⟩,⟨Z694,Z1527,(R (R Z2750 u119 119) u125 125),Z3913⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),Z2997,(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z288,(R Z4132 u109 109),Z288,Z288⟩,Z1182,(R u111 (R u107 Z2203 107) 111),Z3491⟩,⟨(R u107 Z542 107),Z1394,(R u34 (R u18 Z2561 18) 34),Z3774⟩,⟨(R Z746 u47 47),Z1547,Z2789,Z3935⟩,⟨Z953,Z1905,(R u59 Z3074 59),(R Z4019 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1043,(R (R Z1983 u47 47) u55 55),(R Z3202 u61 61)⟩,⟨⟨Z397,Z4152,Z397,Z397⟩,Z1226,(R Z2275 u112 112),Z3617⟩,⟨Z605,Z1446,Z2654,Z3848⟩,⟨Z795,(R u34 Z1724 34),(R (R Z2910 u119 119) u128 128),Z3960⟩⟩,⟨⟨⟨Z150,Z4078,Z150,Z150⟩,Z1076,(R (R Z2062 u103 103) u112 112),Z3328⟩,⟨Z429,(R u91 Z1277 91),Z2345,Z3670⟩,⟨Z634,Z1501,Z2697,(R Z3897 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z1792 107),(R (R Z2961 u123 123) u125 125),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4110 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1120 82),(R u98 Z2151 98),Z3445⟩,⟨(R Z484 u2 2),(R u82 Z1329 82),(R (R Z2460 u47 47) u64 64),Z3741⟩,⟨Z710,Z1532,Z2756,Z3917⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),Z3004,Z4006⟩⟩,⟨⟨⟨Z300,(R Z4136 u112 112),Z300,Z300⟩,Z1200,(R u111 (R u107 Z2214 107) 111),Z3506⟩,⟨(R u107 (R u91 Z558 91) 107),(R u91 Z1421 91),(R u98 (R u82 Z2587 82) 98),Z3803⟩,⟨Z777,Z1620,Z2799,Z3939⟩,⟨(R u91 Z963 91),(R u34 Z1918 34),(R u59 Z3081 59),(R (R Z4025 u23 23) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4063,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1052,Z2016,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z404,Z4156,Z404,Z404⟩,Z1230,(R (R Z2297 u47 47) u61 61),Z3632⟩,⟨Z615,(R (R Z1470 u31 31) u61 61),Z2671,Z3861⟩,⟨Z815,(R u98 Z1736 98),(R u59 Z2915 59),(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z185,Z4091,Z185,Z185⟩,(R u18 Z1087 18),(R Z2088 u43 43),Z3341⟩,⟨(R u65 Z443 65),(R u18 Z1290 18),(R (R Z2376 u109 109) u112 112),Z3686⟩,⟨Z650,Z1507,(R (R Z2721 u55 55) u61 61),Z3902⟩,⟨(R u18 Z887 18),(R u34 Z1801 34),Z2966,Z3985⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4124 u109 109) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1158,(R u98 Z2158 98),Z3458⟩,⟨(R Z506 u66 66),(R u91 Z1369 91),Z2512,Z3759⟩,⟨Z718,Z1536,Z2776,(R Z3922 u23 23)⟩,⟨(R u82 Z914 82),Z1854,Z3015,Z4010⟩⟩,⟨⟨⟨Z315,(R Z4140 u112 112),Z315,Z315⟩,Z1211,Z2236,Z3551⟩,⟨Z574,(R u91 Z1426 91),(R u59 Z2608 59),Z3810⟩,⟨Z781,Z1643,Z2805,(R Z3943 u23 23)⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),Z3111,(R Z4029 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z4069 u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1059,Z2021,(R Z3229 u128 128)⟩,⟨⟨(R u1 Z411 1),Z4160,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1259 u27 27),Z2329,Z3639⟩,⟨Z622,Z1479,Z2681,Z3874⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2932,(R (R Z3971 u79 79) u109 109)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4099,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1103 82),Z2117,Z3395⟩,⟨(R u65 Z450 65),(R u18 Z1303 18),Z2446,Z3703⟩,⟨(R (R Z668 u79 79) u109 109),Z1513,Z2732,(R Z3908 u109 109)⟩,⟨(R u18 Z894 18),(R u34 Z1813 34),Z2991,Z3989⟩⟩,⟨⟨⟨Z276,(R Z4128 u109 109),Z276,Z276⟩,(R (R Z1177 u95 95) u119 119),Z2166,Z3464⟩,⟨Z513,(R (R (R u91 Z1389 91) u95 95) u123 123),(R Z2539 u97 97),Z3763⟩,⟨Z722,Z1541,Z2782,(R Z3930 u109 109)⟩,⟨Z949,Z1877,(R u63 (R u59 Z3023 59) 63),Z4014⟩⟩,⟨⟨⟨(R Z347 u79 79),Z4144,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1215,(R Z2247 u43 43),Z3589⟩,⟨Z585,(R u91 Z1430 91),Z2636,Z3826⟩,⟨Z785,(R (R Z1657 u95 95) u128 128),(R (R Z2883 u55 55) u64 64),(R Z3951 u109 109)⟩,⟨(R u82 Z999 82),(R u98 Z1944 98),(R (R Z3118 u123 123) u128 128),(R Z4033 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
