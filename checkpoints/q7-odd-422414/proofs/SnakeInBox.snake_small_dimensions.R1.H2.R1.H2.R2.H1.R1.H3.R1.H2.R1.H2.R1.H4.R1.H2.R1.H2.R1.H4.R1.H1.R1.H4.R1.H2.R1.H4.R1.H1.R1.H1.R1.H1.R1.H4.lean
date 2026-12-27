import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2573765 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11879702695) (lf 8855446076609906966728) (lf 66528306077785)) (node (lf 7674566190327676371080) (lf 101717107859607) (lf 9150562459341049888920) (lf 3473729)) (node (lf 102814874558611) (lf 139101174472891) (lf 1859683) (lf 1179664)) (node (lf 100617059377319) (lf 15638012041) (lf 1974507) (lf 105565599039546))) (node (node (lf 13356032135) (lf 106114751783081) (lf 1089988771796639890) (lf 139104127525053)) (node (lf 14161436819) (lf 136901614297269) (lf 990912328639266970) (lf 3391835)) (node (lf 121506840682651) (lf 9298023808193998979228) (lf 128108608413863) (lf 119856968712216)) (node (lf 7046897705) (lf 1053962173263995018) (lf 16175145169) (lf 136352327729216))) (node (node (lf 13624270987) (lf 11289920813158069854226) (lf 119311441748167) (lf 3383707)) (node (lf 118209782161559) (lf 9150418326558640242840) (lf 139103053766861) (lf 3309929)) (node (lf 35736342732825) (lf 1679561) (lf 136904835670185) (lf 131951865233436)) (node (lf 102815948431499) (lf 1504246261309063238) (lf 68727597867123) (lf 136353804124246))) (node (node (lf 43433863553039) (lf 7852204085) (lf 136903762043093) (lf 3457327)) (node (lf 101715094462601) (lf 102816283967642) (lf 1843297) (lf 3309941)) (node (lf 123705863905425) (lf 1035941177416278150) (lf 1062978719843958954) (lf 2064508)) (node (lf 11611234445) (lf 62128917192777) (lf 991319) (lf 133056342933606)))) (node (node (node (lf 9799024774) (lf 35737416622125) (lf 1728595) (lf 136905574121656)) (node (lf 7674638256168252833928) (lf 828762948696850582) (lf 1558296054712647754) (lf 3178821)) (node (lf 120409073885339) (lf 139100906021037) (lf 16242229475) (lf 113259361976336)) (node (lf 100617059360903) (lf 12175256455500821782538) (lf 1925351) (lf 123157785346106))) (node (node (lf 110511187370119) (lf 106114751766673) (lf 14564368595) (lf 139104060407996)) (node (lf 10182981059645284720658) (lf 101717107875993) (lf 53332555816989) (lf 3318163)) (node (lf 121508719763613) (lf 1441187618913452064) (lf 15503777959) (lf 131951596797976)) (node (lf 15637749927) (lf 14027432139) (lf 1990771) (lf 123159127523406))) (node (node (lf 7453250302387237781643) (lf 102816485367955) (lf 118761685926086) (lf 3375389)) (node (lf 963853893275631750) (lf 1414163272303001642) (lf 123709890928797) (lf 3457387)) (node (lf 53330676293661) (lf 1630279) (lf 1117024664621220008) (lf 1490998)) (node (lf 129205167055019) (lf 14027448519) (lf 136905641320661) (lf 128657491050586))) (node (node (lf 113809185431691) (lf 16443154611) (lf 123709622509721) (lf 3277107)) (node (lf 119309428007061) (lf 35738222026781) (lf 1585320401323032608) (lf 3449251)) (node (lf 1008894837687255184) (lf 7047094345) (lf 68726792233005) (lf 102266795671606)) (node (lf 15906250925) (lf 123709085573321) (lf 942135) (lf 133056611369066)))) (node (node (node (lf 10134560903) (lf 35737416622097) (lf 118211795902611) (lf 2072701)) (node (lf 10134659219) (lf 35737953558553) (lf 121510733439179) (lf 3375433)) (node (lf 981870491076804746) (lf 106115557073053) (lf 7047274535) (lf 128652524994576)) (node (lf 1035923583082487942) (lf 120410282221707) (lf 1892527) (lf 136351925076026))) (node (node (lf 900812294652502150) (lf 132504104607913) (lf 16443449557) (lf 3227907)) (node (lf 117108525703317) (lf 136902151184565) (lf 68725987057693) (lf 3490145)) (node (lf 6936696433977169445004) (lf 106115288670369) (lf 62129454243913) (lf 102265050841116)) (node (lf 12416524425) (lf 14832771277) (lf 134706483585203) (lf 133054732320846))) (node (node (lf 95118293049483) (lf 133602945163411) (lf 118761685827734) (lf 3260709)) (node (lf 48932092846101) (lf 103916399648939) (lf 139103053717661) (lf 3309933)) (node (lf 53330676293649) (lf 12027736550504451858438) (lf 1630362445917470762) (lf 1753174)) (node (lf 1053944579064422538) (lf 1712209) (lf 139104933028053) (lf 126458870415456))) (node (node (lf 113811198697607) (lf 12685058197) (lf 136904298930389) (lf 3391803)) (node (lf 7969822186296669536392) (lf 68723570860061) (lf 123709890896033) (lf 3391869)) (node (lf 160532187676712) (lf 14564270279) (lf 139104127639725) (lf 119858981978166)) (node (lf 8707709976289488486540) (lf 132505178595473) (lf 13798705061769037660214) (lf 136355548954736)))) (node (node (node (lf 11208351879) (lf 62126769446953) (lf 133605092909203) (lf 1711436585126035516)) (node (lf 12013723795) (lf 35737953443865) (lf 120960977617098) (lf 3457359)) (node (lf 1286173) (lf 139100905906333) (lf 128108608643271) (lf 1245208)) (node (lf 3825541159) (lf 129207314768011) (lf 1657386792527921232) (lf 123158187999296))) (node (node (lf 11476770955) (lf 8855234388183685070992) (lf 16443416725) (lf 3350935)) (node (lf 100615582834835) (lf 136902151184537) (lf 139103322218715) (lf 3195235)) (node (lf 8117414155484147122316) (lf 106115221553312) (lf 136904835915977) (lf 119857237147676)) (node (lf 1400875) (lf 14832738445) (lf 134156727763122) (lf 126458199326806))) (node (node (lf 112711552868493) (lf 3825639475) (lf 53332287332377) (lf 3309863)) (node (lf 119307280507029) (lf 103366643826858) (lf 9298167940976811344028) (lf 3457393)) (node (lf 106113677893777) (lf 127008023109831) (lf 15906726091) (lf 1917034)) (node (lf 7315267629) (lf 62127843434569) (lf 1135041812513849524) (lf 136354475212896))) (node (node (lf 1187857) (lf 3825655847) (lf 123709622395033) (lf 3350935)) (node (lf 50031738724379) (lf 68723570810909) (lf 123709823844512) (lf 3539325)) (node (lf 12081004712) (lf 15638077641) (lf 1135039063399416012) (lf 131953610063926)) (node (lf 1360113478899417102) (lf 132506252353737) (lf 8121131065) (lf 1360113478899417102))))) (node (node (node (node (lf 1138823) (lf 11745452199) (lf 8855378520966094717072) (lf 136905641238745)) (node (lf 7674638247921714299016) (lf 100617327796375) (lf 9150593986187708924056) (lf 3506497)) (node (lf 120407060603027) (lf 103916399665309) (lf 194621209362531) (lf 95667175669776)) (node (lf 100616656707719) (lf 8560262142083443769480) (lf 1974503) (lf 113262180548666))) (node (node (lf 7305658333200028598407) (lf 106114751783057) (lf 1089990970819895442) (lf 139104597410012)) (node (lf 7748434236364146507923) (lf 106115288719529) (lf 120410617757850) (lf 3473755)) (node (lf 103914386186389) (lf 1581121) (lf 15504007367) (lf 123155503644696)) (node (lf 11879653543) (lf 1053962173398212746) (lf 132507057856721) (lf 138551351017536))) (node (node (lf 11476885643) (lf 102816619602099) (lf 119311441748119) (lf 3277077)) (node (lf 118209782145171) (lf 9150449853405299277976) (lf 121510733389981) (lf 3342697)) (node (lf 53328528777241) (lf 1745097) (lf 1117024664621465800) (lf 136349911810076)) (node (lf 129205167038635) (lf 1504246261309063182) (lf 68727597867061) (lf 138552827412566))) (node (node (lf 43433863536651) (lf 12416622771) (lf 119311441764505) (lf 3506479)) (node (lf 119307280507017) (lf 1548349) (lf 1585320401323098192) (lf 3342709)) (node (lf 123708011454617) (lf 1035945575462789254) (lf 1941613) (lf 105564793733166)) (node (lf 15906218155) (lf 62128917192721) (lf 991287) (lf 136354877866086)))) (node (node (node (lf 2617368583) (lf 62125695688749) (lf 50033618231379) (lf 136905573990584)) (node (lf 5570207763) (lf 101167352037526) (lf 1558296054712647706) (lf 3293509)) (node (lf 120409073868947) (lf 139100906021021) (lf 16242262243) (lf 117657408552976)) (node (lf 127005875364007) (lf 120410416455883) (lf 1925327) (lf 126456320278586))) (node (node (lf 92919001391241) (lf 132504104607917) (lf 14832804051) (lf 1139544861982818492)) (node (lf 86321931657363) (lf 136901614297257) (lf 68725718605853) (lf 3375457)) (node (lf 121506572181645) (lf 1441187618913386528) (lf 1044962122311188646) (lf 136349643374616)) (node (lf 12416589993) (lf 14832738507) (lf 7718199347) (lf 126457662455886))) (node (node (lf 86321394720907) (lf 133603213615283) (lf 972895731106496662) (lf 3522845)) (node (lf 963870385950048390) (lf 1414163272303001626) (lf 139103322218701) (lf 3506539)) (node (lf 35736342700049) (lf 47834058006599) (lf 1925227) (lf 1523770)) (node (lf 129205167022219) (lf 13893198023) (lf 136905641320629) (lf 131956025983066))) (node (node (lf 96216999387271) (lf 12685090997) (lf 136903762043081) (lf 3309875)) (node (lf 6789122479188201341064) (lf 68723839311931) (lf 1585320401054597152) (lf 3187075)) (node (lf 1008911880453062808) (lf 7047159881) (lf 13429734148749316948012) (lf 105565330604086)) (node (lf 12684992653) (lf 114912858284177) (lf 843863) (lf 136355146301546)))) (node (node (node (lf 11208302727) (lf 62126769446959) (lf 133605361361107) (lf 1711436585663037532)) (node (lf 10403094675) (lf 66524816023607) (lf 121510733439131) (lf 3162443)) (node (lf 981886983818403986) (lf 139101174472877) (lf 6913024071) (lf 131951059927056)) (node (lf 1035927981128999046) (lf 129206375243915) (lf 1695919) (lf 138550948364346))) (node (node (lf 1138699) (lf 132503030800529) (lf 14564368533) (lf 3260675)) (node (lf 954862087250813074) (lf 136901614280857) (lf 68725718556701) (lf 3514795)) (node (lf 8117288054694580748428) (lf 106115490054320) (lf 66528037642281) (lf 105563585773596)) (node (lf 15637881001) (lf 15906513101) (lf 133605898215603) (lf 136353267253326))) (node (node (lf 112710479093899) (lf 133603213598867) (lf 118211594469526) (lf 3326245)) (node (lf 84628054252200188107210772) (lf 103916399648923) (lf 139103053652125) (lf 3285391)) (node (lf 88521223381137) (lf 118211393167559) (lf 1630362445917274154) (lf 1785946)) (node (lf 1417261) (lf 53331750412365) (lf 139104933028021) (lf 128657893703776))) (node (node (lf 927837190414786698) (lf 16443220149) (lf 123709622493337) (lf 3473723)) (node (lf 7969822190145161576584) (lf 68723839311925) (lf 123709622460577) (lf 3416479)) (node (lf 1417385) (lf 15638012103) (lf 139104396091597) (lf 123157516910646)) (node (lf 1433647) (lf 132506252353741) (lf 2039929) (lf 138554572243056)))) (node (node (node (lf 13355835527) (lf 62126769446929) (lf 133605361344659) (lf 139104664527069)) (node (lf 14161207443) (lf 66524816023577) (lf 990912328639266970) (lf 3490127)) (node (lf 85837127663781805736280084) (lf 7084401006900703232156) (lf 128108608643239) (lf 100065759117336)) (node (lf 7046766631) (lf 1053962173398221003) (lf 1657386792527921200) (lf 126456722931776))) (node (node (lf 13624254603) (lf 8855301943827497320592) (lf 9003002018649834406036) (lf 3482023)) (node (lf 118207768879251) (lf 136901614182553) (lf 123709890977949) (lf 3309923)) (node (lf 8117414157133615890572) (lf 869298094524989600) (lf 136904835915945) (lf 123155772080156)) (node (lf 58827831894059) (lf 15906480269) (lf 1099011914909499570) (lf 128657222615126))) (node (node (lf 112711552966797) (lf 7852171315) (lf 53332287234073) (lf 3326247)) (node (lf 88520954929289) (lf 103366643826842) (lf 9298167940976811278492) (lf 3482023)) (node (lf 123705863938193) (lf 118211393151111) (lf 15906726059) (lf 1966192)) (node (lf 7315365933) (lf 62128917192783) (lf 1135043461982617780) (lf 138553498501216))) (node (node (lf 97316510998665) (lf 3691405351) (lf 136904298930329) (lf 3375425)) (node (lf 50031738707987) (lf 106115557187765) (lf 123709823778976) (lf 3383707)) (node (lf 1368103) (lf 14027399305) (lf 1135039063399415980) (lf 133053121708086)) (node (lf 1360113478899384334) (lf 123709085524113) (lf 8121032793) (lf 1360113478899384334))))) (node (node (node (node (lf 1204359) (lf 792729753094504590) (lf 8855446076609906966672) (lf 136905641107641)) (node (lf 7674638256168252850316) (lf 101167352135846) (lf 1794139) (lf 3522881)) (node (lf 102814874558603) (lf 139100906021045) (lf 133606435250403) (lf 100065222246416)) (node (lf 127005875314855) (lf 1663051) (lf 1974479) (lf 117660227125306))) (node (node (lf 84122371432583) (lf 132504104607919) (lf 7852466261) (lf 139104597409980)) (node (lf 29139004497941) (lf 106115288719513) (lf 1810525) (lf 3490139)) (node (lf 121506572230797) (lf 35738221944865) (lf 15504007335) (lf 126454038577176)) (node (lf 12416524455) (lf 1679437) (lf 132507057660081) (lf 117661569302606))) (node (node (lf 13624369291) (lf 100617462112403) (lf 119311441649815) (lf 3424537)) (node (lf 118209782145159) (lf 1531963) (lf 139103053766813) (lf 3359083)) (node (lf 35736342732817) (lf 1745101) (lf 1080992019110232232) (lf 138548935098396)) (node (lf 129204227498123) (lf 1504246261309030414) (lf 13724918087124272185396) (lf 123159932829786))) (node (node (lf 43433863536647) (lf 12685058227) (lf 123709622509769) (lf 3522863)) (node (lf 119307817394325) (lf 35738222026805) (lf 12986944727638820388896) (lf 3211639)) (node (lf 123708011454609) (lf 1646665) (lf 68727060930667) (lf 123156980039726)) (node (lf 12685025453) (lf 123709085573325) (lf 942183) (lf 138553901154406)))) (node (node (node (lf 4764852231) (lf 35737416622121) (lf 120410953392339) (lf 1121530463204868280)) (node (lf 3422773267) (lf 100617260679318) (lf 1558296054712582170) (lf 3342661)) (node (lf 120409073868939) (lf 106115557138589) (lf 1892455) (lf 123154966773776)) (node (lf 127005875298439) (lf 113813212455051) (lf 1925295) (lf 128655343566906))) (node (node (lf 110511187435657) (lf 132503030833297) (lf 16443416787) (lf 1139544861982818492)) (node (lf 117108257235091) (lf 136901614297241) (lf 68725987057749) (lf 3408225)) (node (lf 121508719730837) (lf 1441187618644951072) (lf 1908841) (lf 1277980)) (node (lf 11879653513) (lf 15906480331) (lf 134706483716307) (lf 128656685744206))) (node (node (lf 95117487743115) (lf 102816619585683) (lf 118761685926038) (lf 3178789)) (node (lf 1253401) (lf 1414163272302936090) (lf 123709890863261) (lf 3539307)) (node (lf 53328528744465) (lf 56630151028807) (lf 59930564976683) (lf 1572928)) (node (lf 1053937981860438154) (lf 13893165199) (lf 139104664576213) (lf 136354072559706))) (node (node (lf 113809185431687) (lf 12416622741) (lf 119311441666201) (lf 3326259)) (node (lf 7969714099905612644488) (lf 68723570860085) (lf 12986944727638820388896) (lf 3219847)) (node (lf 434217) (lf 99135754527527676485877768) (lf 139104396091627) (lf 113261912113206)) (node (lf 15906349229) (lf 132506252353743) (lf 843831) (lf 138554169589866)))) (node (node (node (lf 13355786375) (lf 62125695688721) (lf 133605361377491) (lf 1711436585663037500)) (node (lf 12013707411) (lf 35737953542169) (lf 121510733373595) (lf 3359055)) (node (lf 981886983818403978) (lf 139101174472861) (lf 6912794663) (lf 138548129792016)) (node (lf 1035927981531652230) (lf 120410416439435) (lf 1080992568866095278) (lf 113262583201856))) (node (node (lf 1812062219) (lf 132504104607889) (lf 16443482325) (lf 3293443)) (node (lf 954862087519248530) (lf 106115288604825) (lf 123709890978005) (lf 3539297)) (node (lf 8117414157133615939732) (lf 106115490054304) (lf 13282196222757367775272) (lf 113260167282716)) (node (lf 15637749897) (lf 14027432077) (lf 134156727894226) (lf 138552290541646))) (node (node (lf 95118293082253) (lf 837769598330101906) (lf 1777753) (lf 3162407)) (node (lf 84122774184073) (lf 103916399583387) (lf 9298167940976811344076) (lf 3375473)) (node (lf 106113677893785) (lf 127008023060679) (lf 1630361895557480490) (lf 1835104)) (node (lf 4094042157) (lf 62127843434573) (lf 1135043461982863540) (lf 131956428636256))) (node (node (lf 927837190414786694) (lf 1499191) (lf 136903762026649) (lf 3506491)) (node (lf 7969822190145161560200) (lf 68723839311917) (lf 123709823844560) (lf 3473789)) (node (lf 1482921) (lf 13490512009) (lf 139104396091565) (lf 126456051843126)) (node (lf 26941189349391) (lf 123709085556881) (lf 8121131113) (lf 136355683172466)))) (node (node (node (lf 11208417415) (lf 106114751783085) (lf 1089990970954121427) (lf 139104664527037)) (node (lf 12013756563) (lf 106115288719541) (lf 120960977617050) (lf 3539279)) (node (lf 85837127663781805736280076) (lf 9298023808194401697964) (lf 15638257863) (lf 102264782405656)) (node (lf 3825606697) (lf 981897982156300426) (lf 1657386792527724592) (lf 128655746220096))) (node (node (lf 10403045515) (lf 8855301943827497287824) (lf 1761367) (lf 3514795)) (node (lf 100615582834823) (lf 7084382990303170461848) (lf 139103053766869) (lf 3342691)) (node (lf 1318945) (lf 696393) (lf 136905372803273) (lf 126454307012636)) (node (lf 102816082665643) (lf 8707854109071898132620) (lf 133605831098546) (lf 131955757547606))) (node (node (lf 1171471) (lf 4094107701) (lf 66526963769369) (lf 3359023)) (node (lf 101715631349911) (lf 103366643761306) (lf 9298154428528259072156) (lf 3506545)) (node (lf 123708011454621) (lf 127008023044231) (lf 130307900334251) (lf 1982578)) (node (lf 11879686315) (lf 53331750412305) (lf 991347) (lf 128658296356966))) (node (node (lf 114910844559497) (lf 101717107957927) (lf 136903761928345) (lf 3408193)) (node (lf 50031738707979) (lf 106115557187757) (lf 123709555343520) (lf 83572547584016)) (node (lf 56628540203047) (lf 15638143177) (lf 1080994218401956012) (lf 136351656640566)) (node (lf 1360112928808026126) (lf 132505178546321) (lf 8121032761) (lf 1360112928808026126))))) (node (node (node (node (lf 1204363) (lf 1450033) (lf 8855446076609906933904) (lf 136905574121688)) (node (lf 7674638256168252850312) (lf 101167352135830) (lf 51133398278171) (lf 3547567)) (node (lf 120407060603019) (lf 103916399599773) (lf 15705358563) (lf 105562780467216)) (node (lf 127004935774343) (lf 58829979639883) (lf 1974447) (lf 119859250413626))) (node (node (lf 92919001325703) (lf 132503030849681) (lf 5973385237) (lf 139104597278908)) (node (lf 46731190542357) (lf 136902151184567) (lf 68725987057755) (lf 3539291)) (node (lf 121508719730843) (lf 1441187618913452080) (lf 127008828350631) (lf 128653061865496)) (node (lf 11342766217) (lf 7315529805) (lf 1085497268139327664) (lf 119860592590926))) (node (node (lf 13624500363) (lf 133602945179827) (lf 118211661586583) (lf 3244315)) (node (lf 819738705199775878) (lf 33539064422427) (lf 139103322218709) (lf 3391851)) (node (lf 53328528777233) (lf 14228750536) (lf 1117020816129196200) (lf 1425454)) (node (lf 102816082649227) (lf 1504245711217672206) (lf 139104933028083) (lf 126458467762266))) (node (node (lf 96216999387275) (lf 12148170901) (lf 136904298930391) (lf 3162419)) (node (lf 119307280490633) (lf 35738222026797) (lf 1585320401323098144) (lf 3252619)) (node (lf 864779649611399312) (lf 5973352521) (lf 62129722712141) (lf 131953073193006)) (node (lf 11879686285) (lf 114912858316945) (lf 942167) (lf 131957099724906)))) (node (node (node (lf 9597689991) (lf 62125695688745) (lf 133605092925651) (lf 136904768684216)) (node (lf 5570256915) (lf 1515577) (lf 1558295504352788506) (lf 3342663)) (node (lf 837755303000948874) (lf 139101174472885) (lf 7047274567) (lf 126453501706256)) (node (lf 819750800968704134) (lf 129207314784459) (lf 1892559) (lf 131953878499386))) (node (node (lf 900812294115631238) (lf 106114751733905) (lf 14832836821) (lf 3195139)) (node (lf 99516339658901) (lf 106115288703129) (lf 68725987057741) (lf 3473761)) (node (lf 121508719730829) (lf 106115557105825) (lf 66528037642343) (lf 100066027552796)) (node (lf 15637815465) (lf 13758980237) (lf 134706483716275) (lf 131955220676686))) (node (node (lf 112709673787531) (lf 133603213631667) (lf 972895731106496662) (lf 3227941)) (node (lf 31337759285257) (lf 1414162721943142426) (lf 139103322218653) (lf 3244397)) (node (lf 53330676293657) (lf 56630687948871) (lf 1630362445917470794) (lf 1687630)) (node (lf 1053944578930204810) (lf 936862535504150670) (lf 139104664576181) (lf 138553095848026))) (node (node (lf 113811198697611) (lf 16443187381) (lf 136903762043033) (lf 3359035)) (node (lf 7969822190145161576596) (lf 68723570860077) (lf 123709890961569) (lf 3375485)) (node (lf 434221) (lf 14027399367) (lf 139104127639757) (lf 117659958689846)) (node (lf 15906218125) (lf 123709085573265) (lf 712759) (lf 133057014022256)))) (node (node (node (lf 10134610055) (lf 62126769446957) (lf 120410953375891) (lf 1711436585662906428)) (node (lf 10403111059) (lf 66524816023605) (lf 120410684874907) (lf 3408207)) (node (lf 981886983751221386) (lf 139100905971869) (lf 15638257891) (lf 85772107743256)) (node (lf 1384489) (lf 129206509461643) (lf 1974385) (lf 119859653066816))) (node (node (lf 10403029131) (lf 8855301943827497320616) (lf 14832803989) (lf 3326211)) (node (lf 1237015) (lf 136902151184553) (lf 123709890977997) (lf 3162467)) (node (lf 8117414157133615939724) (lf 106115489988768) (lf 136905372803303) (lf 117658213859356)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 134156727894194) (lf 123159664394326))) (node (node (lf 112710479126669) (lf 1089973376486105234) (lf 53332287348761) (lf 3211559)) (node (lf 101715094462613) (lf 102816351084699) (lf 8265136760400524181660) (lf 3408241)) (node (lf 123705863938201) (lf 118210990497927) (lf 15906726115) (lf 1884262)) (node (lf 3288702989) (lf 53331750412361) (lf 1117027414004367540) (lf 133055940280416))) (node (node (lf 927837190347636870) (lf 3825655859) (lf 136904298930377) (lf 3522875)) (node (lf 1269787) (lf 68723839311901) (lf 1013430876934635680) (lf 3506557)) (node (lf 1482925) (lf 14564335817) (lf 139104127393965) (lf 128655075131446)) (node (lf 1360113478899417126) (lf 132505178579089) (lf 8121131097) (lf 138555109113976)))) (node (node (node (lf 13355901063) (lf 97318524526737) (lf 981902380739747986) (lf 139104664395965)) (node (lf 14161240211) (lf 101717107974297) (lf 120960977551514) (lf 3359067)) (node (lf 103914654638235) (lf 9298010295745849426076) (lf 15638257831) (lf 113259898847256)) (node (lf 7046832169) (lf 1053955576194228362) (lf 1657386792259289136) (lf 131954281152576))) (node (node (lf 11476787339) (lf 1466419) (lf 5839151175) (lf 3547567)) (node (lf 118207768879239) (lf 9150449853405433594024) (lf 121510733455517) (lf 3178857)) (node (lf 18143888220177) (lf 178126521466952) (lf 136905372803241) (lf 128653330300956)) (node (lf 96218878664843) (lf 1695823) (lf 2007157) (lf 133055269191766))) (node (node (lf 43431850270727) (lf 3825639445) (lf 123709622509781) (lf 3408175)) (node (lf 119307817394327) (lf 846779546229620890) (lf 9298167940976408625308) (lf 3539313)) (node (lf 106113677861009) (lf 963883583378350214) (lf 15772442795) (lf 2031736)) (node (lf 12684992683) (lf 62127843434513) (lf 991335) (lf 131956831289446))) (node (node (lf 6493974569610265067656) (lf 101717107957911) (lf 8265118743802991411352) (lf 3440961)) (node (lf 10404224881745549475850) (lf 106115557187741) (lf 1013430876934635680) (lf 85771570872336)) (node (lf 10847144912192706764806) (lf 14564270217) (lf 1135039063399170220) (lf 138550679928886)) (node (lf 97318524510375) (lf 132506252353681) (lf 8120901689) (lf 97318524510375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d923fcc4150891 0x1d8a3b2c70d042a 0x1c1a3b1c2150436 0x1c0e3b187030426) (w 0xd1a3b1c3db0781 0x17ac3e047fb86ee 0x1ffe05f80088ffb 0x1ca2400c6fb0cf5)) (q (w 0x200e3f887d508ba 0x1a12402c1cb0011 0x117438c46858c7e 0x11b41a348078ebe) (w 0x202e37d865c9013 0x1c02337c6fb0cdd 0x1972406c75b07c6 0xa3c143465d9002))) (q (q (w 0x20461d487fa901f 0xd1a409c6fb0da9 0xd1a1f5c3e707d6 0x6e416e4815877a) (w 0x206640586d4902f 0x114240dc2130659 0x17843dc481d817e 0x1ff43f1481f8bbe)) (q (w 0x17bc3be47fd903e 0x178c3b7481f8bc2 0x1dd23b7c81f0f82 0x1f8a3e0c5df0bc6) (w 0x1f063e0877d0bda 0x1d2c40fc1bb03f1 0x94c00448218e8e 0x193437586669047)))) (q (q (q (w 0xc9a333c1710482 0x9bc2ed482585d6 0x170c1768614904f 0x83c299859a9053) (w 0xdbc1bb84509057 0x20be1318254905b 0x2042418c66f0cf5 0x127427c84fb0852)) (q (w 0x11bc3074833893e 0x20de2e385b8906b 0x1ab241cc2af02f1 0x13f241dc6f10de6) (w 0x1acc358483d87da 0x13a4420c683107f 0x1a62422c32b1087 0x8c419c46998db6))) (q (q (w 0x21261fc84fc908f 0x198c34dc6b30d35 0x1bc4379867c9097 0x40c0838008909b) (w 0x21460828008909f 0x1bec34f48538202 0x19d242bc6ab10ab 0x1bcc338463d8c7a)) (q (w 0x18f631e86a490b3 0x194242dc8550ddd 0x2a40b886430da6 0x12dc1f483468153) (w 0x132c26383468c87 0x21760dd87588ca3 0x127a41cc2b51071 0x118c404485f8716))))) (q (q (q (q (w 0x2186420832a9013 0x1a040fd863b0cc1 0x45400381128cc3 0x4561f283468227) (w 0x218e2cf863f0dbd 0x21963d985e30ed9 0x1d24433c5ef0ea1 0x21ae31f866490d3)) (q (w 0xa32436c21d066d 0x13041a3486f8316 0x21ce37986f090e3 0x5e243ac46f0c15) (w 0x21143aa48778352 0xa4c3ec48458e9a 0x5e243cc7730f32 0xad40bc487b843a))) (q (q (w 0x1d442f0875e90fb 0x22062f1875e90ff 0x18e432948838e92 0xe5424f463982e2) (w 0x22162e3860a8ca7 0xb6243dc22110f5 0x221e17e833303ba 0x182c30785cb10ed)) (q (w 0x22260e3800890ef 0x1e82445c4170899 0x1f623b5c76b0bc6 0xcca3d0c7730bc6) (w 0x171c2db488d844a 0x22460218008911f 0x1aac449c6fb0d29 0x1a8637986a0912b)))) (q (q (q (w 0x1d3a44bc5c70c0d 0x6bc0bc4899878a 0x794305860f04e6 0x227611583369137) (w 0xcd419c847b1135 0x2d244dc2a502c6 0x9c61388437025a 0x126244fc1130091)) (q (w 0xba43a248a1872a 0x99c05a48a385d6 0x229e2618132914b 0x22a623184110899) (w 0x1efe2f585e50f7d 0x22ae17d824305b1 0x1f12456c63b0db1 0x22be39d87db0956))) (q (q (w 0xb3237dc6fb0d89 0xb02458c2f10376 0x1fa160c17302ee 0x1b12459c039007e) (w 0x200436248b59026 0x2006206844a8d8b 0x2245bc84d0651 0x22ee03688b980d2)) (q (w 0xd1a45ec6fb0ddd 0x6cc1c148bf881a 0x98c13582da9183 0x23160ee81789187) (w 0xb2a463c67b0651 0x5e2464c3291062 0x77c0e648cb8356 0xba466c2db05c2)))))) (q (q (q (q (q (w 0x197419548cf86fe 0x21cc36b48d183f2 0x234e379865e8daf 0xa4c39548d58ce2) (w 0x20c4166472b8522 0x235e2b2875a9063 0x19da46cc0970011 0x19bc377463f8c7e)) (q (w 0x236e25886128cef 0x1a0234ac8130d29 0x188a31dc6d90c76 0x8bc0bc46d98ada) (w 0x12f625e88709027 0x10c42eb48718932 0x202405d844a91bb 0x238624982dc91bf))) (q (q (w 0x19cc471c6db0d91 0x18a413986228ce7 0x239e0dd855291cb 0x19ce2a986730599) (w 0x952474c6f30d8d 0x16942be48eb84ca 0x23b631f82c88b4b 0x1b1a40cc81903f1)) (q (w 0x10d431446c791a6 0x1a24375869291a7 0x190a1c4c33f0712 0xfb427a4643896a) (w 0x1a4e18086268d13 0x1d9e3b382110e25 0x1d9a477c1f30426 0x159430c47678e06)))) (q (q (q (w 0x164c2c7819491e3 0xd4c22f8346832b 0x1142479c453089a 0x128a47ac46506a6) (w 0x15942ce48f7882a 0x23ee1a9834691f3 0x1cca47ec4b7068d 0x10bc1a348ff85e2)) (q (w 0xec4416844d1203 0x24161c583469207 0x241e22f8465068d 0xd1a484c35b08a5) (w 0x5cc161490b88ee 0x243e0dd8780921b 0x1762488c42b068d 0x244e303860f04de))) (q (q (w 0x8ea48ac4b511f9 0x1a5a11dc23d02e6 0x181a11ec6710de6 0x183a338c52d0b7e) (w 0xaf248bc28f0a5a 0x6cc2a2491984c6 0x183a48dc6070c16 0xfa408a491d835e)) (q (w 0x19964318664822b 0x218e14381a50321 0x247e27e83c90891 0x190632086ef0c31) (w 0x141a490c2650669 0x176a491c5910b1a 0x249e30f892584e6 0x24a602883110261))))) (q (q (q (q (w 0x13e2495c9230b6d 0xd1a496c44d0856 0x93c146492f87f2 0x13f41d884f89263) (w 0x24d612782e09267 0x5d414e81910509 0x24e617e82dc926f 0x24ee19c81e50669)) (q (w 0x24f627d837709f1 0x24fe30f82730641 0x139a4a0c37106bd 0xd1426d494390c2) (w 0xf8c27544d989b2 0x251635986dc89b7 0x20724a3c4150899 0x10d42da481d9012))) (q (q (w 0x150423586069293 0x181c0d9860a9297 0x114c1b8844c8367 0xec41dc8082929b) (w 0x30c0628008929f 0x128c1d5849c92a3 0x274169810e92a7 0x255e12785bc92ab)) (q (w 0x25660b283f509f5 0x188a4adc4670899 0x1141cf495d83da 0x5e24afc49d0932) (w 0xbdc194496183da 0x9a42d885d692c7 0x13e40ad840292cb 0x259e1a2834309ea)))) (q (q (q (w 0x190624486410d3d 0x1a7e22384450875 0xcd24b4c5650a9d 0x11cc1a3496b82aa) (w 0x11c4485496d88f2 0xfce1f9892e9217 0x122436486db0d45 0xb62364c3870aaa)) (q (w 0xc236dc26904e6 0x3e0448085001e 0x1232497c35908a5 0x215c273496f894e) (w 0x251435849718916 0x251610c859a8d63 0x25124b9c24f0b6d 0xadc0bc45338a66))) (q (q (w 0x25d60258048928b 0xce24bbc1cb1269 0x68c0c84979845e 0x25f618a833492f7) (w 0x5e2346c68d067d 0x94075497f8306 0x260e42686189303 0x2616224801f0899)) (q (w 0x261e2cc86b109c5 0x1bc637986f10c31 0x1122379c1630669 0x16724c4c98506c2) (w 0x1154273498b87b6 0x263e233891a931b 0x6424c8c46709e9 0xa141438993803a))))))) (q (q (q (q (q (q (w 0xa1c0ba8992932b 0xecc27a4993850a 0x26661a38997876e 0x5e24cdc42d1235) (w 0xa8c142499d8556 0x268604d8286933f 0x268e2e582470b6d 0x26962cc86d70c25)) (q (w 0x181a4d3c2d104a9 0x10b430349a98a6e 0x26b62e386229357 0x16f24d7c605050d) (w 0x6a42a249b18abe 0x26d62df86169367 0x126219fc68b067d 0x9a42ed438f871e))) (q (q (w 0x176a345c5b50b7a 0x26224c9c8271326 0x225427449b788ce 0x11d430548958786) (w 0x1a9635986a49373 0x2622359c10d0945 0x131c31149bb88be 0x26fe1158178937b)) (q (w 0x224e0c6510c45 0xd6422449c38132 0x271e148832c938b 0x22924e4c2a70c15) (w 0xc8c3b34095812a 0x229621a89268ecf 0x259a454c0bb1151 0x18d400049278992)))) (q (q (q (w 0x18de31b80008c6b 0x2317c62f0001 0x18cc00046318c62 0x18ce32681708003) (w 0xdb20b8c64f02e1 0x1b942f8436d8d22 0x191637486448be3 0x1ada325c6870c95)) (q (w 0x1bac32a464d8dd6 0x195637686b88c9f 0x18c2317c6ed0c5d 0x1b9c0b846318dce) (w 0x6369800082e3 0xcfa31ac6a90c69 0x19e432d433f8d52 0x19b633c866c8cb7))) (q (q (w 0x259231bc6790c6d 0xecc2d24679885a 0x1a1e35086968b4b 0x1852348c27f105d) (w 0x4c0c846a98cee 0x1ade0f281788027 0x44235cc0430399 0x27c46646d38086)) (q (w 0xb1c2a946e5800e 0x1b9e31d859c858f 0x8ac374c23102f1 0x1bb621589488dd7) (w 0x25262db842d0b79 0x259631381ed0af9 0xbd431c4967937a 0x186442d848c937b))))) (q (q (q (q (w 0x272e17884ab01f2 0xcda4e6c5c91351 0x26c20f49cf8622 0x274e050841e93a3) (w 0x1af24eac5010b79 0x13ea4ebc5030c6e 0x276626683f502b6 0x1852373c6e70655)) (q (w 0x10242dc49db8dae 0x27524efc23f13bb 0x203a4eac23f0812 0x634004480f847e) (w 0x278e180862893c3 0xa124f2c95108a5 0xea424c49e78346 0x27a625b8991082a))) (q (q (w 0x114a4f5c41908a5 0x11c44e649ed86ba 0x27c6439861693df 0x122a4f9c6850651) (w 0x213430b49f590b6 0x15941c3864093ef 0x2516158894493f3 0x1b024fac9f50c2d)) (q (w 0xcfc36846c1867e 0x261446c46d18ad6 0x2f400449fb889a 0x27fe186817893fb) (w 0xce419a81e50471 0x8ac17e83369403 0x28162b285989407 0x188a4d5c5a11355)))) (q (q (q (w 0x127a4b2c5d112ca 0x167a503c38501ee 0x18a2504c32d0c76 0x6c2294a0b84e6) (w 0x283e0a48942941b 0xd42508c3870911 0x20fc2714351801a 0x3431b868e9427)) (q (w 0x13442698346801b 0x8cc11681788c6f 0x28562b286128d1f 0x12241a484090891) (w 0x26c21147638ec6 0x15aa50bc4510892 0xd441e0456b8d9e 0x103c2da43518786))) (q (q (w 0x30422846cf8b9a 0x286e2e785b69433 0x5e250ec1850515 0xc5c0bc4a1f848e) (w 0xebe1d780809443 0x1b0a511c0c513d9 0xd5422446c38c72 0x185c41d84e6944b)) (q (w 0x28a642084e6944f 0x1bb43454a2b8652 0x4341cc849e945b 0x4341cc84a0945f) (w 0x3c604a80f08943 0xb6a518c30105b9 0x283a519c5b90c3e 0xd742284a0f85d2)))))) (q (q (q (q (q (w 0x72c08282dc946b 0x2fc05d8008946f 0x28ee1f984fa9473 0x285a372c0a10dc9) (w 0x285a51ec34306de 0x127a51fc34306aa 0x1c04f8a41873e 0xa12521c95f0842)) (q (w 0x24405a4a45849e 0x5e2523c0f301ea 0x12fc1a34a498612 0x8d419c4a4b8986) (w 0x293e2df8608949b 0x14d2528c35708a1 0xa9c19946c18d82 0x13a441d861894a7))) (q (q (w 0x188a41dc4b105e2 0x11ac2284a558ae6 0x11841a34a5786aa 0x31451a446188d6) (w 0x11f423a834694b3 0x297615c833894b7 0x1fea52fc4351225 0x182a3fdc42f0762)) (q (w 0x7944654a618bb2 0x299615c860e94c7 0xa2a533c2eb0651 0x1272290c4510a42) (w 0xbac1954a698206 0x694140818e94d7 0x29b6228852b003a 0x29be2e982a10c11)))) (q (q (q (w 0x29c61aa8a6d0c1d 0x29ce2b883090c51 0x29d62e983050c4d 0x244a53bc5890a11) (w 0xa3253cc34306f2 0x19c42cc4a7b849a 0x21cc35788ad0c26 0xa8430546718d5a)) (q (w 0x29fe13985d894fb 0x14ec540c2ab0c1d 0x2a1601580f29507 0x1762543c63d0915) (w 0x5e2544c54502ea 0x250a545c3170632 0x90c0bc4a8d85d6 0xa2c1438185151f))) (q (q (w 0x26be4d785b69523 0x5e253ec5cb14f9 0x22dc30b4a938366 0x2a5625e89ac916f) (w 0x2a5e1ed8565130d 0x13a254cc22d0b4d 0x21543b14a9b8d62 0xeb424c47639126)) (q (w 0x13044d64a9d876e 0x2a8618889fe953f 0x1182551c83f0d95 0xb6a552c415153a) (w 0xf6c5024aa7849e 0x172c12585b89553 0x11845528a9e9557 0x189418584d6953f))))) (q (q (q (q (w 0x1892552c5c7135a 0x274c2db4aad8aea 0xbf419949d38b6a 0x2ac61278994955f) (w 0x31a326c64d0c65 0x6bc2a24ab38006 0xd0c2e8891a956b 0x14fc29b8190956f)) (q (w 0x2aee2b886249573 0xb6a4b2c965068d 0x9cc16d4abd8132 0x2b06358859c957f) (w 0x285a561ca4b093d 0xce2562c34306a6 0x2b40514ac782d2 0x2b261878178815b))) (q (q (w 0xd0c26b4acb8626 0x85c10c8638959b 0x86612c8666842f 0xccc29682070b35) (w 0x56419a42598c12 0x2b461538334959f 0x1b8619f86e10b89 0x25da569c3ab1201)) (q (w 0x30c2264ad5821a 0x17242da4ad78832 0xb8256dc40f15b3 0xeac4884add84a6) (w 0x2b7e35884ea9223 0x106c5344ae18b32 0x2b8e214842294d3 0x24be04f8097125d)))) (q (q (q (w 0x2b9629d82bb0c1d 0x2b9e29d82ab0c11 0x167a574c3450af9 0x10642244aeb8d62) (w 0x18f631e82cc95db 0x2bbe20a83530891 0x182a578c23f0509 0x1fec3034af38ba6)) (q (w 0x11dc3284af58c46 0x189a57bc4fd09f6 0x1a6c3654af98b9e 0x2bf61f2890a95f7) (w 0x189257fc2b70c1d 0xbec0bc4b0183d2 0x2c1621885d89607 0x2b0426d4b078c12))) (q (q (w 0x8a40bc44db87c6 0x51c5134ac1845e 0x3e42454b098962 0x7404d80089617) (w 0x2c3e1ad8450961b 0x2a2546c4a71519 0x344213825f0116 0x46c245819d03ae)) (q (w 0x2154194832b023a 0x1ad435586850c96 0x11a422840a985d2 0xbdc258894281a3) (w 0x75e14d877c823b 0x109e253884314d5 0x29aa3bec2f70efd 0x18ec47c48439306)))))))) (q (q (q (q (q (q (q (w 0x117414d8a2a9307 0x2c4e18181789623 0x98430b4b15860e 0x29aa130c2f30652) (w 0xd1a58bc2eb1062 0xca258cc4cd0992 0x1cba58dc2e5052a 0x1df626684cb0efa)) (q (w 0x16d258ec10905b9 0x107a58fc4310852 0x10bc47e4b218852 0x274621489d091fb) (w 0x2c8e27388570911 0xce2592c24b05b1 0xcd2593c22f056a 0x2cae1868b29855e))) (q (q (w 0xb6a4e7c229139d 0x24c09d4b2d84a6 0xe040074093826e 0x16da597c089036a) (w 0x184a598c24b0b96 0x27416c46018c02 0x11bc3914b3385ba 0x1cb243cc29110f2)) (q (w 0xbc43964b35828e 0x22c433b88f0966f 0x1b41e7467785e2 0x16f43ae4b3986b6) (w 0x297e52f86069677 0x2a264898a891235 0x1be03780710011 0x1132038c5930e8d)))) (q (q (q (w 0x2c3422848d991b2 0x19940fd4b3d8892 0x23e40dd88188ccb 0x20c6418832a9033) (w 0x95259fcae308a1 0x2d062de85b504d2 0x114c226837106c1 0x2d1620a85bc9687)) (q (w 0x10542da82690b79 0x2d1c12a85bc968f 0x260c5354b49882a 0x62c14549838436) (w 0x2d360a787209697 0x1dca5a7c58b0fa5 0x10a4228487990f2 0xb225a8c35b1212))) (q (q (w 0x1b1c2a948d591aa 0x2d4e1aa83468d8f 0x13b647c86b109d9 0x189c31283b709ad) (w 0x16fc4ed859a96ab 0x276e307860b0a5a 0x7da4e3c213138d 0xdcc2284b578cba)) (q (w 0x187c53f4b5986fa 0x78c0f7804894ff 0x2d76194874c96b7 0x127a5afc35508a1) (w 0x2d8635984210856 0x7dc164817b15e1 0x1082578c86b0c7e 0x15dc3144b638856))))) (q (q (q (q (w 0x2bf657e84fa96cb 0x25ca1b1c37106c5 0x269c2b04b678b8e 0x188c31283ab04ca) (w 0xb442b049a78ade 0x2da631186250922 0x127a470c62111c1 0x156c470862705a6)) (q (w 0x18244178b690ab2 0xd1c230837d13a6 0x16dc2da80a1134e 0x18922accb1f0b8e) (w 0x98c0bc85710612 0x156430581b3105e 0x171c2db85b50142 0x238603087008ab3))) (q (q (w 0x17b43d549a78e9e 0x84c3a64b698eda 0xd3e1a783c496d7 0x2b825b6c3df0b3d) (w 0x17b43ef4ae187b6 0x2b843aa4b6f8ef2 0x2dce2f5875696e3 0x17ac3a84b758ea2)) (q (w 0x1ee42f7877496ef 0x129c3b047b996ee 0x22b42cd4b798ea6 0x2df62f6875696f7) (w 0x2e062c48b7f8e92 0x1e525c1c3db0785 0x16642cd83db0426 0x1d340a4872c970b)))) (q (q (q (w 0x2e260ef81ce970f 0x64e10285910325 0x108a343c6870785 0x5e25c5c4930856) (w 0x1a541e14b8d837a 0x189421a85d68d2b 0x2e462db875c971f 0x2e4e0c480bd0519)) (q (w 0x2e562db8949104d 0x29ca5cbc26b05b1 0x2e3e1848571171e 0x175a5ccc42b083d) (w 0xa407648d391a6 0x98e1318b969737 0x2e5e0d581a50409 0x1eba2eac8d30ba9))) (q (q (w 0x1d12469c3dd07c6 0x167a3a2c4a70952 0x11743904a9b9536 0x18142da4b9d8f9a) (w 0x224c1e14b9f889a 0x18e435e85029743 0xf061c383c08d7b 0x2d0a5d1c3870785)) (q (w 0x254c1cf4ba58832 0x624146439f8946 0x2ea61588178974f 0x1f3a5d5c29d02f1) (w 0x1d163a287390962 0x2eb62c085830a0d 0x2ebe27c893309b9 0x1afa5d8c5c70c49)))))) (q (q (q (q (q (w 0xbec19a46bf8c9e 0x2ed61db857c9767 0x13724eec5bf13b9 0x22ba5dbc3410686) (w 0x2edc49e47458e8a 0x24f615b8338915f 0x189a5dcc5010aa1 0x31a5dac625176a)) (q (w 0x8125ddc44d130a 0x26b43ae4bbd80d6 0x1d4443f85e7177f 0xfd41fd83469783) (w 0xde42d184009787 0x78c0bc45a38766 0x194425e84d6978b 0x2f1e21a86370762))) (q (q (w 0x182c5e4c37d1365 0x26cc3074bcb8c12 0x2f2c2ec84310686 0x2f3e083849e979b) (w 0xd042034bd18732 0xab43a44405880a 0x1d4443f85ef080f 0x2f561ed84e897a7)) (q (w 0x177c3ae8bb10ebd 0x16bc2844bd78bca 0x2f6601680ec8a13 0xcca5edc30b1639) (w 0x179c3ae4bdd8602 0x15b450586d897bf 0x282e29e85a68db3 0x177c5eb875f03ca)))) (q (q (q (w 0x2f862ba85830eae 0x1d7c3ae85c715e9 0x1d5a57ac5df0bca 0xde457a8be38b06) (w 0x18a257ac57517c2 0x199a5e3c625178e 0x97c04582770b56 0xca408d82cb033a)) (q (w 0x1a14325863f12e2 0x13a442286b50152 0x1d540a484a901f2 0xea41a3408b8e9a) (w 0x2a620a85cd0932 0x1d4a12fc5e517c5 0x2a41f9808b8116 0xf4430f8bc10b9a))) (q (q (w 0x22a054cbc705c6 0x2a431189c1097a 0x1d2c396825f0eba 0xb8c18483190626) (w 0x15d40e983d1178e 0xb2407c8a868117 0x12f4204823f0ea6 0x26b42da85b7094a)) (q (w 0x1d642a381bb0b8e 0x16042c1875d0e8e 0x169c12f8587175a 0xc640f2874b0e5a) (w 0x15d40b982e30612 0x2f5c5f1408b8116 0x2bd42ba808b0153 0x74e022810e8117))))) (q (q (q (q (w 0x151e2e983050c49 0x2cc42d5c5e50eb9 0x10bc4d487570a0e 0x464270848509ae) (w 0x98c35c88c28c97 0x1d52131c5870c12 0x1d4c396864b0ca2 0x98c29e84bd0c6e)) (q (w 0x15b453a83b70ba6 0x6ac2d342638a8e 0x15b62f487488a8f 0x171c155864b8eba) (w 0x14fc333c1b30c1e 0x29d62c18b7c908b 0x2bd61558a878e92 0x182430d861f0151))) (q (q (w 0x13d2054c53f15ea 0x11844344af587e6 0x188c30485730556 0x8c45ee4bc18a7e) (w 0x97e12f875c978f 0x199c0548bc10b8e 0x98c333c1790a7e 0x2f062f6874884c7)) (q (w 0x174c4d487570542 0x21140bc85d30c16 0x242c3288a54908b 0x2f864d685aa97af) (w 0x2f842b9846116ed 0x1d725f0c5370eae 0x2eb42f28be38b6a 0x1d340a489710812)))) (q (q (q (w 0x3e42b98625061e 0x10bc3a9872d068e 0x2f8425284bd0c6e 0x5e43ab8bd70eaa) (w 0x14fc29e85370c06 0x211422a82630e96 0x2f5e135860884c7 0x11844334be18ba6)) (q (w 0x189453787490ae6 0x5e22b9c5d317c2 0x98c42285730152 0x15ce2f787488153) (w 0x1d5a422c5e50ead 0xadc30447bf8f7e 0x174c5eb862697c3 0x2a613180a90cce))) (q (q (w 0x1232131c3870ea5 0xff41a34667870e 0x2f9629b875697af 0xd825f3c1090939) (w 0x2fa62118a17000a 0x2c8218bc3170c4d 0x5b41204beb88c2 0x18d432c866b02fe)) (q (w 0xb24166800b011a 0x202c33781f703f2 0x18d60dd83270cf6 0x19bc0fc80350599) (w 0x18d433d86599016 0x196231ac1bb064e 0x6ec2a846598376 0x2fb642581fa8cd7))))))) (q (q (q (q (q (q (w 0x45a5f7c539068d 0xa9c5574bf1808a 0x18dc18c862c97e7 0x16142c785448c5b) (w 0x2fde153860e97eb 0x95a5fcc2a30671 0x2fee13485b10142 0x2ff61bc85870a89)) (q (w 0x2ffe1a183450805 0xa1a600c2690509 0x30c0044c0397f6 0x11241b98988980b) (w 0x8741898332980f 0x2a6e1f18a9a9813 0xa2c142809904ad 0x30360c081789817))) (q (q (w 0x303e1a0896d1091 0x1d2444185ed17c9 0x30462c4875697cb 0xdcc3074c138bbe) (w 0x66c3604c158892 0x305e17f83348d83 0xdd40174c198572 0x1c040a887549837)) (q (w 0x20ce25d883282a3 0x307627d845f0229 0x8e260fc90709f9 0x13aa610c3f31786) (w 0x119447e4c2387b6 0x16960f485a491fb 0x29fa4e8c44313a1 0x27c5c54a7f886a)))) (q (q (q (w 0x5460a8874c9717 0x2c9a595c1551655 0x55460c4b2782be 0x2e9e0628ba69833) (w 0x21e251ec3771479 0x5dc5c748798646 0x30562358c14971f 0x1d208ec1490239)) (q (w 0x2b12039c0730006 0x53c588407588d6 0x2c460f1857c958b 0xe8602284950741) (w 0x30964a485db0b6d 0x43a506c0171419 0x22da613c003000a 0x2e241024c2985ee))) (q (q (w 0x30ae41f84e69713 0xc3c1994c2d8962 0xa741994c2f853a 0x30ce48589c89863) (w 0x64261ac3871395 0x114261bc257000a 0x5c1454c3986c2 0x1ab443988f09877)) (q (w 0x30fe0c58bca987b 0xa2a2a8c5650aa1 0x5943804c3f987e 0xf7c621c7551883) (w 0x100c27a4c4587b6 0x311e1a183450856 0x16da361c6c30a69 0x9cc3044c498a4a))))) (q (q (q (q (w 0x1c341ef87a89897 0x18241348286989b 0x14bc304875e989f 0xe1c2aa452f8a5a) (w 0x314e612875c98a3 0xc262ac42d0899 0x8ac5f94c578702 0x22ac35c82da98b3)) (q (w 0xcca62dc2fb02ee 0x3041434c5d8dd6 0x31861278b9498bf 0x141a631c3871741) (w 0x2914632cc25030a 0x17545564c67849e 0x12e43144aad8aea 0x31ae266890698d3))) (q (q (w 0x2912248c4910891 0xb62636cab10346 0x2aba637c20504fa 0x10b42ec4c71843a) (w 0x22ac0ff833298e7 0x88419941ff85f6 0x11408848ab856e 0x2a2263acb3305ba)) (q (w 0x92c3ae4c77886a 0x31ee0b2875498f3 0x16d263ec09f0b79 0x10544c24c7f882a) (w 0x30f661e8bd49903 0x1d5a641c109093d 0xbec4094c858b1e 0x204e19a833905fa)))) (q (q (q (w 0x321e09e81470e02 0x1d32644c5b90eb9 0x1aca643c149190e 0x26d43054c8b8732) (w 0x23c436b88f8936b 0xb741838a8e8daf 0x29dc2b04c8d85c2 0x8a41178a8e94ef)) (q (w 0x324612782d8991f 0x19c45ea4c938eba 0x5e40ee8336992b 0x291400e8286992f) (w 0x2a3c1434c99849e 0x5e264dc01d0306 0x327e62d8c9d910e 0x1892650c26f0b6d))) (q (q (w 0x2e2c31345d58baa 0xdc448046798cf2 0x2db2651c44d08a6 0x32445c74ca58a5a) (w 0x1d3a5c7c2fd0386 0x214c3964ca78b1e 0x30165d38c049953 0x175a655c493083d)) (q (w 0x2ba65da85d515d2 0x31d2656ca9d0af9 0x6461d4caf892a 0xde41bb860e9877) (w 0x32ce23387549963 0x32d6233847b0191 0xa1c627824f1609 0x119c23d86090192)))))) (q (q (q (q (q (w 0x93c12185d8996f 0x32ee0c281789973 0x1c6265ec3051491 0x7a42ea4cbf8182) (w 0x8543804cc195d2 0x331606182869987 0x26c658689b10399 0x324283844312ad)) (q (w 0x2c144d880070396 0xc045fb860901be 0x6140d481810306 0xa8c0d18339050e) (w 0x26c617e82fb02f2 0x26c4663c5df0ebd 0xbec0bc81850eae 0x277430b49b185fa))) (q (q (w 0x177c3ab49dd8916 0xbec0bc81851993 0x289c3aa4ccb85fa 0x4f422a8cb70b7e) (w 0x1d7c49e8bf70c12 0x4343a984ab1996 0x26c417080970012 0xbfc39682e3050e)) (q (w 0x60c15183010ec2 0xbec0bc81a90346 0x5e4151828505fa 0x1d424d8c2fd05f6) (w 0xe1c3a74cb78bce 0x2c1c5fb4ccb8eb2 0x2a0a667c53f199b 0x17943ab853b160e)))) (q (q (q (w 0x1d7415185dd0ebe 0x93c17e82fb02f2 0x2a1c4d8c9b10602 0x1d5c4d88bc0960f) (w 0x334e2c4875899a3 0x14ec643898d0c1d 0x1bdc41f8883056e 0x12c42c4875911e2)) (q (w 0x1d54583875b19a2 0x1d8417f872d05c6 0xbf417d81790602 0x2c14307498d9362) (w 0x58c19c49b18c12 0x2f845d44b07856a 0xa844ce4ba98c12 0x16442ad81cc933b))) (q (q (w 0xc1416d4be183c6 0x2afe55f8972990f 0x3346021804711ed 0xc9a66ac2bd0c15) (w 0x1b942dc46618cc2 0x25764ae862699af 0x1db266cc1bd1665 0x2a266dc7ab02fa)) (q (w 0x207a66ec3330456 0x293a363c1bb0d8e 0xc4c0544a4f8a5a 0x171c3044cdd99ba) (w 0x19ce0dd867299bf 0x33863d483870f89 0x3372671c30105b1 0xc043124ce5928a))))) (q (q (q (q (w 0x33a62c3874699cf 0x1f1a672c08b19c9 0x50c37e4ceb8bda 0x178c3bd4147828e) (w 0x1cb237ec75f0bba 0xc3c19a477b81f2 0x7e442583c299db 0x33c642e82ce99df)) (q (w 0x1d7a679c85d03ed 0x33de3ae8cf58bba 0x10544a98ca30939 0xdcc1be87f899f3) (w 0xdbc1bb87f899f7 0x241ca8c0699fb 0x1fe42dc85190132 0x2b4c21a86ed1902))) (q (q (w 0x33e447b8cfb068e 0x2b4e20a849d12a6 0xcaa67fc1c31921 0x66c29a4d018426) (w 0xa9c14245358a22 0x2bfe29d8afe9a07 0xc15982a1018d 0x19b43714d05800e)) (q (w 0x19b612d82410b8a 0x23be47787030f3d 0x19aa683c1ab046d 0x6b411b4d098aca) (w 0x3242685c0850102 0x16e2686c2fd0382 0x2642264d0f849e 0x248c2af81cc9a23)))) (q (q (q (w 0x345611483369a27 0x1232486c1771219 0xa5c31a463d8c7a 0x17742f185df05ca) (w 0x7bc0f48084852f 0x345e252813685cb 0x1a324dec2f31379 0x7da68cc4af095a)) (q (w 0x2f414548d591aa 0x302a68ec18d1a37 0x170c35e4d1f8b52 0x68436145c18b82) (w 0x7e4005817e8b87 0xdac27546bd83ee 0x138a1f0c3e10b32 0xf6c1c445998c02))) (q (q (w 0xf8425384af095a 0x22b441f88f111f2 0x19f4340868310e6 0x221c4c5650656) (w 0x193c35e43e18202 0x26842de44ad8c66 0x129c274460184a2 0x193e32980088c67)) (q (w 0x22dc37b85ff1855 0x17dc51546538c2e 0x15522fcc6530bf2 0x19bc37d82cd140e) (w 0x268629b86088ca7 0x15aa503c47b0c15 0xfbc27e417182e2 0x171637185c48ad7))))))))) (q (q (q (q (q (q (q (q (w 0x107a371c21b16d9 0x1232515c5bd1292 0x27d22a6c6190a9a 0x27724fac4090b7e) (w 0x21f24eec8730d42 0xf8c36b487d8622 0x172c158860a9857 0x18ce1f186329a43)) (q (w 0x25b2691cbc309f9 0x79c0984d2587ca 0x28ec23884f89a4f 0x13ec2398bc29a53) (w 0x171c3134d2b89f2 0x1bce15786f29a5b 0x9ee0fb827b0591 0x9ea697c5630cd5))) (q (q (w 0x235213dc80b0cde 0x19ec412827704f2 0x242a13dc2eb04f6 0xac419a4825896e) (w 0x34c6253861691ab 0x242a424c90b1091 0x34ce27d84fd099a 0x7ea69ac5050ab1)) (q (w 0x12f43134d37840e 0x34ee05082549a73 0x14aa69ec2b9140d 0x185269fc5890a16) (w 0xe242a94a4f949e 0x1bec0dd85650cb2 0xbac109832b0cf6 0xfde1fb8bd68713)))) (q (q (q (w 0x1b4432cc1bb0591 0x1094370816f04b6 0x21cc30c8617074e 0x19ec33e83670cde) (w 0xbac1958427151a 0x23410c416f894e 0x21210cc2cd0592 0x9a45e6436780aa)) (q (w 0x2e400443a79796 0x337c1be8ab4884b 0xdf431b46d1910a 0x2a364428cdf1a5a) (w 0x174c2a2837d0c15 0x91c50d4a6f94de 0x2ad62fe859a9437 0xab429c847d0c1d))) (q (q (w 0x994135828497af 0x239e1c388e69a83 0x302a6a1c1811815 0x242c27c4d458ba6) (w 0x35261fd86509a8f 0x2652695c1611a55 0x352e1538537044a 0x35360bc8acb1a29)) (q (w 0xc826a7c30702f1 0x354616d82e103be 0x23426a9c88905c1 0x16fc4f84d558422) (w 0x16fc22a8b0893e3 0xe061c0802e9613 0x234c38483db0e25 0x355e21a8cb891a7))))) (q (q (q (q (w 0x13ac25383dd0f4d 0xdf423f4d5989ce 0x356e3058609085e 0x75e39581d70e35) (w 0x2a4a38dc5c713a5 0x2f4212472b8b8e 0x84403088d0884b 0x262e109898a9527)) (q (w 0x1d726aecc9b0011 0x1ac45ea4d5f908a 0x2dac2cf4d619316 0xf6c5ea86af115a) (w 0xf6c5758bd49ac7 0x25621c809495d7 0x206a6b2c03d0221 0x35a65ea8d679082))) (q (q (w 0x1d726b5cc130eb1 0x171c3ae4d6d8bba 0x5f45f6834e9adf 0x22e04580a8869f) (w 0x1cd25f6c8850eb9 0x302a6b8c7a701f2 0x178c3a14d73830a 0x8fc62f472f8e5e)) (q (w 0x35de29b860e9aeb 0x26521b3c22d06cd 0x15409b4d79951e 0xc00281109af7) (w 0x5e45478c869afb 0x1d0c17b87f69aff 0x25604a80f49b03 0x360e0018005022d)))) (q (q (q (w 0x7c21b3c3f106cd 0x15c09943f185c6 0x361e2e8860a9b0b 0x3d26bdc3191af5) (w 0x24c5f84d8994b6 0x2c40994d8b877a 0x2bc0754d8d897e 0x2a161548a849b1f)) (q (w 0x36462b883191761 0x364e14f824718bd 0x20250ec2a91439 0x32e43054d958096) (w 0x362e6c581369b2f 0x23c318864701fd 0x3fe127875c811f 0x1d6a318c9e10a0d))) (q (q (w 0x191e2968be51552 0x1d7a4f0c5ed1821 0x172c3054be59826 0xb6a6cdc2b31b33) (w 0x15943d74d9d8496 0x14ec3044d9f8f5a 0x33243af4da18576 0x369626286289b47)) (q (w 0x4a6d3c1490e69 0x129c3e44013834e 0x7ac0994da98fda 0x25243ae41eb863a) (w 0x296c027807e9b57 0x172c30440e381c6 0x36be2d786089b5b 0x1dd26d8c85b0c25)))))) (q (q (q (q (q (w 0x1c023bac5e90bca 0x1ba45744db387ba 0x17943e846e98602 0xc4c5564db58fae) (w 0xe1c6d983c29b6f 0x1f342f187709b67 0x36ee29d8aca9b73 0x2ed26dec9a71041)) (q (w 0x1d6a6dfc177061e 0x21ac0fd8cc39986 0x370e13985b69b83 0xef2410c8210eb1) (w 0x1fda03dc07d00f6 0x1d8203ec77f0bc6 0x2ca23fbc7590c8e 0x18440c4dc5861e))) (q (q (w 0x1c363d4870d189a 0x3c606080f118bd 0x23b635a81bb11d9 0x371e0ba81770471) (w 0x1d6a59acb350e01 0x37263a587611032 0x1d6a6e5c5e50fb9 0xabc43e4dcd87b6)) (q (w 0x21f615c8882855f 0x1da63b485e30f21 0xa2a6e7c2fd1a29 0x2a844b54dd181be) (w 0x1ca40a7879e9ba7 0x375e0a787189bab 0x37663bc85e30fe1 0xcd4114822f1755)))) (q (q (q (w 0x50c3964bab866e 0x8d40b44ddb8e32 0x1eca6eec3350666 0x2bca6efc71f08ba) (w 0x53437f4af38542 0x1d7a0a3c1470e2e 0x21543bd86671ad6 0x1d6238bc74b0d56)) (q (w 0x24f26b5c75b11e2 0x1d826f0c22f02b2 0x378e35688731a62 0x33326f2c1590671) (w 0x5d40d181af148a 0xf6c4014de78546 0x138427384e91bbe 0x377e0a687189007))) (q (q (w 0xa8c4234de98e02 0x1c9622b87249bd7 0x37b638f81430e69 0x50e39481430e81) (w 0x18626f7cd411815 0x2ca6f8c7b51b3e 0x37ce0988137086e 0x1d62526c1591499)) (q (w 0xc5456748d791ae 0x34b44ae8ac8959f 0x150423f4ac98b8e 0x37d666f8885163e) (w 0x37de2e38d5b1591 0x8a40f48da502d1 0x36da6d2c3350666 0x5c4984db782ee))))) (q (q (q (q (w 0xcd40908ddc9bf3 0x5e414e8c5b0db2 0x33946db8a8f05b6 0x106c06446d98602) (w 0x267c14385bd0306 0x32b43144db78546 0x8bc5fd8169098a 0x5cc19a8333176a)) (q (w 0x114c0108b42995b 0x14942de4ddd8516 0x36ba6fecd031bf7 0x14743fc4daf8a2e) (w 0x14a42294dff97ee 0x14aa701c28b1c03 0x37fc3018283088a 0x10546fe8daf18fe))) (q (q (w 0x37ee6fd82849b5f 0x1fe26fecb1f0d15 0x16e429188270862 0x257a6ffc415172a) (w 0x38164138345086a 0xf74164823d0785 0x36dc38581bb047e 0x10543c287a50f76)) (q (w 0x269c24f849d070a 0xc7c526811f0252 0xce4199850705c6 0x5d411885830b02) (w 0x20a08fc2a302e6 0xdc01e80310452 0x43c61381690ff6 0x105447b84990242)))) (q (q (q (w 0x2b6c5fa8bf7120a 0x5e449d8251182a 0x43e5a38415168a 0x1bb43fc83cb0931) (w 0x43a11ec415163e 0x141c11e868b054e 0x5a2087c4150b1e 0xc7c19a8333045e)) (q (w 0x2b42385c17302ea 0x23dc24c8121024e 0x30543858905082a 0x163c283823d0d16) (w 0x8f615184150b16 0x2724304846b0a89 0x7a41994785854e 0x7160e2856103da))) (q (q (w 0x16c0f7839d0ac1 0xeac02441e183c2 0xc441988d26920b 0x293629384528663) (w 0x1c2e1178de50e15 0x267a4e7c159139d 0x141a4cfc17518ca 0xa9c6308bf58a4a)) (q (w 0x319612782871262 0x1f862ee85df0fc1 0x33323fac5e50fe9 0x35ca627c2a7189e) (w 0x31646bc4d2782ea 0x1fd43f14d73854e 0x90c62d47e18fc2 0x2a3c6478bf28feb))))))) (q (q (q (q (q (q (w 0x21ac69b833298b7 0x13ac0b486b505fe 0x7cc4d388d31402 0x316c6814d3789c2) (w 0xd0c1be8a6098b7 0x26541218ccd0a8a 0x5d46674a61854e 0x17943ef4ccf8546)) (q (w 0x17943d847ef8fde 0xf745d047b18f56 0xd642284ba18d56 0x1fa66e587e89af3) (w 0x36de09084931af9 0x1b6636c82a3178d 0xa2c2da8daf13a1 0x14ec28f85171bee))) (q (q (w 0x2f1e2e38cdf110a 0xdc429186cf0905 0x36926d7c44d08a6 0x2c045da4da58626) (w 0x22144e885b49603 0xc4c55d4dcb8b8e 0x114c1b884829577 0x171c5e54371889a)) (q (w 0x26540d183329bef 0x147c6a24e07850a 0x95a6a2cbf70c16 0x6a40c88995000a) (w 0x2fdc30585d31816 0x237462a85d684af 0xcdc6db800891bb 0x328c3134c5593c6)))) (q (q (q (w 0x4844f148dd91ba 0x5a40ee81e9191a 0x147c6818c5b151e 0x294c5688aff17ee) (w 0x68c69b41698602 0xa1c1458c8f02f6 0xa2c0d18a8e98b7 0x2dca69bcbdd050e)) (q (w 0x30b433a4db78b06 0xb8c55086590e5a 0x8fc12386eb14a6 0x1d6415381f3132a) (w 0x378c6ac4c2d8b02 0x1c043a982e30b7e 0x1c2c08f8a530c12 0x160c61682310a7e))) (q (q (w 0x1d843a580cd09c2 0x47e12f8db7054e 0x97e3af85831991 0x3794396411f823e) (w 0x23e441d82071986 0xf12616c75b0aca 0x330c4d3859f0a1e 0x7126acc75b0e9e)) (q (w 0x3144e183470726 0x14240bc8ddd182a 0x26542e585c917f6 0x1d446ac870b0f0a) (w 0x7cc2c487570bd6 0x179460841c5854e 0x1d640e2875d0a13 0x33427082a7185a))))) (q (q (q (q (w 0x1d6c1ed87610e96 0x82c32641c58e9e 0x23e4414882b0a06 0x304c3ac85651a12) (w 0x7143af85df0bba 0x224c37d88ad10e6 0x13ac35586af0d5a 0x1d8408f875b07b6)) (q (w 0x2a8208fc74f0e96 0x2a82105cad11bc2 0x33427083350e16 0xa8c4e781788c9b) (w 0x377c380864d053a 0x33408f813d1bb6 0x26545fd8988823f 0x193629f853d0a6e))) (q (q (w 0x330c4d38dc919a5 0x1e163a7875b07b6 0x1abc44988ad0389 0x19343ad8bd50d56) (w 0x1d7c1538bf70c16 0x115422b875108ba 0x7163a781f3023e 0x1d72105c1590415)) (q (w 0x301c2f28829882a 0x1cb410587850eae 0x1d840e28b790962 0xa9c5fb860b0c9a) (w 0x115c3a8845d0ebe 0x7160f9811f08aa 0x376c6ef820b0e01 0x11743af81c50c9b)))) (q (q (q (w 0x161408fc0cd023e 0x1e162c7811e838b 0x1d6c66184db0e01 0xbc447684e69057) (w 0x2654396823f0962 0x1594415870b0416 0x1d8406684e103e6 0x7143ad82a70e96)) (q (w 0x162c3ac41c58f0a 0x43a0e2c11f038a 0x18cc2c58753047a 0x1b742f2883f0eba) (w 0x330c38083e30b3e 0x1d6c5fb852d0ec2 0x1d442c787570b0a 0x19340e2845508ae))) (q (q (w 0x43e27080cd023e 0x26542a28bfb1829 0x16142c7810f0e16 0x115c5fb860b0ea2) (w 0xa9c32681c508aa 0x47c06684e103e6 0x1d7c2c78cc8821f 0x43e08f810f038b)) (q (w 0x36f208fc2a7178d 0x34e211ec1f31986 0x5e4235830f0ba6 0x47c6938da51a8a) (w 0x1dec24646dd854e 0x1b743a983870952 0x1d4411e8acf0e5a 0x1aac2f3886b10aa)))))) (q (q (q (q (q (w 0x1d3c1ed84eb0d6a 0x33743ad864d0e96 0x1d742c48759054e 0x1384066810f023e) (w 0x11546a2448d8b1e 0x334270811f091a 0xb2a08fc2a7021e 0x18fc3a9848d8ef6)) (q (w 0x13ac2b186b5152a 0x1b763a583db15c2 0x141c6e58a9f1be9 0x8fc36e874f0b16) (w 0x340c2a282e3062a 0x11541be8a530516 0x22143688df70a5e 0x193427085c719be))) (q (q (w 0x1d5c1538cdd0eb6 0x33408f87570b56 0xb8c656411f821e 0x8fc123865902f2) (w 0x1d2c6d284151bf6 0x14be2c185890eb2 0x19363a984a90e2d 0x8f4567872d0a5e)) (q (w 0x1ad443f886b0c7e 0x117406684e109d6 0x16243ac811f0ebe 0x1d6c2c7874f07b6) (w 0x376a297c10f0b06 0x334297813d12fa 0x34bc0f8452f821e 0x2d14668804d0a02)))) (q (q (q (w 0x288c13f80c30012 0x1cb432684151b5e 0x1bec11e89cf0452 0x1ad4355887f10d6) (w 0x1d2c06684e109d6 0x1d6408f875f08ba 0x163c3a783db0b12 0x5e418985830eb6)) (q (w 0x43c297829d0546 0x377c4e78700821f 0xa8c0bc810f1bb6 0x35b4066852f053a) (w 0x1d7c664811f0ebe 0x25c448410f823e 0x263416d82d9050e 0x96208fc24f1932))) (q (q (w 0x184c47885bf05c6 0x1abc35688ad10e6 0x82c39684b109ce 0x15944158cf50aca) (w 0x1d843ae85830eb6 0x16243ac84e1023e 0x10342ec420b821e 0x2de43968be70fea)) (q (w 0x1d8430988db094a 0x2aa4653423d8b7e 0x159411e86f5115a 0x182c29685370eb6) (w 0x11743a8875f17ee 0x1d64105845508ae 0x47c3b081f30b12 0x376a105c4e1021e))))) (q (q (q (q (w 0x334105813d182e 0x47c3ae8845021e 0x21fa105c10f09c2 0x1d746868c6512a2) (w 0xa740bc85890bba 0x43c153875f0546 0x141c630423d8416 0x8f42ee875d19fe)) (q (w 0xa8c0bc875f05fa 0x43c105829d054e 0xa0c0c28c9c8417 0x1d4462d84450a56) (w 0x5a42f384550c06 0x1fd4580850b1982 0x1d745ee85890b1e 0x1b641808335027a))) (q (q (w 0x334087820b023e 0x1d7442281f309c2 0x5a608784e1023e 0x1d4c20a89511b5d) (w 0x1aac43f88550cce 0xcdc252813d09ce 0x2f840ee80f713c6 0x93c6868c9105b6)) (q (w 0x2e3c3ac830109c2 0x1d7c6b6858f0e9e 0x78c04f8c54847b 0x32444ab82db03ba) (w 0x966180824f1a1a 0x5e422e823d1991 0xa7415382a30ebe 0x334087820b02d2)))) (q (q (q (w 0x350428f8608821f 0x11144a041698b96 0x7a411c420b803e 0x8f629b8bf68473) (w 0x11766e3827314a5 0xf12297c229063d 0x21ac44981fb0a2a 0x2db428ac6df0daa)) (q (w 0x6bc52e45d9842a 0x302a326c1551ba6 0xd6c0c846d9979a 0x3046ee84530516) (w 0x1c2e01081908dbb 0xa2c20781a701e1 0x302a078c0c1089a 0x182a0d3c995186e))) (q (q (w 0x265423786dd17f6 0x1b7c1f188f88dbb 0x8bc578875b0e02 0xb8c55082070dd6) (w 0x6ec595896b0672 0x32ec145471782aa 0x1c623c2c0c11b26 0x1d643b0810f0e2e)) (q (w 0x268238bc74b0b12 0x30aa11ec23d1612 0x1c0411e875b1986 0x5a4297423d8962) (w 0x8f40af8ad114ba 0x1cb417885890eb2 0x21fa0b4c7610e96 0x1be431f86591aea)))))))) (q (q (q (q (q (q (q (w 0x5a42c1875b11e2 0x1c5c39684b105e2 0x43c38c85890eb2 0x20d20b4c74b0ec2) (w 0x11bc11ec0c10a42 0x33d43ae8cb70a5f 0x43c38c81690eba 0x193441a8b7682d3)) (q (w 0x1d5c0878719198e 0x3c436e464d82d2 0x331c3ab8b7708de 0x43c38c81f30c9a) (w 0x1d5c2d581690eae 0xa9438c40f182d2 0x1c62078c10f01e2 0x374452e4169821e))) (q (q (w 0xa9444286d11bee 0x274c25e8ac88c9b 0x14e428b847508de 0x22142e3864d0a76) (w 0xcca23ac2a519be 0x11bc12b464d9602 0x95e15287e10f7e 0x11d61528cdd08e9)) (q (w 0xa94297875117be 0x193236ec0f102d2 0x1e147018bfb0626 0x162415280c118be) (w 0x1d7c6b6887f0b06 0x19360b480f10dba 0x5a40788475198d 0x193412b864d0eae)))) (q (q (q (w 0x3c60f980f102d2 0x6141278589193d 0x55419d4169948a 0x14bc3ab425785fe) (w 0x1d442ee85e50ebe 0xa9408f875d17be 0x1384078810f0e32 0x1f742f587ba81e3)) (q (w 0x47e47887ca821f 0xa963ef85eb0f79 0x11d639e85eb0e6d 0x15ec2bc83b305c9) (w 0xa342928b9485cb 0x1936188889c8af3 0x315a1d0c3ab0741 0x7cc47746dd836a))) (q (q (w 0x1cde1218abe8e2f 0x333a3c2c53f1a95 0x131c4b347bb99ca 0x1f7e0bb8aac8f7b) (w 0x335a415c429188d 0xa9c666489d84a6 0x23b665782dc91b7 0x1ef2477c17518cd)) (q (w 0xddc53c47bd8b9a 0x7fe14e81fe92cf 0x2902071c0df01c5 0xe7c210842b068a) (w 0x283400d8b3e8843 0xc3c6e38c3092fb 0x29062ab85069387 0x33b253cc22f17f1))))) (q (q (q (q (w 0x15943e94aad853a 0x2b261518bdc957f 0x2b22567c0f10ea9 0x28c45e281e30dd2) (w 0xa32374c3010baa 0x44404b825917ea 0x7340f189e30972 0x93c64882db0086)) (q (w 0x9440e942598602 0x2b262de849d0932 0xe72570cbdf0ea1 0x2c72578ca770b16) (w 0x273c4ff4b0985fe 0x25b64b684fc963b 0x11ce27c84731475 0x79417d8de702f1))) (q (q (w 0x1edc2f387d69477 0x6bc46d47d781e2 0x1e143044b2b82ea 0x1e16153826504e6) (w 0x19da40cc3df1031 0x325c648467781f2 0x1d1a59fcaad0602 0x9340044b8f8b22)) (q (w 0x2cd659a8754972b 0x27fa5e3c87b0e8d 0xce419a8221043a 0x2eac53c8b1c93ff) (w 0x21b6188886c963b 0xa1c14582431819 0x2b3c3a34bab98e2 0xb2c4ef8b0a97c3)))) (q (q (q (w 0x2622585c66f10aa 0x5d46a14be7881e 0xc4410e833297eb 0x206610a8818843b) (w 0x225fcc2a31a4d 0x31406181791a1a 0x1644632899f0fea 0x12624cfc589049e)) (q (w 0xf7c6e44c0d882a 0x1d6466187010e9e 0x16242c78c11934e 0x1d4c2558676982f) (w 0x19de3a587590e5a 0x3c43aa8165182d 0x368c6b6899f0e8e 0x114a60bc75b10fe))) (q (q (w 0x381413f85b50a46 0x164460b4c2b9bfe 0x241c4964c2d9b46 0x1d6a496c3f51786) (w 0x30c63b086778cee 0x91c6a082731891 0xcd419c81e5063e 0x162420a8c2a986f)) (q (w 0x1d1c61b858f1862 0x21fc6b68589133e 0x368c2c88c2d1b46 0x21fc4cf8d6c9857) (w 0x30443ad4c2d9b46 0x1e2438687d29823 0x16242c78c108e1b 0x28941a34c318e8e)))))) (q (q (q (q (q (w 0x2c746188da2944b 0x16446158c2d182e 0x2c7612f875f1b46 0x23725fac2a317e9) (w 0x2f14671827f0cf2 0x33040b98aaf0aee 0x1fd43748ae90baa 0x12e456446798602)) (q (w 0x23764f389948dd3 0x5e2374c4150dd1 0x4fc38049e79576 0x199a09fc7190e5a) (w 0x3e42548bd510ae 0x2b263bd875290af 0x2cfa60bcaad02f1 0xcdc19a8cc10546))) (q (q (w 0x21fa151caad0602 0x368c2c482590cf2 0x9665f0815d163a 0x1d4c20a84b90931) (w 0x330c6778385070e 0x269c3ad874f188a 0x1144f2467982ca 0x1ba424e84990a46)) (q (w 0x19e2374c4150972 0x163c3a587590376 0x9643a3887f19ee 0x2f8458e8da30b12) (w 0x19e61898d1484b3 0x33ba4f2ca791a99 0x330c3a983df070e 0x269c3ad874f0e02)))) (q (q (q (w 0x1ba43ac81bb167f 0xa8c3a3887f0e96 0x368c2c7858904b2 0xa8e58e8cf717c2) (w 0x13ec19b85a50c51 0xa8a2d2c4cf062a 0x96455685a513ca 0x2c746d1858917c2)) (q (w 0x368c2c18da30b22 0xa8e1268cc484b3 0x30c2dc843106e1 0xdc620c8ad704a2) (w 0x1d322d2c0c31115 0x2dac0fb46e99bae 0x1e040a7871c9117 0x291410186da8e3b))) (q (q (w 0x248c4958c61184a 0x1cdc61246db849e 0x1cde12789770a0e 0x279612788631261) (w 0x2b0a5b5c83f1845 0x129c4784c2b820e 0x218e4318a7a985b 0x25cc515861f093d)) (q (w 0xb6c1708507008e 0xc246bf4c3192ee 0x2e5c5224c3785ba 0xc2401e81790302) (w 0x71c64882e1060a 0x93c6184b97849e 0x30dc0e08d7e9863 0x30c60038c30986f))))) (q (q (q (q (w 0xb6a315c5630c55 0x2d5c1954c47972a 0x3156342881a96af 0x315256fcadf0b3d) (w 0x13ac56f86b50bfa 0x18ec40d45fd8426 0x17ec2ff859f18ab 0x288409a4c578426)) (q (w 0xac01686371af6 0x2ac0a980ea98b7 0x316e0558c5a98cb 0x29ea633c40f0b71) (w 0x131424e4a7b8186 0x327e1858c46992f 0x233e07788cf01d5 0x2b12656c02d0101))) (q (q (w 0x106c2de4caf85d2 0x10e409c4cbb84a2 0xd0c2148c388873 0x93443144298846) (w 0x10a62148b4290c7 0x17e625382eb0bf1 0xb74023800716c1 0x1cdc0044c39988e)) (q (w 0x311e04e8c7c8e6f 0x31f63ac86670e9d 0xb2a561c3911585 0x1a0c33a8329101e) (w 0x33064c18758901f 0x3262664c38b1215 0x842284ccd98c2 0x2d442118908999f)))) (q (q (q (w 0x144be4cd7800a 0xd042b789c092fb 0x33760e382e09383 0x2fdc6818bb71365) (w 0x17346334ced82ba 0x34362e4898e98cf 0xf9408a840f11e5 0x94420c85bc87cb)) (q (w 0x1c0868b6091e7 0x345622384a296c3 0x100a693c3910931 0xa043074d2f92ce) (w 0xe44086849e8503 0x228e451874a9a73 0x142c004895113d5 0x349e693895e93d7))) (q (q (w 0x12726a1c2130b35 0x260c3a648d991b2 0x86e10d87009a8b 0x2bbe4838aef068d) (w 0x1d326a5c207066d 0xd4c3284c299852 0x31de63b891a9ab3 0x55c06e8885176d)) (q (w 0x206603088189adb 0x35d61a2841312bd 0x23c2225c3570895 0x2d4c3fc4d7f85ee) (w 0x6cc48c85b696a7 0x35fc3c949198c16 0x364e398878d0f1e 0x119c4e6840f136d))))))) (q (q (q (q (q (q (w 0x20bc4908254939b 0x248658c84f8905f 0x10ac21a89c5131d 0xdbc2244da588ce) (w 0x36f607b82ca9b5f 0x1fb43da86670f9d 0x37461d5839a9b93 0x231e166866f118d)) (q (w 0x122c08fc11f0f91 0x372643986a11b92 0x6e00d801708a1 0x1e8c61ac5651869) (w 0x1ccc3cb879d0f2a 0x30d43ad4ddf8f3e 0x1d4c3a787590e5a 0x1ecc2ef87aa986b))) (q (q (w 0x37960a587189bc7 0x379e1ef869511f1 0x1d52675cceb0ee1 0x178c3f54de99bd2) (w 0xc3446a4dfb8eee 0x5360a68726861b 0x19f442a88730a99 0x35c44638a670cf6)) (q (w 0x1ecc38f8b190536 0x119c234846505d6 0x1eb43da87a70f2a 0x1d322a6c4a50f52) (w 0x50439a47b594d6 0x11a42328b190e3e 0x18f2463c7a90f2a 0x18f246ac3870ef6)))) (q (q (q (w 0x1e5a6ffc0f905e2 0x53c3934b4d969a 0xbac08f4e038f3a 0x284c37b411f8f2e) (w 0x1ad434287b49427 0x284c47847b589ce 0x1d34175875b07b6 0x1846774a138eb2)) (q (w 0x382612c8dfa9c0b 0x21541c382c70ccd 0x6ec46a42c78df6 0x382e17588d58eb2) (w 0xe1c0dd8dff0e59 0x22c43964dff9c12 0x122c353863f0eb2 0x1dec2c189890812))) (q (q (w 0x161c3a384a5176e 0x22c62c087610ea6 0x6ec1758a930e01 0x1d3c3b087590e9a) (w 0x1d1c09e815d02b6 0x13241f9858709fa 0x5ba458c8b10b02 0xd0c26a416f8bf2)) (q (w 0x275424445f98682 0xe1c0dd86590aaa 0x155637d88550cde 0xf740308ba109d1) (w 0x299c31f821893ab 0x824244867b0d4e 0x6ec2aa85ed041a 0x1d643ab816f070e))))) (q (q (q (q (w 0x1d1c20487550e9e 0x12942c185871312 0x22c42fc85970b52 0x5be3a6875305d6) (w 0x1144079801506c1 0x2dfc37480c1055a 0x160c09e87551b46 0x1604458816f0bf2)) (q (w 0x165e14789b482df 0x36624dac5011459 0x1bae11586eb128a 0x161c3a380f116fd) (w 0x5bc45887550b06 0xc36186817882df 0x5642d38a5d165d 0xee41db83b1046a))) (q (q (w 0x22c629f8a80846b 0x28920b7c16f0ec1 0x133417589f90812 0x1d6c3a687590992) (w 0x5bc252874f186a 0xf02516c7531b46 0x11244498a5d8692 0x27e447884090dde)) (q (w 0x17ec4d24ba187b6 0x1d7c2b283db0bee 0x284c2fdc7590eb6 0x28b4252874f0eaa) (w 0x352c47c4a2d82de 0x190435182e3115a 0x13f420483d10912 0x1324266815d144a)))) (q (q (q (w 0x21941c389cb0e5e 0x38243e08dd90aca 0x28b40b784a504b2 0x21940788b8e8c83) (w 0x138a6a5c7a91bc6 0x17ee37b883f0bf6 0x184c2fa85f7152d 0x15943aa83db0bf6)) (q (w 0x1d643af8d4b0eb6 0x28b40b784a50c82 0xbac3a645f78ea6 0x1d7c60985f68bf7) (w 0x19063568bd48bef 0x181a12ac41904a9 0x28b626484cd17de 0xde4533813d1a65))) (q (q (w 0x162461a4a97851e 0x16445364d4b82de 0x14e41aa85ad0c1e 0x36665168b19144a) (w 0x17dc6a584c9099a 0x67c1b586c29c13 0x1b5447c84e31552 0x159416383db0d56)) (q (w 0x1e543cf879d0f32 0x67e17582ed05de 0x1d3c3ac8ba10eb5 0x38242c4819f0eaa) (w 0x17cc0b784a50a1a 0x17b43bb419f8bee 0x26434842ed8fba 0x113460a85bd05df)))))) (q (q (q (q (q (w 0x1d644fc875a8fbb 0x2c643a787dd0812 0xb142528507186a 0x1f762fb819f02de) (w 0x2a5e3058a970c0d 0x1dec4db89f51235 0x1c024fac4a5176e 0x22b40ad875b0dc6)) (q (w 0x14b41bc86811a66 0x13f2371c607152e 0xc9c09e828f1962 0x16343a3821314d6) (w 0x185c37c86850eb6 0x2c6425286e30b7e 0x1f743a789f50e9a 0x1b8e2fb819f02de))) (q (q (w 0x1f762b28db10ccd 0x1d5a371c5fb0dc5 0x1bec1e0854f0a26 0x15941ed86ef1126) (w 0x1d641c3875b11e2 0x14442cf45138eaa 0xf6c3a3888b0426 0x1d6c3aa858d0372)) (q (w 0x2a5e2d685610eae 0x262261ac2ad18bd 0xeac43588ad152e 0x135437c86f5076e) (w 0x17e42df84350c2e 0x67c371874f0a26 0x17dc48d84a502de 0x5bc37185f9033e)))) (q (q (q (w 0x23c442d8666833f 0x17ec0cf874c8a27 0x32c42d68a6c833f 0x16da371c53906aa) (w 0x2724303882f0a2e 0xae40a6871090b7 0x5e45ea893b139e 0x155441f87e70fa6)) (q (w 0x53630b86ef0dee 0x28b451286e309f9 0x1324266815d1632 0x17dc0cf85911a96) (w 0x1bde0ac8c108dc7 0x14745764a2d858a 0x53242dc60710b6 0x1d3c42d85bf0b96))) (q (q (w 0x136457f84a5145a 0x53616285910e8e 0x216e30385190b69 0xb142c886f70e8d) (w 0x239c45a86468def 0x1d6c3aa87590aca 0x22d6303874f0c8f 0x191c1148a65001d)) (q (w 0x1d3c1628c1102f2 0x172c26a83b10772 0x1bdc56888b5086a 0x16443a3814d05c6) (w 0x3e2fc84d915fe 0x3a0a6cccb0911 0x67c0b786e30b12 0xac412a400f8bee))))) (q (q (q (q (w 0x272430585b50b6e 0x1d043ee873e8c8f 0x1dec4fa82f10e6a 0xa9c5bf46e3894a) (w 0x57458c84fd1962 0x141c32385bf0dc6 0x3c2fb819f058a 0x57469946e382de)) (q (w 0x263c3038bb706f2 0x3c59b89f48def 0x37ca39ac16f0bee 0x360c4a281e10622) (w 0x10642d680c70006 0x20b415382b90892 0x2c6427e8cb106de 0x1bdc2e5873502ba))) (q (q (w 0x67c0b782c50dc6 0x18ca0f0c00f0bee 0x367c38488d30ce2 0x3252319c7a90f5e) (w 0x1d6c3aa8c4511ae 0x4f40ac8633027a 0x2e841718ad08c67 0x1d6c3aa875916fe)) (q (w 0x2e02319c6330e9e 0x16343a3875501e2 0x247449e46338c66 0x17b438242b7856e) (w 0x78431984d88ce3 0x67c0b784a5001e 0x216c224400f8bee 0x67e215843502df)))) (q (q (q (w 0x1d1a007c00f0ea5 0x3c3b041e18b1a 0x1536463854c801f 0x160c6ef8e0b171d) (w 0x13842c4854d094a 0x160c08f454d801e 0x5044b1867d10e6 0x1c843cb87390536)) (q (w 0x12942c4854d0f9a 0x31ac007846908ce 0x119c6d1411f801e 0x219208fc11f001e) (w 0x37fc3a3454d84b2 0x9646dc45f78b22 0x16242a685f70c67 0x47c0078467094a))) (q (q (w 0x153412c87c08a9b 0x3c233811f18d6 0x15365098754823f 0x1154252874f0b06) (w 0x17de007811f0b12 0x368a371cabf0fa9 0x28443ac46f78bee 0x180c2da84090e13)) (q (w 0x1aac10388550b4e 0x1d5437484e70f6a 0x1d4c25284550e9e 0x1294283874f0a9a) (w 0x13541db83b108aa 0x11bc2fb811f085e 0x7822a6c00f0dee 0x6740ec81710426)))))))))) (q (q (q (q (q (q (w 0x21cc53382610c32 0x250c35a86ad0d0a 0xe94175854b09ce 0x1ba43a684a508aa) (w 0x1bdc237854d0eaa 0x3c217811f09aa 0x676110893c82e3 0x220a0ecc2590f41)) (q (w 0x9860b8822184b2 0x36ca2a5c56511cd 0x269c35582ed1126 0x37a43a384e701e2) (w 0x12942c182350b0e 0x1ab416386f0846b 0xf6c2b284e30d56 0x1d62163c2ed16de))) (q (q (w 0x138c35586fb0a96 0x16443a3875b07b6 0x4a445542c7858e 0x268c10e89ff02f2) (w 0x3c43a382a71246 0x12943a78235058e 0x10bc26a84d908aa 0x9843a9846f0eaa)) (q (w 0x3e0b8800f023e 0x78208fc11f0ea9 0x47c5c0821d81e2 0x25a2007c171001e) (w 0x1d6c3ac811f870e 0x1f442f6877282e3 0x3e0078760846b 0x3402130c5ed0efd)))) (q (q (q (w 0x1d343ad868505d2 0x1dec24586a70e5a 0x10242c887470ea6 0x13f2163cda3144a) (w 0x4f409f854d87f6 0x30444142c7858e 0x13f22fbc35508a2 0x368a378c3fb02c2)) (q (w 0x129412f82c70bee 0x133c32884c70996 0xd5c40e42c7801e 0x1cd670187d28def) (w 0x1cbc6fd88570f41 0xba431e47739bb2 0x1cec67081bb01f2 0x215c3cf477f8fa6))) (q (q (w 0x1aaa399c79d0e66 0x1e841c38bd50ec6 0x1d523dacdd91bf6 0x32bc39347dd970e) (w 0x2154333873f0fd6 0xca23f5c8030d56 0x1d043f882e90bfe 0x215434286ab17aa)) (q (w 0x102424589710d4e 0x1ccc3f580c1089a 0x1d3c3bd87730eaa 0x129412f87530fba) (w 0x2642de45ff858e 0xd1a399c44d1682 0x1aac40180c116be 0x1d3c3da870910aa))))) (q (q (q (q (w 0x134451284090eaa 0x368c252800f09a6 0x1ba42fb86368e13 0x3c3848da30eaa) (w 0x1d4c12f85ff058e 0x1c64060880e858f 0xba43338ac50d4a 0x1d343af87591106)) (q (w 0x3b22fbc77b0e5a 0xb1a2ffc0ab0176 0x133c3aa42c797ca 0x1c261a08acc8d4b) (w 0x29423b9cdcd0e9d 0x1f7419447eb818a 0x3e41748b0b0cf6 0x171c3e287990e76))) (q (q (w 0x16dc13f89188fe3 0x2d642838af71ada 0x2214328853906f2 0x1d6a401c5c70c0e) (w 0x1d4c396875910ae 0xa3c3f885370e9e 0x12942e38607110a 0x14de00782c71006)) (q (w 0x1d1c3a988d50e9d 0x1b3c5aa82e30b0e 0x129429b85071236 0xb1c40187090b8e) (w 0xb1c40187dd001e 0x10643484537801e 0x2d642838c070b6e 0xb1429b86370a72)))) (q (q (q (w 0xb1c2e38607110a 0xba44f94537801e 0x122c396874d0d4e 0x2bdc09e87530ef6) (w 0x181c252865106f2 0x1a46442828f0b8e 0x1a4438485811235 0x1a4620485890b8e)) (q (w 0x1e643ea8c4d1411 0x1d6c6b481e08fe3 0x1d54147874f0e9a 0xacc6c88178901f) (w 0x14f440787550dd2 0x301c34884cf0c6e 0x221425285370b12 0xb1c2e386070366))) (q (q (w 0x216c22742c7801e 0x206c31d8b848a6f 0x203e37487548d23 0x33c2167c1bb059d) (w 0x1dec24586a70c7e 0x22d611082c6905b 0x141c49582550b69 0x5942a642558b22)) (q (w 0x231e63186aa8a9b 0x2356355885518f9 0x3ec5c1800d06a1 0x177c1c383c101fa) (w 0xf6c3af875918fa 0xd1c2158448801b 0x141c1db85390a32 0x5e45658abb1762)))))) (w 0x181c0d986470562 0xb1c45a85c7110a 0x7dc00f058a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,31608697469327922303123167638359539219689709830203),(7,76171292748756839694975035),(9,126455515504777),(13,118761685377159),(55,113811198722191),(56,1695790),(57,113261375783055),(58,9187568539678377894089),(61,71334740848004539675189385),(62,138555109589116),(69,16980582641),(71,3062420740409147867142),(73,8117414157133615882380),(74,606655908033303576105819775112),(84,139104932995244),(86,64383048328715367900954771),(104,1013428126947156118),(113,616559730283776518244101374091),(120,106115153797167),(125,73450397984372782437875771),(127,102816619585650),(135,128658297241706),(137,119859250954395),(138,123709286916303),(142,4612122915974116933661),(143,109412398870107956041179215),(159,85772108693537),(161,8855139800492855271457),(163,702645114417979425),(166,12766200854575686836306),(168,123158188392481),(180,73450766806648320945479854),(183,75264635376620353927962834),(184,109416642166190359754530895),(201,55012618834602977764950150),(202,113811668656262),(206,1121502421832769696),(207,75264598429083513422274773),(211,599232499111769452597506064552),(217,136905573990569),(226,2031823),(233,914332989407846546),(235,1116992773347090489),(236,136354475810912),(240,1925166),(245,41875144472763757057525538908229812372),(255,7121285486199667286183),(261,119310837670039),(267,1842034374364004401),(268,6368958884011645846577117779017768),(269,79172421034033),(270,129205569773665),(272,2031809),(282,126458871070816),(284,8855504605810728960144),(285,1080969475564880016),(286,75264155639668449299849369),(298,604188190048851765555887505583),(299,7121285486749087408281),(300,16644579511),(303,2031857),(304,138550679928935),(305,119853948723275),(312,121508719665298),(317,37781330205429361757511722),(320,9187523502580444749975),(331,36573953939340721308172335),(337,968376736571383955),(338,131956832125040),(343,869298644347756697),(347,1121515067424448672),(352,1116994424628682904),(359,11585037195888675905562),(370,76171182140358783877128334),(374,128658296979562),(375,102266997989527),(390,9187347838004714799261),(395,1139544860908757149),(408,58337496888945382551404692),(415,222656742391880),(423,255041945181199821217651351566),(433,1035947225669755014),(435,72845418363038630533013646),(438,124523196739434889154707464),(440,74962366942651357987012755),(448,1049431081818857606),(452,309519165923789298674753200160),(455,1058466873409683661),(463,8634062630277010899082),(464,128657693171867),(467,623997044361407791257462661287),(471,62871706699349633019265160),(480,12322906976431257542726),(496,842259452384067718),(498,8966131047950527881366),(501,116562259992721),(504,8707655931444491026493),(505,132506252378321),(507,132505379938449),(514,1080987069898670224),(515,136901614051382),(528,599233709255209296722970951818),(530,100615582834826),(531,309514329630138468605683433504),(532,599232500292500697545736077446),(540,74054823978158554413744268),(549,7969961829224621981831),(558,616568195125877223662843969680),(560,136903762043084),(569,1085491220019675289),(570,126458199769116),(582,11585257889863274291250),(584,8154447287659701821638),(592,8670960626972128403595),(598,6125540256393235927987932551790632),(606,139103053766856),(620,1135030266232520860),(621,34156139337730741036646417),(630,2535581007247682056356713288040480),(644,1925235),(649,309519165923766794971609792538),(650,111527207249060129654824974),(656,70428452361209932601024662),(663,9187518998431128805529),(665,13577348635934797078569),(666,1621361843598065703),(667,616567893005273939377871536278),(675,8892393620597372297385),(677,896306371543924372040243961903),(678,1013428676904624273),(680,13356005721448725102634),(682,8377236837509392865375709563412527),(684,9335174031210683580598),(693,1013428677307007121),(694,1491059),(697,1491031),(700,623996742166805818611863011478),(715,114857140314784724117061689),(716,7708187196958688130282974519984208),(721,1067481219825541326),(722,986407080079843475),(725,1982567),(736,37783396502000237560561704),(737,36271648864101102483046444),(738,15053083660431359901748),(746,9335169527061367193780),(748,279805884750195533073965260814),(760,14462787848422581518390),(763,337598992265641145456830821805083821826080),(764,1135030266232520905),(765,105561505374267),(766,299615645240530850851462701088),(767,65289927079803932852248712),(768,1094498966614499475),(789,1139544860908814445),(790,9335151509361906786461),(791,216055242899462),(792,8634098644228005576842),(793,136354073157722),(794,18943669410322057190275958781503733807),(795,139103053611165),(796,224853617901608),(797,3023169),(798,27808651491857247890653210),(799,3547451),(800,15348200029416728420384),(801,1013431426891784399),(802,3449113),(805,1982646),(806,1085473624679514269),(807,8117553794560386285702),(808,139103322218696),(809,1022604971449958754996294475818),(810,3219811),(812,11585037196439035723823),(813,3350823),(814,2629935),(816,19647258430254539801411598),(818,34155991687194967395319822),(819,12765628834750780792858),(821,13355929156955920621615),(822,36272091640008663909163026),(823,3383611),(824,100065222647824),(825,32644945066126123295170586),(827,72544183234991230370684975),(828,1139516820207960209),(834,3547457),(835,1562793056464879630),(836,1085491220020134095),(837,9298276039463033012434),(838,224306009833544),(839,132503232192657),(840,34231515393912578560979619022712987680),(841,1139544860908855483),(842,1661872248267030542),(844,3481935),(845,3514703),(847,73752592532275843088703636),(848,3416411),(850,139103053258848),(852,1418702609883955260),(856,3023201),(857,986403780672577675),(859,103915929870504),(860,1053937981860438171),(862,747804643539490373091471999016),(863,2957607),(864,36271648864107700828045351),(865,36271648864101102147436584),(866,2974017),(867,32644945066125572801159182),(868,32342381650910976496230442),(871,1139544311555875029),(872,76473745663680668939780273),(873,981878737481195666),(875,37783101309053563100954672),(876,5111783787408652625982233968566452),(877,9298276039460415529135),(878,128103306305670),(880,36272091640008665385730100),(881,8855491120847081283680),(882,1053958323832209555),(883,34156139261156903793066016),(884,105563317608481),(885,9187573055922455978161),(886,133605831188693),(888,1013428676904296593),(889,1013416031648391321),(891,968386083560824967),(893,3383659),(894,16644980918),(897,864786795631353905),(900,1008927827197239452),(901,1035937327380496551),(902,38884462646547523806025379523173154863),(907,1080969473349263407),(909,76473745663672971553325268),(910,7084387477404552478753),(914,8486186877131357364311),(917,9335174031209408135340),(919,136351656935452),(921,73450582442805770187129014),(922,8634085138375918829601),(923,5111781311830436381587432015020166),(930,1135030266030686301),(945,8377170021389043374715695199281226),(946,8264925050529462878257),(947,1080959577744744497),(948,136351925583930),(949,136352328237120),(951,16644751542),(953,131955220553809),(954,15436529779),(957,85768014356507),(958,68010231737541454230691894),(959,318541518243955751490058822461470022262831),(962,75264524470952838343073969),(976,136354475720800),(984,133056343687246),(986,337599989572083012913872633198320449871904),(988,15436791990),(989,9187568552321285021865),(990,76473524289237686672859340),(991,16242229462),(992,16644882614),(1003,8929233055652651655215),(1006,123158188490785),(1007,9335169527061702738093),(1008,16644980966),(1012,133056612319338),(1013,972895730502393991),(1015,133057014972528),(1016,39881383643388024099338071821437501472),(1018,8633945524040772264110),(1019,111230473617529451810922575),(1020,1094495120471548102),(1021,14832836817),(1022,16644882646),(1023,968358042658816138),(1024,8080646800016091431062),(1025,42041886288398863301690979102842609856),(1026,1058448728246075526),(1027,136349643186265),(1028,119311441690777),(1029,3383599),(1030,131951059804241),(1031,123158188458017),(1032,119311240405195),(1033,869297544769044625),(1034,71334740879533037279838348),(1035,103366643630123),(1036,37783101309046414865981457),(1037,11806425149669892284448),(1038,968386083359498375),(1039,11142315338119512449038),(1040,11142887365099632590862),(1041,1094477525801844870),(1042,1121520017106231513),(1043,1135043461982617785),(1044,120410953375858),(1045,8855450582408893153424),(1046,579403089887133721403188461615),(1047,7121280982050149761170),(1048,19647258443765338347929626),(1049,1013430323420307610),(1050,1121523864993988761),(1051,1139547611231568050),(1052,106115288629401),(1053,37782916796570231252451357),(1054,1085491219751624864),(1055,3514721),(1056,2892097),(1057,309517654212968340240143351840),(1058,1884275),(1059,1085473625417785504),(1060,9187564039926302974112),(1061,2744623),(1062,3121473),(1063,120407060603014),(1064,842259452384133254),(1065,102814874558598),(1066,3383643),(1067,279806791223248854758038175773),(1068,3416379),(1069,75264635376620353927921863),(1070,128646820257835),(1071,990912328437964954),(1072,1589806406616612896),(1073,69520134534379144305860742),(1074,136353267761230),(1075,1753143),(1076,1753270),(1077,3547439),(1078,869290946961080477),(1079,1040432131183337622),(1080,1139531116342493384),(1081,3416445),(1082,1121530462063755417),(1083,9187573042176412975271),(1084,67707852753721205614714937),(1085,106114953126063),(1086,106115288711321),(1087,2031830),(1088,2031671),(1089,2031798),(1090,1139547611231617208),(1091,869297544769192109),(1092,842269349062525062),(1093,11142698173774585741350),(1094,1085473625686343855),(1095,1139547611231699122),(1096,94018647244934),(1097,3383631),(1098,29319845686895725909377038),(1099,1139547611231748312),(1100,1504315530608689166),(1101,1121520015226888345),(1102,9003105611335123452051),(1103,539802914745270831757384581259),(1104,990912328639307915),(1105,1135009371148263485),(1106,136355885326525),(1107,66196252509633430609363084),(1108,118211795427475),(1109,1121502422705234089),(1110,3481969),(1111,9298172442926029996188),(1112,1121528812863414441),(1113,6494024117452704669832),(1115,37783211921949166198521888),(1116,932325396946477190),(1117,113809252556943),(1118,3121515),(1119,986406530055766216),(1120,65289669010057027776749704),(1121,102816753819802),(1122,98967926169768),(1123,13023883251232220504078),(1124,19647258443769736931311642),(1125,101716906614956),(1126,8633918497494601515146),(1127,455612715245090992391564951686),(1128,19647258394225192691040270),(1129,1080977169931051089),(1130,13024455271607620558874),(1131,131957099831405),(1132,66499000725604620498452614),(1133,76171514204269011489185972),(1134,8486331036855090684078),(1135,7933045819780329840787),(1136,79170139185167),(1137,3481963),(1138,139104060407989),(1139,109411771653779054783848495),(1140,3416427),(1141,851282596369686674),(1142,8154375214670621786268),(1143,623996742166819330510323900585),(1144,14020088508102268911676),(1145,1094498968694874259),(1146,1013428127551529110),(1147,1094495120404332698),(1148,13577366650333239574576),(1149,968390482010407111),(1150,1013431426891849943),(1151,7084252354570109820987),(1152,121510599164104),(1153,995413729243439254),(1154,66800715464475091397607563),(1155,123709622509772),(1156,968389382498336903),(1157,136904298930380),(1158,1116998273120706712),(1159,7084387452663326171179),(1160,121510196502728),(1161,9298280542513307254996),(1162,123709890977992),(1163,136903694032953),(1164,616567893005251421378190950552),(1165,9187577558973267247304),(1167,8302007728900404797600),(1168,1013428676837245085),(1169,1859759),(1170,1135043461982617789),(1171,8855450584058294812829),(1172,58337054090517623562469515),(1173,134156727500975),(1174,8302003221998886633617),(1175,1040449725315375251),(1176,1094477526070509718),(1177,123709555318944),(1178,1094477526070542490),(1179,69520355895311878990446726),(1180,869297544030929050),(1181,106115221528736),(1182,1121502421899878560),(1183,9039899997201130422428),(1184,977398780709625990),(1185,29319845722916825407553568),(1187,1094495120471548054),(1188,133605831123122),(1189,1121530462063894697),(1190,118211594494102),(1191,8154384215269987958920),(1192,118209782145162),(1193,120410617782426),(1194,851278746333962378),(1195,1094498968359362743),(1196,1013430876196315281),(1197,1121520016703504534),(1198,139104597278893),(1199,8634067138824709456076),(1200,130304812941480),(1201,11806479192865420607517),(1202,76473745650166570851860680),(1203,1135044011537080521),(1204,13356005721448725102666),(1205,869298094524833945),(1206,1013424279059169433),(1207,12765709902292852490266),(1209,1099011914909311159),(1210,61057026490673648194666635),(1211,8966176068551893532811),(1212,869295894494970001),(1213,1035925232752582790),(1214,8929206034601757237383),(1215,824257699399393415),(1216,55616491349509745386070151),(1217,309519165923712737481087778833),(1218,118761685926023),(1219,34156139369260889183813712),(1220,8486475169637500305608),(1221,111225344855148633803726895),(1222,123158255870139),(1223,75264635363109005894017224),(1224,1121520017039089872),(1225,623996742240588306150480822446),(1226,8486331036855090659496),(1227,130307229155533),(1228,1067476821242183880),(1229,75264487744112722557165768),(1230,136901614297260),(1231,623996742166805835105208590519),(1232,1121530463808970936),(1233,1121529913046130869),(1234,37783212016548400826384464),(1235,113259361722383),(1236,1121530463808970968),(1237,9187564034979104710865),(1238,1139547611231781084),(1239,75264598406563314047271062),(1240,9298280542513306992820),(1241,1080992019110232231),(1242,9298276039462697451619),(1243,75264118786712700272099528),(1244,1121530461929537689),(1245,69521536631065378811396296),(1246,1842040971433844776),(1247,1085473625149415592),(1248,1139544861915750605),(1249,76473413397076021429518480),(1250,1040450275608510671),(1251,96718234826095207838384153),(1252,1121530462130938039),(1253,4612172457219889520669),(1254,616567590700005037278085365960),(1255,106114483200145),(1256,119861331779735),(1257,9003105606939157643476),(1258,29319845682389375690997777),(1259,4206317070394803175430),(1260,123708816728209),(1261,616559428347343398083389521968),(1262,1032515441575152628765896966170),(1263,134156726722611),(1264,1925175),(1265,1139540462862344379),(1266,73450729886136376067539078),(1267,9335151508811681267880),(1268,9187573047126564462797),(1269,70730536237648054674604166),(1270,1040449725516660871),(1271,9187573055923462873301),(1272,1878135743177261116),(1275,1445724207648047164),(1276,309519165923766794971811274812),(1277,972895731106144394),(1278,824242854582960266),(1280,72542670448848202592682128),(1281,1085473625619144864),(1282,13577366650333239771216),(1283,1121530462734844057),(1284,34155991687204313848217632),(1285,9187564045973885362352),(1286,118211594018951),(1287,29319845722916825340444701),(1290,14020088509751939129436),(1291,8929206035155875692742),(1292,972895730301067417),(1293,1139544311555612853),(1294,1040432130579177622),(1295,1094475326778867880),(1296,1139514621117661341),(1297,1040449725516931207),(1298,8523368657785053659340),(1299,37783211944482009621430304),(1300,1445708812874612768),(1301,8966135553199758000274),(1303,1058466873409495179),(1304,1139516821147566234),(1305,76473524203656097062863002),(1306,1040450275608019079),(1307,1058449279075721355),(1308,118207768879242),(1309,76171513983568989845381297),(1310,1089990971021205705),(1311,8929264583050610270409),(1312,15906685155),(1313,599233709292125307270466224332),(1314,1094477526137757862),(1315,534854176828936409132123234440),(1316,1139514622124392616),(1317,121510733349021),(1318,8523418197380820164758),(1319,114857140170669537115316284),(1321,1121502422705299632),(1322,1139544862318362829),(1323,1121523315238314134),(1324,1040450275608289415),(1325,136903761952921),(1326,12323321316393806856271),(1327,9298280542513307295960),(1328,41875732786451682312077987517155360936),(1329,103916265439409),(1330,1121523865061171353),(1331,11806479192865622130720),(1332,1094495670428213395),(1333,11806479192865622065184),(1334,574474002033400409435051335854),(1335,626472924366146514227314466984),(1336,616564265785070719723181252782),(1337,1139539913106481325),(1338,1974327),(1339,1090000867967975594),(1340,869295344739156113),(1341,968376736504135827),(1342,1121529912375042229),(1343,134706416558269),(1344,1121523865061089449),(1345,1121523315305275561),(1346,65288746528717261354746001),(1347,1974454),(1348,623997044361407791259610415304),(1349,139100905865373),(1350,9335174031207529119901),(1351,842273747646120104),(1352,8523238036351483216022),(1353,23878683284360327426474001),(1354,9335174031210750632136),(1356,8892393620597372199057),(1357,34155991763780350383489041),(1358,130306826453197),(1359,9335174031209609765079),(1360,106115557032093),(1361,2974049),(1362,5132066197314388150353245138157755),(1363,1094478076094898330),(1364,111225787599529900205940815),(1365,1121529911972421813),(1366,1139516820879220896),(1367,869297544769175725),(1368,73450729886136926427529384),(1369,819738705199775883),(1370,13577348635934797013040),(1371,9335174029561080512725),(1372,9187564044322335940742),(1374,846779544618852499),(1376,106114953126033),(1377,8080597252170094690443),(1379,67706967170390784600113296),(1380,119857236893723),(1381,139101174472872),(1383,123158255820847),(1384,1121502422705299616),(1385,1094502817254269082),(1386,8966176086144348250251),(1387,1094493471136735379),(1388,1121529913046376658),(1389,1121529913046393045),(1390,1094477525197996179),(1391,34155991763778153507848224),(1392,1982678),(1393,1089990971155439762),(1394,1121523315305160857),(1395,1121530463137489065),(1396,626472622208523650349258932396),(1397,34155991763780352463994912),(1399,73450545562828421784527052),(1400,73148720008353628869181578),(1401,1139547609419407541),(1402,1085491220020134100),(1403,1139547610023592096),(1404,1139544311153000629),(1405,2974031),(1406,9187491979584358441120),(1407,1121523315305357481),(1408,9335151511563211866289),(1409,869298644482097320),(1410,1135041812513890484),(1411,1013416030842986649),(1412,986394433816969373),(1413,8377239354492949303023205873852442),(1414,116009685147786),(1415,972895730904776839),(1416,1080994218401956011),(1417,851283145454321821),(1418,103916399558813),(1419,37781330205425513064038426),(1420,123709890822301),(1421,11806208973589042167833),(1422,138555109679287),(1423,133605831155925),(1424,981904030141407378),(1425,29319845736440270149992480),(1426,1094478076094881962),(1427,106114214731921),(1428,869298094323531929),(1429,76171514204247570341306537),(1430,1094478076094660755),(1431,70427603630808318149271692),(1432,1121529913046163637),(1433,103366643761299),(1434,123155772473377),(1436,7933036814230610911367),(1437,124258908258418),(1438,972895730300936330),(1439,72543592885114583103430698),(1440,8966135548799832473746),(1441,8486470663288824971398),(1442,1094498968963571890),(1443,1094498968963571893),(1444,73450582456316567458594962),(1445,1040432681274695830),(1446,8043645190835213647905),(1447,123159194714208),(1448,968391031765778567),(1449,73450766923757856256327884),(1450,76473561110659443088392348),(1451,19647258394225192691089440),(1452,128107534688406),(1453,8744666513181148037259),(1454,1441257437901815840),(1456,8929210537655118815371),(1457,1089992620221554834),(1458,1139531665762648237),(1459,9335174031210079281335),(1460,126457663111246),(1461,15827815375332908326944),(1462,13577312602188029493265),(1463,131956831862896),(1464,67704015349025832409096224),(1465,1884247),(1466,1884374),(1467,1753191),(1468,138553095626845),(1469,1914091971288039472),(1470,1884215),(1471,1884342),(1472,1925302),(1473,12322934001327489499150),(1476,579413066993516285054074077322),(1477,133055739748507),(1478,842272098110234792),(1479,1892398),(1480,134155586650226),(1481,824256600088977543),(1482,842273747645841542),(1483,9335146978823103701131),(1484,995415378779332754),(1485,65289410570967669760229511),(1486,9150566928848098377817),(1487,75264598406562216347639958),(1488,35893516913776679601333252806903717948),(1489,12322906976431257542670),(1490,73450730012249808406995078),(1491,968374537145409671),(1492,1121530463204679852),(1493,7121285486749557317782),(1494,1974499),(1495,76170628652458287555674268),(1496,1139547611231781052),(1497,869297544769216672),(1498,9335151511563211866284),(1499,1135028616763613340),(1500,1630427866926506026),(1501,7969961829223346929810),(1502,6494042137350181625991),(1503,1139547610761887858),(1504,1491047),(1505,123709286916241),(1506,130304208887976),(1507,106114953125934),(1508,1080992019110371495),(1509,9187577558973266985127),(1510,623997044361407791257462669479),(1511,990912328102027403),(1512,1058466873409249419),(1513,14362812569),(1514,12987016787981905813536),(1515,1121523314298642585),(1516,65289410570967669760229521),(1517,1139531114798727325),(1518,1139516821147680944),(1519,1982551),(1520,123158255820974),(1521,134155586912370),(1522,2031851),(1523,73450730016758360065032392),(1524,4908912642396202648349303235002568),(1525,9187460452737296728210),(1526,1139547609419415666),(1527,1121524415823773900),(1528,981896331680506002),(1529,9187347846252058771629),(1530,8929093428670369226921),(1531,1121523865061171383),(1532,8929264569304701395113),(1533,134704335896755),(1534,1049465171041706152),(1535,1080981022584717456),(1536,1103483076057931942),(1537,9039854957905986379926),(1538,7932924208295196156042),(1539,8597218685024632193230),(1540,1139516820946280621),(1541,8929061902373466046630),(1542,1094495670428688586),(1543,1085491218744606873),(1545,1925241),(1546,1121514518809747640),(1547,9334921796641973665952),(1548,1121502422637977753),(1549,896308694488260742),(1550,8302025744398761451680),(1551,1013428127618662560),(1552,68009899714159784504950952),(1553,12987016787981637378080),(1554,9298276039463032750258),(1555,102265051635847),(1556,58033051549988765842014237),(1557,986399382491603083),(1558,114852565058373787260248124),(1559,1139516820879220912),(1560,626471110608410154864590667915),(1561,9187577550725185020087),(1562,1121514516997619865),(1563,9334894775043940892811),(1564,599229175598801197092744413318),(1565,101167351849095),(1566,309519165923789313519502458912),(1567,75264635363083714307678358),(1568,123708011454480),(1569,106113677393936),(1570,869283246352506959),(1571,133605830647955),(1572,1099011915244781735),(1573,1121523863249158325),(1574,8265069165717538734161),(1575,76171514204269011489185942),(1576,13355924648408021327914),(1577,9298276030114096889970),(1578,13614206068893428342816),(1579,36574175408367542557073440),(1580,9187564022332975931565),(1581,626446022704158281875865084041),(1582,1085473625686343860),(1583,968375087236792473),(1584,76171477315281164759933111),(1586,55616380669045303061651592),(1587,1139544310817661106),(1588,1139540463198101692),(1589,1013431426757615773),(1590,73450729886136926427553966),(1591,465521978879489530049099808910),(1592,869297544769167533),(1593,1135041812513841332),(1594,8043694750228364476572),(1595,623997044361407791259945992392),(1596,102816485367922),(1597,106113677795424),(1599,1099011914909573335),(1600,1094495120471548039),(1601,990912328102273181),(1602,1695846),(1603,1139513522210095258),(1604,134154512908402),(1605,1058466323049701515),(1606,6899906535768945041562),(1607,7121285486199533084817),(1608,1094478076094898346),(1609,846779546565165170),(1611,1139531116342124698),(1612,1094477526137757831),(1613,6899911046515666509959),(1614,7121285486749356015784),(1615,76471457997153916479946886),(1616,1094498966681591986),(1617,995413729243398294),(1618,13577853039091116277777),(1619,1892430),(1620,102814740168732),(1621,8154424767462272884882),(1622,62871558931738411075223692),(1624,136903225057464),(1625,136903762042976),(1626,9187491977930661314694),(1627,1753203),(1628,9298262511619103187123),(1629,1094498968963309715),(1630,139100906021032),(1631,118209782145048),(1632,579393721486745410181135597585),(1633,131951059410991),(1634,968375087236792467),(1635,2031719),(1636,9187491979034602627275),(1638,76171477315281164759916679),(1639,972895728220422279),(1640,1094495120404078731),(1641,1892458),(1642,616567892008974100318041473176),(1643,8929206034605582499975),(1644,846779546028318867),(1645,8486430115490425069607),(1646,842270998598467723),(1647,1139547611231748280),(1649,1139516821147631786),(1650,139104932995265),(1651,1139544861982597307),(1652,1974318),(1653,126458468417626),(1654,2810232856133817155439244968482547005637673121),(1655,24181431311148993462222862),(1657,11142887295272188502054),(1658,2031731),(1659,2031858),(1660,1094495120403939478),(1661,1094502817254269129),(1662,1094495120404390089),(1663,8966176069101918019757),(1664,11806425149670160719904),(1665,1121502422369714342),(1666,1121498024188764299),(1667,8855301948225745174700),(1668,109412398870107956040917039),(1669,4868293345967603203088656224075916),(1670,616567590663134072626495529160),(1671,1099011913835569335),(1672,972895731106341011),(1673,124806113878154),(1674,8080642289268698595479),(1675,6936696433977169379421),(1676,1837537373954220104),(1677,828762947891437703),(1678,1040432681274515591),(1679,6863017558368784269427),(1680,1121529912375124149),(1681,1013428677642551441),(1682,1013429227197423769),(1683,8634067138824709456011),(1684,1121528813467697312),(1685,123709823328401),(1686,1139547611231649980),(1687,623997044361407779714067169424),(1688,14020088509750865256508),(1689,1121520016233332893),(1690,9335174031210683621558),(1691,76471679376112044857458838),(1692,990912328303599755),(1693,950361788171845811),(1694,1121530462734917785),(1695,1089998668676251814),(1696,103916131229862),(1697,13577312604388730609711),(1698,475406758186895072525885374481),(1699,1121520017038999712),(1700,1139534415615631505),(1702,9334921794992437723281),(1703,851283145991192733),(1704,76169411027718040785748122),(1705,6899884020518647644294),(1706,19647258389718843613388814),(1707,9298262516566905512115),(1708,9335065932723656450247),(1709,75264635291046463315312792),(1710,56524071293056340049674378),(1711,1982694),(1712,279807093454708262015361998880),(1713,475403131077349805913727688736),(1714,981870491076804751),(1715,13023910258534722691104),(1716,279803768724178326555694850080),(1717,14020606488581077958716),(1719,139104933027954),(1720,8043708243427744768027),(1721,616566985831122729758635704488),(1722,8966171583096624423118),(1723,1121528813870317752),(1724,1040450275608486038),(1725,76472675437228434505547921),(1726,119857237680263),(1727,114852565058373786924490781),(1728,9298275991627162460221),(1729,119859250946183),(1730,66498483964537087903039633),(1731,1139547609419653304),(1732,75263159371343042257780872),(1733,39216688545572550453213186462837874828),(1734,66196547657538609962229900),(1735,55617266144289887205113992),(1737,7707939643711617683618049972248634),(1738,62870046285209169762017416),(1739,623997043402050974995499638963),(1740,41377150566335502281676800138623418525),(1741,1121529912375025817),(1742,1094478076094881946),(1744,1121530463137374361),(1745,2031846),(1746,616566683415326501548989210824),(1747,7600761173241754034209),(1748,9298212975316300472413),(1749,124259109585010),(1750,1121529913448792245),(1751,972895731106586825),(1754,133056343834720),(1755,1974359),(1756,136354073067610),(1757,9335174025712856735933),(1758,1414215499172503602),(1759,9335151511563211907253),(1760,15975961310911032246286),(1761,1094498966950027442),(1762,1139516820744831129),(1763,1080963428250927248),(1764,69291121041790809157195973726378098714),(1765,76473745663672971553079447),(1767,869297544030847121),(1768,1053963823470985419),(1769,869295894427836569),(1770,8855301930079440609313),(1771,83569393803297),(1772,136355549462640),(1773,85772108308513),(1774,69521167673662056447795350),(1776,1121502421430018193),(1777,136354878570574),(1778,83567246057489),(1779,309519165923708238828524412942),(1780,123155504037921),(1781,1085473625350676640),(1782,7600761203479598972961),(1783,8929075414271926919334),(1784,940910601039015841510602686524),(1785,465519862336850895076083253388),(1786,5132066197314019215469570044534936),(1787,76473745663680668939780263),(1788,8965959893569615552647),(1789,136355146809450),(1790,9298276039463033053394),(1792,1040449725516800150),(1794,24181431311148993462222865),(1795,69520355917831526730317998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573765,get4 s2573765 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573765 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139a07ec4650ca1 0x1dfc3cc42c791aa 0x191e6d3879486a3 0x177c3a385910fa1) (w 0x3f425287d906a2 0x17da1a8c00f01f6 0x12941a8874f0fba 0x2f9407d800f01fa)) (q (w 0x3045a58da286a3 0xca414782930ee2 0x84c35a87470d0a 0x5241748a0f09ce) (w 0x1e5c3e287390f96 0x1c2424183510f9a 0x115400784a501fa 0x52612f80fb085e))) (q (q (w 0x1d1a149c00f0d4a 0xa6c2c884e71ace 0x1ebc38f8de3029e 0x1d6a1a8c7950f66) (w 0x1aac4498855001a 0x129421e8dd709ce 0x120c1b283510e9a 0x20242178455094a)) (q (w 0x134c267825f01f6 0x2f94149800f0292 0x35a45c787c6801b 0x2d34390829b0bbe) (w 0x1e5c3e287cb1012 0x134c00687a70f9a 0x129412f8149099e 0xcb2006c0fb001e)))) (q (q (q (w 0x884006414983ae 0x161c4168746801b 0x223c2da823f0812 0x171c25285830a0e) (w 0xb32149c00d001e 0x1aac31f85551ae2 0x37521a8c1bb0d6a 0x139c271864707b6)) (q (w 0x12344ef848a8aab 0x215435a863f0ef6 0x15562aa848d8d56 0x32cc23784550526) (w 0x171c2178b5505c6 0x3c07d800d08ce 0xd442734293894a 0x2c2a2fbc7ad1bda))) (q (q (w 0x1aac1a8873f01f2 0x138c1ed814286a3 0x50e1a885f709ce 0xa9c2838dcb187d) (w 0x33946df82550b22 0x33940a187470b8e 0xb142528cb30526 0x2d54171846f08aa)) (q (w 0x119c00785c7085e 0x18dc3a980fb001a 0x3ec006846b001e 0xd34298836c8287) (w 0x85c067868d07b2 0x16043ea832b0652 0x192408d80a5014e 0x3e40a08b0b0cf6))))) (q (q (q (q (w 0x1c8c39d87d10f32 0x171c23384550f52 0x1552053c2e308de 0x171c22a80a70b02) (w 0x24f2053c2e308de 0x1dcc27240cf845e 0x33943aa8ddb091a 0x171c2338455014e)) (q (w 0xe943a982e308de 0x171c2178b5509ae 0x129400781430b12 0x18dc07d800d08ce) (w 0x3c07d800d08d6 0x25cc1278992801b 0x1a2c280811e801f 0x27e437784090df6))) (q (q (w 0x1e043c782f71b26 0x1e0c3c687930e62 0x37646bf872e814f 0x19f4439807d1bf6) (w 0x3e63b581d70652 0x1d343be85e31b01 0x35aa07cc4a501f2 0x84c195867d10e6)) (q (w 0x3ee3b0874d0eb6 0x240e6890d0545 0x324416d8d7d0086 0x3e412780fb05c6) (w 0x29c2c8874709ba 0x136412f84a5001a 0x1c640a0872c81f3 0x3e607c80fb8e9a)))) (q (q (q (w 0x141c3e086db001d 0x97c05380f90237 0x317a07cc4a5001a 0x220c12780c10af2) (w 0x3405380f90236 0x35fa053c4a504be 0x1e043c7811f117a 0x1e0c3c687930e62)) (q (w 0x3e4687888281f3 0x10ac21a86ed0a02 0x34252825f014e 0x3e6006874a814f) (w 0x279208dc42b1375 0x29a0a0c931199e 0x220a053c75317ca 0x2c743e04143933e))) (q (q (w 0x29e05380f90286 0x16fc305828f12c5 0x215434286ef0c2e 0xe1c17b84890d4e) (w 0x1e343c987310f02 0x169a0a1c7870f06 0xf4347894f0dba 0x50406281670222)) (q (w 0x2dfc1278c351aa2 0x161c59884dd076e 0x26dc20484190286 0x4f41f985830a0e) (w 0x3423389cd175e 0x2edc26c80a7094a 0x2fdc29f8d728287 0x6e417e81f0842f)))))) (q (q (q (q (q (w 0x5f429f81fd02f2 0x1bac3ab87490b4e 0x2cc40a686a710d6 0x1d2c10b87530a0e) (w 0x161c0b28747134e 0xee44db84090286 0x13745d78583076e 0x3425289cd07e6)) (q (w 0x29c26c8467176e 0xe1c1ef8e048287 0x1c5c3ce879f0e0e 0x1f9c652860683fb) (w 0x185c1c385bf0e22 0x215443988ad0912 0xcac33d867d0d02 0x27c433e421785ee))) (q (q (w 0xbdc204832b02de 0xe1c6f34217842e 0x95639f87410dfe 0x1d3c12a82170e99) (w 0x85e3b08717134e 0x258c39482910ef1 0x5ba12ac2f71a02 0x53430b84090b7e)) (q (w 0x19ec33e885510e6 0x1d3439682f704aa 0x79464842558ec2 0x5e401e8043129e) (w 0x29646a880310222 0x2a0c53e824f15ae 0x1d2c10b816104aa 0x3425285910e8e)))) (q (q (q (w 0x137409e8143176e 0x13640538467033e 0x85e4268d0082c3 0x164417b8d7f0e8e) (w 0x1ce43cb87c90f96 0x50c25281610f9e 0x15941764161827a 0x64a12ac61316de)) (q (w 0x5cc10285450502 0x114416c832103ca 0x4441b0803d0086 0x119c3a58d511afa) (w 0x246c2d885cb0b2a 0x5844db841908ce 0x13640538bb7001a 0x67c68641618286))) (q (q (w 0x6e456e419388ce 0x102407b8b3f1776 0xf0a0cfc14d0cce 0x67c3518699188a) (w 0x1d644d3875b070e 0xa9c0b4419f8e9e 0x1d1c3a9874b033e 0x58c0b284670b22)) (q (w 0x2154377825482d3 0x33b46758761029a 0x26dc2df85b10812 0x2ebc0b081691236) (w 0x3425281430326 0x13640538467176e 0x1c120a6c5810287 0x34020b0c70f02fa))))) (q (q (q (q (w 0x5a617b875b13ee 0x5f60e581111aa1 0x1cc43c081690f25 0x4f400684a502fa) (w 0x33b45c041698e8e 0x16b42b0858d02d2 0x246c2df85cb0b62 0x13745d783b7029a)) (q (w 0x26dc08d84191222 0x29c23381430b12 0x2752053cbb709b2 0x92c5c6411b870e) (w 0x5366888bba8287 0x199c01a805f011d 0x224c42a83c30912 0xe1c1ee84e90d56))) (q (q (w 0x37ea01ac7590e02 0x50c16d405f870e 0x46c383408f85ba 0x233208dc7950f3a) (w 0x1540e641439046 0x31449841698096 0x10c1f0417d831a 0x26ba0c9cc91154e)) (q (w 0x353c0c9419f93a2 0x67c4588141018a 0x2cc4543824f12ae 0x29c12f858701f2) (w 0x1d5212ac5830a0e 0xa4e6f48281806a 0x47c30985330b81 0x215445688e30dde)))) (q (q (q (w 0x27e424482f50d46 0x2892151c565070e 0xd3626484cd18d6 0x1b5437785991551) (w 0x159436586fb107e 0x26d408f435187b6 0x10241a6878906a2 0x1e043c787910546)) (q (w 0x12943c1878d0f26 0x238c08f42a38a1a 0xe1c2448dd90d46 0x1294432807d0eb2) (w 0x7f21a8c4090a02 0x21cc33d8df1064e 0x269c0fc865f1016 0x341c0d888b30e2e))) (q (q (w 0x5e40dc88ef051e 0xc1c094874705c2 0x64c08282e30606 0x16cc1a8817d13d6) (w 0x129458c834d06aa 0x19740a4434d8b22 0x269c0dc876b03f2 0x55c0ad82dd0e2e)) (q (w 0x52609e81290242 0x269c0dc805f19dd 0x75c330405f85ba 0x12407a805d0ed6) (w 0xb8c097812d05a2 0x63c0ba8c2500be 0x5ec59e801d020a 0xdec38b852b14da))))))) (q (q (q (q (q (q (w 0x13f41e88bc306f2 0x16443a388650292 0xd54228834d0992 0x64a02fcc6b1632) (w 0x5260be8973114a 0x46a02fc34d00be 0x5444d3875511a2 0x6e445987470e2e)) (q (w 0x24d40bc8d070362 0xc1c09489eb148a 0x149417181270606 0x220c0be81930a46) (w 0xa8c02f8591094a 0x3405382551ba2 0x63e1ed87e680bf 0xa8c02f81491105))) (q (q (w 0x17e12a80a7001a 0x132426684671b31 0x2f5419288f88293 0x1b2c37d883f0daa) (w 0x22f447841d787b6 0x1f6c3e987d5023e 0xaec01580f48547 0xf6c0eb86d6864b)) (q (w 0x1e243a3811f0426 0x1e343c987810f1e 0x73416f41d78f06 0x2b945dd80070202) (w 0x2144098434d82f2 0x37406b80bb06a3 0xee41a68173057a 0x183c21a85af09aa)))) (q (q (q (w 0x11240c9851902de 0x75c555844d130a 0x29c0a485910a02 0x17c252800d04aa) (w 0x53c51489c6869b 0x1e543d7876d0e3e 0x1b1440d414f8f52 0x1e643ea8879023e)) (q (w 0x1c9a1b6c7db0fa6 0x1e743bb87e7138e 0x1aac34286fb18a2 0x4f41b684e70d6a) (w 0x41416e8df30372 0xf6622a85010012 0xf661ec81011659 0xf1c1e28387031d))) (q (q (w 0x63c42581f8831f 0x1d1c1ec814e83f3 0x2aac0a484a50326 0x11841dc846f08aa) (w 0x54401a836c878f 0x46425281210102 0x1bec0b8876087b3 0x4f41b684e70d56)) (q (w 0x1d1c0a783d91be6 0x5f450684530022 0xee41e3800506ba 0x115423784610ff6) (w 0x14040eb8aab069a 0x29c02f81490b22 0x5c6252800d04aa 0x14640bc8d0508a1))))) (q (q (q (q (w 0xd3630381b30c16 0x53c1b6c6c90eb1 0x7041a6845508de 0x2416f87470372) (w 0xd36280819310a6 0x48404081510501 0xaf2140c119094a 0x7340d9860b02ee)) (q (w 0x443a7828105be 0xc51a801b017e 0x1f4c39a84e6878f 0xf7637187da87b3) (w 0x153c1ee86e909cd 0x238c35583d9070e 0x3dc24586a310aa 0xb7c0dc836c87b3))) (q (q (w 0x1154237814f07b2 0xd340be8747078e 0x16b426a83b10772 0x102420c842b0b66) (w 0x164428081d702e2 0x954053805f0292 0x23320b8c4a5001a 0x5365dd814d000e)) (q (w 0x13541d880890069 0x183c21a8d070362 0xa8c00686e90366 0x46457284a50a02) (w 0xa121a6c74f0a76 0xdb6127899d030a 0x16fc6288a270fd9 0x1bec17085b90372)))) (q (q (q (w 0x63a1e3c4e70d56 0x124229805d0692 0x94c41182d1018e 0x1aac44982e3078e) (w 0x34043f3418f89ce 0x102459183870f3a 0x139c35a8685031e 0x63e17185010dd2)) (q (w 0xf1e3d18d010fe5 0x11bc0a7818f0545 0xb8c6e8834d08aa 0x1d1c094812f024e) (w 0xc1c181817906da 0x52428081d702e2 0x12940068255014e 0xd20c7c59100be))) (q (q (w 0x28343fd8d0b02a2 0x233415185b3130a 0x4a40c780030e9e 0xb8c093812f060e) (w 0x129428081d702e2 0x52412a8119001a 0x4be2c880a700be 0x1b5438e846f0ec5)) (q (w 0xf6c2b288f91ac2 0x1e243a383870426 0x1e343c987810f1e 0x85c47841718f06) (w 0x75e0be8192831f 0x2eec10bc5b11231 0x7040bc8ae50547 0x2cb416d82dd1046)))))) (q (q (q (q (q (w 0x5240b88b3110a6 0x85c16d434d894a 0x6c05f80110502 0xec41a68985146a) (w 0x5240b8874f0772 0x5240b881d7094a 0x218408d4011894a 0xc940a6411b89d2)) (q (w 0x27e40c7840902a2 0x1f4c3cc87d502f2 0x1c520ebc7470fb6 0x342c38987111742) (w 0x85e0dc803f1526 0x124151832500e5 0x85a039c00705c2 0xfc68581fd02a2))) (q (q (w 0x50c0bc80730372 0xb8c3a38b3103ae 0x2a0c0bc4073860e 0x1ce1838b3100e6) (w 0x5e459e853b0a55 0x4a4039800306ba 0x44093812d060e 0x2cc41dc83b10e9e)) (q (w 0x46252814902e2 0x12b2039c8530285 0x340412e81db04f2 0x4b61098d691ac2) (w 0x4b42958a5d0f39 0x1d6c1ed888b02f6 0x1aac342886b1126 0x14ec3aa84e70d6a)))) (q (q (q (w 0x70409e8179032e 0x1c16e8df30372 0x2cc4286807310a6 0x64c22a8747029e) (w 0x1ba4163412d88de 0x65e22a80f70eaa 0x75e0bd87f70a55 0x1d6c0eb88171115)) (q (w 0x1ad4357886b115a 0x37cc09e875509ce 0x5f43a3814f032e 0x1294096800506ba) (w 0x115459883b90292 0x23c43ce412d88de 0x21cc1e3875b1a02 0x139c35a86ad0d0a))) (q (q (w 0x11543a387550dd2 0x67c4ab414f88de 0xb8c0a74197849e 0x13540b88011025a) (w 0x5242c8812f0dda 0x29c00684a500be 0x463a982551ba2 0xb7446181c102f1)) (q (w 0xcd40d588530286 0x308202fc2ff066e 0x31ac40e84fd0582 0xd740d584cd0992) (w 0xbfc19b833500be 0x57412c85910ed2 0x1d1c0788768825b 0x269c0fc412f8f12))))) (q (q (q (q (w 0xd2412b8207045e 0x6e40a68449056a 0x5363a382ff05ba 0x114c4d3834903f1) (w 0x95c06c8207045e 0x120c0aa82b50262 0x21943d0814d085e 0xb740dc82db0b66)) (q (w 0x1ed20a6c74705fe 0x17c0aa8483027a 0x12940a686ed0e9e 0x214c03982dd0072) (w 0x7040bc82ff0326 0xb6c125807305ba 0x164409782ff10a6 0x3412a812d0bf2))) (q (q (w 0x220a02fc0a70022 0x1644006812f02fa 0x3400880a7025a 0x17e008863300be) (w 0x46425281590525 0x2b046f4803480e7 0x1cc19b83350562 0x464252874f0eaa)) (q (w 0x5243a58c1905fe 0x34008805f0ea6 0x9843f24011814e 0x17e0088b7e806b) (w 0x2e9c0c981271aa5 0x141c4798595049e 0x29c12a874b00be 0xcda006c011001a)))) (q (q (q (w 0x163400640118242 0x342c487c080bf 0x1fac429873680e7 0x16246358b1915ae) (w 0x3e400680a700e6 0x10ac21789888233 0xc0c2af8c24825b 0x3242097c2db05c2)) (q (w 0x3c097855f024e 0x16242fc80a7025a 0x343a007c24f001a 0x1ca097c42b086a) (w 0x3e402f8119001e 0x17e5c0800c801f 0x64c09389770011 0x17c56b87eb01f2))) (q (q (w 0x3405384671632 0x16b448d4073801e 0x6cc66a41199312 0x52621584351556) (w 0x2b5c06288050ac1 0x24d208cc1410232 0x65c2af8c91024e 0xedc2fc80a70232)) (q (w 0x13542c0858d0756 0x1cc2c4805f025e 0x3607c800d001e 0x19fa007c0d70261) (w 0x514380405f8c8a 0x178c3a440738e5a 0x4661318758814f 0x1b42093c4671005)))))))) (q (q (q (q (q (q (q (w 0x16445bf41418356 0x5262178148828b 0x234c4a1811b0f2d 0x337a0a3c717028e) (w 0x5360bc853f0a8e 0x6c404481470ea9 0x6cc66f84551a0e 0x5ac3a385c70a76)) (q (w 0xee40a68cbd0b2a 0x188418283090762 0x5245aa84d705c6 0x49c2e380f9094a) (w 0x5160a2800d1106 0x4b40a4ca4916a9 0x3444185c701f2 0x10ac0a4414d8e12))) (q (q (w 0x6cc159814d02de 0x49c0a2846f110a 0x3444185c701f2 0x31c5ac41279702) (w 0x31a0a2c6511afa 0x246c21585371afa 0x2ccc0a2870916aa 0xac415c8bc51462)) (q (w 0x118444286070366 0x33941808ce7076e 0x220c2e380f9024e 0x3741a84127801a) (w 0x94c5ac86f701ae 0x141c0f7888f1232 0x14e429e8a8d176a 0x171c18584610c0e)))) (q (q (q (w 0x1fc4348875a828b 0x2cbc0a887170e9a 0x1d1c16f8121024a 0x248c12582b31a0e) (w 0x15642b8855d02f2 0xa3c4a58563028a 0x133c2d1852d151a 0x134c23086070a7a)) (q (w 0x48618586370b8e 0x2f1458080111461 0x14f409082b113ce 0x1184546894b0c0e) (w 0x133c1858aa50c6e 0x171c09384d309a2 0x4600680f91106 0x2a9c64887eb1121))) (q (q (w 0x25cc452865101fa 0x1a1c244412191e6 0x1d3c3ac8753070e 0xe0c1e88bc3134e) (w 0x2ed418281790362 0x29143a380c1121a 0x145c22884090b5a 0x3f41aa8a250a4a)) (q (w 0x141c4918bad0ca2 0x3425284cb0242 0x3f607c8011025e 0x229455386d31921) (w 0x4865d688f312e6 0x10e55380431921 0x1c5c0a3811b1739 0x5ac044875511a6))))) (q (q (q (q (w 0x6ac0d882a90fba 0xc246248179148a 0x10c171861f060a 0x16440be80090e8e) (w 0xec4127800d094a 0x48409784d70772 0x46e00880f901fa 0x2e9c45280430011)) (q (w 0x46c283859512e6 0x4407c8121049e 0x27ac2918b428237 0xdc420c80b911e6) (w 0x3f408d8005000e 0x1bdc48640fd8022 0x2e9c64c8347039a 0xc2c0c98c910086))) (q (q (w 0x93c09780fd09a6 0x2f94008800d01f2 0x46e1848cfe81fb 0x3f607e82590021) (w 0xc14184836d02f1 0x10640be80090086 0xa1a090c5c71a1e 0x2674442812593a2)) (q (w 0x343c09085070236 0x3e42e38b67049e 0x36006801101fa 0x344c4812d17d1) (w 0x2c646358a3e8023 0x3f6602828c81f3 0xa34147823f1191 0x42090c18b1696)))) (q (q (q (w 0x4942dd4127922a 0x4be1c386c6824b 0x274a0a2c26b0e55 0x171c26384b9175a) (w 0x181c29e8650828f 0x51e2e3814708ce 0x5261538c031391 0x25f20a6c1db0d85)) (q (w 0x12c0994017802e 0x5be25c8a3c829f 0x1a3207cc4bb01f1 0x33ba0b8c45908b6) (w 0x2e3a0cbc3870376 0x3004305419f9a02 0x250429541d78542 0xf120edc53b1506))) (q (q (w 0x91466241ef9096 0x5360d0814c83f3 0x15120d0c0c5161d 0x42464641fd96b2) (w 0x9160ee88ca842f 0x9561508c011341 0x95e00180070191 0x34a0ccc19903ed)) (q (w 0x17f202fc81b00be 0x66425640d398ae 0xdcc4d9828a8333 0x11bc15684510c1e) (w 0x4cc3fd80f484c3 0x3b43fd808884f3 0xa4e5fb82588503 0x3652151c3b314ed)))))) (q (q (q (q (q (w 0x39c04442b380d2 0x2ca160c0570266 0x4dc219826701ca 0xb7416d80390272) (w 0xc201cc105000e 0xb8c315403186fe 0x1a14456832b1316 0x84c27586b50d5e)) (q (w 0xbdc680426787b6 0x12a41098942858f 0xd364768a76864b 0xd46126809705c1) (w 0xdb6085809b073d 0xdc65558a331aa1 0x28ac1908129093d 0x2a9c12785071862))) (q (q (w 0xf86155828687b3 0xe820edc18503b5 0x13c41d0c3cf0b16 0x372c54f8884885f) (w 0x1abc4568aa88907 0x182422a852d09ce 0xeac1ce448b8c16 0x12360fd8746873b)) (q (w 0x49c57a89ab09e9 0x12a62c285831312 0x141a256c4b91485 0x301c30344d58a2e) (w 0x107226ec9a909af 0x84c504441d97d2 0x13960808a2a89c7 0x11ca278c4ab13b9)))) (q (q (q (w 0x139a239cc0f1632 0x10dc05a4531894e 0x1d4c42b8758816b 0x1d3c3a587550eb6) (w 0x9ac62545338e5a 0x5d40bb82368a6f 0x151e1588dac846f 0x2f522aaca5b1109)) (q (w 0x11e437844a7894e 0x4522b0c6510abf 0x15e627a86270ba2 0x16660bb85d31769) (w 0x35da239c15708e5 0x8a2d1c9a1160a 0x1ae416c4023804a 0x311c65545ad85b6))) (q (q (w 0x107a2ddc2db0b7a 0x124e2158493013e 0x16045d68dc30b59 0x13e22e0c24b02ee) (w 0x91419a45f7922a 0x74c24e4245866e 0x119c09341d38932 0x141c4ab44999322)) (q (w 0x724522818b161a 0x28ec19c41c9838e 0x15122fcc2a715a2 0x18ec4c545fd86fa) (w 0x187e34a859c8c27 0xe7a1d7c3a9075d 0x1886003810b0dca 0x3402315c0971579))))) (q (q (q (q (w 0x54c5ec46138c26 0x18ee49384008c67 0x359219fc3d5067d 0xdfc4804645813a) (w 0x4c21bfc0eb01de 0x2ff404146478202 0x281c06446498dba 0xdf46cb465d88ce)) (q (w 0x93c4d885450686 0x31457046618486 0x1762333cb95049e 0x323c19c45d987be) (w 0x19fe09e8de9101e 0x1a1e195884d1a61 0x1d3c3ad8aa90ec1 0x84c47c468b8eb2))) (q (q (w 0x1a3e4c683328d1b 0x1cb425588d71349 0x1a463a9875b0ec2 0x2c644ec815b1a8d) (w 0x132c1848b648d2b 0xa8e1d482a28d33 0x9fc12185a31abd 0x322045c08b049e)) (q (w 0x32322d1c46114b6 0x10e465c46a3820a 0xf746a144399aae 0x63a352c7990faa) (w 0x2aa435246b985ee 0x16441278d5e8d4b 0x1b1e21684228d8b 0x2b82362c6c50e8d)))) (q (q (q (w 0x1b4e07d86c98182 0x199c1278c37020a 0x1b6e13f813d066a 0x174430781b5148d) (w 0x4f407d8a0708f6 0xb741dd8b108dbb 0x133c0828629026e 0x90c36d86dd146e)) (q (w 0x4f419a808b0cce 0x34bc27f43bb84fe 0x4dc029804b0b46 0x1b6e00181051632) (w 0x3ec503847b0129 0x4f42a081b50db6 0x14e436d86d2812b 0xeec4d880950cc2))) (q (q (w 0x199c121824d049e 0x9fc09e83350116 0x254364867e812b 0x165204ac27f049e) (w 0x134c01c43bb9506 0x41461b83bb0b46 0x29da01cc003146e 0x180c69f85950396)) (q (w 0x13041d583b716aa 0x34fc2ca43bb868a 0x189c31486030ade 0xc2d1820b0776) (w 0x180e5418d5e8777 0x90c127857702f2 0xd1c29c8d5e8cff 0x183c30585d10cfe))))))) (q (q (q (q (q (q (w 0x1b140f980390776 0x93414186670116 0x19fe314827f049e 0x1d521a6c1cb0699) (w 0x1d3c369c75b15d6 0x180c0bc81f1040e 0x14b404a82dd006e 0x182c30d84a50c1e)) (q (w 0xe433f82830776 0x9fc04586c503e6 0x93c333824d0486 0xb5c3018c368cff) (w 0x93c01c83bb0cfe 0x7cc3338283049a 0x1aca01cc08b0d8a 0x43461c83bb8886))) (q (q (w 0x122c3f246038006 0x1d542d587e90fde 0x6bc4628c8c8917 0x90c13f824f1362) (w 0x7c233fc667020a 0x122c3d841f18382 0x19fc0f881790a76 0xee41db860309b2)) (q (w 0x355c30585a30756 0x199c001824d094a 0x90c13f89b1012a 0xee612780390116) (w 0x182c07284330165 0x93421c8139026e 0x14ec6af40e58486 0xe4121827f1362)))) (q (q (q (w 0x1dcc3484433849e 0x1c5a21cc5bf0eaa 0xccc0f8816b05ca 0x1d143a786d3040e) (w 0xb7401e810d006e 0x5ae0e0852d0182 0x26c40b586c90191 0x144072416b8006)) (q (w 0x10cc0bc816b020a 0x90c126824f0772 0x1b1413f808b0cce 0x1d6a072c039012a) (w 0x2a243a7845516e2 0x5cc2a0857f068a 0x29dc2b185890cc2 0x3940e582dd008a))) (q (q (w 0x93c01c89b10a5a 0x22c13f86670486 0x2c1432e4039812a 0x3246978990812b) (w 0x226c1998c8f01cb 0x32e41a28d570116 0xc01c80950c16 0x93c12682430cce)) (q (w 0x31d453b416b84fe 0x158c46b81cb0942 0x1d8417b821313b6 0x1b143ad874d0e5a) (w 0x182c6ab8c730116 0x199c0018039012a 0x9fc127824d0486 0x182c65c892702d6))))) (q (q (q (q (w 0x90c126824f012a 0x22c333800304fe 0x76c3df416b8072 0x2c4428583b31322) (w 0xc12781cb178a 0xe40b586290116 0x26620edc2430cce 0x1b240648467182a)) (q (w 0x76c16e810d0d8e 0x93c31386290ba2 0x9fc3338003049a 0x16520edc16b0072) (w 0x183c30d8539069a 0x133c32884770c16 0x93c01c816b03b6 0x7cc13f808b0cce))) (q (q (w 0xeec5b040398d8a 0x14ec61b86a309b2 0xeac1db8a770b2a 0x182c30485a30cba) (w 0x31ca0b5c00314fe 0x168c541860b186e 0x34e4517849d0b2a 0x14b421c41db8006)) (q (w 0xb440b581db0c1e 0x1b140f9803905a6 0x93412186670116 0xee613f860b049e) (w 0x5cc0d7868f0641 0xe41dc85890cc2 0x9fc30782430116 0xd1c1c98a768773)))) (q (q (q (w 0xe4e54185410b2a 0xee461b85d10c3a 0x7cc0458667049e 0xe416982d10d8a) (w 0xee613f860f0c16 0x1d6c3a78d630ea9 0x76c3a287dd0777 0xe416982d102d6)) (q (w 0x199c04586c503e6 0x93c4d8852d049a 0xe44c6824304fe 0x1cb419287528867) (w 0x1f743ad87550e9a 0xee422a84330602 0xb440b581db05c6 0x1b140f9803905a6))) (q (q (w 0x90c13f86670116 0xeea192c24f049a 0x10021dcc75516f2 0x12c04485950546) (w 0x6bc1dc813d02a2 0x1504296853b036a 0xbfc1858c8d1362 0x5ac12181db064a)) (q (w 0x7cc01c82d105a6 0x9fc333808b0d8a 0x13e20edc24f049a 0xb44169816b027a) (w 0x22c36281f30072 0x199c00181db012a 0x9fc127824d0486 0x340425589f68547)))))) (q (q (q (q (q (w 0x1d3439687610ea6 0x25430585bf0eb6 0xc04a89270006 0x127465c82e30546) (w 0xc04a860b18e6 0xb440b581db0486 0x199c04586c503e6 0xb4c127824d04fe)) (q (w 0x59407242a38072 0xd14151889b0bf2 0x90c04a860b1972 0xb44169816b0006) (w 0x22c36281f30072 0x93c126827f0cce 0x11c46c3409583b6 0x5ae32e860a81cb))) (q (q (w 0x187465a83930c1d 0x25461b80e502d6 0xe416882d303b6 0x93412786c503e6) (w 0x22c333800304fe 0x22e5bc87548073 0x1f740a88105029d 0x31343ea4095827a)) (q (w 0x43432740e591a6 0x163c6af41db8006 0x26c201cc039049e 0xe9a151c2ab0a7e) (w 0xaac151828b1522 0xe4121824f02f2 0x68c0a08c0a8547 0x18642c488d6864b)))) (q (q (q (w 0x160c255867d10e6 0x17ac3a6875705ee 0xee62c1875a8727 0x17ac3ab82f7033e) (w 0x28aa1c9c3930e9a 0x324408081b91772 0x2f7c127843d154e 0xaac0c28a448777)) (q (w 0x1a1440d875a8867 0x121446b83ba8873 0xa3c21c86cd0eb2 0x1d1c2c180091932) (w 0x10c6488101037a 0x2f7c1838cff154e 0xeee3a683930e5a 0x33fc553850709c9))) (q (q (w 0x93c21e8475060e 0xe4c24283bb17be 0x10e61ef83c48777 0xeee2f783bb0e91) (w 0x11c6522899d0ebd 0x9cc3a089a10e85 0x5e4109826b0606 0xb8c0bd818516ae)) (q (w 0x326465444758372 0x634429448597be 0x12144ce87e30e86 0x178423885e10bd6) (w 0x230c0bc448597be 0x11d43ab448b834a 0x122c14381c90e8e 0x1214553893508e2))))) (q (q (q (q (w 0x2f7c1dd8573049e 0x1d341c985e10bd6 0x172c0928a7c8393 0x183a092c2a1048e) (w 0x1d2a1c9c2ad08f6 0xc042fc41c98392 0x30ec21743bb95a2 0x29844bd870b13c6)) (q (w 0x5cc1dd858f1272 0x1e92217c2a7155e 0x164c3a744718bd6 0x12162f587b688eb) (w 0x119c18f8df70f7d 0x6a4149875502ba 0x25ec4ca833902e6 0xa9c2c789371c0e))) (q (q (w 0x743a380f104b2 0x3c462144a18506 0x29e435b83388957 0x37bc0f28a1e89b3) (w 0xa9c53c8ad10672 0x19645a744e59a06 0x13922b9c78905c6 0x96407880791886)) (q (w 0x172e2e38b008aff 0x74c17884ef13b5 0x1d6c33b88d70e5a 0x309c42f45f98e96) (w 0x5ac61984ef13a2 0xa9c2fc8bfb1392 0x1d840ae809904b2 0x162c2e58acf0bf3)))) (q (q (q (w 0x294c1038dc71816 0x15fc12c8d03054e 0x17e2301c7470942 0x309c24f45f99986) (w 0x372c0b584ef1992 0x141c2fc85c7110a 0x964153815d0b1e 0x37bc3aa858b0132)) (q (w 0x340c07882a70c06 0x1d1c250857f04b2 0x1f6c1ee86a88bf3 0x340c11f80f10ae6) (w 0xf7612c858b05c6 0x15ce30b84a515f9 0x43c47c83d11a65 0x15cc37a88ad054a))) (q (q (w 0x17ac3e1457388ce 0xf7423385730fca 0x337c2df831f0b1e 0x81c0d7858b0c12) (w 0xb8c6f78d4103ca 0x2b4419c8a01056e 0xa9c250857f0bf2 0x1d621eec74704b2)) (q (w 0x33cc32f88590cb2 0x594661874b0943 0xce40d186b68ae7 0x8fc0bd82e30ae6) (w 0x119c0a4844c8ae7 0xbc43b0414984b2 0x5743a5872d0942 0xbc65298ad1040e))))))))) (q (q (q (q (q (q (q (q (w 0x15ca250ccc30941 0x5ec3a382f104ca 0xa9c143823f0516 0x2b42178c3dd04b2) (w 0x2b822b9c15d062a 0x12841718a530b96 0xa1c11f817b0e8e 0xa9c1ee828b0292)) (q (w 0x305a1eec25905e2 0x12860b28a790cf2 0xbc425083dd0e95 0x1d1c07887550b16) (w 0x2b42178c4750e9e 0xf761538aad09b2 0x294a250c4ab0e8d 0x36fa255c3130452))) (q (q (w 0xa9c60481790ba6 0x151c5e48d0289b3 0xcd2123c2471a42 0xbc219ac29d1a82) (w 0x26fa178c74f0b0a 0x37ac56883390f0a 0x162446e4547854e 0x30bc121829d0fea)) (q (w 0x96445584d8853b 0x136617883010b1a 0x1ea42c78c6d1b69 0x96407882a714a6) (w 0x13643a382f10602 0x31b4595866089b3 0x15fe1538a531c0e 0xa4c4ab84430909)))) (q (q (q (w 0xf8414281a9179a 0x15fc17e81790546 0x163c3fa87d10a0e 0x3c42c58259054e) (w 0x1d1c07887a90e8e 0x5e2149c2f109b2 0x7fe142818103fe 0xa9c1498c710546)) (q (w 0xa4e17884d904b2 0x31c45d5803903fd 0xbc412c81ff854e 0x121625c811087c3) (w 0x340c26cc0390515 0x147c62745f9854e 0x1d3a301c2a7074e 0x2f740f481dd085e))) (q (q (w 0xf8401c86031a6e 0x9642fc8293054e 0xc045e641dd85e2 0x162c2c787f50b5a) (w 0xf840ee88870e9e 0xbc412c85f9054e 0x25c2c588cc83bb 0x119c65a874f04ae)) (q (w 0x3264443828710ee 0x226c2fc81dd049e 0xa4c1f08259054e 0x110c23841dd85e2) (w 0x2eb42c189570f56 0x339415182870b0a 0x77462c85f910ee 0x1fd2149c2a705e2))))) (q (q (q (q (w 0x5e417d8581111a 0xa9c62c82930f76 0x77612c81dd05e2 0x114a149c5850e9d) (w 0xbc61ac84190186 0x7e010801f1261 0x18aa010c0191bf1 0x221acc35103be)) (q (w 0x77c24543e18c56 0x13c43b0442f926a 0x2d7433e87530e5a 0xd64689895688e3) (w 0xd4600383510136 0xa1c146842f154d 0x14944f2442f849e 0xa342178c471246))) (q (q (w 0xd46127800506a2 0x122e283858b0e9d 0x13c6127828d0a4a 0x2dd208ec4570239) (w 0xc24666860508a2 0x9bc0bc818d003e 0xa3414381a50b6e 0x134c6be4603849e)) (q (w 0xb0c612881d0c52 0x2dd40d084150c0a 0x324467f8bc50b2a 0x7c0c681790c06) (w 0x255c14681a5085e 0x93c14385b704de 0x69465389e4834b 0x11d4278829303ba)))) (q (q (q (w 0x1c6408e8750834b 0x1d843a6872d0eaa 0xf3c1f581150e2e 0x840628d7d092e) (w 0x255c1278949003e 0x434238411d8a0e 0xab407d811d0012 0x141c4ca8c61051e)) (q (w 0x164c2c5858f0e8e 0x5cc17183510e9e 0x93c1838d5101ee 0x9be0ee81770612) (w 0x35044958c490321 0x368a146c17504e6 0x414190848b16ce 0xa34149826f03ba))) (q (q (w 0xd4400481a5049e 0x29141558da288e3 0x37a43a68b5702f6 0xf3c1f581150e2e) (w 0x3d2245c0c9088e 0x24fc13884c30b46 0x29140ed8013114a 0x30415483d91456)) (q (w 0x16dc4a481790916 0x141c3a3859512ae 0xfc0238977038e 0x11c449a81b90012) (w 0x9bc171835103ba 0x93c1468293034a 0xaac3fe4013994e 0x32643a7858f02f2)))))) (q (q (q (q (q (w 0x4c64c80c504d6 0x4e0d2829304de 0x156c4a485bb0c51 0xaac2d68d13184a) (w 0x10c127817502e6 0x344c65041db9922 0x28aa137c90d0586 0x163c08e85070212)) (q (w 0x31405e8351049e 0x33fc0f18bb10e9e 0x76c13782a102f2 0x2f406284750e8e) (w 0x10c64883e11932 0xa4c0d28013154e 0x1efa009c1dd049e 0x4c3a7811d8b1e))) (q (q (w 0x242c2bc84ac834b 0xe2c1e741db8972 0xa3626c828484df 0x141a149c1830556) (w 0xb0e5a28415149a 0xcea1c5cc970fb9 0x1d32117c22f056a 0x171c2da43d980e6)) (q (w 0x11d62c385c088e3 0x1ef2117c15f045d 0x10c1f0448b868a 0x125e0ee874c87c3) (w 0x349a256c00510c5 0xd0c6d244d99142 0x156e1a086f689e3 0x13921b6c00706d9)))) (q (q (q (w 0xd0c68644e58776 0x4b61a1812c8af3 0x18ea160c1530581 0x28dc1a645ad8686) (w 0x16d603085d8869b 0xa2c295820b1501 0x14ec0c2858f0556 0x16ee1508a6e8417)) (q (w 0x9822d6c3450b59 0x11bc64042618182 0x176625c8d7c8b83 0x2ec2301c10d19b9) (w 0x32f41a38627076e 0x18662e3853b0a72 0x2ab230dc15d09f1 0x2be2313c9c318f6))) (q (q (w 0x3dc68b430f861e 0xc92247c48f0912 0xc960ba8259054e 0x2fe2315c1810e8d) (w 0x964153853b19be 0x5e4192c3250a77 0x69a31dc339155a 0x302c0bc8c090a3e)) (q (w 0x183c5798885035e 0x193e12c82a708ce 0x27040e782050b29 0x5ac61980031876) (w 0xa2c60580990b8e 0xa9c0ee83bf1a06 0xc4c61781790a76 0x1d1a0e7c25914a6))))) (q (q (q (q (w 0x77460484ab11c2 0x18ea32ec259054e 0x11fa31dc259054e 0xa2c06f837d0906) (w 0x141c4428cdf163e 0x5e429d8bf50302 0x9641538c090b1a 0x120e2418df48cc3)) (q (w 0x26b454a800d1ab5 0xdf42ca84830aae 0x302c2e3888519be 0xa9c0ee83bf0516) (w 0x2ec21bec53b04b2 0x12ac60583330472 0x5dc0b983131812 0x120e12c85f9054e))) (q (q (w 0x5e444280df06f9 0x18ec153828b1816 0x37e12c85f90906 0x9640ba85910b75) (w 0x120e2338ae086fb 0xcd45e5851b1346 0x5e413989c90a6e 0x2b44153833903ca)) (q (w 0x82c5ba451b84b2 0x340c0d786090b5e 0xa9c19c81a31656 0x96428d82b708ce) (w 0x146e2338b748417 0xc7c529455784b2 0x91c0b981af0b5f 0x2ffc1bc8a890a8a)))) (q (q (q (w 0xa9c30781dd077e 0x163446b437984b2 0x26443a384a5134a 0x31143a887610b6a) (w 0x183c29684e11886 0xde45b98757054e 0x5742ab89c90b7e 0x77412c820b02ca)) (q (w 0x20645c743798eb6 0x1d842c487590aaf 0x1d2c0ee875b06f2 0xde610584e11886) (w 0x327231dcc410415 0x2fdc218845d1972 0xa340c581850c12 0x1d6a218c259054e))) (q (q (w 0x7ec40586d516da 0x10c4296863b02f6 0xa340c58747134e 0x59412c82a706f2) (w 0x10c60ee83bf0416 0x9645f98b0314a5 0x1174103843088bb 0xa9c1bc828d030a)) (q (w 0x7fc2bf443184b2 0x7fe218837904b2 0x2a0414383511969 0x326c1518bcd0352) (w 0xcbc17e82fb08ba 0xde4146843103fe 0x7fe12c82a70416 0x6a454084670f7d))))))) (q (q (q (q (q (q (w 0xc4c0e781791bee 0xa9c5298c2f17ba 0x69a0d4c25903fe 0xc942dd81791812) (w 0x69e12c82a70da2 0x28c44bd85d90c51 0x5e44628c0903d2 0xc045e581a30ba6)) (q (w 0xa9c0d481a7051a 0x6a612c81ff0ae6 0x13bc0e7c51f0c1d 0x62c0b282390c52) (w 0xa341dd83010346 0x6a40ff8259054e 0xbf65d88bde8417 0x59419782390ea2))) (q (q (w 0x7fc327832504b2 0xf7450042398416 0xc9412c82a70472 0x5e211cc1ff0416) (w 0x8e4197cc0906fa 0x964153820b064a 0x14ec0bc420b83fe 0x294c6178bdd0626)) (q (w 0xa9c0ff81a90416 0x37dc6da41a984b2 0x6a43a380df01e2 0x294c18981790a76) (w 0x9641538bdd185e 0xce46178bdd0cc2 0x7fe0d48259054e 0xc9412c82a7065d)))) (q (q (q (w 0x3c4313420b83fe 0x118211cc20b0e8e 0x1edc5fb86290982 0x19943e28bdf0a5a) (w 0x5ec626865d032e 0x12ac0f485cb0fa6 0x5e42c480df0626 0x3c43ea87890472)) (q (w 0xc940d3820b0e8e 0x6a412c81dd077e 0x1f5a06fc1ff040e 0xa7446283011922) (w 0xa340d181a90402 0x37c0ff8259054e 0x2e2c29484530e8e 0x28c40bc81e913c6))) (q (q (w 0x338c01c83011922 0x68c100829d118a 0x9640ff82a7051a 0x12541ce41a781be) (w 0x69c2ca8a77069a 0x28c464881e913c6 0x80414e88c502f2 0x37c14683010346)) (q (w 0xa9c0ee83bf03fe 0x6a45f040df84b2 0x18220d3c58d0347 0x2fd413481d70bfa) (w 0x164406f82a70db2 0x9642fc8d030346 0x21ec5c48a5283ff 0x17e41538c3b034e))))) (q (q (q (q (w 0x68c2c881ff048e 0xa2c04c800904b2 0x69e12c82a71a06 0x7fe12c82a70c01) (w 0x22105c5651075 0x141c0d3818903fe 0x1efa0ffc1a30b22 0x7fc1d38009198a)) (q (w 0x9642c882a701be 0x16340d181a70312 0x2fec5e541a38346 0x7fe0d48754834f) (w 0x3041a384c3158d 0x2d0c60a84d910f6 0xefc123841515b6 0x6a412c82a703ba))) (q (q (w 0x8e628381a30006 0x1a2c3ac850f0781 0x1abc44988ad043a 0x2de43a984e90d56) (w 0x91e06f81dd077e 0x17ac10e82390ea1 0x1d5c07887470b56 0x7fc4698757048e)) (q (w 0x12820ffc1dd077e 0x7fc12c83bb00f2 0x604111845c843b 0x964153828d043a) (w 0x303444f421d83fe 0xddc3fd881108fe 0x19245fb80310106 0x5e42e48203009a)))) (q (q (q (w 0x2f2c0c082730db2 0x87400180df0352 0x56452981a300ce 0xa9c111833902be) (w 0xc7a018c1ff04b2 0xc46a08205037e 0x19c529833902b2 0x37c12c82a70446)) (q (w 0xc610e81ff0346 0x1e412c8c4309c9 0x5cc6f085ae809b 0x1340c8897b02ea) (w 0x874018874701e2 0xc06f825903fe 0x8044bd40318346 0x11bc3db41918006))) (q (q (w 0x3c43e885eb1bd2 0x21ec0bc8747056e 0x7940c884e5066a 0xc409e8ad10672) (w 0x68c0d48259054e 0x1d942c4870c8063 0x3c43ea87db009a 0x6a40ee83bf0e8e)) (q (w 0x9642fc803101be 0x2f82026c0310b22 0x6a4018804d0316 0xa9c2c188dc8063) (w 0x287a026c03104b2 0x37e018822b0462 0x3c60188acf19d1 0x9620c5c5870061)))))) (q (q (q (q (q (w 0x1320c8c0310a8e 0x75a026c031044a 0x96414182550a36 0x3c4118822b02f2) (w 0x1efa0d1c04d0062 0x68c15189a10292 0x5e402680df04d2 0xa9c672822b0462)) (q (w 0x13601880f104b2 0xc46728c590545 0x12645ba40df84b2 0x7741df85a70a7a) (w 0x57406f831f03da 0x1345298ce504ca 0x96401880f10322 0x13cc2d0860e81bf))) (q (q (w 0x64412c82a701be 0xc42c1803101e2 0x32d41a8831e81bf 0x33945fb853711b6) (w 0x3c40c8815d0062 0xa1400e804d14a6 0x96415380df050e 0x1342c38ab8809b)) (q (w 0xa1c142801d0062 0x7612c82a701be 0x740b9818b1329 0xa9c01880df0b06) (w 0xea41cd401d84b2 0x13617785b88063 0x4ea06fc5c910b5 0x3c608b8113006e)))) (q (q (q (w 0x1d32089c1eb0269 0x1d4c3a58761084e 0x62e338870e8293 0x16f20c8c29302f1) (w 0x20520d1c41904a6 0xf408b41a98706 0x75e02083a2837f 0x77669689611359)) (q (w 0x7ae09e81370fb9 0x2dfa0ffcaa317a9 0x7b44d64201803a 0x2bec1e1421d9a5a) (w 0x6ec62842238a9e 0x1d3c3a9874b19a6 0x1d3410d875a844b 0x31920a4c1490437))) (q (q (w 0x20242ff422b8176 0x91e00e8b808473 0xc5a051c0bb0145 0x3c409a42558b9e) (w 0x96632283a081e3 0x128a134cd590891 0x210a14ec49f16c6 0xfa449042a385d6)) (q (w 0xade3f58008854f 0x2362189c90b0c1d 0x303420a89850732 0x13ac1eb8d18862f) (w 0xa6c3af431f89ce 0xa3c62f829b8e32 0x10c0e68c90864b 0xcd664c89e4865f))))) (q (q (q (q (w 0x1a521bcc1091065 0xc9a1becd3307f6 0x1bd434288ad156a 0x2ac32343278df2) (w 0x2f0c1ff85ac8733 0x276460f890707de 0x5440dd8d548737 0x1bc45d87470e02)) (q (w 0x16f21cec74d00ba 0x94420c82f10a0e 0x23d458c84f685e3 0x1c6465f846907ca) (w 0x234409e80730296 0x1c040dd8211073a 0x17403788bb0e8e 0x141c44740738646))) (q (q (w 0x1d7c30b850d0ec2 0x5b414b825b02fe 0x18bc33486570482 0xb3411f808d0002) (w 0x2c33788730592 0x23445ab867b0cfa 0x16a40dd82110656 0x161433b40018eb2)) (q (w 0x24543288b190ec2 0x59c267876082db 0x114400080c105d6 0x1c043a383cd0b16) (w 0x1d3413a88bb00de 0xefc009874b003a 0x6840048033094a 0x1d82000c13d15ae)))) (q (q (q (w 0x368c535828f110a 0x125c3a582131036 0x1a9c3428bc10026 0x10243a983850912) (w 0xefc22487f9079e 0x1d6c2c98747094a 0x4f42c787570b0a 0x4c5e0403389fa)) (q (w 0x1d5c019835302da 0x164c2c7858b0e8e 0x1ca019c115077e 0xbc43a6874b1146) (w 0x1d641df801d0026 0x1ce2f68c8480df 0x162c037816d8e92 0x24540068b190ca2))) (q (q (w 0x119c278803280df 0x43a44033838a 0x163c3ab8c1f0bda 0x1bc1a083e908ca) (w 0x4f461440018066 0x307c14785bf003a 0x17b430786070e92 0x2d4c39687571b46)) (q (w 0x1d842328cfd19f6 0x245425b84b50976 0x1294000800d0972 0x1cb407d89628003) (w 0xcfc1e040338e9a 0x140c21f840b0d76 0x1d4c1c3811f0912 0x215437d80330976)))))))) (q (q (q (q (q (w 0x1be437786851126 0x1d8414785bf142a 0x14e444b860f0c0e 0x12942d4836517ae) (w 0xce00e8cd30bd6 0x102407b824f06e1 0x272c4fc85130e96 0x1cb41c3856505ee)) (q (w 0x194458c87530ec2 0x743a684a5122a 0x1bc23b803280df 0x21a443f8ca719a6) (w 0x1d6c000875116ea 0x120c019c5830003 0x304156852080df 0x21cc4788cd2823f))) (q (q (w 0x47c07d819f0cfa 0x1d6c0378a5f15c2 0xbdc25280330b06 0x2c64396801d0e9a) (w 0x32037c6510ec2 0x33d43ae887f0b1e 0x192a037c91500de 0x281a019c06f0066)) (q (w 0x20f4093406f855a 0xcc6af424188ce 0x13bc2548b7484b7 0x9045ba42978066) (w 0xcc6d18033052e 0xd3a019c25b0002 0x18a2120c061042a 0x2fba14bc1e503d2)))) (q (q (q (w 0xbf2166c4cb098e 0x1d72178c1e503d2 0xbc43a842fd9762 0x19441aa8d5e85e3) (w 0x7a45d882f1142e 0xa5c25c84c703ca 0xbc6174872c852f 0x9b6079826d01d9)) (q (w 0x6ca191c01d10d1 0x1041de41b38b8e 0x1b1c4ad8ae0867f 0xb6401c8b3312ba) (w 0xd3e184862903c6 0x76c4b2890b056d 0x1a642e8834f021a 0x2ccc2ba8a7312ba))) (q (q (w 0xc2431481e305ba 0xade109859c83b7 0x9620edc1db19ed 0x4746518269088a) (w 0xb6426384230d32 0x78c1848b3305ba 0x4540ed84cf0972 0x1efa08ec1db098e)) (q (w 0x12e425686c704d2 0x18942c9890b03b6 0xc240bb811d0baa 0x69212cc6990b1e) (w 0x9641ac86c704d2 0x4742ea86251216 0x12e4184869902ee 0x2bc208ec3bf03b6))))) (q (q (q (q (w 0x1a642b881c3069a 0x9660ed84b90612 0xdc485829703e1 0xb7408883090d32) (w 0x17542ca8cd9037a 0x12e4267830902ee 0x9a608e825903b6 0x44616e8b330221)) (q (w 0x31bc1418ddd0f7d 0xf416c8595040a 0x2ccc211811105ba 0x9a40f481e3098e) (w 0x133c25c8259023a 0x28fa01ec30903b6 0xf45708651120e 0xf60ed84b90d32))) (q (q (w 0x131c32883f31415 0x1f7c2ba890b052e 0xc2434c81db007a 0x18a42678484807b) (w 0x10c553835103c6 0xf6184803d1922 0x3472088c4550a61 0x23dc006411d855a)) (q (w 0x78e0028ba483b7 0xb6c16e824b0489 0x92e1588bb2848b 0x51669681451109) (w 0x25e128809710dd 0x113212cc505188d 0x9ea134c40f08c6 0x1054506427b8376)))) (q (q (q (w 0xa5e2af89148507 0x36720a2c21d0289 0xbec59242b185f6 0x6d60da838085b7) (w 0x1d321a6c2ad1a35 0x74407434f803a 0x1f9417b873c86b3 0x6961df81a486cb)) (q (w 0x18a21b8cde50e01 0x6345ba4381875a 0xe243f2434d869a 0x43c2f587d10f16) (w 0x2dd2087c751054a 0x119c0d0439d8b1e 0xd3439243a1873a 0x163c22a81a10ea2))) (q (q (w 0xf0e1df80128777 0x5241748a8d0e59 0xcac14782e30e96 0x13ac35a8685065a) (w 0x7cc2c28767003a 0x242420a81a108aa 0x17ac1e18751018a 0x16144068c850b56)) (w 0x293 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133606770745565),(6,1094496220117393614),(7,465521373494125413362618785932),(8,69521389070625237620080840),(9,133603213631566),(11,1089990971020664967),(13,118761685377159),(14,1581239),(15,1094484123408851079),(16,1094477526070321287),(17,59847953079089831810809991),(24,1053962173599563979),(25,15101305032),(26,138553901629564),(28,1121499123834839191),(30,1139534413333717165),(33,1094478076094898315),(38,9003105598140916899991),(47,2292130182306663800595177550299156),(55,1121530462734835865),(56,1695790),(57,1695799),(58,9187568539678377894089),(61,71334740848004539675189385),(62,138555109589116),(69,138553499271261),(71,8965964399368870363290),(73,8117414157133615882380),(74,67707963330605608711839777),(75,8966158051953823932563),(81,64987511238522682488291475),(83,1491065),(84,139104932995244),(86,64383048328715367900954771),(90,995394484165582994),(103,1121502421430042769),(104,1013428126947156118),(105,36574175444396339576037408),(111,75264598429080764441837767),(113,616559730283776518244101374091),(114,1080987069696835665),(120,544759510679549847462585991314),(124,8929264586899236511901),(125,105563586494497),(126,7932924208295196278922),(127,102816619585650),(135,41875550224955186282662697170555494432),(136,12987485177736650776608),(137,5111711971772808855189187672096916),(138,123709286916303),(140,128657490829387),(141,9335147005211651268781),(142,1121523313090437255),(143,75264229494199290384801945),(144,4685689757393953241241532473016346),(146,9187573047676252905653),(147,69521536658088626178605256),(150,1035949424760234190),(151,267427390608980068933149515790),(159,85772108693537),(160,76473745663680668939722921),(161,73450877460084016599351430),(162,1139547611231650008),(163,9335174031211086225629),(164,5050832553799199600698467272744992),(166,297138556531351426848310894644),(167,66496823744058005491163275),(168,123158188392481),(176,8486322008206566809616),(180,8633859946850014077069),(181,75264635295529717749399686),(182,1695926),(183,76473487328188397346496713),(184,1837521980254421017),(190,8966158069546815512711),(197,126456052187152),(199,309519165923766780676683456544),(200,9187320822455069933703),(201,8965964399369407144070),(202,113811668656262),(203,264946674421302480245042307086),(204,6125540257300004097690147737665578),(206,1121502421832769696),(207,11806956600814805155872),(208,972895730905047175),(209,1094498968694907027),(210,117661637238967),(211,616566683599748890344946032807),(212,39216931939441972540383522010923368584),(217,1139547611231617193),(218,128102769434758),(223,981886983751221391),(226,2031823),(228,7084112724291507142688),(231,1121523315305283751),(233,8117553796211801292946),(235,1053962173398212751),(236,136354475810912),(237,8966113033551817031834),(238,9335174031209676570792),(240,1925166),(241,8966153565948462940307),(245,67707963330606158870315041),(247,1364634672860545038),(248,71333560175304735051579531),(252,968375087236817043),(254,8855486620552029077654),(255,13392845157603515949088),(256,1884353),(261,309519165923789306921090285597),(267,8080516178031825715357),(268,6368958884011645846577117779017768),(269,131954281414705),(270,1139547611231649965),(272,2031809),(273,32644945174223510810738702),(274,109416310052783975071236143),(277,64986551913254707258335368),(279,869298093518168209),(282,126458871070816),(283,1080969475833340078),(284,64987289796530653948436616),(285,1080969475564880016),(286,75264155639668449299849369),(288,279805581928444819058503049233),(290,8965986917917568270490),(291,1925313),(293,1121502422638174368),(298,1139544311152943261),(299,117657945956491),(300,1094503917570711699),(301,133056008265928),(303,2031857),(304,9187559539076192723097),(305,119853948723275),(307,42041784819369028507202486142413168672),(308,1094492921246458006),(310,7969808679346279465096),(311,8080610766820489085070),(312,121508719665298),(316,4239479217460481894408915371786376),(317,37782879758955350617096239),(320,4482848325663525781442146834940040),(321,1094495120403849351),(326,1121499123901980838),(329,1121499123834757255),(331,1013431426891325585),(333,136349642924089),(334,8929210537655118545042),(337,37782916774043986778521632),(338,131956832125040),(339,8302007725601668202653),(343,869298644347756697),(344,1094480824873951386),(345,62871780292669494613074056),(347,13577312604387119996975),(352,4462667441652123926058495919726737),(353,73450877604221746274427030),(355,96718677764131256539545629),(358,9335174025712856998109),(359,11585037195888675905562),(365,1094480824873951402),(370,76171182140358783877128334),(374,128658296979562),(375,102266997989527),(376,85766269542459),(382,1139547610761625714),(390,9187347838004714799261),(391,1139544311153041589),(393,1121523865665241272),(395,8966176086696251818199),(399,123323420671523352985853984),(401,1753281),(402,9150553435097082110009),(403,115154648939325402485588016),(407,73450877464594764998754476),(408,58337496888945382551404692),(410,73450729886136926427529366),(415,71334740861516985543000203),(422,1121513967241601159),(423,1499200),(424,133603213631635),(428,123157584478241),(433,1035947225669755014),(434,9298194926832661831741),(435,72845418363038630533013646),(438,8634062628076712550547),(440,83572547919905),(444,1013430325232271517),(446,1121520013012082833),(447,66800678634040638034854036),(448,1139531665762771132),(452,309519165923789298674753200160),(453,76472823218374097180508193),(455,1058466873409683661),(457,1121523865665069209),(460,56826413324833400894414988),(461,1013428124397052049),(462,1753295),(463,8634062630277010899082),(464,1121520016166412423),(467,623997044361407791257462661287),(471,7564079388915934544008),(476,1892464),(477,75263270047290137569402969),(480,12322906976431257542726),(483,792357796324581012256233742368),(492,105563586428961),(496,8965964399369407094918),(501,116562259992721),(504,8707655931444491026493),(505,132506252378321),(507,132505379938449),(514,1080987069898670224),(515,136901614051382),(526,599232500292505204447992463560),(528,599233709255209296722970951818),(530,100615582834826),(531,309514329630138468605683433504),(532,599232500292500697545736077446),(535,1094477526070411414),(537,9187573050422951600297),(540,12322933991431280402446),(549,7969961829224621981831),(560,136903762043084),(568,1139547611231699154),(569,132506251927705),(570,133606837543093),(581,9335147007963584798933),(582,1360182748199043086),(583,856711332602670283501880361034),(584,8154447287659701821638),(585,121510397894811),(588,75264118786712700137881800),(595,106390084321065885076414496),(606,139103053766856),(618,15705383139),(619,75264635318065312367788238),(620,1053963273782313099),(621,34156139337730741036646417),(622,75264635367604908268863694),(625,34155991687204313848209440),(630,2535581007247682056356713288040480),(644,1925235),(650,111527207249060129654824974),(663,9187518998431128805529),(664,12987070831177367224352),(665,594281949282553230761127018528),(666,1621361843598065703),(677,896306371543924372040243961903),(678,1013428676904624273),(680,13356005721448725102634),(682,9335174031208602861721),(683,69820078277728849294221329),(684,9335174031210683580598),(685,118210990121095),(687,123708548259985),(688,1139534415615172753),(693,1013428677307007121),(694,1491059),(700,75264598469620858474914005),(715,114857140314784724117061689),(716,9335174029561348718773),(721,9187455941986816770182),(722,986407080079843475),(730,4169432591649756012561),(733,76473745650164369345388712),(736,9187573043827760636039),(737,36271648864101102483046444),(738,15053083660431359901748),(741,76473745663680669208248497),(760,14462787848422581518390),(763,1013430327178756256),(765,105561505374267),(767,65289927079803932852248712),(769,986391134678147211),(777,279807093454649707523289243680),(780,76473745663676820716421307),(781,1013430876934512797),(783,34156139261164601313984526),(784,8634062628076712738963),(789,100616656707630),(790,9335151509361906786461),(792,8634098644228005576842),(793,65289410557456870878118033),(794,18943669410322057190275958781503733807),(795,139103053611165),(796,224853617901608),(798,27808651491857247890653210),(799,3547451),(800,15348200029416728420384),(801,1013431426891784399),(806,1085473624679514269),(808,139103322218696),(809,1022604971449958754996294475818),(810,3219811),(812,11585037196439035723823),(813,3350823),(821,13355929156955920621615),(822,36272091640008663909163026),(823,3383611),(825,32644945066126123295170586),(834,3547457),(835,309520072249192106574746091552),(836,1085491220020134095),(838,111225787599529898595065903),(841,1139544860908855483),(844,1139534414541709485),(845,3514703),(847,73752592532275843088703636),(848,3416411),(850,4103680161037077476063644573151854575995183151),(852,1418702609883955260),(856,3023201),(857,986403780672577675),(860,309519165923766780675810918429),(862,747804643539490373091471999016),(863,2957607),(864,36271648864107700828045351),(865,36271648864101102147436584),(867,1103514964244193426),(871,1139544311555875029),(875,37783101309053563100954672),(880,36272091640008665385730100),(882,1053958323832209555),(883,34156139261156903793066016),(886,133605831188693),(889,1013416031648391321),(893,3383659),(894,16644980918),(897,864786795631353905),(901,1035937327380496551),(907,1080969473349263407),(909,76473745663672971553325268),(921,73450582442805770187129014),(930,1135030266030686301),(951,16644751542),(953,131955220553809),(954,15436529779),(988,15436791990),(991,16242229462),(992,16644882614),(1006,123158188490785),(1008,16644980966),(1020,1094495120471548102),(1021,14832836817),(1022,16644882646),(1023,968358042658816138),(1024,8080646800016091431062),(1027,136349643186265),(1028,119311441690777),(1029,3383599),(1030,131951059804241),(1031,123158188458017),(1032,119311240405195),(1033,869297544769044625),(1036,37783101309046414865981457),(1037,11806425149669892284448),(1039,11142315338119512449038),(1040,11142887365099632590862),(1041,1094477525801844870),(1042,1121520017106231513),(1043,1135043461982617785),(1044,120410953375858),(1045,8855450582408893153424),(1047,7121280982050149761170),(1048,19647258443765338347929626),(1050,1121523864993988761),(1051,1139547611231568050),(1052,106115288629401),(1055,3514721),(1056,2892097),(1058,1884275),(1059,1085473625417785504),(1060,9187564039926302974112),(1063,120407060603014),(1065,102814874558598),(1066,3383643),(1070,128646820257835),(1074,136353267761230),(1075,1753143),(1076,1753270),(1077,3547439),(1078,869290946961080477),(1079,1040432131183337622),(1080,1139531116342493384),(1081,3416445),(1082,1121530462063755417),(1083,9187573042176412975271),(1086,106115288711321),(1087,2031830),(1088,2031671),(1089,2031798),(1091,869297544769192109),(1092,842269349062525062),(1093,11142698173774585741350),(1095,1139547611231699122),(1097,3383631),(1098,29319845686895725909377038),(1099,1139547611231748312),(1100,1504315530608689166),(1102,9003105611335123452051),(1105,1135009371148263485),(1106,136355885326525),(1107,66196252509633430609363084),(1108,118211795427475),(1110,3481969),(1111,9298172442926029996188),(1112,1121528812863414441),(1113,6494024117452704669832),(1115,37783211921949166198521888),(1116,932325396946477190),(1119,986406530055766216),(1120,65289669010057027776749704),(1123,13023883251232220504078),(1126,8633918497494601515146),(1127,455612715245090992391564951686),(1128,19647258394225192691040270),(1131,131957099831405),(1135,7933045819780329840787),(1138,139104060407989),(1139,109411771653779054783848495),(1140,3416427),(1141,851282596369686674),(1143,623996742166819330510323900585),(1144,14020088508102268911676),(1146,1013428127551529110),(1147,1094495120404332698),(1148,13577366650333239574576),(1149,968390482010407111),(1150,1013431426891849943),(1151,7084252354570109820987),(1153,995413729243439254),(1154,66800715464475091397607563),(1155,123709622509772),(1156,968389382498336903),(1157,136904298930380),(1158,1116998273120706712),(1159,7084387452663326171179),(1160,121510196502728),(1161,9298280542513307254996),(1162,123709890977992),(1163,136903694032953),(1167,8302007728900404797600),(1168,1013428676837245085),(1169,1859759),(1170,1135043461982617789),(1171,8855450584058294812829),(1172,58337054090517623562469515),(1174,8302003221998886633617),(1175,1040449725315375251),(1176,1094477526070509718),(1177,123709555318944),(1178,1094477526070542490),(1181,106115221528736),(1182,1121502421899878560),(1185,29319845722916825407553568),(1187,1094495120471548054),(1190,118211594494102),(1192,118209782145162),(1193,120410617782426),(1194,851278746333962378),(1195,1094498968359362743),(1196,1013430876196315281),(1197,1121520016703504534),(1199,8634067138824709456076),(1202,76473745650166570851860680),(1203,1135044011537080521),(1204,13356005721448725102666),(1205,869298094524833945),(1206,1013424279059169433),(1207,12765709902292852490266),(1210,61057026490673648194666635),(1211,8966176068551893532811),(1212,869295894494970001),(1215,824257699399393415),(1216,55616491349509745386070151),(1217,309519165923712737481087778833),(1218,118761685926023),(1219,34156139369260889183813712),(1220,8486475169637500305608),(1221,111225344855148633803726895),(1222,123158255870139),(1223,75264635363109005894017224),(1224,1121520017039089872),(1226,8486331036855090659496),(1227,130307229155533),(1229,75264487744112722557165768),(1233,1121529913046130869),(1234,37783212016548400826384464),(1235,113259361722383),(1241,1080992019110232231),(1244,1121530461929537689),(1246,1842040971433844776),(1248,1139544861915750605),(1250,1040450275608510671),(1253,4612172457219889520669),(1255,106114483200145),(1256,119861331779735),(1257,9003105606939157643476),(1259,4206317070394803175430),(1264,1925175),(1265,1139540462862344379),(1266,73450729886136376067539078),(1268,9187573047126564462797),(1270,1040449725516660871),(1271,9187573055923462873301),(1276,309519165923766794971811274812),(1277,972895731106144394),(1278,824242854582960266),(1281,1085473625619144864),(1282,13577366650333239771216),(1284,34155991687204313848217632),(1286,118211594018951),(1290,14020088509751939129436),(1291,8929206035155875692742),(1292,972895730301067417),(1293,1139544311555612853),(1294,1040432130579177622),(1296,1139514621117661341),(1297,1040449725516931207),(1301,8966135553199758000274),(1304,1139516821147566234),(1306,1040450275608019079),(1308,118207768879242),(1310,1089990971021205705),(1311,8929264583050610270409),(1312,15906685155),(1314,1094477526137757862),(1317,121510733349021),(1319,114857140170669537115316284),(1322,1139544862318362829),(1323,1121523315238314134),(1324,1040450275608289415),(1325,136903761952921),(1327,9298280542513307295960),(1329,103916265439409),(1330,1121523865061171353),(1331,11806479192865622130720),(1332,1094495670428213395),(1333,11806479192865622065184),(1336,616564265785070719723181252782),(1337,1139539913106481325),(1338,1974327),(1341,968376736504135827),(1342,1121529912375042229),(1344,1121523865061089449),(1346,65288746528717261354746001),(1347,1974454),(1349,139100905865373),(1350,9335174031207529119901),(1351,842273747646120104),(1353,23878683284360327426474001),(1356,8892393620597372199057),(1357,34155991763780350383489041),(1358,130306826453197),(1359,9335174031209609765079),(1360,106115557032093),(1363,1094478076094898330),(1364,111225787599529900205940815),(1365,1121529911972421813),(1368,73450729886136926427529384),(1369,819738705199775883),(1371,9335174029561080512725),(1372,9187564044322335940742),(1377,8080597252170094690443),(1380,119857236893723),(1381,139101174472872),(1385,1094502817254269082),(1386,8966176086144348250251),(1388,1121529913046376658),(1391,34155991763778153507848224),(1393,1089990971155439762),(1395,1121530463137489065),(1396,626472622208523650349258932396),(1399,73450545562828421784527052),(1401,1139547609419407541),(1402,1085491220020134100),(1403,1139547610023592096),(1407,1121523315305357481),(1411,1013416030842986649),(1412,986394433816969373),(1417,851283145454321821),(1418,103916399558813),(1419,37781330205425513064038426),(1420,123709890822301),(1421,11806208973589042167833),(1423,133605831155925),(1424,981904030141407378),(1425,29319845736440270149992480),(1427,106114214731921),(1428,869298094323531929),(1432,1121529913046163637),(1434,123155772473377),(1436,7933036814230610911367),(1437,124258908258418),(1440,8966135548799832473746),(1441,8486470663288824971398),(1442,1094498968963571890),(1443,1094498968963571893),(1444,73450582456316567458594962),(1448,968391031765778567),(1449,73450766923757856256327884),(1451,19647258394225192691089440),(1453,8744666513181148037259),(1459,9335174031210079281335),(1460,126457663111246),(1461,15827815375332908326944),(1463,131956831862896),(1466,1884374),(1467,1753191),(1468,138553095626845),(1469,1914091971288039472),(1470,1884215),(1471,1884342),(1472,1925302),(1473,12322934001327489499150),(1479,1892398),(1480,134155586650226),(1481,824256600088977543),(1482,842273747645841542),(1483,9335146978823103701131),(1484,995415378779332754),(1485,65289410570967669760229511),(1487,75264598406562216347639958),(1489,12322906976431257542670),(1491,968374537145409671),(1492,1121530463204679852),(1494,1974499),(1495,76170628652458287555674268),(1499,1135028616763613340),(1501,7969961829223346929810),(1502,6494042137350181625991),(1503,1139547610761887858),(1504,1491047),(1505,123709286916241),(1507,106114953125934),(1511,990912328102027403),(1512,1058466873409249419),(1513,14362812569),(1514,12987016787981905813536),(1515,1121523314298642585),(1517,1139531114798727325),(1518,1139516821147680944),(1521,134155586912370),(1522,2031851),(1523,73450730016758360065032392),(1525,9187460452737296728210),(1526,1139547609419415666),(1528,981896331680506002),(1535,1080981022584717456),(1539,8597218685024632193230),(1542,1094495670428688586),(1545,1925241),(1548,1121502422637977753),(1549,896308694488260742),(1550,8302025744398761451680),(1551,1013428127618662560),(1553,12987016787981637378080),(1557,986399382491603083),(1558,114852565058373787260248124),(1562,1121514516997619865),(1563,9334894775043940892811),(1565,101167351849095),(1566,309519165923789313519502458912),(1569,106113677393936),(1571,133605830647955),(1577,9298276030114096889970),(1578,13614206068893428342816),(1581,626446022704158281875865084041),(1582,1085473625686343860),(1583,968375087236792473),(1584,76171477315281164759933111),(1587,1139544310817661106),(1588,1139540463198101692),(1589,1013431426757615773),(1595,623997044361407791259945992392),(1596,102816485367922),(1599,1099011914909573335),(1600,1094495120471548039),(1601,990912328102273181),(1602,1695846),(1603,1139513522210095258),(1604,134154512908402),(1605,1058466323049701515),(1608,1094478076094898346),(1609,846779546565165170),(1612,1094477526137757831),(1613,6899911046515666509959),(1615,76471457997153916479946886),(1617,995413729243398294),(1622,62871558931738411075223692),(1624,136903225057464),(1626,9187491977930661314694),(1627,1753203),(1629,1094498968963309715),(1630,139100906021032),(1631,118209782145048),(1632,579393721486745410181135597585),(1633,131951059410991),(1635,2031719),(1638,76171477315281164759916679),(1640,1094495120404078731),(1641,1892458),(1643,8929206034605582499975),(1645,8486430115490425069607),(1647,1139547611231748280),(1650,139104932995265),(1652,1974318),(1658,2031731),(1660,1094495120403939478),(1661,1094502817254269129),(1662,1094495120404390089),(1664,11806425149670160719904),(1668,109412398870107956040917039),(1669,4868293345967603203088656224075916),(1671,1099011913835569335),(1674,8080642289268698595479),(1679,6863017558368784269427),(1680,1121529912375124149),(1681,1013428677642551441),(1682,1013429227197423769),(1684,1121528813467697312),(1685,123709823328401),(1686,1139547611231649980),(1687,623997044361407779714067169424),(1689,1121520016233332893),(1690,9335174031210683621558),(1693,950361788171845811),(1694,1121530462734917785),(1697,13577312604388730609711),(1698,475406758186895072525885374481),(1700,1139534415615631505),(1702,9334921794992437723281),(1709,75264635291046463315312792),(1710,56524071293056340049674378),(1712,279807093454708262015361998880),(1716,279803768724178326555694850080),(1719,139104933027954),(1722,8966171583096624423118),(1724,1040450275608486038),(1725,76472675437228434505547921),(1729,119859250946183),(1730,66498483964537087903039633),(1732,75263159371343042257780872),(1733,39216688545572550453213186462837874828),(1734,66196547657538609962229900),(1735,55617266144289887205113992),(1738,62870046285209169762017416),(1741,1121529912375025817),(1744,1121530463137374361),(1745,2031846),(1748,9298212975316300472413),(1749,124259109585010),(1751,972895731106586825),(1755,1974359),(1756,136354073067610),(1757,9335174025712856735933),(1758,1414215499172503602),(1759,9335151511563211907253),(1760,15975961310911032246286),(1762,1139516820744831129),(1764,69291121041790809157195973726378098714),(1767,869297544030847121),(1769,869295894427836569),(1773,85772108308513),(1774,69521167673662056447795350),(1776,1121502421430018193),(1780,123155504037921),(1786,5132066197314019215469570044534936),(1790,9298276039463033053394),(1792,1040449725516800150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573765 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x335c23083eb04dd 0x684062835b16a2 0x163c3df814900da 0x8742c5810e84df) (w 0xeec41f84e7094a 0x206c2f5868302f2 0xe840d282a50ea2 0xaac150858f0b0a)) (q (w 0xfc2152c28f04de 0xd6e1968329040e 0x19643c385310f25 0x36a46c1813905c6) (w 0x19bc41f84e70e8a 0x8741ad867b0d06 0x16dc48883ad047e 0x11841f580591672))) (q (q (w 0x162c28381d102f2 0x11ac30284150166 0x24245a8801308aa 0x9bc15281a1018a) (w 0xa3c15682a10556 0x163c0028003077e 0x1660a481f30742 0x242414581a7050d)) (q (w 0x2ce2c2858f018a 0x15dc18484c10c51 0x335c64d83a708c2 0xa344ca81a1018a) (w 0x163c0d282931932 0x356c0ee41398b0a 0x43c2e38df51436 0x4e4059834d0f7e)))) (q (q (q (w 0x7cc02c858b0a0e 0x1d542c283a10b1e 0xd3c2c987470742 0xd3423781a080b3) (w 0x1661d0805906b2 0x2b7a059c29f1b1d 0x26c217410f8426 0x93c4ab8a2b013e)) (q (w 0x52638584508273 0xf6409e892d09f9 0x3043ee80fb08d2 0x17da0d2c01d01f6) (w 0x37f44c241a78abe 0x206c4208c2283a3 0x13ec69284f8849f 0xa4e6dd8ba884df))) (q (q (w 0x16e214fcd450eb5 0x299a152c8eb114a 0x2644072434d9082 0x119c27e434f87a2) (w 0xfcc1fc8be686b3 0x36bc4c4435b88ce 0x136026860c8743 0x11841a380df0891)) (q (w 0xeb61858c9081bf 0x242a1cdc15b0735 0x24521ddc4f912b2 0xf0e69484b71092) (w 0x12741c284a51129 0x58c13743d78946 0xf96156828687bb 0xe821f8c16312d9))))) (q (q (q (q (w 0x1a2427a8af5081e 0x514166889687f3 0x102e67e8914859b 0x1056175859714cd) (w 0x166a177c2ef0c1d 0x1a0430a88ad0bea 0x32193c32b064e 0x5bc201440b8816)) (q (w 0x1d720b7c3b11a5e 0x11845a943b18ab2 0x1d72218c4c3097e 0x273c186443f968a) (w 0xfcc69944459bc2 0x160c093445d8992 0x11fe25c849c824f 0x337a241c5cb0eb9))) (q (q (w 0x12163ae888f09aa 0x59457b8d490775 0x125e2e78dbe892b 0x12860068cfb1229) (w 0x1d72118c231160d 0xf7c12044a3906e 0x78e0f1875c8483 0x15ac0d3800d1a55)) (q (w 0x69444141a788d2 0x172430544a990fe 0x69c27f8bd31786 0x4f400084a908f6) (w 0x12ae5db80328953 0x3ec09e847b09f9 0xffe1ec87dd07fe 0x4f41ff81a710fd)))) (q (q (q (w 0x12a43ee80fb07b2 0x69e3ee80fb07b2 0x37a21ffc0331a55 0x138409e8ddb088a) (w 0x1d2c0a5829e8953 0x1c643a687610e02 0xa7e03389748297 0x175a256c5050eb9)) (q (w 0x208c3ae44bf8b52 0x13262d4850a898f 0x108a26ac5b30eb9 0x17343ae44238b52) (w 0x103e207875c89cb 0x1d72209c4130eb9 0x10643ae441b8836 0x139e2d8875c8833))) (q (q (w 0x1d72277c5c90eb9 0x9443ae425384a6 0x13c643b875c84a3 0x244a279c8f70eb9) (w 0x255c3ae44f78b52 0x142e4bb875c8a0b 0x1d72289c9310eb9 0x27a43ae448b8916)) (q (w 0x14862d48a168a37 0x1d7229bc9ef0eb9 0x1bb43ae453b8d9e 0x153e2d48a3e8a8f) (w 0x1d722acc7f90eb9 0x16a44b34571953e 0x15d62d48a3c8ae7 0x1d722bfc9d30eb9)))))) (q (q (q (q (q (w 0x2ac43ae458794fa 0x165e58f875c8b1b 0x1d7203ac5a900e9 0x2d243ae459b94d2) (w 0x169e5a3875c8b43 0x1d722d5cb670eb9 0x16a452f45ad9662 0x16c65cf875c8b5f)) (q (w 0x1d722d9c88f0eb9 0x32043ae45b798c2 0x16f663f875c8b73 0x1d722e3cc990eb9) (w 0x23bc3ae45c9948a 0x17362d48ae88b97 0x1d722e7cd0f0eb9 0x2d043ae45d19556))) (q (q (w 0x175e668875c8bab 0x1d722eccad30eb9 0x33e43ae45f799fa 0x17f644e875c8bf3) (w 0x1d72300cd2d0eb9 0x268c3ae460b951a 0x18be515875c8c4f 0xe9a31dcd350eb9)) (q (w 0x16a43df43a78b52 0x191e2d487e08c8b 0x1d72324c9e50eb9 0x32ec3ae45798af2) (w 0x193e633875c8c97 0x5a32bcaef0eb9 0x16a421440178b52 0x1976666875c8853)))) (q (q (q (w 0x1d72330cb970eb9 0x16a437e4665988e 0x36006875c8ccf 0x1d720bec17d0eb9) (w 0x35d43ae46698e66 0x19de606875c8ce3 0x1d72021c0430eb9 0x23c3ae41938326)) (q (w 0x46e08d875c811f 0x31da33ccb530eb9 0x50c3ae467f8b52 0x5060a0875c8287) (w 0x1082345c9350eb9 0x16a420e44218b52 0x1a3e38d875c883b 0x1d72238c4710eb9))) (q (q (w 0x51c3ae4691912e 0x1a56690875c828f 0x1d722aac5550eb9 0x11d43ae46a3954e) (w 0x4e009875c88eb 0x1d72219c4330eb9 0x10bc3ae46198c32 0xf861f0875c885f)) (q (w 0x1d7235bc5a915c5 0x17043ae42c38586 0xd461a8875c8b83 0x1b1a010c0210eb9) (w 0x4943ae46bb8b52 0x7e00f875c824b 0xa72362cad90eb9 0x43ae429d8b52))))) (q (q (q (q (w 0x87610e875c8003 0x1d7218bc3170eb9 0xc3c3ae41db83b6 0x95612a875c861f) (w 0x1d720eec1dd0eb9 0xcbc3ae4245848a 0x6ce0d9875c865f 0x1d7212dc5a904b5)) (q (w 0xcd43ae41a38346 0xeb61d6875c866b 0x1d72158c2b10eb9 0x9643ae42db85b6) (w 0xa96152875c84b3 0x1d7206fc0df0eb9 0x1343ae435b86b6 0x5160a2875c809b))) (q (q (w 0x1d72363cad50eb9 0x9a43ae46c9928e 0x25e04b875c84d3 0x1d720e8c1d10eb9) (w 0xa0c3ae41398272 0x3e62d480f88507 0x1d721fcc3f90eb9 0x102c3ae42cd859a)) (q (w 0x5be2d4816e8817 0x1d72218c4310eb9 0x12843ae4497892e 0x69e0d3875c8943) (w 0x12322d4cd9b0eb9 0xa5c695448d8e06 0xab42978260852f 0x14be415842284c3)))) (q (q (q (w 0x4da1cfc829073d 0x16ea049c093022e 0x15dc31645bb82ea 0x18b607380808aef) (w 0xc5c22f85810801 0x20a41d4895f068e 0x32221d4c6770bee 0x79418e409d813a)) (q (w 0xafe13582be8803 0x117e2b283870c3d 0x186e0ae8c1d0c35 0x2c6426683e9183d) (w 0x320aec15d0c36 0x18521f4c76f0cce 0x3230dc67d10e6 0x11e458c461f8976))) (q (q (w 0x91617f824488f3 0xff454c46cf82b2 0x51c10e43fd8a7a 0x8b402a8088828f) (w 0x1b4600e856c845b 0x21a423085390d21 0x1d243688b7d1102 0x13442698347003a)) (q (w 0x134e2c5800c89a3 0x134626784d1101d 0x4fc1fd8c1f196d 0x134409e84cb04b6) (w 0x132e6ed875487f7 0xf621fdc4d107f6 0x15841fd44d18da2 0x11fc1c543fb89a2))))))) (q (q (q (q (q (q (w 0x84c5bd86808717 0x2642fc447f9a02 0x2662d0843f0cca 0x22b45548565149d) (w 0x134635688730d5e 0x1e8a013c02701d5 0x2f522b0c8a311fe 0xbfc19b45a1894a)) (q (w 0xf641f8813e8da3 0x1b4e45c815087e3 0x368c4c885850001 0x17941ce81150b1e) (w 0xa6a36cc58f0eae 0x181a0b5c28f02d6 0x1774504875f0a5a 0xfbc1b8821b02d6))) (q (q (w 0x1a243ad84f507a2 0x1b64207842d0856 0x684060801d0e9a 0x5ae04d839d0886) (w 0x103c10dc5e51909 0x9fc2d943ef873a 0xe243b0868997da 0x368c28385930e8e)) (q (w 0x1d6c00e874d0b1e 0x1a2236cc7590b0a 0x1d2a344cda30a0e 0x114211868b0db2) (w 0x1d541ca8397008e 0x30400e816b101e 0x110c0d0800907de 0x52a023c39d0136)))) (q (q (q (w 0x203400e80130d12 0x1d5c2c585e50eb2 0x3040b587550b1e 0xefc1ce84430b0a) (w 0x1a41f583ce8297 0xfbc023814b02d7 0x110c0d084470012 0x4ca023c09b073a)) (q (w 0x53a022c03b008a 0x228c3c0414b82a6 0x163c3dc414f8ac2 0xe5e0aa81328343) (w 0x11e2c7804716fd 0x11609e80450fb9 0xe3401d8cad068d 0xf3e1f5806902d6))) (q (q (w 0xf7427e842b0229 0xd0c4cd43dd82c6 0x26e04d89d1083e 0xfbe02481c11a15) (w 0x4f412281510096 0x1b3c1f7441f820a 0x54e082804b02a6 0x2d6c183805103e1)) (q (w 0x2a6c0c54051820a 0x14b40f8c23516de 0x18dc06b85db106a 0x4dc09884a5086e) (w 0xfbe082804905a2 0x14c1a386c51105 0x1d1c122871707de 0x141c59d8c7917c6))))) (q (q (q (q (w 0x12940f84245820a 0x15ec1a38053077a 0x14b42a184710d8a 0x1c5c0288179036e) (w 0x37406d81550476 0x1d1c5dd8153048a 0x2cec263841f18f2 0x164c2838669130a)) (q (w 0xf341e589c50b16 0x65422483530792 0x27143ba8047130a 0x3c4b54051808e) (w 0x74028400f82aa 0xc065858502ba 0x1dd41524051803a 0x4c41cb82ff0b1e))) (q (q (w 0x36e0298155003a 0x162c3ba85070ba9 0x202406d81050b1e 0x11c02880d908de) (w 0x7400180c70196 0x23ac4928c8880a3 0x7400680f1062a 0x414083801d0ada)) (q (w 0x36e231846f02aa 0xe5c00e846f07d1 0x20240298155114e 0x32c22180d901b6) (w 0x14400e8003018e 0x36e0d6833881b3 0x8143a340dd81ea 0x3840aa80da82a7)))) (q (q (q (w 0x65600e8003018e 0x374a0dbc4230019 0xc06380e1032a 0x24a441c40e1803a) (w 0x31c0aa80e101ea 0x38606c801d0006 0x3a07ac1551275 0x4ac24f400f8076)) (q (w 0x101468a83828077 0xec09b84bb1496 0x6bc11780d5001e 0x35c19d80af02f2) (w 0x2994333400f82aa 0x241409b403b803a 0xd543e0419580a6 0x14c20283470706))) (q (q (w 0x3409b84f914ca 0x8bc0d7800f0076 0x32c19d80f502f2 0x35c06c805102aa) (w 0x38405880af01aa 0x3e00e8003018e 0x2df400e8aff1105 0x364550801d0e92)) (q (w 0x330c410400f801e 0x37201dc747134e 0xc4455081231072 0xfa4078405382aa) (w 0x41c0aa80d70572 0x3640078053020a 0x7400180c700a2 0x364007805312d6)))))) (q (q (q (q (q (w 0x3e00e8003018e 0x211a028c53f1069 0x20e2029c155056a 0x3c0298dd30c9a) (w 0x7400180c702aa 0x6da029c7ff001f 0xa32065c3450986 0x35e0bb82a11936)) (q (w 0x3661ca838d17d5 0x35e206ec44106c5 0x119c070c9c5008e 0x51452a846081eb) (w 0x44420a41239ade 0x55629285128223 0x6420bbc34f08bd 0x137c4af40d781ae))) (q (q (w 0x816589808e83e3 0x48a117cbc31321 0x25445ba4123801a 0x16dc0c184ad0a26) (w 0x60e2e3819102f2 0x16dc283817d10fd 0x214c2e381910306 0x324c1d68303060e)) (q (w 0x87c5de4183820a 0x72c0e18d5c8323 0x1034096849c8387 0x114c1a981e2825b) (w 0xe6c1b841cb8832 0x2b210fc80f01f6 0xdc43a640ad8822 0x17fc0d880ee8477)))) (q (q (q (w 0x916055846902ae 0x9ba152c0bb1945 0xa9c27e426f88f2 0x55e0ab826f054f) (w 0x1c0028101193d 0x2f0c08a840284df 0x13f44998cb109de 0x58c23d82b91a7a)) (q (w 0xd4e05d844c85ff 0x1a2a1b1c4190145 0x1c00741838306 0x6de0db8b98801f) (w 0x34a21b8c01d105d 0xfb41ad438d88ba 0xe5e147832c86b7 0xe721d6c46f1b45))) (q (q (w 0x13cc1ce43c99052 0x195c5ba439d872a 0xf2e2c783430682 0xf2c26f84711b45) (w 0xd0c2c5858f0a0e 0x1c08381d30682 0xefc009839d0792 0x1e4c0c7878c8797)) (q (w 0xf1a1e6c7810f1e 0x19bc33d86ef0c2e 0x16fc11f83cd0596 0x16143a38be31676) (w 0x3dc2c585930a0e 0x1c0e984a5034e 0xe541e58871029e 0xefc009801d0792))))) (q (q (q (q (w 0x86c2c7839d020e 0x1d84163872c8437 0x12dc1f842c78e9a 0x2dfa1cac4bb0c86) (w 0x127210dc58f0436 0x68c04c439d9052 0xebe01283ae8347 0xf1e28384d51445)) (q (w 0x144428781ef03f5 0xa1a0f7c5150b3e 0xa1e07f85c707c2 0xf2634881b303f9) (w 0xcb40fb890f0f39 0x1824342886b051e 0x13ac29685110d6a 0xc6409d41f795be))) (q (q (w 0xaec6c443cb80aa 0x9741b585c28577 0x1aac195832d1846 0x94136425d8cf6) (w 0x11bc67a432d817e 0xf36254822086d7 0x5ba1f4cbad18a5 0x1d52093c573024e)) (q (w 0x25621e6c39b079a 0xfb623289070066 0xfb427c854d0065 0x4f41e684cb07db) (w 0x12ec2ba8c1e879b 0x4f430f8b19099a 0xf346f4813f02ba 0x13e42338880827f)))) (q (q (q (w 0x4f41e68de9027e 0x2209fc01d0e92 0x14c227400f801e 0xdbc1bd85ff0a5e) (w 0x5742398b190c3e 0x11a427c84bb09fa 0x13e41fd84aa82bb 0x4f409f815d08d2)) (q (w 0xe540938cf4879b 0x13e41fd84fd079a 0x4f409f815d08d2 0x102c1ee891e824f) (w 0x57623484fd09f2 0xfb409e813f024e 0xf2c0bc4127827a 0x2fc4c043958156))) (q (q (w 0xf3615c88808797 0xf7609f801d10f9 0xf7409e82290671 0x4f44bc81788453) (w 0x16a2114c3dd0452 0x1d24440846f0bd2 0x8a419cc13f003a 0x3e05d800e8453)) (q (w 0x2fc41c802702f1 0x2cd4007813e804f 0x2cd2007c1270452 0x79c36842af855e) (w 0xcea1eec0271b06 0xcee15a80eb035a 0x16c11c8c1b11bd 0x2404f833b02f2)))))))) (q (q (q (q (q (q (q (w 0x4ec01b83dd001e 0x2cd409f813d026a 0xde19c81270452 0x2a8415ac2b501b5) (w 0x49c1148b35006e 0x3aa19dc13d027e 0x9c007833b055e 0x4fc09e80370622)) (q (w 0xce40938229166a 0xcee4278b34806f 0xabc46780db01d5 0x4f41888027001e) (w 0x49c1148b35027e 0x20041a340db8672 0x20240768029002a 0xcec05f802700b6))) (q (q (w 0xdc06d81350276 0x8a459a813f027a 0x2e6a014c339024e 0x20e201bc46d017e) (w 0xdfc15783370662 0x130c01b800f0676 0x2cd409f813d1496 0xa601481270452)) (q (w 0x16e236837508a1 0x4f402d82b5005d 0xbe0078229027e 0x3c01783cd01d5) (w 0x4fc00e8749027a 0x360c60c8880801f 0x743a481e70262 0xce401383110052)))) (q (q (q (w 0x49c1148b35027a 0xc4419b813f001e 0x2cd419c800f004e 0x49c114813f027a) (w 0x114400a81b4801f 0xae4532805301e6 0x3c055813d08de 0x49c1148b35027e)) (q (w 0x106404e400f8442 0x21c1da807e802b 0xa61ef8196804f 0x11a4017c39b0475) (w 0x14e00781a70b72 0x203c0a883af1011 0x3c09e867700a6 0x203a029c2830b72))) (q (q (w 0x14c6358a4b08da 0x14e00781a70b72 0x203c3ee855b1495 0x23f427e405b801e) (w 0x13ea02dc13d00b6 0x14a02dc05b027a 0x3c02d880f06d6 0x224531813680a7)) (q (w 0x5e41ab88c0810f 0x27602b8055068e 0x27400dc01b0101 0xcb407680f30162) (w 0x54405f802500a6 0x4f402d880f0fba 0x9400d4053801e 0x13f40a8401b827a))))) (q (q (q (q (w 0x6e007813d0036 0x6c02dc4fd101d 0x16a00dc00f027a 0xda02dc00f027a) (w 0xde27f8b190256 0x3cc07680b10139 0xdc0a88025065a 0x4f400d805b017e)) (q (w 0x13f43ee401b801e 0x6e007813d0036 0x2cc1e582bf0275 0x8b41198179015e) (w 0x94044846f017e 0x1f744048057027a 0x3c00d846902a2 0x45c0438c3a806f))) (q (q (w 0x8dc00280030042 0x4f4040806b0112 0x29c0a887dd00ae 0x283400b80cb006e) (w 0x11bc3af8053000a 0x4f4012808100da 0x5443ee880900ae 0x5e00d8469001e)) (q (w 0x203c00dc02f01f5 0x5e0078017006f 0x5441ec84691241 0xdec007813d0476) (w 0xe6c07d4053802e 0x3c0298025101e 0x6e007801a804b 0x12ec58c81b70895)))) (q (q (q (w 0x14058811509f2 0x11a405f80ed002e 0x14e012813d0036 0x3b402980b509f1) (w 0x6c05f846904da 0x6e0128005027a 0x177c2f684070ebd 0x3cc51a8757101e)) (q (w 0x3c4078025017e 0x368a029c01b027a 0x203c029846f06ba 0x331a02dc00f0036) (w 0x6c407805308de 0x98c111406b801e 0x642a4852b0a02 0xc74013817300ba))) (q (q (w 0x1d6405785650802 0x4f408b85890266 0xddc3ee802507a2 0xfac3a783b508de) (w 0x54423183f70eb6 0x1ac3ab80030ec2 0x5c3fd83b30c46 0x14c404805b000a)) (q (w 0x66007801b101e 0x64012c5dd0ced 0x2044237875f0ff6 0x5c407805308c6) (w 0x29a00cc01b001e 0x1d7c05f81870512 0x3c407805308de 0xd7422984e70036)))))) (q (q (q (q (q (w 0x4cc07485df0eae 0xc6433b8179022e 0x641398925097e 0x1f740028003027a) (w 0x11bc3af87fb017e 0x118c40483b51022 0x5c00d880f00a6 0x5f40534019801e)) (q (w 0x11bc3af85df0eae 0x6c00c880f00a6 0x1adc4f64027801e 0x320c2ef80270eae) (w 0x2fc3ee80050032 0x2044237875f0ff6 0x6c407805308c6 0x29a00cc00f002e))) (q (q (w 0xd742298423050e 0x1464185df0eae 0x2044237875f017e 0x6409d80e908c6) (w 0x20241da813d0ff6 0x203c02987dd002e 0x24a002c00f0036 0xed400c8005004a)) (q (w 0x118c404875f1022 0x1f7402987fb08de 0xc00b801b101e 0x126a002c00f027a) (w 0x2200bc4170206 0x1f740028017179e 0x30452b4017801e 0x17a43af87570e92)))) (q (q (q (w 0x41c0ed85dd0bca 0x140048a4b0436 0x5c00787dd101e 0x292c40486328033) (w 0x130c00c80bb0156 0x5443ee880f002e 0xe2c3b04017801e 0x3c3ee84170206)) (q (w 0x6e060856c8033 0xb403f81ab01e6 0x35ec404834702f2 0xe441ce80af0162) (w 0x12c02281070082 0x643b08009098a 0x1f744078005027a 0x6600b800f02a2))) (q (q (w 0x52c09b80af0801 0xdbc24880258096 0xd1c016808100fe 0x1041c88d8d1012) (w 0x1f74407813d0096 0x9e308800f02a2 0x130c525802d0471 0x4d4132811280a7)) (q (w 0x2ac20b80a300a6 0x1409e80270012 0x3c0a887dd101e 0x5c00c884f0c22) (w 0x5e002800f0fba 0x12ec09e846909f1 0x5c007802f002e 0x3ec14b83d88033))))) (q (q (q (q (w 0x5e00b8019001e 0x2c6200cc94d068d 0xa9c27c800d0aea 0x9ea017c907004f) (w 0x6942b640538426 0x16e007839b034e 0x11a400b813d004d 0x3c02d823b07b2)) (q (w 0x1a840458488804f 0x16e1e083870d2e 0x1d4c1e8861119a6 0xd841a4874f002e) (w 0x1024013836f000a 0x17fc04f8c5a80d7 0x1a84545848e80db 0x1d641e083870d2e))) (q (q (w 0x1b4004804b0b12 0x1104542806b0ec2 0x1f741e8813d0812 0x1d3c00b875302a2) (w 0xdbc00283610692 0x3c013880f0182 0x8fc167874680d7 0x3dc0748c5f0b22)) (q (w 0x287454581eb01e2 0x1d2c3ee8017027a 0x203c40483b50182 0x17d430a406d801e) (w 0xbac3ad8565140a 0xe52043c75f0ec2 0x21c50e806d04aa 0x177431f88730daa)))) (q (q (q (w 0xf0434e86971126 0x1d2c3ee83d1027a 0xd243a780170ea6 0x54423183f71206) (w 0x1ac226846f0ebe 0x3041b7800506c2 0x334c0078027101e 0x1ae1b7800506c2)) (q (w 0xdbc002858906c1 0xe1c4b7875480db 0x121c478875a810f 0x29d43508873010e) (w 0x1d641e0805b0d2e 0xf443b082eb00da 0x1d3c00b87530e96 0x1ac3a48349004e))) (q (q (w 0x1b6237814480b7 0x203c2f185e90ebe 0x1d2431b8087801e 0x9c00787dd06de) (w 0x27e202dc05b00d6 0x1ae2c487590116 0x1d5c3b084090ea6 0x1d84175875b0bbe)) (q (w 0x3c407846f0ebe 0x3c1d6880e8127 0x18a450e8a8a813b 0x24c2f18749013a) (w 0x11bc3af87dd08a6 0x118c0a883f70ff6 0x3c40788090766 0x24c06080a68127))))))) (q (q (q (q (q (q (w 0x16c3a7874b002e 0x9c407846f0ebe 0x103c2244093801e 0xfdc051c5e9013b) (w 0x5444078a190e92 0x1ac3ad40b3801e 0x2df4043876105d6 0x1d3c00b8753036e)) (q (w 0x2cc4078a190e92 0x24c22484090e96 0x28c02d800f004e 0x16c0498a190e92) (w 0x1ae0078027101e 0x24c03580bb08a1 0x3c013880f00b6 0x1d3202dc00f0e9a))) (q (q (w 0x304134406b801e 0x1d5c2f685e50e92 0x2024007880f01c2 0x203c0a883e707d6) (w 0x9e013805b001e 0x16e013813d09f9 0x2f02049c4190899 0xd9c2a2860f055a)) (q (w 0xacc015802d02f2 0x1f74407813d00d2 0x24a034c75702a2 0x16a403480090176) (w 0x203c2378005001a 0x1a6007813d06b2 0x1d431b85850cfd 0xd64407846f0fba)))) (q (q (q (w 0x1d6034800f027a 0xb411c801b0851 0x1a403a80110682 0x11bc0a887dd000a) (w 0x3c09e8359101e 0xd1c04f8d848023 0x2ec05588a9089a 0x2c403d83468037)) (q (w 0x5e409d8bf103d2 0xac0168401004a 0x1b4c02582b3010a 0x1f74407813d0012) (w 0x72c00d406982a2 0x3045e040758176 0x2040df802480f7 0xd841ba80258112))) (q (q (w 0x1a4025807b08a2 0x5142d480750012 0x5c0028011108a 0x11bc3ab81510fba) (w 0x4f40138359101e 0x92008cda3001e 0x21bc2b640258096 0x9ac200808500ee)) (q (w 0x3bc04f80a10262 0x9c002813d089a 0x2ac05d80070022 0x163c006836b001e) (w 0x5c31b834700ae 0x18ca034c0111152 0x25c053407588da 0xef42b186730e8e))))) (q (q (q (q (w 0x9643ac83a3070e 0x1d3c3a980f7000e 0xb8c3a5875f0bba 0x4cc09d846f125e) (w 0xd1c03480570036 0x9c00b813d00ea 0x2ac00888a90176 0x34460d85fe8037)) (q (w 0x6c0a88469048a 0x2ec002800f027a 0x153c01984fe8037 0x6c3ee81a708d2) (w 0x9c00b800f027a 0x47c2b6401b8022 0x18dc2ee875f0b5e 0x5c070800d0a9e))) (q (q (w 0x3c02d87dd0022 0x1d6156823c80d3 0x1de67a80110ada 0x1d1a03dc69f0139) (w 0xb94049c673044e 0x1ec1a383bd0ac6 0xe1c139826b01de 0x7943ac8a8b02f2)) (q (w 0x2142c4802b005a 0x3dc0df82e30102 0x4f4099804501e2 0x5c3a9874b004e) (w 0x12c00880e10e9e 0x1f74002801b0012 0x1a4007805b02a2 0x21c012407780ee)))) (q (q (q (w 0x4f406080d50e92 0x6c0048017004e 0x1dc0348151000a 0x96007805b0fba) (w 0xac04481ab01e5 0x7b419f808480f7 0x1ec54581790802 0x942288355068e)) (q (w 0x12c0088027027a 0x544002801b0012 0x1dc05880af00d2 0x96007805b0fba) (w 0x5e41a381e91b15 0x204042802b005a 0x2c401281eb037e 0x12c0348077015e))) (q (q (w 0x16c3ee81510012 0x5c002800f027a 0x18b2012c01b004e 0x4f40f5813b037e) (w 0x3202dc1510fba 0x9c02d858f0bba 0x11bc3af80170022 0x1400d80090096)) (q (w 0x9423481510fba 0x81c097405b801e 0xef416087590ac6 0x1d1c2ee800d0b12) (w 0x10403381bf0e9e 0x44013805d0da6 0xd1c00b87530e96 0x11bc3af846308da)))))) (q (q (q (q (q (w 0x1400d80090096 0x9423481510fba 0x24c2bd4067801e 0x3dc1de83870ac6) (w 0x16240a580450eb2 0x1f740258753001a 0x1774007874f02a2 0xac07381e51516)) (q (w 0x19c2c78081010a 0x1d7c025805b05c6 0x5443a58009068e 0x118c236846f0fba) (w 0x4f400d802508d2 0x9c00b8005001e 0x4600780370022 0xb42fb80411b29))) (q (q (w 0x254c1528a4b0012 0x424414839d09e6 0x1f744078005027a 0x5e008800f02a2) (w 0x131c08080ab06c5 0x203c00880050012 0x2e0200dc00f0fba 0x1f7400d81050a16)) (q (w 0x1d5a012c011001e 0xd1c2f681a906aa 0x2241de81af1012 0x2c40c18749027a) (w 0xc0c0bc802b012a 0x1b4c00681eb060e 0x5c00380050092 0x1f7400d804b020a)))) (q (q (q (w 0x3c0a8880f0022 0x21cc6168798804f 0x2e8c22f86970426 0x1d6c2bd802707a2) (w 0x1d1c01287590ea6 0xb8c3a7805d053e 0x7ac1858761060e 0x1402486d3001a)) (q (w 0x12c0828017000e 0x1f7400881510036 0x8cc0444027801e 0x5e4015802707ee) (w 0x25418383030162 0x124369800d03d6 0x5c4078005027a 0x12c0088105000e))) (q (q (w 0x3c0a887dd0036 0x2bc1818130800f 0x22c36b8760804f 0x340f582e30616) (w 0x1d6c13c80b107d6 0x81c11981ab07a2 0x5e401588b30102 0x1d6400b81c1007e)) (q (w 0x5440258027004a 0x203c3ee801b020a 0xb609e8011001e 0x6ac1f580b104f1) (w 0xac040807f0062 0x2c447d83ce8063 0x4dc0988195001a 0x1040188179060e))))) (q (q (q (q (w 0x94013802d000e 0x5c00d81050096 0x1f744078011027a 0xb72003c00f02a2) (w 0xe6400481050382 0x1409e8055060e 0x5443ee880f0022 0xdac4074017801e)) (q (w 0x2a1200dc007001e 0x54400d856d0182 0x4140138179000e 0x44007880f0fba) (w 0xa02003c017027a 0x5e4015822b0356 0x2ec05580270266 0x4f400380090202))) (q (q (w 0x1f744078011000a 0x1e00b800f02a2 0xd1c0bc82490159 0x2ec05586330056) (w 0x2440482390202 0x5c003804b00ae 0x4f440787dd02a2 0x160088005001e)) (q (w 0x55c234856b07b1 0x14007813d043e 0x157c12d400780d6 0x13f427c840b07b2) (w 0x3c035821f08d2 0x1e0038005027a 0x24cc0038379005d 0x4f410f846909fa)))) (q (q (q (w 0x1ac0028011001e 0x1e2b78bbe800b 0x19e2007c0bf1211 0x4623080df0686) (w 0x30da00bc1bd0e8d 0x14e425e401b821a 0xcaa012c1450d22 0xd34298402785ce)) (q (w 0x814183808e8057 0xbe20986c4805b 0x43a018c4d11845 0x4843a340378a5a) (w 0xf6c12e859e808b 0xf4c25784e88093 0x1560b8831e8097 0x15e02582950c72))) (q (q (w 0x19ec01386d50091 0x127456188be804f 0x15c5334049820e 0x17626c800880b7) (w 0x20a426280678b36 0xb0c486828880d3 0x74c4aa831b0186 0x1a4472862908d2)) (q (w 0x288c26c8a9d09ea 0x20a41d4839d12be 0x23f433c40698972 0xa22035c4b5096e) (w 0x94400a82c3104e 0x136403381d312a2 0x288c0358671073a 0xca200ac0691052))))))))) (q (q (q (q (q (q (q (q (w 0x1a62b180678c36 0x2f5422a84a5062d 0x3403640779846 0x1ee15081f880db) (w 0x51203fc0c303c5 0xa2a003c00708c2 0x11c415581810886 0x29c2040c14503ba)) (q (w 0x15c4012408588d6 0xd0c2358678810f 0x41c56140898682 0x3dc35482ca811f) (w 0x2f8c24e823f0b7e 0x168c17740939676 0x17e42ec8953018a 0x15c426e40959052))) (q (q (w 0x135a04bc8291ade 0x2764148d6f0ae2 0x9dc4a9863f1b79 0x185403386790df2) (w 0x146402685bf09de 0xbac41486c90ab2 0x13e42a68914809b 0x146c008406782ca)) (q (w 0x87414940119052 0x26e204fcd6f0c02 0x20941dd40a389de 0x160c46b406780ce) (w 0x2841b840a78ec2 0x5b2050c5b308e2 0x105c1a940ab803a 0x2b2c0a0893c815b)))) (q (q (q (w 0x2860508a4105fa 0x2204050808710cd 0x120c44040a18bd2 0x2842998315066e) (w 0x2862f482470156 0x20643a3859116f9 0x82c39684450e02 0x1d3c3ad87730ec2)) (q (w 0x1d6405588810e96 0x29d43aa82470142 0x2df404388688143 0x1b2a055c01d1102) (w 0x154422a80af96d6 0xe74024850113f6 0x22404c88290862 0x1cb45be888110d2))) (q (q (w 0x7405587610416 0x1263ad874b0376 0x2204434800d013d 0x152a044c01d16fa) (w 0x2243b08b7903fe 0x1d6c3b980490ea6 0x1d2c3ac874f0eaa 0x18428881fa8093)) (q (w 0x1d22044c5b5042a 0x12204fc01d0142 0x34ec23840498b1e 0x1243a340a18b66) (w 0x125c05085070b22 0x17a44408247003a 0x82c2c787728093 0x155c3a740ab8eb6))))) (q (q (q (q (w 0x1c043b0875b01c2 0x2ce19e85c48163 0x115426d8cc3171d 0x1cb40ac87010162) (w 0x1d8446b88690156 0x2ae00e874b0eb6 0x2df2058c5230ab1 0x1d6404f80490156)) (q (w 0x12653a8755048e 0x34a41e188af0065 0x6243a34033871a 0x2ae0f981cc813f) (w 0x165205ac1c70e8d 0x80c3a340bb83e6 0x32e4918746818b 0x1632068c1f30dc9))) (q (q (w 0x2e4c3a340d583e6 0x37e5d3874681b7 0x2652073c1f31571 0x7cc2fe40e983e6) (w 0x3b6436874681d7 0x1922077c1f31041 0x7cc46640f183e6 0x4060f9814281e7)) (q (w 0x1d1a081c1f302d1 0x7cc31040fd81fa 0x43e3018746820b 0xcd2089c1f3065d) (w 0x7cc0a4411583e6 0x47e3308746822f 0x1d1a090c1f30919 0xb43a341279112)))) (q (q (q (w 0x4ae0c88746805b 0x1d1a042c1f30109 0x6743a340818102 0xee0f9803a825f) (w 0x3532098c0050ea1 0x4c2099cdc5164e 0x1d2402481358bde 0x3d44344049803a)) (q (w 0x2df4024801d1102 0xf7c0308ba2826f 0x21a42f4808680c3 0x269c66181970ea6) (w 0x1d643a58881003a 0x1d6c38083df13c2 0x2df45c781370e9e 0x4ee4408049092a))) (q (q (w 0x19e03385570e01 0x206409780ed0619 0x272c396837d0e02 0x1d6403387530232) (w 0x19e3b088d70eb6 0x1d8403385571885 0x1d2c3ac874f0eb6 0x2df44f0813709c2)) (q (w 0x29d444080490276 0x1d34024c01d0e92 0x1c04e800c80cf 0x3b60ad837c800f) (w 0xd6427c85730cfd 0x1bbc088412f88ce 0x19d4337883f0cf6 0x2b623780ac8223)))))) (q (q (q (q (q (w 0x16cc05082650b31 0x2862f489e104ea 0x158c41f85a1177d 0x4de68086130d06) (w 0xbf425285631ac1 0x4de09b82e30c02 0x141a070c46f01c1 0x22044f080a1171e)) (q (w 0x2842c785068277 0x1d3a050c9e11102 0x1d343aa875b026e 0x17a402480a1026f) (w 0x28609a813b1102 0xe1422a80af12d1 0x26433b8501009a 0x1d3c61e84a50116))) (q (q (w 0xbac66988d700e6 0x2842f489e10ec2 0x1d2c5be80671102 0x1d6c13a85ef0ea2) (w 0x1d6a026c1350eaa 0x1d843ac87011306 0x4ec0338d2b00e7 0x119c27a83d113c2)) (q (w 0x2df400880f5001a 0x1342f787510e96 0x1ca04cc8810bd2 0xf4409d806713c2) (w 0x3d4006846709ea 0x1d443a58b7d0022 0x22042f4804d0bde 0x256c0488bba80e7)))) (q (q (q (w 0x2f0c277840f0876 0x3427a809900e6 0x1d4400880f508ce 0x9d444085ef16fa) (w 0x1d82039c04d0bd2 0x19c3ad875900a6 0x2df43a88467059a 0x1d2c2f488810bde)) (q (w 0x4d44f08073009a 0x14e04b8122809b 0x368a026ca750099 0x1343a44073971e) (w 0x25e02383c88123 0x21fa04cc5e70261 0x3d465b40a1800a 0x3d62cb8ab6815f))) (q (q (w 0xf2406e80d902d5 0x16423880f5008e 0x115440681f681b3 0x86c34783c901b2) (w 0x3d402382510012 0x1d846b784710b66 0x1d5c3ac83890426 0x1d2c3a6875b0eaa)) (q (w 0x1640248507108a 0x1c42c581c50122 0x2c845cc814481b3 0x94420d84a281bb) (w 0x16602c821b0012 0x263a06cc58f01b1 0x11c42bf804711ea 0x163c6b7848b0a0e))))) (q (q (q (q (w 0x2bc422404780b2 0x14d202cc0d9038a 0x2c288817f0d7e 0x23445ab819b06d2) (w 0x235c175847f0dce 0x6ec02c80470ec2 0x1d343ad87590426 0x13402480d90e96)) (q (w 0x162c04881c50be6 0x15dc510400b80e2 0x182c2aa8bd715ce 0x2dd2023c2ad1ade) (w 0x2c2c78059800a 0x2e3c3ab400b8b0a 0x20fc03b40af8bca 0x29ac21386830ea6))) (q (q (w 0x368c09b876116ea 0x1d542c483db0426 0x19c3a5874f0eb6 0x2c02481e10a12) (w 0x21629c808480ef 0x196c27182990d79 0x116422d81710d82 0x347a06cc213009a)) (q (w 0x93c133828f0ba6 0x12f44b283a501b2 0x3d60bd83db01a6 0x159c29580d9006d) (w 0x1d4c1e088e70692 0x1c64445817b01ea 0x21440588930df6 0x32dc3ab802704c2)))) (q (q (q (w 0xe243af87610bca 0x2bc0dd80d30426 0x1d6c3aa875907b6 0x2443a580670e9e) (w 0x2c03b80490992 0x2042de800c804f 0x2e3c06585bb16ea 0x11428340379ade)) (q (w 0x136404980f712a2 0x1161758829073a 0x22c0228b8f16e9 0x235c1758c3d094a) (w 0x1d6403980370ec2 0x1d343a7875b0eaa 0x2c03b80490e96 0x1d7a01bc0270122))) (q (q (w 0xe240698761026e 0x1d6c3aa875907b6 0xdc3a5874d0e9e 0x2c0248077004e) (w 0x7841e380de804f 0x20a46ee8b430b62 0x301c13f8312806f 0xdc414851b087e)) (q (w 0x51201bc0cb08ce 0xdc5bb404588f6 0x2c42280911b46 0x8ba01bc757004e) (w 0xffa039c579001a 0x330438040778abe 0xd3c3b080670e96 0x2c00680730102))))))) (q (q (q (q (q (q (w 0x9c0f08507024a 0x2ddc0488037108a 0xde3ab875b1b46 0x119c41483a11321) (w 0x368c0008b750103 0x24e013800b108a 0x1cc1a789a703dd 0x2dd42f28213001a)) (q (w 0x19c3ab874f0eb6 0x2c01380931b46 0x24e5c78037806e 0xa6c39682e90c69) (w 0x1c02057c0770736 0x1d4c05789a70052 0x304c00a821319a6 0x1d2c3a6874f0bba))) (q (q (w 0x1d7c43f87490eb6 0x1434013800b009a 0x560498049006e 0x2f0c1fa840d12bd) (w 0x5400589151322 0x217441840af804e 0x2b2417880cb8426 0x132404280af0e96)) (q (w 0xdc07680670b12 0x542f387510126 0x3e45e84085804e 0xd640b784f8815f) (w 0x2bc00440d988ce 0x1d442338a590b4a 0xdc01380150bce 0x206c48b859e815f)))) (q (q (q (w 0x226207ac67b0daa 0x179c3a885210692 0x1d62091c00b134e 0x224c091881f015e) (w 0x249c1a780f51016 0x1d2c06c816701f2 0x21438b89a700ce 0x179c3a8846700ea)) (q (w 0x5401b800b0092 0x1d601380930122 0xf4407a86fb0449 0x19c4c885030426) (w 0x442f8800d0caa 0x2c026843d08ce 0x542f980370a1a 0x21603a80270126))) (q (q (w 0x1d8447c83d109e9 0x1a0445687590002 0x53c03382131a02 0x1d42c48049059a) (w 0x9c01b80150126 0xb8c300814e815f 0x2344eb40d98092 0x6ec32c88310ca6)) (q (w 0x3bc3ac806300ca 0x202c337874f0e96 0x19c1098d010cf6 0x2bc23b891501b2) (w 0x1624286800b01da 0x9c01b80150126 0x202c01d406380ea 0x2c024871701ea))))) (q (q (q (q (w 0x542c4806300ce 0x59a01dc093006e 0x13d425d891517ae 0x12401d83d109fa) (w 0x9c0488015006e 0xd2c0a6403b80c6 0x167c468881b1636 0x19ec36a83c5056e)) (q (w 0x202c1ef81bb0d36 0x3bc38087590cc6 0x11ec3a5874f0e32 0x1c5c4d380670076) (w 0x1434005804900c6 0x162404287510be6 0x9c01b80150126 0x53c32880d88077))) (q (q (w 0x2b2406540638092 0x2bc23b80630e96 0x162401d806701da 0xdc03a8027002a) (w 0xa43ac40158126 0x1d2c3a787530e02 0x84c00a800b134e 0x24c2c4803b00ce)) (q (w 0x28400ac75b006e 0xa602c8014804f 0x1bc69584351a45 0xde1be80fb08f6) (w 0x2ffc6588933068d 0x8ec699847b055a 0x2c024815107b2 0x543a48027027a)))) (q (q (q (w 0x2e3c014403b809a 0x19604c801480c7 0x1962033c5890051 0x19ac366863f0bf6) (w 0x1f7402387610a02 0x1d640268749101e 0x1be11f80490e96 0x152c37d86d50d49)) (q (w 0x14ac047852d0ea6 0x2f5c051835f068e 0xa1405c800900de 0x1d3c3a580050516) (w 0x47403182ad0016 0x1d8403387590aca 0xa43ee8065008e 0x1343a4880f0eb6))) (q (q (w 0x1be00a8049004e 0x129430685bf1429 0x30ac24f853908fa 0xe143258009020e) (w 0x152c2a985010ea6 0x197c47488731a12 0x1594037817b1116 0x47403387590376)) (q (w 0xab4005874f0e96 0x194023876100c6 0x203c3ad80290fba 0x124013804d0e92) (w 0x12401d8037002a 0x543a48027027a 0x9e2c18015809a 0x45c14540299b46)))))) (q (q (q (q (q (w 0xde156846f00a2 0x187c267853d0b5d 0x5400589910932 0x33a400a403b88ce) (w 0x1c6465f8036808f 0x1462c08014806f 0x19ec104820d00b5 0x19d43378b17107e)) (q (w 0x8fc04a82c901ee 0x141c3ac843f0376 0x11c01b874f00a2 0xbac026874900fe) (w 0x1d542f280530ec2 0xa400a800b0eae 0x146024874d0e96 0x116c22c85690dc1))) (q (q (w 0x8244a182a30d0e 0x1164336405b85d6 0xae175802b116e 0xa6414a805b0431) (w 0x196431e808d0056 0x16043ac81190376 0x1443a98b790222 0x1794029876105d6)) (q (w 0x1d343a585f30eaa 0x1d5c005874f0092 0x1343a48047006e 0x1a2015c0150052) (w 0x181c1fe828f0b7e 0x5e417581670c1e 0x1d8424c803b0942 0xd6c1fc85870066)))) (q (q (q (w 0x119c458884500a6 0x11c01b80cd0056 0x1d343a580150016 0xa402687490092) (w 0xa60a380a88017 0x152005c00b16e9 0x9c005402b8096 0x2c6db81308017)) (q (w 0xd6c3dc400b802a 0x11c200ac3f30a6e 0xb14005402781ba 0xde584800a8067) (w 0x2a01dc2430015 0xbec005404798f2 0x12e182800a8093 0x2a026c4c70015))) (q (q (w 0x42c0054051821a 0x16e084800a80ab 0x2a031c2d70015 0xb64005406585a6) (w 0x1a616e800a80cf 0x2a037c2df0015 0xb8400540758616 0x23607f800a810b)) (q (w 0x2a00bc0170015 0xc04005408f816a 0x24e129800a8123 0x2a04ac24d0015) (w 0x70400540a185a2 0x2a6184800a8147 0x2a057c3070015 0x221c00540b585aa))))) (q (q (q (q (w 0x336282800a8197 0x2a06cc5130015 0x34400540dd9406 0x35606a800a81a3) (w 0x2a077ca730015 0x278c00540f58b56 0x3fe359800a81f3 0x2a083c5ad0015)) (q (w 0x2f7400541099462 0x4365ed800a8217 0x2a088c5b70015 0x322c0054117951e) (w 0x49660c800a8247 0x2a09acc930015 0x172c005413b8b92 0x5062e7800a827f))) (q (q (w 0x2a0a1c5d10015 0x321c0054147931a 0x3ae075800a8293 0x2a0a5ccbd0015) (w 0x2c54005414d90a6 0x55e6e7800a829f 0x2a0acc8130015 0x197400540f181e2)) (q (w 0x5960be800a82b7 0x2a021c0430015 0x3cc00541698326 0x406080800a81e7) (w 0x2a0b5ca7b0015 0x1a4c005416d8d16 0x5c61b6800a82df 0x2a0bec2170015)))) (q (q (q (w 0x414005417f8d46 0x60623a800a820b 0x2a019c0330391 0x4c00541878d32) (w 0x43e087800a8027 0x2a0c4c4330015 0xe40054191851a 0x64e30c800a8073)) (q (w 0x2a0cac42f0015 0xd44005419787c2 0x86010800a8337 0x2a00fc01f0015) (w 0x44c005403d807a 0x45608a800a8227 0x2a0cec2b10015 0x1b1c00541a585b6))) (q (q (w 0x4e609c800a8353 0x2a0dac24b0015 0x47c005411b8236 0x6ee2e3800a823f) (w 0x2a093c1270015 0x2e54005415582aa 0x35e06b800a837b 0x2a016c02d0015)) (q (w 0x70c00541838306 0x706137800a837f 0x2a0e1c2870015 0x18c1cf400b8036) (w 0x141c04787b9087e 0x6e3ba81e100e2 0x20a40d181d10011 0x1ee404e87c0838b)))))))) (q (q (q (q (q (q (w 0x21c204ec0710eea 0x253400c84bd0702 0x176c2a384d88033 0x169c2de8829038a) (w 0x1943028332838b 0x7c41a089531312 0xaea01bc037178e 0x4a42ac817906ea)) (q (w 0x7c42308347015e 0x254c00180c704e2 0x1a41cf85f9073a 0xd9401840039052) (w 0x2da401a82ed0f36 0x115430287550bda 0x16c028804d0b72 0x71401780370006))) (q (q (w 0x68c21f85bd0b4e 0x141c3ad87491052 0x1c400d877503c2 0x1ee2001c7b9013a) (w 0x1ff2001c003000a 0x141c323808d087e 0x64200dc1e10006 0x1912018c2ab0c56)) (q (w 0x49c325817900f6 0x784283801701ae 0xd6001801b0062 0x2201bc0550011) (w 0xe9c0c8406581be 0x27c010815280f7 0xc8404ec00903ca 0x192c09a8627021e)))) (q (q (q (w 0x5f4422808d01ea 0x141c00d8031006a 0x33a4001801d03c2 0x6e02581788007) (w 0xd600b80d7024d 0xb8c3a28dc90c81 0x5b409a818301ee 0x33403f8409006a)) (q (w 0x78428385b30272 0x4c1df808d0006 0x368c4228ce90eb6 0xb2001c75516fe) (w 0x203c3ee80db029a 0xc4422808d0006 0xe5bf801d1b46 0x1bca016c0a10b99))) (q (q (w 0x24945c8407f8092 0x19a050c0a1013f 0x10741d0409f813e 0x10b44c740af8aea) (w 0x119c2ba83a1015e 0x16bc1b98520815f 0x2bc24c89910686 0x3b411d40af88ce)) (q (w 0x14400440c781f6 0x9f41d340f780aa 0x36e06d848081f7 0xb601d802d0119) (w 0x5e431580fd0ff9 0x7845bf802d0292 0x282016c08f002e 0x2114046817f1b56))))) (q (q (q (q (w 0xb40f0850716fe 0xb4323816c805b 0x21140cd402d96fe 0x13da01acb7f006a) (w 0xee233812d03fa 0x108402080fb02a5 0xf40f2803b053a 0x21404a8039022e)) (q (w 0xee0b6803100d2 0x10601e81170109 0x104034c0af0c89 0xc401a816d0076) (w 0x1c45bf8003005a 0x265a016cce903c2 0x37c1a0834501b6 0x15463481270afa))) (q (q (w 0x18c00b81e116fe 0x5e001802d016a 0x191c09c80c501f9 0x7842838b7f002e) (w 0x5e0168063011e 0x21140ad86650011 0x7842838b7f002e 0x5e674802d011e)) (q (w 0x199408f80650ff9 0xb42838647011a 0x27a01dc1e116fe 0xec323808d1b56) (w 0x5c0f0850716fe 0xf400d8066802f 0xd601a80168037 0x2ba00dc0310035)))) (q (q (q (w 0x191406f80f700e2 0xb45bf80030036 0x4d200dc035002e 0x59c5d7403b813a) (w 0x4e42338c3500e6 0x1c4190803b021e 0x16cc6d581830cca 0x7400d8135020e)) (q (w 0xc01681e10a0e 0x6e01a8b7f002e 0x4ac0b3812f0c89 0x7402d8051037a) (w 0x9f4156802d006a 0xc408b803d00f6 0x2dfc0018017011a 0x1c401e80690036))) (q (q (w 0xc00d808d022e 0x33a45bf80170062 0x55c0bc4003971e 0x6e0af8132802f) (w 0x1e43aa8c4307d9 0x1845c18701005b 0x1d6400187530232 0x84c17b86e68063)) (q (w 0xaac0c28190806b 0x6442a089b28077 0x482020c2ab1502 0x644076817b134e) (w 0x5aa02ac01d0006 0x18e06180d11c02 0xf4429685af1321 0x196233868d1a86)))))) (q (q (q (q (q (w 0x2bcc31480a902f1 0x262c22a84a50ac6 0x1ad436f8c2317aa 0x114a034c01d0e9a) (w 0x2c03386bb0072 0x14a400480a30c12 0x6440bc818d0a3e 0x206c171828f0b32)) (q (w 0x18c0348685033e 0x1d6c00e874d0006 0x662005c56d0076 0x21ac0be881b0372) (w 0xbcc17a872d0d0a 0x184c01a86df0116 0x1d842b2868d1ac2 0x1d7c01d8cb70016))) (q (q (w 0x9d43aa877301a6 0x84c28487590e9e 0x1d6c2b6801d0e9a 0x1662005c50d0006) (w 0xf40bc80398096 0x206c147805480c7 0x1b7c342886b058e 0x1d842b28cb700ca)) (q (w 0x14243ac803b00c6 0xc3ad801d0e9a 0x211467a800b0ada 0x15c4de83288017) (w 0x1aac0158209041a 0x160c005402b8cf6 0x2e422858f108a 0x5e09e80171669)))) (q (q (q (w 0x2a02ac2ad0321 0x33c00b400b8132 0x5e09e81b5166a 0x5c22281251bd1) (w 0x12c435c4017827a 0xc407813680af 0x32407840658016 0x46c0cd800701ae)) (q (w 0x19e00580030b12 0x50c2ae849300dd 0x52c15e8625008e 0x35bc5f681b3028a) (w 0x160403240478762 0x1944e0890a80cb 0x19c31d8007008e 0x93a023c00b1ade))) (q (q (w 0x2f92032c755100e 0x16043ad4047808e 0x2c0098457049e 0x115418b40678006) (w 0x35a412784a50116 0x19c3a885810eb6 0x1c6400580130006 0x6e45ab40678eaa)) (q (w 0x1d6c19082130306 0x5d40b9817b05c6 0x35409d81c30b02 0x203c3a68067051e) (w 0x2e042c480030016 0x2040394047808e 0x2dd404480010e02 0x206c33d880b1b46))))) (q (q (q (q (w 0x16243ab80030026 0x19e00585810eb6 0x6ec020819b1969 0xa3c14d80d5022a) (w 0x1624001874d00ce 0x2c5c080470b02 0x8ec1be87fc8083 0x10409e8005034e)) (q (w 0x1060058589008e 0x2aca023c00b010d 0x19e2fc839f02e2 0x2c0018053026d) (w 0x1d6c62a898a80d3 0x160c037c00311ae 0x17b43ab80690ec2 0x1d3c40780411106))) (q (q (w 0x1d343a482910eaa 0xada038c8690e32 0x5446b875b18aa 0x343b084f507a2) (w 0x119c3ab8011059a 0x2c44188690bda 0x1d2438c82910006 0x1ce0028868802b)) (q (w 0x104038874d002a 0x64c2218606802b 0x128c6b7850702aa 0x2c046864f01ea) (w 0x368c03283b880e3 0x2340018069064a 0x203c00580150026 0x160c09b40658e9a)))) (q (q (w 0xc0328b7510fe 0x70a032c80f0016 0x1bc309828f05c6 0x4c00188d70eb6) (w 0xe5c06a40698016 0x215445886850056 0x2c8c24484550d4e 0x10243a9808b0232)) (q (w 0x160c5d680cd087e 0x1a4009808d0006 0x97c00587610eaa 0x1d5438c876100d2) (w 0x57 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,131956496638066),(1,46),(2,1761313),(3,76473745627646373356224626),(5,115),(6,995415378846400626),(7,968389382498361479),(8,9187519003931036016754),(9,12281856078),(10,113262584053912),(11,136904231624737),(12,76472638732920062295376022),(13,139101174177937),(14,1581239),(15,109413688991858),(16,100614911615090),(17,59847953079089831810809991),(18,9335174024612539990130),(19,76473745587107379572523122),(20,1139547611097473138),(21,623992510225388833913157722144),(22,118210453184608),(23,1121520566727778418),(24,827014676446830275607040483342),(25,864759854039490592),(26,309519165960606225627701575709),(27,120406926246022),(28,1139547611030438069),(29,136904701305001),(30,139103321907373),(32,129206442262680),(33,103366375071858),(34,9335174021314071699570),(35,1139547610426335447),(36,12953559221),(37,16980091061),(38,98415552807026),(40,14698111115),(41,9335174030109829611634),(42,136901479940249),(43,309519165923789298673947770909),(44,1884193),(45,14698127515),(46,8634067138824708964486),(47,2292130182306663800595177550299156),(48,100949475383917387656323089),(49,76473745650166571187232936),(50,1139533864853045400),(51,579422135007209662884344954994),(53,8523409193480704680050),(54,76473745551076932749303922),(56,1139547610627629239),(57,1490977),(58,16980091037),(59,15100747921),(62,138555109589116),(63,123708011618457),(70,12282388594),(72,16980123837),(73,12013690994),(75,5132066196407472388682942389018738),(77,75264487744113822135902359),(83,138554170466413),(84,16980091053),(85,1053936882281431087),(86,1121516718168154259),(88,8523418199580246466674),(89,15053083660431359811636),(93,1080992568866095151),(99,1121520015159525409),(101,106115221569709),(102,124258908299378),(105,36574175444396339576037408),(108,100616455241842),(110,132504104575136),(112,1121523315238363289),(113,616559730283776518244101374091),(114,1080987069696835665),(115,9187564044321865908271),(116,8486331036855090610223),(117,1099006961804787759),(119,139103993299117),(120,8486326515110568149039),(121,1053940179675463727),(124,139104060408001),(127,120410617757835),(128,8633769856713981050927),(129,8633846428353745231919),(130,1053962723153567791),(131,136904365744242),(132,139101174317210),(133,139101174431920),(134,139102919147677),(136,9298276030114432475250),(137,8633923003842873409583),(140,128657490829387),(142,1121523313090437255),(145,129207314825355),(146,136902150955161),(152,704545),(155,5132066196407250982705410706104352),(157,101167352037490),(159,76171477274725678100848754),(160,134154512949362),(163,15033966781),(167,12684951709),(168,123158188392481),(171,106114483224721),(172,106115221422225),(174,8302003213202793635954),(176,8486322008206566809616),(178,1040449723704598642),(180,846777345796784242),(182,100616723710066),(183,139104597278913),(187,22747295619870210410667339823853422556795218821134),(192,16174719090),(193,100616723734642),(195,139103322087597),(196,1121523313090568306),(197,126456052187152),(199,309519165923766780676683456544),(202,100615649935474),(203,846777345394131058),(205,12282126450),(206,106115020046450),(208,14362992822),(210,106115020177522),(211,105563586183201),(212,1058466321237368946),(219,8154442781860782784658),(221,101167351783538),(223,8670798477591716356242),(224,139100503122067),(225,103366442541170),(231,1121523315305283751),(235,1053962173398212751),(236,136354475810912),(238,9335174018562608398450),(245,67707963330606158870315041),(256,1884353),(269,14698537099),(270,1139547609687761010),(272,2031809),(280,1085491218207809689),(282,126458871070816),(288,34155954825249060334985233),(291,1925313),(299,117657945956491),(303,2031857),(355,96723363592960381536296992),(358,9335174024612942643314),(382,1139547610761625714),(383,9187559536325937012850),(391,1139531664957284466),(401,1753281),(402,9150553435097082110009),(403,309521583996838996413585424416),(423,75264487699076176057335889),(455,1058466873409683661),(457,1121523865665069209),(462,990912328974418034),(491,542281211494560396289652293646),(498,1121496924475826326),(500,9298276038360434098290),(505,132506252378321),(508,72846267147486191104483442),(514,1080987069898670224),(530,100615582834826),(536,75264155662188648540119154),(540,12322933991431280402446),(543,1017933926738837618),(559,309519165923762285324668370958),(568,1139547610090717298),(575,34156139369243294849949728),(578,9335174026259458310258),(593,1139547609016713330),(595,106390084321065885076414496),(617,1058467423098429554),(626,139104664330354),(627,134704335839346),(630,2535581007247682056356713288040480),(632,9187451427393482580082),(669,1139534964968824946),(729,1139547610090455154),(736,9187464955233519591538),(747,986406527370879090),(768,1139547609687883890),(791,8338910223695174844530),(792,8634098644228005576842),(796,224853617901608),(807,1139528917520367730),(840,1139547610493419634),(842,1121515067424546930),(856,3023201),(865,36271648864101102147436584),(868,986407080079573106),(880,36272091640008665385730100),(883,34156139261156903793066016),(893,3383659),(930,1135030266030686301),(951,16644751542),(953,131955220553809),(988,15436791990),(992,16644882614),(1028,119311441690777),(1031,123158188458017),(1037,11806425149669892284448),(1044,120410953375858),(1050,1121523864993988761),(1052,106115288629401),(1074,136353267761230),(1076,1753270),(1081,3416445),(1082,1121530462063755417),(1087,2031830),(1089,2031798),(1097,3383631),(1110,3481969),(1123,13023883251232220504078),(1131,131957099831405),(1148,13577366650333239574576),(1155,123709622509772),(1215,824257699399393415),(1219,34156139369260889183813712),(1221,111225344855148633803726895),(1224,1121520017039089872),(1234,37783212016548400826384464),(1235,113259361722383),(1270,1040449725516660871),(1278,824242854582960266),(1290,14020088509751939129436),(1292,972895730301067417),(1308,118207768879242),(1325,136903761952921),(1347,1974454),(1353,23878683284360327426474001),(1407,1121523315305357481),(1427,106114214731921),(1428,869298094323531929),(1451,19647258394225192691089440),(1466,1884374),(1468,138553095626845),(1470,1884215),(1471,1884342),(1472,1925302),(1494,1974499),(1501,7969961829223346929810),(1505,123709286916241),(1522,2031851),(1553,12987016787981637378080),(1562,1121514516997619865),(1566,309519165923789313519502458912),(1582,1085473625686343860),(1583,968375087236792473),(1633,131951059410991),(1645,8486430115490425069607),(1650,139104932995265),(1712,279807093454708262015361998880),(1719,139104933027954),(1744,1121530463137374361),(1745,2031846),(1749,124259109585010),(1756,136354073067610),(1760,15975961310911032246286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573765 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1d6c4c586b11845 0x2dd422b858311ae 0x1d343aa802b0ea2 0x203c03287610e32) (w 0x5400980410006 0x41402e402b8016 0x2c001806b1052 0x3644bf80f080cb)) (q (w 0x241c22183e9030e 0x6dc1f983f91322 0x604066843f1b56 0xc0cd8583175a) (w 0xef2034c00b011a 0x504041861d03ae 0x13d44838443009e 0x1c040d881ab1786))) (q (q (w 0x224c03080d90276 0x433d8753030a 0x206c032800902f2 0x44c19281650096) (w 0x193c038819b0176 0x1d64009808d007a 0x1400580690eb6 0xb8c373403d8006)) (q (w 0x244c8804307a2 0x2ec0088165001a 0x1d842b282130336 0x1a43ad8759007a) (w 0x12e00180050016 0xbdc0b281690e59 0x1d7c1938da305c6 0xf43b085650096)))) (q (q (q (w 0x1d6c3a682130eb2 0x2c001800500d2 0x12e0158041002a 0xc0ca825701e5) (w 0x17a027c00b011a 0x2dc3708455014a 0x36425984f50c2a 0xda41ea8873051e)) (q (w 0x6340c7847f07a2 0xbdc01a867d0376 0x14439682c70012 0x4019875300b6) (w 0xec031876111ae 0x4c001875b0176 0x2c0cd85f30eb2 0xd42c18b74806b))) (q (q (w 0x54027802b018e 0x1d4438c874d0082 0x56025887f0096 0xae2a981f511f1) (w 0x52014c00b0051 0x4c5bf40358b1e 0xd40058015077e 0x162400387c0802b)) (q (w 0x540058323003a 0x1804023800c800f 0xc8c04882210016 0x33943e04035802a) (w 0x7400180350176 0x52003c007002a 0x2cc50a4035848e 0x83c43986c30c72))))) (q (q (q (q (w 0x13b435681d505f2 0x12c46118987187a 0x16c5dd872d08aa 0x7408280671052) (w 0x2c2f98003002a 0xd400387610eb2 0xc201dc74f07b6 0x224c37d88ad0056)) (q (w 0x46425386ab0d5e 0xc00a803b0ea6 0xd400387610eb2 0x74434874f07b6) (w 0x330c0bb402b802a 0xb40068753134e 0x1d6c3a780030022 0x21a43aa800b0b06))) (q (q (w 0x1d84053875b0056 0xd4003801d0eb2 0x2dfc00a85830a1a 0x52003c015003a) (w 0x2df42c780070442 0x1e00a801d0e92 0x5e2006c1a502f1 0x1cc003402b81ba)) (q (w 0x28e2003c015003a 0x11bc41486c90246 0x1ee400ac00b000e 0x66c4fe402d8b12) (w 0x1c04683e50352 0x1b22016c02d0016 0x20a409180071472 0xb46d140318016)))) (q (q (q (w 0x13041c7402d8b12 0x2c41480311012 0x26c2514031800e 0x1c1f28c350b12) (w 0xb45f2800b011a 0x60c190402d9702 0x3a40df817502e6 0x15405c80bd032e)) (q (w 0x1c00183e5055a 0x368c2c4800b011a 0x16045c0802d0b12 0xd62128006805b) (w 0x296c6d084c103b9 0x2c01c80251ade 0x10c41ce4025800e 0x137a01dc05b0016))) (q (q (w 0x13402e80ff0756 0x170441480ad087e 0xbe005802f000e 0x9c237809700d9) (w 0x2c2d984710126 0x163c09b4041800e 0x3582023c00b0006 0x38401d874f16f2)) (q (w 0x235c02b88690e5a 0x1c3ad80470ec2 0x1d643aa874d0006 0x1d245be8583005a) (w 0xab4242403b9106 0x11e005808d000e 0x1c0410380e309e1 0xfc0ef8a9316ae)))))) (q (q (q (q (q (w 0xc003800b0372 0x1d4a01fc2e302f6 0xfc0b680510066 0x10940e187510ec2) (w 0xab402a8c35008e 0xb4046800707ca 0xce3a6800b0026 0x97c3ad877301a5)) (q (w 0x2c00983bf0ebe 0x1d343aa80330006 0x40c08640338076 0xc03a84c503d6) (w 0x69c02d8151005a 0xca01dc00b0066 0x7c011403f80e6 0x18bc31880350042))) (q (q (w 0x70401d804302d2 0x14016800700ea 0x69c01f808d02a2 0x4fa00fc00b0066) (w 0x1c00581890552 0xcc016803f00b2 0x53c0cb401f803e 0x1d7c3ab83e5023a)) (q (w 0x4c400385e10bd6 0xfc0468033034e 0xb3200fc01f0016 0x86003800b08f6) (w 0x8e003800b0089 0xa401184b90081 0xb444180210a0e 0x117c3a94021803e)))) (q (q (q (w 0x441a7874f134e 0x1d6c434800101c2 0x1c04108800b0b06 0x2df4001800700ee) (w 0x1d243ac87611106 0x7c01680210e9a 0x39c0e780ba8003 0xab402a8393017a)) (q (w 0x1c001847b07ca 0x2c00983bf011a 0x36429381108023 0x30462f803d1432) (w 0xefc046800708d2 0x21fc008800b0026 0xb400f80010022 0x40088da30e9a))) (q (q (w 0x1a42000c02d003e 0xbf428b83b714b6 0x1b410e80a9004e 0x3684075858f02f2) (w 0xc0128d6f0072 0x462c4800b000e 0x2c02885d70211 0x27b2009c0010646)) (q (w 0x44441401f817e 0x46000801d0b06 0x224c66d843902c1 0xd2436f86d51b82) (w 0x6b410383830b3a 0x20241a3810b035e 0x158c2b7883902f2 0x3e4077830f09ca))))) (q (q (q (q (w 0x1d6c01884d302de 0x742c080e5080a 0xc4d383230016 0x4400380010036) (w 0x6405f804c8037 0x1c4148013087e 0xc8c005853b0122 0x14c3e040138002)) (q (w 0xc008801b0176 0x40058323003a 0x161402087c08023 0x163c2838013003a) (w 0x4600080110b16 0x49423780b1005d 0x4400080070016 0x57c15c81588027))) (q (q (w 0x5e200cc0070002 0x40058051033a 0x6c055800c8037 0x2c0018b2702ae) (w 0x1624003800102be 0x4c1918000801b 0xf5c43240138b12 0x7c004805103b2)) (q (w 0x7400380051052 0xc4d38589020a 0x42c1800d01ca 0x4c3b780130016) (w 0x1f04004c001003a 0x3600c8001003a 0x1d6a009c0491651 0x1c043a787570482)))) (q (q (q (w 0x160400a87510e92 0x340048001003a 0x7400487c10006 0x51c62e400d8002) (w 0xae408380bb0002 0x141c00180070016 0x1f04000800d0012 0x26000801d0012)) (q (w 0x2c9c0ab801302f1 0x36003800102be 0x1624009c2010001 0x112427380ca802b) (w 0x1a5457f851d02f2 0x2c237883510ea 0x6600380010572 0x21946dc88c7094d))) (q (q (w 0x743ad81d900fa 0x543ac80090022 0x39400189a70002 0x644344009801a) (w 0x4c0008009003a 0x26000801d150e 0x5c00e80050edd 0x163c002c0010012)) (q (w 0xc01b81008013 0x20a42c5800f0016 0x68410d80070016 0xe000801d000a) (w 0x269411a83e30315 0x1d842b2852d0b7e 0x743ad883510ea 0x1c15c800d0022))))))) (q (q (q (w 0x142c587590b1e 0x742c787b90002 0xc3a280050002 0x243e040038022) (w 0xe000801d0006 0x1c00181250f81 0xe0048001003a 0xe00185850009)) (q (w 0x740b1815d0edd 0x8c4015400585fe 0x4001807f02c6 0x140014009800e) (w 0x2400080070016 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h59 h79 h95 h119 h123 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2573765 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u119 Z1162 119),Z2058,Z3085⟩,⟨Z401,Z1375,Z2273,Z3617⟩,⟨Z650,Z1530,Z2488,(R (R Z3897 u15 15) u79 79)⟩,⟨Z948,(R u98 Z1841 98),(R u127 (R u119 Z2834 119) 127),Z4050⟩⟩,⟨⟨(R u65 Z130 65),Z1213,(R Z2114 u97 97),Z3223⟩,⟨(R u65 Z452 65),Z1424,(R Z2327 u125 125),Z3735⟩,⟨Z701,Z1552,Z2630,Z3930⟩,⟨(R u18 Z985 18),(R Z1903 u97 97),(R u119 Z2891 119),Z4077⟩⟩,⟨⟨(R u65 Z233 65),(R Z1259 u17 17),Z2198,Z3341⟩,⟨Z548,Z1444,Z2363,Z3799⟩,⟨Z789,(R u98 Z1735 98),Z2693,Z3957⟩,⟨Z1057,(R (R Z1979 u47 47) u55 55),Z2966,Z4122⟩⟩,⟨⟨Z310,(R u18 Z1303 18),Z2252,Z3540⟩,⟨Z599,(R (R Z1499 u95 95) u125 125),Z2435,Z3848⟩,⟨Z821,(R Z1795 u97 97),(R Z2751 u125 125),(R (R Z3980 u15 15) u79 79)⟩,⟨(R u82 Z1108 82),Z2028,(R u63 (R u59 Z3024 59) 63),Z4155⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1184,Z2064,(R (R Z3119 u123 123) u128 128)⟩,⟨Z405,(R Z1391 u123 123),(R (R Z2297 u47 47) u61 61),Z3632⟩,⟨Z654,Z1535,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3906⟩,⟨Z960,(R Z1874 u33 33),(R u127 (R u119 Z2843 119) 127),Z4056⟩⟩,⟨⟨Z176,Z1222,(R u98 Z2145 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z483 u2 2),Z1428,Z2333,Z3756⟩,⟨Z713,(R (R Z1629 u31 31) u64 64),(R u119 Z2639 119),Z3936⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),Z2912,Z4105⟩⟩,⟨⟨Z244,Z1267,(R (R Z2217 u111 111) u123 123),Z3451⟩,⟨(R Z560 u79 79),(R (R Z1469 u31 31) u61 61),Z2368,Z3806⟩,⟨Z793,Z1746,(R Z2699 u114 114),(R (R Z3964 u15 15) u79 79)⟩,⟨Z1064,(R u119 Z1990 119),Z2994,Z4128⟩⟩,⟨⟨Z330,(R u82 Z1323 82),Z2256,Z3559⟩,⟨Z607,Z1503,(R (R Z2459 u47 47) u64 64),Z3861⟩,⟨(R Z825 u79 79),(R u34 Z1811 34),Z2773,Z4034⟩,⟨(R u82 Z1115 82),Z2042,(R u63 (R u59 Z3031 59) 63),Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1190,Z2094,Z3177⟩,⟨(R u65 Z434 65),Z1400,Z2307,Z3652⟩,⟨(R Z666 u79 79),Z1540,(R u59 Z2603 59),Z3913⟩,⟨(R Z966 u81 81),Z1887,(R u127 (R u119 Z2850 119) 127),Z4063⟩⟩,⟨⟨(R Z191 u66 66),Z1226,(R u98 Z2157 98),Z3321⟩,⟨Z498,Z1433,Z2345,Z3762⟩,⟨Z718,Z1649,Z2653,Z3945⟩,⟨(R u82 Z1010 82),(R u98 Z1942 98),Z2948,Z4111⟩⟩,⟨⟨Z281,Z1277,(R (R Z2221 u111 111) u123 123),Z3493⟩,⟨Z581,Z1478,Z2374,Z3816⟩,⟨Z797,(R Z1770 u33 33),(R (R Z2722 u55 55) u61 61),(R (R Z3970 u15 15) u79 79)⟩,⟨(R Z1075 u81 81),Z2011,Z3003,Z4135⟩⟩,⟨⟨Z345,(R u82 Z1331 82),Z2261,Z3591⟩,⟨Z615,Z1510,Z2476,Z3874⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1827 98),Z2788,Z4040⟩,⟨Z1126,Z2047,(R u59 Z3042 59),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1200,Z2106,(R (R Z3201 u61 61) u64 64)⟩,⟨(R u65 Z446 65),Z1411,(R (R Z2323 u111 111) u125 125),Z3684⟩,⟨Z671,Z1546,Z2623,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u18 Z972 18),Z1898,(R (R Z2880 u55 55) u64 64),Z4070⟩⟩,⟨⟨(R u65 Z226 65),Z1231,(R u98 Z2163 98),Z3328⟩,⟨Z541,Z1439,Z2358,Z3767⟩,⟨Z722,(R (R Z1657 u95 95) u128 128),Z2681,Z3951⟩,⟨Z1023,(R u98 Z1949 98),(R (R Z2961 u123 123) u125 125),Z4118⟩⟩,⟨⟨Z289,(R u18 Z1290 18),Z2236,Z3505⟩,⟨Z595,(R (R Z1495 u95 95) u125 125),Z2378,Z3829⟩,⟨Z817,Z1789,(R u119 Z2729 119),(R (R Z3976 u15 15) u79 79)⟩,⟨(R u18 Z1089 18),Z2017,(R Z3016 u114 114),Z4139⟩⟩,⟨⟨Z353,(R u59 Z1350 59),Z2267,Z3613⟩,⟨Z628,Z1519,(R (R Z2484 u111 111) u128 128),Z3879⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1837 98),(R Z2800 u114 114),Z4046⟩,⟨(R (R Z1153 u31 31) u55 55),Z2054,(R u59 Z3075 59),(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u119 Z1168 119),Z2060,Z3111⟩,⟨Z402,Z1381,Z2275,Z3618⟩,⟨Z651,Z1532,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3900⟩,⟨Z951,Z1850,(R u127 (R u119 Z2837 119) 127),Z4053⟩⟩,⟨⟨Z139,Z1216,(R Z2115 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨Z455,Z1425,(R (R Z2328 u111 111) u125 125),Z3738⟩,⟨Z703,Z1606,(R u119 Z2632 119),Z3931⟩,⟨(R u82 Z997 82),(R Z1904 u97 97),Z2897,Z4078⟩⟩,⟨⟨(R u65 Z237 65),Z1262,Z2200,Z3417⟩,⟨Z554,Z1446,Z2364,Z3800⟩,⟨Z790,(R u98 Z1736 98),(R Z2694 u114 114),Z3959⟩,⟨Z1058,(R (R Z1982 u47 47) u55 55),Z2978,Z4123⟩⟩,⟨⟨Z316,(R u82 Z1316 82),Z2253,Z3542⟩,⟨Z600,Z1500,(R (R Z2456 u47 47) u64 64),Z3849⟩,⟨Z822,(R Z1796 u97 97),Z2753,Z4019⟩,⟨(R u82 Z1109 82),Z2031,(R u63 (R u59 Z3025 59) 63),Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1186,Z2065,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u1 Z415 1),(R (R Z1392 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3639⟩,⟨Z663,Z1536,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3907⟩,⟨Z961,Z1880,(R u127 (R u119 Z2846 119) 127),Z4059⟩⟩,⟨⟨Z184,Z1223,(R u98 Z2148 98),(R Z3228 u125 125)⟩,⟨Z486,Z1429,Z2339,Z3758⟩,⟨Z715,(R (R Z1630 u31 31) u64 64),(R Z2644 u123 123),Z3938⟩,⟨(R u82 Z1007 82),(R u98 Z1936 98),(R u59 Z2928 59),Z4108⟩⟩,⟨⟨Z275,Z1268,(R Z2218 u111 111),Z3458⟩,⟨(R Z564 u79 79),(R (R Z1470 u31 31) u61 61),Z2369,Z3808⟩,⟨Z794,Z1751,Z2700,(R (R Z3965 u15 15) u79 79)⟩,⟨Z1069,(R u119 Z1996 119),Z2995,Z4129⟩⟩,⟨⟨Z332,(R u82 Z1325 82),Z2257,Z3560⟩,⟨Z612,Z1504,(R (R Z2460 u47 47) u64 64),Z3866⟩,⟨(R Z826 u79 79),(R u34 Z1813 34),(R Z2776 u50 50),Z4035⟩,⟨(R u82 Z1119 82),Z2044,(R u63 (R u59 Z3035 59) 63),Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1191,Z2096,(R (R Z3198 u61 61) u64 64)⟩,⟨(R u65 Z437 65),Z1401,Z2309,Z3661⟩,⟨(R Z667 u79 79),Z1541,(R u59 Z2608 59),Z3914⟩,⟨(R Z967 u81 81),Z1888,(R u127 (R u119 Z2852 119) 127),Z4064⟩⟩,⟨⟨Z194,Z1227,(R u98 Z2158 98),Z3323⟩,⟨(R Z509 u66 66),Z1436,Z2348,Z3763⟩,⟨Z719,(R (R Z1654 u95 95) u128 128),Z2665,Z3946⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),Z2958,Z4112⟩⟩,⟨⟨Z282,Z1280,(R (R Z2222 u111 111) u123 123),Z3496⟩,⟨Z588,Z1479,Z2375,Z3823⟩,⟨Z814,Z1777,(R (R Z2724 u55 55) u61 61),(R (R Z3971 u15 15) u79 79)⟩,⟨Z1076,Z2013,Z3004,Z4136⟩⟩,⟨⟨(R Z350 u79 79),(R u82 Z1332 82),Z2262,Z3594⟩,⟨Z616,Z1513,Z2479,Z3875⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z2793,Z4041⟩,⟨Z1129,Z2051,Z3071,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1202,Z2109,Z3220⟩,⟨(R u65 Z447 65),Z1413,(R Z2324 u111 111),Z3686⟩,⟨Z694,Z1547,Z2624,Z3923⟩,⟨(R u18 Z974 18),(R Z1899 u97 97),(R (R Z2881 u55 55) u64 64),Z4073⟩⟩,⟨⟨(R u65 Z227 65),Z1232,Z2166,Z3335⟩,⟨Z542,Z1440,Z2359,Z3773⟩,⟨Z723,(R Z1658 u128 128),Z2682,Z3952⟩,⟨Z1038,(R u98 Z1950 98),(R Z2962 u123 123),Z4119⟩⟩,⟨⟨Z293,(R u18 Z1297 18),Z2241,Z3506⟩,⟨Z596,(R (R Z1496 u95 95) u125 125),Z2379,Z3830⟩,⟨Z818,Z1790,(R u119 Z2730 119),(R (R Z3977 u15 15) u79 79)⟩,⟨(R u18 Z1094 18),Z2019,(R Z3017 u114 114),Z4140⟩⟩,⟨⟨Z391,(R u59 Z1356 59),Z2268,Z3614⟩,⟨Z637,Z1527,(R (R Z2485 u111 111) u128 128),Z3881⟩,⟨Z917,(R u98 Z1838 98),(R Z2801 u114 114),Z4047⟩,⟨(R (R Z1154 u31 31) u55 55),Z2055,(R u59 Z3079 59),(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1176 u95 95),Z2061,Z3113⟩,⟨Z403,(R (R Z1389 u95 95) u123 123),Z2276,Z3619⟩,⟨Z652,Z1533,Z2525,Z3901⟩,⟨Z952,Z1852,(R u127 (R u119 Z2840 119) 127),Z4054⟩⟩,⟨⟨Z172,Z1217,(R u34 Z2131 34),(R (R Z3225 u125 125) u128 128)⟩,⟨Z471,Z1426,Z2329,Z3739⟩,⟨Z706,Z1620,(R u119 Z2633 119),Z3934⟩,⟨(R u82 Z998 82),Z1905,Z2901,Z4103⟩⟩,⟨⟨(R u65 Z238 65),Z1264,Z2205,Z3434⟩,⟨Z558,Z1447,Z2365,Z3801⟩,⟨Z791,(R u98 Z1739 98),(R Z2696 u114 114),Z3960⟩,⟨Z1059,(R (R Z1983 u47 47) u55 55),(R Z2989 u50 50),Z4124⟩⟩,⟨⟨Z319,(R u82 Z1319 82),Z2254,Z3543⟩,⟨Z604,Z1501,(R Z2457 u47 47),Z3852⟩,⟨Z823,Z1799,Z2755,Z4025⟩,⟨(R u82 Z1113 82),Z2039,(R u63 (R u59 Z3029 59) 63),Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1187,Z2091,(R Z3121 u123 123)⟩,⟨(R u1 Z423 1),(R (R Z1393 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3641⟩,⟨Z664,Z1538,Z2594,Z3909⟩,⟨Z963,Z1882,(R u127 (R u119 Z2847 119) 127),Z4060⟩⟩,⟨⟨Z185,Z1224,(R u98 Z2151 98),(R Z3229 u128 128)⟩,⟨Z489,Z1430,Z2341,Z3759⟩,⟨Z716,(R (R Z1631 u31 31) u64 64),Z2647,(R (R Z3940 u15 15) u79 79)⟩,⟨(R u82 Z1008 82),(R u98 Z1937 98),Z2946,Z4109⟩⟩,⟨⟨Z276,Z1273,(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨Z565,(R (R Z1471 u31 31) u61 61),Z2370,Z3809⟩,⟨Z795,Z1752,Z2710,(R (R Z3966 u15 15) u79 79)⟩,⟨(R Z1072 u81 81),(R u119 Z2003 119),Z2997,Z4131⟩⟩,⟨⟨Z333,(R u82 Z1328 82),Z2258,Z3561⟩,⟨Z613,Z1507,(R Z2461 u64 64),Z3868⟩,⟨(R u18 Z891 18),Z1824,Z2781,Z4038⟩,⟨(R u82 Z1120 82),Z2045,(R u63 (R u59 Z3036 59) 63),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1192,Z2102,(R (R Z3199 u61 61) u64 64)⟩,⟨(R u65 Z440 65),Z1406,Z2311,Z3680⟩,⟨(R Z668 u79 79),Z1542,(R u59 Z2614 59),Z3917⟩,⟨(R Z969 u81 81),Z1893,(R u119 Z2855 119),Z4067⟩⟩,⟨⟨(R u1 Z205 1),Z1228,(R u98 Z2160 98),Z3325⟩,⟨(R Z510 u66 66),Z1437,Z2356,Z3764⟩,⟨Z720,(R (R Z1655 u95 95) u128 128),(R Z2671 u50 50),Z3949⟩,⟨(R u82 Z1012 82),(R u98 Z1944 98),(R (R Z2959 u123 123) u125 125),Z4113⟩⟩,⟨⟨Z287,(R Z1282 u81 81),Z2223,Z3498⟩,⟨Z593,Z1481,Z2376,Z3826⟩,⟨Z815,Z1780,(R (R Z2726 u55 55) u61 61),(R (R Z3972 u15 15) u79 79)⟩,⟨(R u18 Z1087 18),Z2014,(R Z3013 u114 114),Z4137⟩⟩,⟨⟨(R Z351 u79 79),Z1341,Z2265,Z3595⟩,⟨Z617,Z1515,(R (R Z2482 u111 111) u128 128),Z3877⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),Z2794,Z4044⟩,⟨Z1132,Z2052,(R u59 Z3073 59),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1210,(R Z2111 u97 97),Z3221⟩,⟨(R u65 Z449 65),Z1421,(R (R Z2325 u111 111) u125 125),Z3688⟩,⟨Z695,Z1548,(R u119 Z2626 119),Z3924⟩,⟨(R u18 Z981 18),(R Z1900 u97 97),(R (R Z2883 u55 55) u64 64),Z4074⟩⟩,⟨⟨(R u65 Z231 65),Z1233,Z2170,Z3337⟩,⟨Z546,Z1441,Z2361,Z3774⟩,⟨Z777,(R u34 Z1720 34),Z2690,Z3955⟩,⟨Z1051,Z1955,(R (R Z2964 u123 123) u125 125),Z4120⟩⟩,⟨⟨Z300,(R u18 Z1299 18),Z2242,Z3536⟩,⟨Z597,(R (R Z1497 u95 95) u125 125),Z2380,Z3831⟩,⟨Z819,Z1792,Z2733,(R (R Z3978 u15 15) u79 79)⟩,⟨(R u82 Z1103 82),Z2020,(R u63 (R u59 Z3019 59) 63),Z4153⟩⟩,⟨⟨Z398,Z1369,Z2269,Z3615⟩,⟨Z638,Z1528,(R (R Z2486 u111 111) u128 128),Z3895⟩,⟨Z935,(R u98 Z1839 98),(R Z2802 u114 114),Z4048⟩,⟨(R (R Z1155 u31 31) u55 55),Z2056,(R u59 Z3080 59),(R (R Z1155 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1182,Z2062,(R (R Z3118 u123 123) u128 128)⟩,⟨Z404,(R (R Z1390 u95 95) u123 123),Z2283,Z3620⟩,⟨Z653,Z1534,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3903⟩,⟨Z953,Z1866,(R u127 (R u119 Z2841 119) 127),Z4055⟩⟩,⟨⟨Z175,Z1218,(R u34 Z2132 34),(R (R Z3226 u125 125) u128 128)⟩,⟨Z472,Z1427,Z2332,Z3741⟩,⟨Z707,(R (R Z1628 u31 31) u64 64),Z2636,Z3935⟩,⟨(R u82 Z999 82),(R u34 Z1917 34),(R Z2911 u128 128),Z4104⟩⟩,⟨⟨(R u65 Z239 65),Z1265,Z2211,Z3445⟩,⟨(R Z559 u79 79),Z1455,Z2367,Z3803⟩,⟨Z792,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2697 u114 114),(R (R Z3963 u15 15) u79 79)⟩,⟨Z1063,(R (R Z1984 u47 47) u55 55),Z2992,Z4127⟩⟩,⟨⟨Z329,(R u82 Z1322 82),Z2255,Z3553⟩,⟨Z606,Z1502,(R (R Z2458 u47 47) u64 64),Z3854⟩,⟨(R Z824 u79 79),(R u34 Z1810 34),Z2756,Z4030⟩,⟨(R u82 Z1114 82),Z2041,(R u63 (R u59 Z3030 59) 63),Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1189,Z2093,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u1 Z424 1),Z1394,(R (R Z2302 u47 47) u61 61),Z3651⟩,⟨(R Z665 u79 79),Z1539,(R u59 Z2602 59),Z3912⟩,⟨(R Z964 u81 81),Z1886,(R u127 (R u119 Z2849 119) 127),Z4061⟩⟩,⟨⟨(R Z190 u66 66),Z1225,(R u98 Z2154 98),Z3319⟩,⟨Z497,Z1432,Z2343,Z3761⟩,⟨Z717,Z1646,Z2652,Z3944⟩,⟨(R u82 Z1009 82),(R u98 Z1938 98),Z2947,Z4110⟩⟩,⟨⟨Z277,Z1274,(R Z2220 u123 123),Z3491⟩,⟨Z579,(R (R Z1473 u31 31) u61 61),Z2371,Z3813⟩,⟨Z796,Z1763,(R (R Z2721 u55 55) u61 61),(R (R Z3969 u15 15) u79 79)⟩,⟨(R Z1074 u81 81),(R Z2006 u111 111),Z2998,Z4132⟩⟩,⟨⟨Z342,(R u82 Z1329 82),Z2259,Z3589⟩,⟨Z614,Z1509,Z2474,Z3873⟩,⟨(R u18 Z894 18),(R u98 Z1826 98),Z2787,Z4039⟩,⟨(R u82 Z1121 82),Z2046,(R u63 (R u59 Z3037 59) 63),Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1197,Z2103,(R (R Z3200 u61 61) u64 64)⟩,⟨(R u65 Z443 65),Z1407,Z2320,Z3682⟩,⟨(R Z670 u79 79),Z1545,(R u119 Z2621 119),Z3918⟩,⟨Z970,Z1894,Z2859,Z4069⟩⟩,⟨⟨(R u65 Z225 65),Z1230,(R u98 Z2161 98),Z3327⟩,⟨Z512,Z1438,Z2357,Z3765⟩,⟨Z721,(R (R Z1656 u95 95) u128 128),Z2678,Z3950⟩,⟨Z1021,(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125),Z4115⟩⟩,⟨⟨Z288,(R Z1286 u81 81),Z2230,Z3500⟩,⟨Z594,Z1490,Z2377,Z3827⟩,⟨Z816,Z1781,(R u119 Z2727 119),(R (R Z3975 u15 15) u79 79)⟩,⟨(R u18 Z1088 18),Z2016,(R Z3015 u114 114),Z4138⟩⟩,⟨⟨(R Z352 u79 79),(R u59 Z1345 59),Z2266,Z3596⟩,⟨Z618,Z1516,(R Z2483 u111 111),Z3878⟩,⟨(R u82 Z910 82),(R u98 Z1836 98),Z2799,Z4045⟩,⟨(R (R Z1151 u31 31) u55 55),Z2053,(R u59 Z3074 59),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1211,(R Z2112 u97 97),Z3222⟩,⟨(R u65 Z450 65),Z1423,(R (R Z2326 u111 111) u125 125),Z3733⟩,⟨Z700,Z1551,(R u119 Z2627 119),Z3928⟩,⟨(R u18 Z983 18),(R Z1901 u97 97),(R (R Z2884 u55 55) u64 64),Z4075⟩⟩,⟨⟨(R u65 Z232 65),Z1235,(R u59 Z2184 59),Z3339⟩,⟨Z547,Z1442,Z2362,Z3793⟩,⟨Z788,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2691,Z3956⟩,⟨Z1052,Z1958,Z2965,Z4121⟩⟩,⟨⟨Z307,(R u18 Z1302 18),Z2250,Z3538⟩,⟨Z598,(R Z1498 u125 125),Z2381,Z3832⟩,⟨Z820,(R Z1794 u97 97),(R u119 Z2739 119),(R (R Z3979 u15 15) u79 79)⟩,⟨(R u82 Z1107 82),Z2021,(R u63 (R u59 Z3023 59) 63),Z4154⟩⟩,⟨⟨Z400,Z1370,Z2271,Z3616⟩,⟨(R Z639 u15 15),Z1529,(R Z2487 u128 128),Z3896⟩,⟨(R Z941 u17 17),(R u98 Z1840 98),(R Z2805 u114 114),Z4049⟩,⟨Z1156,Z2057,(R u59 Z3081 59),Z1156⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
