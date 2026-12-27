import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2397854 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16643981413) (lf 90119) (lf 90119)) (lf 1360113478899417102) (lf 66526426882133) (lf 3440943)) (node (lf 9731956871) (lf 1548349) (lf 139103053717661) (lf 3342701)) (node (lf 101715631349911) (lf 15638143177) (lf 129207784521898) (lf 126454307012636)) (node (lf 1466531) (lf 132505178595529) (lf 1693419988130267192) (lf 827450))) (node (node (node (lf 13355786375) (lf 138555109113976) (lf 13355786375) (lf 13355786375)) (lf 97318323159184) (lf 136903762043081) (lf 3473729)) (node (lf 7674638256168252850316) (lf 1441187618913452080) (lf 106994141370980030466244642) (lf 3539321)) (node (lf 51131384569877) (lf 1053962173398221003) (lf 1135039063399170220) (lf 14631067738)) (node (lf 56628540203047) (lf 1728595) (lf 1024059) (lf 16241279040))) (node (node (lf 110512261177481) (lf 4094107701) (lf 121510733439131) (lf 3457359)) (node (lf 7748434236364146507923) (lf 56630687948871) (lf 127558852821190) (lf 126453501706256)) (node (lf 1319063) (lf 15906611405) (lf 7852679219) (lf 524334)) (node (lf 11342766217) (lf 1744981) (lf 139104597410012) (lf 128656685744206))) (node (node (lf 7453250302387237781643) (lf 1396146124410372118) (lf 68725987057693) (lf 3490145)) (node (lf 47832446984211) (lf 1035945575462789254) (lf 136904835915977) (lf 123155503644696)) (node (lf 53330676293649) (lf 1712209) (lf 112434676543674628493180980) (lf 13825065014)) (node (lf 1417261) (lf 16443416725) (lf 3326217) (lf 128657491050586)))) (node (node (node (node (lf 1335431) (lf 133056342933606) (lf 1335431) (lf 1335431)) (lf 35737416622125) (lf 53332287348761) (lf 3277107)) (node (lf 13892706439) (lf 68723839311931) (lf 9298167940976408625308) (lf 3457393)) (node (lf 7969822186296669536392) (lf 1663051) (lf 139104396091627) (lf 136349911810076)) (node (lf 10773348927599370633250) (lf 132505178595473) (lf 136905641238713) (lf 16241279034))) (node (node (lf 11208417415) (lf 1466419) (lf 123709622493337) (lf 3178821)) (node (lf 3422724115) (lf 581699) (lf 133056612294818) (lf 83572547584016)) (node (lf 121506572181645) (lf 1679437) (lf 1657386792527724592) (lf 15704342563)) (node (lf 92370185240710) (lf 133605092925651) (lf 876635) (lf 14362001475))) (node (node (lf 1138699) (lf 12685058227) (lf 120960977617050) (lf 3293523)) (node (lf 86321931657363) (lf 118211393167559) (lf 127558852591782) (lf 136349106503696)) (node (lf 1237135) (lf 1695823) (lf 134706483716275) (lf 14630469678)) (node (lf 15637815465) (lf 6241853525) (lf 1139544861982818492) (lf 138552290541646))) (node (node (lf 95118293082253) (lf 35737953558553) (lf 139103322218715) (lf 3309923)) (node (lf 118207768879251) (lf 5973352521) (lf 132506789159081) (lf 133051108442136)) (node (lf 10805780625) (lf 62127843434569) (lf 139104664576213) (lf 15435874358)) (node (lf 11879686315) (lf 1540279456911474710) (lf 3162391) (lf 138553095848026)))) (node (node (node (node (lf 89070240874630) (lf 133056611369066) (lf 89070240874630) (lf 89070240874630)) (lf 62126769446959) (lf 66526963769417) (lf 3424567)) (node (lf 44533509529617) (lf 35738221912093) (lf 1585320401323032608) (lf 3277173)) (node (lf 10537361547) (lf 113813212455051) (lf 139104127639725) (lf 442403)) (node (lf 1417385) (lf 132506252353737) (lf 136905574121656) (lf 13825065024))) (node (node (lf 9740205152083120300038) (lf 92487031319405306755432466) (lf 136904298930329) (lf 3342661)) (node (lf 10134659219) (lf 696397) (lf 958565) (lf 9664118800)) (node (lf 8117288054694580748428) (lf 7315628109) (lf 132506789224625) (lf 16241279011)) (node (lf 3825541159) (lf 133605361377491) (lf 8389566557) (lf 15704342595))) (node (node (lf 11476770955) (lf 16443187381) (lf 1810525) (lf 3473751)) (node (lf 99516339658901) (lf 118210990497927) (lf 62129454243881) (lf 10200924184)) (node (lf 35736342732825) (lf 1504245711217672206) (lf 134156727894194) (lf 15704342574)) (node (lf 1400875) (lf 14832804051) (lf 3285391) (lf 126458199326806))) (node (node (lf 918828891648401546) (lf 66524816023577) (lf 139103053766861) (lf 3457383)) (node (lf 14429642899) (lf 7047028745) (lf 1117024664621220008) (lf 10469359644)) (node (lf 123705863938201) (lf 62128917192781) (lf 139104933028021) (lf 16643981366)) (node (lf 12685025453) (lf 119311441748119) (lf 3195173) (lf 131956428636256)))) (node (node (node (node (lf 4764917767) (lf 136355548954736) (lf 4764917767) (lf 4764917767)) (lf 62126769446953) (lf 119311441764505) (lf 3277117)) (node (lf 114908697059469) (lf 139100905971869) (lf 123709823844512) (lf 3375481)) (node (lf 14698111123) (lf 129207314800843) (lf 132507057627309) (lf 524323)) (node (lf 1368103) (lf 8855446076609906966728) (lf 1121530463204868280) (lf 827456))) (node (node (lf 110511187370119) (lf 1482805) (lf 9150562459341049888920) (lf 3293515)) (node (lf 14161207443) (lf 1745101) (lf 1612345848116297766) (lf 113259361976336)) (node (lf 8117414157133615890572) (lf 13758980237) (lf 132506722107568) (lf 16912449571)) (node (lf 7046832169) (lf 981902380739747986) (lf 139104664527069) (lf 16912449603))) (node (node (lf 13624270987) (lf 31339772698647) (lf 68725987057749) (lf 3318163)) (node (lf 1237015) (lf 127007486173319) (lf 108807751488355205353373736) (lf 10201096216)) (node (lf 53330676293661) (lf 114363102478534) (lf 2007157) (lf 16912449582)) (node (lf 129204227498123) (lf 16443449557) (lf 3449251) (lf 136353804124246))) (node (node (lf 43433863536651) (lf 136351858458792) (lf 123709890928797) (lf 3211625)) (node (lf 48929945346057) (lf 13490512009) (lf 130307900137643) (lf 113260167282716)) (node (lf 417827) (lf 123709085573325) (lf 1135043461982617780) (lf 13825065018)) (node (lf 15906349229) (lf 118761685827734) (lf 3326245) (lf 15435874405))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449637) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1360113478899384334) (lf 48934106603545) (lf 3457327)) (node (lf 113809185431687) (lf 35738222026805) (lf 139103053652125) (lf 3285391)) (node (lf 6789122479188201341064) (lf 14564270217) (lf 1941613) (lf 128653330300956)) (node (lf 1859747) (lf 114912858284177) (lf 1693419988130136120) (lf 15435874362))) (node (node (lf 10134610055) (lf 131953275011240) (lf 119311441666201) (lf 3506497)) (node (lf 7674638256168252850312) (lf 1441187618913452064) (lf 133606435250403) (lf 3187075)) (node (lf 86322065875085) (lf 981897982156300426) (lf 1974385) (lf 15033172003)) (node (lf 56628540137479) (lf 47834460741651) (lf 942187) (lf 16643981376))) (node (node (lf 110512261243017) (lf 7852204085) (lf 120410684874907) (lf 3490127)) (node (lf 29139004497941) (lf 56630687883271) (lf 127558852821158) (lf 128652524994576)) (node (lf 1319055) (lf 14832738445) (lf 64329148424243) (lf 548910)) (node (lf 15637749927) (lf 5973385299) (lf 139104597409980) (lf 131955220676686))) (node (node (lf 42333143965709) (lf 1515577) (lf 105181121517887267174711324) (lf 3514795)) (node (lf 47832446984199) (lf 1646665) (lf 136904835915945) (lf 126454038577176)) (node (lf 10805813401) (lf 53331750412365) (lf 139104933028083) (lf 14362001462)) (node (lf 4094042157) (lf 9003002018649834406036) (lf 3457297) (lf 131956025983066)))) (node (node (node (node (lf 1204363) (lf 136354877866086) (lf 1204363) (lf 1204363)) (lf 62125695688749) (lf 66526426882121) (lf 3309875)) (node (lf 927820697673220230) (lf 68723570860061) (lf 1843297) (lf 3482023)) (node (lf 7969822190145161576584) (lf 99740291233316286277107722) (lf 132507057873101) (lf 138548935098396)) (node (lf 1384611) (lf 132506252353741) (lf 136905641107641) (lf 16643981370))) (node (node (lf 13355901063) (lf 32439284441139) (lf 136903762026649) (lf 3227973)) (node (lf 3422740499) (lf 614467) (lf 827491) (lf 85771570872336)) (node (lf 121508719730837) (lf 6241755211) (lf 1657386792259289136) (lf 15704809578)) (node (lf 126455112851618) (lf 133605361361107) (lf 876603) (lf 14630469699))) (node (node (lf 2885804043) (lf 16443154611) (lf 120960977551514) (lf 3342675)) (node (lf 99516071190675) (lf 127007486189767) (lf 127008761233574) (lf 138548129792016)) (node (lf 87971266216078) (lf 1504246261309063238) (lf 134706483585203) (lf 15033172014)) (node (lf 12416524425) (lf 7852499029) (lf 3162371) (lf 119861129461846))) (node (node (lf 112710479126669) (lf 66524816023607) (lf 123709890977949) (lf 3342691)) (node (lf 10268893319) (lf 7047094345) (lf 136904835670185) (lf 136349643374616)) (node (lf 15100813465) (lf 62128917192783) (lf 139104664576181) (lf 15704342582)) (node (lf 12684992683) (lf 1540279456911376406) (lf 3490073) (lf 15033213024)))) (node (node (node (node (lf 2617319431) (lf 136355146301546) (lf 2617319431) (lf 2617319431)) (lf 62125695688721) (lf 66526963769369) (lf 3473719)) (node (lf 82209907429036952849072140) (lf 68723839311917) (lf 1585320401054597152) (lf 3309941)) (node (lf 14698127515) (lf 129207314784459) (lf 130307900154029) (lf 1335350)) (node (lf 1482921) (lf 123709085524113) (lf 136905573990584) (lf 14362001472))) (node (node (lf 9740205152083657170950) (lf 133602810945683) (lf 136903761928345) (lf 3162439)) (node (lf 14161191059) (lf 11953940565911115726914) (lf 1892455) (lf 9664151568)) (node (lf 8117414157133615939732) (lf 14027432139) (lf 132506990739664) (lf 16241680498)) (node (lf 2751782921) (lf 120410953375891) (lf 8389566525) (lf 16107044931))) (node (node (lf 13624254603) (lf 12685058197) (lf 68725987057755) (lf 3490135)) (node (lf 117108525703317) (lf 127007083520135) (lf 66527500754985) (lf 10200989720)) (node (lf 53328528777241) (lf 114912858300615) (lf 134156727763122) (lf 16107044910)) (node (lf 32438747504683) (lf 16443416787) (lf 3293443) (lf 128657222615126))) (node (node (lf 918828892453707914) (lf 136901614280857) (lf 121510733389981) (lf 3506535)) (node (lf 14429642887) (lf 14027399367) (lf 1925227) (lf 10469425180)) (node (lf 123705863938193) (lf 62128917192777) (lf 139104664330421) (lf 16912449590)) (node (lf 11879686285) (lf 118211661586583) (lf 3227941) (lf 133055940280416)))) (node (node (node (node (lf 4765048839) (lf 138554572243056) (lf 4765048839) (lf 4765048839)) (lf 62126769446929) (lf 123709622509769) (lf 3350935)) (node (lf 6493974569610265067656) (lf 139100905906333) (lf 123709823778976) (lf 3424633)) (node (lf 14698111115) (lf 120410416439435) (lf 139104127393965) (lf 1335360)) (node (lf 30239724216359) (lf 8265082710607389065360) (lf 1024115) (lf 15435874368))) (node (node (lf 110512261111943) (lf 3825639475) (lf 9150593986187708924056) (lf 3342667)) (node (lf 12013756563) (lf 14228750536) (lf 1612345848116068390) (lf 117657408552976)) (node (lf 10805797015) (lf 14832771277) (lf 1085497268139327664) (lf 16912769148)) (node (lf 7046897705) (lf 1089988771796639890) (lf 139104664527037) (lf 119860592590926))) (node (node (lf 11476885643) (lf 1396146674501828646) (lf 53332555767837) (lf 3375457)) (node (lf 47830433718291) (lf 127008023044231) (lf 136905372803303) (lf 113259898847256)) (node (lf 35736342700049) (lf 114363102478478) (lf 68727597867123) (lf 475190)) (node (lf 94569476931722) (lf 14564368533) (lf 3482023) (lf 138552827412566))) (node (node (lf 43433863536647) (lf 4094124083) (lf 139103322218701) (lf 3309929)) (node (lf 84628054252200188107210772) (lf 14564335817) (lf 129758144512202) (lf 117658213859356)) (node (lf 811043) (lf 132505178595533) (lf 2039929) (lf 14362001466)) (node (lf 15906218125) (lf 118211594469526) (lf 3162407) (lf 15704342629))))) (node (node (node (node (node (lf 1138823) (lf 128658296356966) (lf 1138823) (lf 1138823)) (lf 1360112928808026126) (lf 53332287348809) (lf 3506479)) (node (lf 13892722831) (lf 35738222026797) (lf 8265136760400524181660) (lf 3375473)) (node (lf 7969714099905612644488) (lf 15638012041) (lf 62129722712109) (lf 131951865233436)) (node (lf 434211) (lf 132506252353743) (lf 1693419987324829752) (lf 15704342586))) (node (node (lf 11208351879) (lf 131953275011216) (lf 136903762043033) (lf 3522881)) (node (lf 7674638256168252833928) (lf 1441187618913386528) (lf 128658297348258) (lf 3219847)) (node (lf 103914386186381) (lf 1053955576194228362) (lf 1657386792527921232) (lf 15033720928)) (node (lf 88858040197222780681601030) (lf 102158438020455122562727954) (lf 942171) (lf 16912449600))) (node (node (lf 900812294115631238) (lf 7852236853) (lf 120960977617098) (lf 3539279)) (node (lf 46731190542357) (lf 98530627489893313900199942) (lf 1044962122311188646) (lf 131951059927056)) (node (lf 1269911) (lf 15906480269) (lf 7718199347) (lf 13825065006)) (node (lf 12416589993) (lf 6241820755) (lf 139104597278908) (lf 133054732320846))) (node (node (lf 86321394720907) (lf 35737953558581) (lf 123709890978005) (lf 3539297)) (node (lf 10256777027746147745798) (lf 5436416071) (lf 136905372803273) (lf 128653061865496)) (node (lf 10805813393) (lf 62127843434573) (lf 136905641320661) (lf 14630469686)) (node (lf 7315267629) (lf 1761367) (lf 3522833) (lf 133055537627226)))) (node (node (node (node (lf 1335435) (lf 138553901154406) (lf 1335435) (lf 1335435)) (lf 35737416622121) (lf 66526426882073) (lf 3326259)) (node (lf 26940249612303) (lf 35738221977629) (lf 1585320401323098192) (lf 3506545)) (node (lf 7969822190145161560200) (lf 120410416455883) (lf 132507057873069) (lf 376867)) (node (lf 1417379) (lf 123709085556881) (lf 136904835801273) (lf 16912449594))) (node (node (lf 13356032135) (lf 32439284424723) (lf 136904298930377) (lf 3260741)) (node (lf 5570224147) (lf 680003) (lf 860261) (lf 10939924496)) (node (lf 121508719730829) (lf 7315497035) (lf 132507057856721) (lf 16107044899)) (node (lf 1384489) (lf 120410819158163) (lf 745531) (lf 15033172035))) (node (node (lf 5033287691) (lf 12685090997) (lf 990912328639266970) (lf 3359063)) (node (lf 99516339626131) (lf 113812943986823) (lf 1908841) (lf 85772107743256)) (node (lf 1318945) (lf 1504246261309063182) (lf 133605898215603) (lf 827438)) (node (lf 15637881001) (lf 7852433429) (lf 3187075) (lf 123159664394326))) (node (node (lf 112711552868493) (lf 66524279136281) (lf 139103053766869) (lf 3359079)) (node (lf 14429659287) (lf 7047159881) (lf 1080992019110232232) (lf 138548666662936)) (node (lf 15100813457) (lf 53331750412305) (lf 134706483601589) (lf 16107044918)) (node (lf 11611234445) (lf 1540278906820018198) (lf 3522841) (lf 126458870415456)))) (node (node (node (node (lf 1543626759) (lf 138554169589866) (lf 1543626759) (lf 1543626759)) (lf 62126769446957) (lf 123709622509781) (lf 3506487)) (node (lf 82209907429036952849072136) (lf 68723839311901) (lf 123709823844560) (lf 3342709)) (node (lf 120407060603027) (lf 120410282221707) (lf 139104396091597) (lf 475171)) (node (lf 1482925) (lf 132505178546321) (lf 1121530463204868280) (lf 14630469696))) (node (node (lf 84122371432583) (lf 98968060313746) (lf 9150593986187843240136) (lf 3162443)) (node (lf 10403111059) (lf 1679561) (lf 57731273252903) (lf 9664200720)) (node (lf 8117414157133615939724) (lf 14832738507) (lf 132506990739632) (lf 16643981347)) (node (lf 7046766631) (lf 133605092909203) (lf 8389501021) (lf 16241279043))) (node (node (lf 10403045515) (lf 16443220149) (lf 53332555816989) (lf 3539287)) (node (lf 954862087250813074) (lf 127008023109831) (lf 108807456308923179341512744) (lf 10201022488)) (node (lf 35736342732817) (lf 114912858300559) (lf 1099011914909499570) (lf 16241279022)) (node (lf 32438747488267) (lf 14295916693) (lf 3326211) (lf 131955757547606))) (node (node (lf 1171471) (lf 136901614182553) (lf 139103053766813) (lf 3539303)) (node (lf 963853893275631750) (lf 14564270279) (lf 7315742819) (lf 10469457948)) (node (lf 123705863905425) (lf 53331750363153) (lf 1135043461982863540) (lf 524346)) (node (lf 15906250925) (lf 118761685926086) (lf 3260709) (lf 136354475212896)))) (node (node (node (node (lf 9597689991) (lf 136355683172466) (lf 9597689991) (lf 9597689991)) (lf 132503030833297) (lf 136904298930391) (lf 3375425)) (node (lf 7674566190327676371080) (lf 103915929829532) (lf 123709555343520) (lf 3449251)) (node (lf 981870491076804746) (lf 129206509461643) (lf 1080994218401956012) (lf 13825761358)) (node (lf 56628540153895) (lf 8855378520966094717072) (lf 1024107) (lf 15704342592))) (node (node (lf 92919001391241) (lf 4094074931) (lf 1794139) (lf 3359055)) (node (lf 14161240211) (lf 1630279) (lf 1612345298024710182) (lf 119856431841296)) (node (lf 10805797007) (lf 15906513101) (lf 1990771) (lf 442414)) (node (lf 11879653543) (lf 1089990970819895442) (lf 139104664395965) (lf 123159127523406))) (node (node (lf 13624369291) (lf 1396146674501828630) (lf 68725987057741) (lf 3440993)) (node (lf 47830433718279) (lf 963883583378350214) (lf 132506789404873) (lf 117657945423896)) (node (lf 53328528744465) (lf 114363102445710) (lf 68727597867093) (lf 524342)) (node (lf 128654404575394) (lf 16443482325) (lf 3514795) (lf 123159932829786))) (node (node (lf 9731956875) (lf 4094124075) (lf 123709890863261) (lf 3342697)) (node (lf 84628054252200188107210760) (lf 15638077641) (lf 129758144512170) (lf 119857237147676)) (node (lf 1368227) (lf 114912858316945) (lf 66527500640313) (lf 14630469690)) (node (lf 8707709976289488486540) (lf 1777753) (lf 3326247) (lf 16107044965))))) (node (node (node (node (node (lf 1204359) (lf 131956831289446) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 66526963769431) (lf 3522863)) (node (lf 13892706443) (lf 35738222026781) (lf 9298154428528259072156) (lf 3441009)) (node (lf 7969822190145161576596) (lf 8560262142083443769480) (lf 110016824868412175078228012) (lf 133051376877596)) (node (lf 368681) (lf 123709085573265) (lf 136905641238745) (lf 16107044922))) (node (node (lf 13355835527) (lf 131953274978448) (lf 136904298930389) (lf 3547567)) (node (lf 1204243) (lf 1441187618644951072) (lf 133056343859362) (lf 3383707)) (node (lf 121508719763613) (lf 1053962173263995018) (lf 1657386792527921200) (lf 15436374118)) (node (lf 127004935774343) (lf 120410953392339) (lf 942139) (lf 13825065027))) (node (node (lf 900812294652502150) (lf 12416622771) (lf 990912328639266970) (lf 3162451)) (node (lf 10182981059645553156114) (lf 98531217821732469624815622) (lf 1044962122311188646) (lf 133050571571216)) (node (lf 1269903) (lf 8707854109071898132620) (lf 134706483716307) (lf 14362001454)) (node (lf 11879653513) (lf 7852433491) (lf 139104060407996) (lf 136353267253326))) (node (node (lf 95117487743115) (lf 35737953558569) (lf 123709890977997) (lf 3162467)) (node (lf 10268893331) (lf 4899528713) (lf 136905372803241) (lf 131951596797976)) (node (lf 15100813469) (lf 53331750412361) (lf 136905641320629) (lf 15033172022)) (node (lf 7315365933) (lf 1540279456911474758) (lf 3277077) (lf 136354072559706)))) (node (node (node (node (lf 1335443) (lf 131957099724906) (lf 1335443) (lf 1335443)) (lf 35737416622097) (lf 66526963769429) (lf 3359031)) (node (lf 44532435656719) (lf 68723839311925) (lf 1585320401323098144) (lf 3539313)) (node (lf 10537361555) (lf 129206509478091) (lf 139104127639757) (lf 1335342)) (node (lf 1482915) (lf 132505178579089) (lf 136905574121688) (lf 548928))) (node (node (lf 7305658333200028598407) (lf 63225878470707) (lf 123709622395033) (lf 3293509)) (node (lf 5570453523) (lf 811075) (lf 893029) (lf 9664053264)) (node (lf 6936696433977169445004) (lf 6241787981) (lf 132507057660081) (lf 16107462768)) (node (lf 3288670247) (lf 133604958691475) (lf 2072701) (lf 15435874371))) (node (node (lf 9597722763) (lf 12416622741) (lf 120410617757850) (lf 3424599)) (node (lf 117108525670547) (lf 127008023060679) (lf 66528037642343) (lf 10939990040)) (node (lf 18143888220177) (lf 1504246261309030414) (lf 134156727894226) (lf 15435874350)) (node (lf 15637749897) (lf 14564368595) (lf 3227907) (lf 14362124374))) (node (node (lf 918820095555379338) (lf 66524816023605) (lf 121510733455517) (lf 3424615)) (node (lf 118207768879239) (lf 5973286921) (lf 1117020816129196200) (lf 10940022812)) (node (lf 88521223381137) (lf 62127843434513) (lf 139104933028053) (lf 16241279030)) (node (lf 15906218155) (lf 119311441748167) (lf 3178789) (lf 128657893703776)))) (node (node (node (node (lf 4764852231) (lf 133057014022256) (lf 4764852231) (lf 4764852231)) (lf 35737416572945) (lf 136903762043093) (lf 3522871)) (node (lf 97316511015053) (lf 95509714816837451367415836) (lf 1013430876934635680) (lf 3252619)) (node (lf 120407060603019) (lf 129206375243915) (lf 139104396091565) (lf 1335354)) (node (lf 98967590600866) (lf 132506252353681) (lf 136904768684216) (lf 15033172032))) (node (node (lf 92919001325703) (lf 133052988022946) (lf 8265118743802991411352) (lf 3244363)) (node (lf 12013723795) (lf 1745097) (lf 1612345848116297798) (lf 9664225296)) (node (lf 8117414155484147122316) (lf 15906480331) (lf 132506990543024) (lf 16644333688)) (node (lf 3825606697) (lf 133605361344659) (lf 8389369917) (lf 16643981379))) (node (node (lf 11476787339) (lf 16443154581) (lf 68725718605853) (lf 3244381)) (node (lf 954862087519248530) (lf 118211393151111) (lf 108807751456828358694338600) (lf 10201071640)) (node (lf 53328528777233) (lf 114912858267791) (lf 133605831098546) (lf 16643981358)) (node (lf 58827831894059) (lf 14832836821) (lf 3350935) (lf 133055269191766))) (node (node (lf 43433863553039) (lf 101716906541208) (lf 139103322218709) (lf 3178857)) (node (lf 31338296188951) (lf 15638012103) (lf 130307900334283) (lf 10469507100)) (node (lf 319523) (lf 62128917192721) (lf 1117027414004367540) (lf 548922)) (node (lf 12684992653) (lf 118761685926038) (lf 3309861) (lf 138553498501216)))) (node (node (node (node (lf 11208302727) (lf 138554706460786) (lf 11208302727) (lf 11208302727)) (lf 132503030800529) (lf 123709622509721) (lf 3440961)) (node (lf 7674638247921714299016) (lf 138551150149804) (lf 1859683) (lf 3473785)) (node (lf 1286173) (lf 129207314768011) (lf 1135037413930401964) (lf 14362001443)) (node (lf 30239724199943) (lf 8855446076609772716176) (lf 1024091) (lf 16107044928))) (node (node (lf 110511187435657) (lf 7852171315) (lf 121510733439179) (lf 3440975)) (node (lf 14161436819) (lf 47834058006599) (lf 128108608643271) (lf 123154966773776)) (node (lf 1319067) (lf 14027432077) (lf 7852679267) (lf 475182)) (node (lf 12416524455) (lf 1089990970954113170) (lf 139104127525053) (lf 126457662455886))) (node (node (lf 13624500363) (lf 1396146674501730326) (lf 53332555702301) (lf 3473761)) (node (lf 47832447000599) (lf 1035941177416278150) (lf 132506789404841) (lf 119856968712216)) (node (lf 53330676293657) (lf 113813011087502) (lf 66528305913909) (lf 548918)) (node (lf 128654337392778) (lf 14832803989) (lf 3547567) (lf 126458467762266))) (node (node (lf 113809185431691) (lf 3959840811) (lf 139103322218653) (lf 3244397)) (node (lf 101715094462613) (lf 14027399305) (lf 129758144315562) (lf 123155772080156)) (node (lf 1400995) (lf 123709085573321) (lf 1693419988130267224) (lf 15033172026)) (node (lf 1360113478899417126) (lf 53332287348821) (lf 3359023) (lf 16241279077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x141a411c3b107e9 0x86c3a04825895e 0x84435a48278426 0xd2a413c8270d5e) (w 0xbec15d482986d6 0xd7c179835a9057 0x20be413852a905b 0x1802418c6a70cd9)) (q (w 0x20d633788338d3a 0x20de3f684cf0fe9 0x1b9a41cc6a70c39 0x20ee40c87f10826) (w 0x189241ec37d06b5 0x20fe15386258bbe 0x187c420c69d0d35 0x211615385811087))) (q (q (w 0x211e34d869d0d0d 0xaea424c4a30981 0x1a9c2ff44238846 0x1a6c34e865c9097) (w 0x21362c184930d37 0x1a62427c4cf0afd 0x1a9c32d48518d4e 0x2156418869890a7)) (q (w 0x215e267884f096e 0x17fa42cc5db0ce1 0x214430745ff9072 0x217618c844490b7) (w 0xd7242fc1c309e1 0xccc41548618046 0x1a12432c35d10c7 0xe0c15d48678d4e)))) (q (q (q (w 0x1a5c33f437d86fa 0x17ce28385f30cff 0xacc283867f0c55 0x19fe0d081fe8a0f) (w 0xa9a434c54709f5 0xaf41af486b8422 0x21be143870490db 0xfe2438c2bd07cd)) (q (w 0x16ac3be40ef81de 0x21941af48738b52 0x20be267882e90cb 0xa9c249857d0a55) (w 0x15f630e865b0d0a 0xa8243ac26b04b5 0x8440ff85ff0512 0xbcc17d83f890ef))) (q (q (w 0x1494433866c90f3 0xb7c1bd82ba90f7 0x91c11a487d85e6 0x7ac0f785c290ff) (w 0x1e5c23487a49103 0x142429948838f2a 0x126c1e78862910b 0x221e22584490932)) (q (w 0x154a444c4250b2d 0x10bc24e488b8ac6 0x223e272858e911b 0x188c448c6630cc1) (w 0x190244ac4911127 0xe4424e46418d16 0x190e3318642912f 0x176430846058c0a))))) (q (q (q (q (w 0x1df42cf878c9133 0x1c8639080109137 0x4244ec8950549 0x1c6c008489f8e76) (w 0x1c9639280109143 0xaea38bc7170021 0x127423d847706fe 0xb541ac48a38932)) (q (w 0x11ec1bc849a914b 0x228c21784290576 0x11ec23b82ba914f 0x108e20c84229153) (w 0x80c301c5db0c05 0xde415d48ab8c42 0x46408d8010915b 0x183e353860e915f))) (q (q (w 0x1872458c8430b05 0x22d612f88b38c1e 0x111245bc5dd0c29 0x22e6234849b10c6) (w 0x193245dc69d0c9d 0x22fe34c88bd8d4e 0xaec2bb833d0b81 0x14ac2ef868e9183)) (q (w 0x1c4e38980109187 0x18fa2efc5df0c0d 0x9ac3ec48c59176 0xaea463c7930ec6) (w 0x101c3b848c988e2 0x196a465c7670ec6 0x20e432648cd917a 0x1e5c13587f49073)))) (q (q (q (w 0x198424848cf8ece 0x174430445dd8bba 0xaca2e8c5f50462 0x1cec0cb48d18c52) (w 0x6242eb85f88e77 0x17e618d844a8baf 0xa92469c5630b25 0x21c45048d59126)) (q (w 0x2ec00848d78f22 0x17ce2f9818891b3 0x13f246dc5630aa1 0x22ac15248dd8946) (w 0x2386353863c91bf 0x19bc25d48e38cb6 0x239e2b1858e91cb 0x19422ecc5d911c9))) (q (q (w 0x20cc30848e590b2 0x1e142d687e08c23 0x1a7431f483390e6 0x23ae18d844491d3) (w 0x23b614482870e15 0x23be3c182870e01 0x23c638382870f11 0x42479c4cf0975)) (q (w 0x1c7400848f58e1e 0x21f643e85388e3b 0x23de0de81c30a71 0x14dc29a82fd09dd) (w 0xbec180853891f3 0x23f62ed868891f7 0x23fe02e84ff0951 0x24063a384070ead)))))) (q (q (q (q (q (w 0x1bfc3fb84570fb9 0xe0426e830688af 0x7ac0fc84fe9207 0x241e19e8520920b) (w 0x211e29288470b09 0xa9a484c2d906b9 0xe84227490b841e 0x6440ca8278921b)) (q (w 0x1d940d087de921f 0x244e1d382ba9223 0x245607980f10021 0xc2f786a30b95) (w 0x13342c049178312 0x1de404286b29233 0x247620985829237 0xa9248fc3db01ad))) (q (q (w 0xa490c2010bfe 0xb822e5c5cd0b96 0xac1ae45cd85e6 0x249608c87249247) (w 0x216e12f885b0b09 0x17361af85cd06b5 0xa8a493c3d10911 0x9ac37549298502)) (q (w 0x5f40d5492b84d2 0x1cf413587408357 0x24be1c082ba925b 0x2472498c26d0b05) (w 0x68425e491d84da 0x129e0c184a69267 0x140249ac5db0c25 0xd7a49bc05b00ba)))) (q (q (q (w 0x16428049398632 0x9ac153493b80ae 0x24fe2678584927b 0x18f24a0c50909f9) (w 0x176c310486790ce 0x250e2ac85c08bb7 0xa9c2edc5db0d11 0xa042e249458a52)) (q (w 0x14242e049478ab2 0x232623688c89293 0x22cc12e494b888a 0x250a4a7c2a3129b) (w 0xb2446449518a06 0x171c12a85c092a7 0x19c649a867092ab 0xd7249ac3d30775))) (q (q (w 0x14bc28e49578702 0x256626e85328a5f 0x14e24adc1a104b5 0xf742e3495d840e) (w 0x191e351864692bf 0x125231ac6a30c69 0x22447a4961870a 0x131626684c492c7)) (q (w 0x8443a9820f0d89 0x259e044835e92cb 0x12724b4c8bd0d09 0x9b43d1496b8286) (w 0x25be165835c92db 0xfdc16484150575 0xb241fc497187f6 0xec422749738836))))) (q (q (q (q (w 0x25de34e866e92eb 0xd6a4bcc4670895 0x119c15d497b80aa 0xa2e14586f692fb) (w 0x25fe014802d07f5 0x113a4c0c3d70575 0xb241ac4983915e 0x1e4404488d6930b)) (q (w 0x2146428863c91af 0x13ba4c3c3350891 0x13be29985370392 0xaea4c4c3d90575) (w 0xa724c5c4150836 0xb5c1fd498d83e2 0x26460b3849a931f 0xccc4c9c2f30575))) (q (q (w 0x11224cac49507f2 0x7fa4cbc2bb07ae 0x10b415d46118c22 0x266e17a82ba9333) (w 0x25f24cec3d10575 0x10342c1499f88ca 0x89c0c882249343 0x89e09f8498844b)) (q (w 0x24524d1c1410939 0x71413b471b8e36 0x269e0a08498934b 0x97a4d4c60f0d09) (w 0x9da338c4bb0ce2 0x73427649ab848e 0x269a4d6c58f0b26 0xdfc45649af87a2)))) (q (q (q (w 0x181e461860686ff 0x245a367c6cf0021 0x15e2456c22b045a 0x1262461c5bd04aa) (w 0x4248bc3f707a2 0xe4415d418b8316 0x26ce24f85509363 0x10e424e833b0931)) (q (w 0x12624dac2b50572 0x17024dbc49b05f6 0x10415d49b987b2 0x26f617a82dc9377) (w 0x124a46ac8d5091d 0x198c34649bf86ee 0x27061d883f68d1b 0x270e23883130895))) (q (q (w 0x153a077c42301dd 0xeac22489c587ba 0x272618c8358938f 0x123a4e5c46b0891) (w 0x11a42e249cd8812 0x13ac210858e939f 0x163c0e6859293a3 0xfec17a83f693a7)) (q (w 0x22ce45982a693ab 0x1f8a2e8c5d10311 0x169c2d688170762 0x7e427b851c93af) (w 0x17142e0854f066e 0x261e4c3844e93b3 0x276e17e82f30991 0x17024eec4a30a9d))))))) (q (q (q (q (q (q (w 0x17419249df83f2 0x65a4f0c449088a 0x274c2e0824d03f2 0xa5415149e38b26) (w 0x22c645882a293cb 0x125424c81730739 0x147a4f3c2b9056e 0x15642bf49e98682)) (q (w 0x238c24649eb899a 0x11a4f6c36b069a 0x14e24f7c02105f2 0x233424949f189b6) (w 0xaea4fac3eb13e7 0x26624fbc42f0852 0xe2c4d84999884e 0x27e616a83fa9363))) (q (q (w 0x13ea4bdc05d12f5 0x2141ae49fb8a1e 0x1a36346866093fb 0x167c3aa83b10e91) (w 0x143427849ff8b36 0x28062b68565032e 0x280e24988e30695 0x149245bc8b70ca5)) (q (w 0x137c2614a0586d6 0x28261b38492940f 0xaca505c59f0eb1 0x41c36846318c62) (w 0x281a07bc0f7029a 0x281e0cb8521034e 0x2804260802d0985 0x15b42b48a070322)))) (q (q (q (w 0x280615c84a30a9e 0x133c25b88550b09 0x282a506c74f0ea6 0x21ec25b4a0f8a12) (w 0x1cfa508c4cf10f7 0x14b42c74a138b5a 0x1d04144873e942b 0x28665098748942f)) (q (w 0x211e267836b108d 0x27d250dca0f0ea5 0x21ea50ec0df02be 0x194a50fc4cf06d6) (w 0x287c50d4a218cc6 0x126250dc5030582 0x5d424e4a1f82d6 0x22be38788ae9447))) (q (q (w 0x260e38789831431 0x1d22512c70f0469 0x28a63ac8a278b3e 0x13dc515c54f0ad2) (w 0xc7c46c8448945b 0x153c2ab83dd145a 0x260e4c184f70e1e 0xfda30bc6270c2d)) (q (w 0xd62516c3f50056 0x9c1ac4a2f86c2 0x8c1af4a3186b6 0x1cf2519c98f05ae) (w 0x1b443ab884704da 0x106420b87450e96 0x28b451983fd1316 0x287436848478572))))) (q (q (q (q (w 0x14244d6842b0e82 0x28d45088756946b 0xe7c041835f057a 0xae42818a3106c2) (w 0x1d2c28487530e9e 0xdac51a87569423 0x28443a282c11436 0x14243a9874f0e7a)) (q (w 0x127c42387470e96 0x14243a985690a9e 0x2846281874f1306 0x22a42e282490469) (w 0x26b44804a1b8e1e 0x286c3a58a1107fa 0x15a44238553000e 0x140c4c185090ea6))) (q (q (w 0x1d2451387590e9e 0x155c2b68a24908f 0x211c508c4f70a9e 0x1cfa423c983000e) (w 0x28d63ac8a258b42 0x2844423844508da 0x1232423c983000e 0x9824c1c5250d1a)) (q (w 0x128c5154a118c2e 0x17446c4a2b908e 0xf7451589c7088a 0x128c500854f0aae) (w 0xfd2423c70f108e 0x1aba46cca2d05be 0x2340a682070142 0x214357408d80ea)))) (q (q (q (w 0xd6451882e09403 0x282e2878a0a9457 0x28e64238a378576 0x125251dc36b0a51) (w 0x16c0ed4a3d883a 0x28e42228748947f 0x211c15d8341066e 0x28e61e989ac908f)) (q (w 0x282c15d8a41879e 0x25a41f34a43908e 0x25a61b582c10a4a 0x124c13180d901ed) (w 0x194432f858507d2 0x1494344868b0d3e 0x1d14515836101ef 0xf3c3a3890112d2))) (q (q (w 0x282c15d83a907aa 0x1d4c5218757099e 0x1d3c42383a10a06 0x211a505ca0f0e96) (w 0x90c2b04a419482 0xaf42508857141a 0x19641ae86690d26 0xacc357862f0106)) (q (w 0xd841b9837706e2 0x1d3c3a6870d0e86 0x442cf80f70ea6 0x133c4b48745063a) (w 0x1d4c52087571202 0x140c279853d0e1e 0xf541d783c10742 0xaec1d48747079e)))))) (q (q (q (q (q (w 0x283c3a78847066e 0xd3a07bc74b1416 0x18fc2498529011a 0x1a9c34e865b0d0a) (w 0xdac1f3864d0c9e 0x151c51f8500811b 0x144c1a0844b0e1e 0x1d241d582bb066e)) (q (w 0xff44d6884701ee 0x28ac3a282c1011a 0xcf41a28753066e 0x1d2c1d887470e9e) (w 0xaec28585030742 0x211c07b87490756 0x25a45158744811b 0x2343ab8901099e))) (q (q (w 0xcdc285833d0ea6 0xec41d587470576 0x140c3a580f70e92 0x2363a788470742) (w 0xaec1a0833d0929 0xaec4cc8a3881ef 0xdcc2878a3486e7 0x12521b9c847011a)) (q (w 0x26641e983d1142a 0x211c1b9850b0576 0x1a8c3144373811a 0x12841e0c2b30cce) (w 0x213c25b83690aba 0x1a1434c86730a4a 0x193432986a70cc6 0xda616084cf07ce)))) (q (q (q (w 0xdbc33484a110f5 0x5d431786af0cb2 0x103424b82b30da2 0xda41fe840b0802) (w 0x1d1c51587450582 0xd0419e875913fe 0x1d0c19483370a1e 0x13cc29e874d0e1a)) (q (w 0x23442383a10a06 0xdcc3ab8753099e 0xeac50c408d8e9e 0x236423808d0576) (w 0x1d6415d83ab144d 0x2341b4c5090a16 0x1964349408d908e 0xdce15985610c5e))) (q (q (w 0xfa224bc4cf096d 0x165a2aec65d1176 0x18a627184c3037e 0x144c00581db0a01) (w 0x193615d83b9066e 0xf3c1e889e30b89 0x193e28785630576 0x144c2808a3f0895)) (q (w 0xeac15d83370682 0x167c329c7490946 0x211c3278759011a 0x18ac159464f8e1e) (w 0x1a76042835a8c57 0xb4008831d05b9 0x13c428084c10986 0x6a242bc19103de))))) (q (q (q (q (w 0x13c426084c305b2 0x21ec0c9823490f7 0x130c01682dc90f7 0x21ea505c4c113c7) (w 0x19441f3487b8946 0x132c34482bd0d16 0x133427881c30a4a 0x21ec3a2836b1416)) (q (w 0xf4c3a389010aa2 0x1c3c51b83af0752 0x128c42383a10a06 0x1a263278753011a) (w 0x217e260885f0995 0x211c38786890ca5 0xfbc07b4689811a 0x193207bc8470752))) (q (q (w 0x3dc21e88470e1e 0x128c42f86890e96 0x1482326c64f011a 0xf4c42b85511436) (w 0x1c3c32682b9075e 0x1a243a580f7108e 0x193c04684a310be 0x234423870f0ca6)) (q (w 0x3de26d858e811b 0x23642383690119 0x24521b4c5630b81 0x5843a0464d8e1e) (w 0x11144648a348c9f 0xaec50987490626 0x1a261878a2a8ca7 0x1c3e18984670889)))) (q (q (q (w 0x1232423c49f096d 0xaca42bc3eb119a 0x92c2bc462f8c5e 0x141a43dc54f0aae) (w 0x1a6c2bf491583ca 0x286e49682a2941f 0x136251bc15f0e81 0x6d625b84bd036a)) (q (w 0xa8a500c1611401 0x28e63a0892d02c2 0x18f6353863d1051 0x1a9e4148851109d) (w 0x214632985691469 0x1d0251fc1450891 0x28e250dca171436 0x19843318623142e))) (q (q (w 0xd841c4848d0d5e 0xf8e06983e28cc3 0x1d6451cc46d0b81 0x2345098749144a) (w 0xc8a329c8510ca6 0x214627e84fb00be 0x28963a784970ea5 0x1702337c8e90cdd)) (q (w 0x19b2474c56908ee 0xf5c24e466d90a6 0x133429a48538936 0x290e45485c09483) (w 0x76a522c2c11051 0xb541fa4a4783d6 0x292e18c8a269493 0xa9a526c4db0a65)))))))) (q (q (q (q (q (q (q (w 0x290c5144a4f84d2 0x194c04682bb07a6 0x12960c184a49453 0x12a20d4c17d0351) (w 0x5fc0ed44a98306 0x7760bf81dc83b7 0x8d211bc181046d 0x5fc0ef42358302)) (q (w 0x21fe0c0887e83bf 0x230a4b1c08712c5 0x60452348c387ba 0x135625684d4948f) (w 0xb1a2b0c4b10ac1 0xaac18542c78552 0x135e25684d68617 0x8c226cc4ad09b1))) (q (q (w 0x5dc0d2423182f2 0xe9615683a4834b 0x1282162c2a90589 0xb2c48144a182f6) (w 0x279e23c89e69207 0x287247fc18311fd 0x245034a1d8812 0x174e2e98002940f)) (q (w 0xa2eac5d50005 0x17bc0c440038b9e 0x17be2f881888b9f 0x6222f8c5f50311) (w 0x18b415941898bee 0x178e34585e28567 0x17922f5c6630bd5 0x189c2f645e58c4e)))) (q (q (q (w 0x17d635186668bdb 0x17a22fbc6a30c65 0x1a8c2fd45e98d46 0x17be35285ee8bf7) (w 0x18aa001c6970005 0x1a0c2f846278d2e 0xace34182b28be3 0x1922315c6590c71)) (q (w 0x19642e9462d8cb2 0x18be32c862e8ba7 0x17f22f0c61b0bc1 0x186c30645fd8c36) (w 0x175630d85d48c1b 0x420bec17d0021 0x60c008418f831e 0x5fe0bf80108307))) (q (q (w 0x420c0c1810021 0x1c9c008418d831a 0x18ce39980108c37 0x4231cc72f0021) (w 0x1cdc00846498dde 0x198e39580108cb3 0x65a008c6ad0021 0x340cb40098012)) (q (w 0x3e0078196801b 0x65e25582af0941 0x23fa250c33d0a5d 0x239425b44ab80b6) (w 0xaec1d58a288a5f 0xcd424a46678ca6 0xd6c02b88f48d07 0xd841c6882e8d17))))) (q (q (q (q (w 0x151c5218a348d2f 0x23450c831309f6 0x164a333c6670ca6 0x12942a746a390fe) (w 0x1ab62d487488d4b 0x1bbe00680090301 0x1542393c2870545 0x14da395c3b9017e)) (q (w 0x1454277472f8682 0x1cde2ce87588e67 0xfa2417c3150895 0x28aa47fc583117e) (w 0x16ac39f4a29861a 0x199c529c75114a3 0x27161e889c48ccf 0x29562a883d30aad))) (q (q (w 0xd741ac8059064d 0x147a52cc4bf14af 0x147e299853903ea 0x92411a4a5994b2) (w 0x17140fc851c94b7 0x297e1d48a4894bb 0x126a530c0b90771 0x298e23e838d02e6)) (q (w 0x1612438c3a110e1 0x299e1538a659086 0x14dc2998207099a 0x3c00488f494d3) (w 0xe842a94a6b801a 0x1c08e4a6d8452 0x27ae4f5853294df 0x1d424d9c2291365)))) (q (q (q (w 0xed41fd47378e6e 0x29c61ae896301e2 0x23fa539c5a50e91 0xb841ae48ff81be) (w 0x126253ac059000a 0x7bc2904a7782ce 0xfa253dc50114f3 0x9b447f4a7d81be)) (q (w 0x29fe284885091ff 0x1a6415189470b05 0x195445e8625128f 0x17bc33c84d49503) (w 0xd74043832689ab 0x19e602c88f48bdf 0xfdc51680b511e9 0x2a0e222844900ba))) (q (q (w 0x23d2542c2bd1271 0x2a1e221897b1462 0x2a263aa85a70e7d 0x242447a4a8b8cce) (w 0x9345354a8d92c6 0x17042e28511151f 0x2a462b789d30b26 0x1d4252eca5d0b81)) (q (w 0x15bc2e04a938b46 0xa9c2ed852a952b 0x2a6616084b6952f 0x15da54dc2550b8d) (w 0x9c1fd4a9d84aa 0x170454e85c6953f 0x2a8619a84fa953b 0x1d04551c15911a9)))))) (q (q (q (q (q (w 0xa0429b86f1040e 0x17042e1833b0906 0x7c45354aa58a2a 0x5e00b82c6954f) (w 0xfda554c2a30e81 0x120c15d4aab81da 0xea41f14aad8902 0xf5c4dc43e38ad2)) (q (w 0x1b42557ca9d1373 0x57c1514ab182be 0xfd405c83bc9567 0x13742604ab587f2) (w 0x6a255cc2cf156f 0xb3c2604abb8052 0x2afe07683f8957b 0x14ca55cc4a31571))) (q (q (w 0x14d2560c2f705e6 0x76a561c53705fa 0x18b43344ac583d2 0xd3400b834a958f) (w 0x2b26251887a802f 0x1582565c4a309f5 0x153a566c5850486 0x15fa567c5690752)) (q (w 0xcac1a54acd959a 0x542ea4ad1865e 0x2b4e1a7834b009a 0x147c56488711091) (w 0x21c615a82b709ba 0xf9c1f580ad0749 0x2b5e0ac874095ab 0x2b41d28ad30c95)))) (q (q (q (w 0x2122056c3e707d6 0x2122325c08d09ba 0x29ac15d84df1582 0x7ac12a85690626) (w 0x171c2e088dd1596 0xc7c2254ad98a12 0x194a56ec11715b7 0x112256fc2bb0756)) (q (w 0xaf44244ae18226 0x2b9608a88f495c7 0x118e313865708c5 0x189e285831309f5) (w 0xd3c1a5804d0615 0x2b9e19c809c8caf 0x149429583311229 0xec45414915899e))) (q (q (w 0xa0446a87409507 0x2b5c3784ae9840e 0x19f2576c47515d7 0xc4c56f4aef8bae) (w 0x212432584dd1596 0x15c04e86ae95e3 0x23d41b6814d00a2 0xbcc169848d091e)) (q (w 0x22ec046865d05f2 0x10fc1f38acb0a02 0xaf425183a1076e 0x25d408b848895e7) (w 0xa8c449848e95eb 0x2b2415b865295ef 0x1b441fe8aaa95f3 0xadc57a4afb8826))))) (q (q (q (q (w 0xec4329831f056a 0x2bf602485ca95eb 0x148256ccad91469 0x140404681ef056a) (w 0x8d257fc4a31596 0x153c05d8b018496 0x2c0e25185570892 0x3ac08980810295)) (q (w 0x58436886f10d5e 0x1d040a68a3702b2 0x16142668848960b 0x19741f38841057a) (w 0x24b458284931502 0x2c1e58183a10e82 0xc7c225805b0a01 0x2c0c1db8b0711ea))) (q (q (w 0x1d4c51a836b0946 0x24043a3875715b2 0x192c57f4ad99512 0x2be421f8af31596) (w 0x192e22889010e8e 0x2bfe26582f70985 0x76c00381910351 0x2b2c46e831f046a)) (q (w 0x155c2a7824b0b72 0x2c0e25188c915fe 0x13343a9836b1305 0x2b2c4248af10a06) (w 0x192c581843f15e6 0x24043a38ad908a2 0x1574247464b9512 0x192e3258a528abb)))) (q (q (q (w 0x1d4c4ec85590d4d 0x7c4089829c8d4f 0x25242e38ac30ad6 0xc2432986a70a12) (w 0x1a9e3a784450892 0x2b0c2b584e9154d 0x14244a488850b8e 0x27661b0836b0ea6)) (q (w 0x16ac3ac86a70ea1 0x1d3c160873f0b42 0x192c54489010eae 0xf1c42746a78e8e) (w 0x22f442080ad07ce 0x123432d865d11c2 0x2a8a553c2c106d6 0x81c3a08ad9850e))) (q (q (w 0x16ac3a885091586 0x11d4378873f15e3 0x2a9c3a98a351192 0x192c3a786a708a2) (w 0x240421e8a890a7a 0x1d0c38687570e8e 0x2b7c4ec834a8d4f 0xb0422589c30612)) (q (w 0x1424434894893b3 0x19a4315865695e7 0x2a9c0cb8ad10c57 0x2bcc3a98a2506d6) (w 0x1d0c3a889d90886 0x190429e843d0e1a 0xe841f3865110b2 0x28d4528874f0582))))))) (q (q (q (q (q (q (w 0x24043538a890eae 0x28d24ecc7470c96 0x2764228848f15da 0xe841f388bb0cba) (w 0x192c3a782c10d4e 0x2142325c9010e8e 0x1a9e2518acb066a 0x692325c64b1431)) (q (w 0xb6c1fc45fb8bf6 0x294607988f493b3 0x194c17a83fb016a 0x17439f85ab0ea2) (w 0xec45418449088a 0xfd2553c64b1512 0x14241fe8aed9582 0x1d442d0875915e2))) (q (q (w 0xac45664af18b56 0x175c3408695104a 0x16140f281b70486 0x23f4420852b109e) (w 0x12344c1865f0cba 0xdac57d81e5899e 0x1d3c3788af10ea6 0xec458188c908ea)) (q (w 0x16ac3aa87590ea2 0x1c343a685a70b42 0xc04442468188a2 0x1424576882585f6) (w 0x2b36136825c9307 0x1d5c55386810e7d 0x151c2e1464b8c96 0x2a9e06480c08d03)))) (q (q (q (w 0x2862340c68110a1 0x2f41dd464b8c96 0x26c424d4aed8896 0x2bc420a849895e3) (w 0x12541c88a8a95f7 0xad426e851e9607 0x2c264128896960f 0x692585c5151539)) (q (w 0x17f410c80df01ba 0x19ac15383eb0976 0x65c31288bd1062 0x161450686a10d32) (w 0x1d3c267815104e2 0x11a450c40dd8ea6 0x2a2433389b7034b 0x17f651a864b0e96))) (q (q (w 0x42c08680b101ad 0x37620680dc941b 0x28d4581882514a5 0x192c3a58a890cce) (w 0x1b4406e87409607 0xb040b3816b0de2 0x1d5c27988490e9e 0xbf458185fd0a7a)) (q (w 0x1d2c544866705e6 0x1d2c24a8a530c96 0x2a0c50c40dd8c96 0x37654480dd0e8e) (w 0x23f42c189510a51 0xa9c30f86211082 0x1d04413836f04e2 0x1b440a6816d0d5e))))) (q (q (q (q (w 0x1d4c06e83fd085e 0x199c51a87571606 0x17f4325874b1512 0x17f62848a6881bb) (w 0x1d2c51a81a501b9 0x98c15140dd8c96 0x192e2c98741142e 0x11be239846f0575)) (q (w 0x13ec280834114f1 0x276607989d8942f 0x29e632b863511a1 0xdac3a984e51109) (w 0xb40d44b0386c2 0x2c3e28a85c0961b 0x2c362618b0d0981 0x142c27d4b118c52))) (q (q (w 0x2c5627282ba9627 0x105e21084170575 0x144c58bc05b03b5 0x130258cc4fb0a02) (w 0x138455e4b1b89c2 0x130417a8a0a957b 0x10cc21582ba963b 0xf5c19d882a963f)) (q (w 0x2c8628585329057 0x1112591c1c514d5 0x24142e34aed95da 0x2c5c2804b258a22) (w 0xa241514b27964a 0x45608a84489653 0x27ea144c2890549 0x287439e49fb8626)))) (q (q (q (w 0x287613a87410da2 0x29aa593cb270895 0xa6c2e34a1d943a 0x165a596c5111657) (w 0x14242738535038a 0x2ac65588740965f 0x2212545c2b71515 0xd842ee4b319362)) (q (w 0xa6414d8a6a8bbb 0x2cd651b848e9667 0x194a590c9b11641 0x128c17a8b1d07de) (w 0xbdc1fa4b379092 0x128c5884b398ca6 0x2ce61d88b389677 0x23459ec8c906d1))) (q (q (w 0x146410e853a967f 0x2c1e17d8b069683 0x2baa5a1c68d0921 0x2ec11a4aeb9666) (w 0xcdc2224b45848e 0x11c41b44b478682 0xec45a384169693 0x2d2e19d82ba968f)) (q (w 0x28625a6c59d0ea1 0x28d406e8421167e 0xac432b4b4f9512 0x22f456980ad0c76) (w 0x215c32d80db11c2 0x93450e40db891a 0x11441b485c50a22 0x2cdc3a782c101b6)))))) (q (q (q (q (q (w 0xc0458186d10b22 0x284c3a48b3f0866 0x1d0c2798b4f0e8e 0x1d2c29e83490e1a) (w 0x28d406e856307fa 0x64c11a40db9512 0x105c5a38b48943b 0x36e06d8a529607)) (q (w 0x22f412e8a6d07d1 0x29b6151861d0c1e 0x2ac653582731561 0x26a1e0c3c1032d) (w 0x14345914b3780d2 0xa8a591c5330a72 0x98c1408aeb112a 0x14940ac8b42912b))) (q (q (w 0x170c23a85030de2 0x28643a088950b8a 0x164c4e9874b06d6 0x36c2b1858f099a) (w 0x225606e8a351512 0x294a5a1c5170b85 0x13945098749167e 0x2a2406d85630b1e)) (q (w 0xda25a3c0dd146a 0x23245a4c2bb0a2a 0x2d1c3a94b4f8756 0x7e45474895912a) (w 0x225422883690b8a 0x28d42b189d30b26 0x36e06e8a8901b6 0x2af2395c72b0a9d)))) (q (q (q (w 0x22bc22748958946 0xbf40d28494915f 0x199c21685630b1e 0x28d406d80dd1512) (w 0x376500874081b7 0x10ac15d830f06b6 0xb5426041a58866 0xd6417a8a2a8ccf)) (q (w 0x2a3e1e7885c9403 0xaea55ec30d15d9 0xe844574b47861e 0xd6451882bd07ce) (w 0x2d460f781da915f 0x218616b886107f1 0x2d4e15b856f1359 0x23d25aac3d30575))) (q (q (w 0xd7a041c08300fe 0x93414e4b5792c6 0x2cd62048b3496b3 0x2ac457585110b85) (w 0x2bae06e835c9563 0x21725adc14906bd 0x29f25aec3dd07a6 0xae455e4a7d8812)) (q (w 0x2d7e17e858e957b 0x2a564648a950575 0x2a725b0c46f0895 0x1d525b1c2bb0a1e) (w 0x19341fc4a7394e6 0x2d9602b835a8c9b 0x2a3a5b3c31d0a02 0xc3c5894a8f87ae))))) (q (q (q (q (w 0x21741d989629627 0x112c05e8a8696d3 0x21b2543c31910ba 0xe8405e83e712c6) (w 0x21b618c885d0896 0xd745b5c0250351 0x123a5b6c1c305aa 0x108c326469b8d36)) (q (w 0x1b441ac830d0636 0xadc242464d946e 0x134c0ce84b896df 0x2dc6164865289a7) (w 0x23d432983af0575 0x2b2a5b9c2d90596 0x2b3c04682bb061e 0x163a5bac4a3112a))) (q (q (w 0x28642b18b031672 0x22bc4158b5e9673 0x1d2459f831910da 0x22f459c87471426) (w 0x36c3a285630cb6 0x164c4e98ab0915f 0x28dc1b086d1034a 0x1d14457848f091a)) (q (w 0x696529856301b6 0x28d2457c3351301 0x2a243a58757034a 0x2bd45728488834b) (w 0x28cc22782b5056e 0xec418c865310ba 0x167c3a48b4d1563 0x2a243ac80db0e8a)))) (q (q (q (w 0x2bd61db808295cb 0xb2c42482fd06b1 0x128c18c89fb15be 0x36c3a28a531673) (w 0x2d7e05d8448967f 0x28d45098b3f0e91 0x28bc0f24b3f9512 0x28942798319057a)) (q (w 0x15642a7849f094a 0x19744188841109e 0x14f4386874d0cb6 0x108a512c74f0ea6) (w 0x23241ad8a83061a 0x193435782c9010a 0x28dc1b083770da2 0x1d4c512848f091a))) (q (q (w 0x284c3a483b10b5e 0x17ea326c0db0e8a 0x6dc25c85cf04b2 0x149429584f50a0a) (w 0x133c386874d03ca 0xd7404186ae836f 0xb0c0db836106ee 0xfa41f38243057a)) (q (w 0xe841db884f0b0a 0x22f441888fd1082 0x196c32f865d144a 0x133c29e80db0e8a) (w 0x1d420dbc7530e9e 0x1cfc18c81e58b56 0xddc357808506b6 0x1d140db848d06c2))))))))) (q (q (q (q (q (q (q (q (w 0x1d1c2d7875301b6 0x2cfc50987490c9a 0x2a243a581a5146a 0x6de17b8358834b) (w 0x23d4121c31d06b5 0x15942a742598106 0x13d65b883f48587 0x1d143a38ab1144d)) (q (w 0x14163ac8a8901b6 0xe0c1ae82cd04b1 0x39c08242598106 0x1cac1e883688bf7) (w 0x2dd459c89dd011a 0x19362b184e10946 0xbf41ac83191431 0x1d1432689ad05ee))) (q (q (w 0x28d42b1858f01b6 0x1d5c0d283fd1512 0x101c282464d94a6 0x2d343a581a50c9a) (w 0xc3c41e45058eb2 0x13d41d88a188e1b 0xb123a6c0db0e8a 0x2a0a00dc4b90036)) (q (w 0x1d44356882312a6 0x2404282874d058b 0x6941fe864d0af6 0x2a243a580db0e8a) (w 0x229419b8532834b 0xd62282c37b09b6 0x2d34187865307de 0x1d1420b842106f6)))) (q (q (q (w 0xf3c329464d81b6 0x2c4c16582bb0d5b 0x1d443a6c4a31092 0x36c3a284db0b3a) (w 0x1d3e3ac81a51512 0x24ba3a9c30f06b1 0x2a3c500883d86f6 0x167c3a887490632)) (q (w 0x2a24326874f0b3a 0x1d6406d8745034a 0xdec430868a8c9b 0xea404682bb09fe) (w 0x2612345c4f5076a 0x27fc27a474f8702 0xed41fb47518eb2 0x2a243a88b4c925f))) (q (q (w 0x19343ac80db0e8a 0x254e26d8b3a8ea3 0x2c8a344c2b50d11 0x26162c785970ace) (w 0x13944ffcadf144d 0x284e4a98689130a 0x1594325c6250c95 0x1abc15d86650c9e)) (q (w 0xe241bd8381091a 0x36c3a28a1306c2 0x289e1d5854e944b 0x19343a88a251699) (w 0x1d640d28a890e96 0x139418e868a8c9b 0xed4430898511ea 0x13d41d4883d09ea))))) (q (q (q (q (w 0x1d5c1fe8b4d0ea3 0x26163ac80db0e8a 0x2d3406d8a130e89 0x1d5c1fe89850eb2) (w 0x12443258664930b 0x1abc15d864f0aca 0xd841c4837b0702 0x1d6432683fd130a)) (q (w 0x36c3a28a890e96 0x170a325c1a50eae 0x145451b853715d2 0x109420b86d106f6) (w 0x26e415d464d87fa 0x19924c2c509104a 0x28dc59a8741107e 0x164410386d104c6))) (q (q (w 0x20fe27288fb0866 0x1644509c1c50a71 0x9242528a6b09b6 0x17142a9854f0a2e) (w 0xaec1eb83cf1372 0x158c1fe8aa5130a 0x16441318aa8944b 0x193c29682810c4a)) (q (w 0x1abc1b485c50cca 0xd841c4882b091a 0x19343a3883f144a 0x36c3a2856307fa) (w 0xb163a882c48c9b 0x194a3a8c0db0e8a 0x153a41fc94907a2 0x20fc2528327169e)))) (q (q (q (w 0x2a9451582bb14ea 0x12944e24a258ac6 0x285415d8369107e 0x163c27280f706f6) (w 0x1d445124a2f8ac6 0x158c2c784e501ee 0x36c3a2864d145e 0x14dc0f885c28ea3)) (q (w 0x1b441398a6b0a2e 0x1d4416287470812 0x19342c989d3145e 0x1d2c3ab864b0ac6) (w 0x36c3a281a51512 0x23d401284ca858b 0xb542f788a48c97 0xaec1d486528bdf))) (q (q (w 0x1d46566873c8c9b 0x1d5e15a82b90869 0x36c3a2843d14b1 0x112405d8a8c944b) (w 0x2be4512874911d6 0xf5c1e7854f0aa6 0x15ec06d874507b2 0x28944388434944b)) (q (w 0x1d5c3a381a51512 0x22f4162857b15ca 0xff43a5848f0cb6 0x36c525874490e3) (w 0x21c45008b4d0eb2 0x2b943ac80db0e8a 0xf3c180843490e3 0x20a3a6caf90e9a)))))) (q (q (q (q (q (w 0x12fc1ae8a5716be 0xf5c1e785530a9e 0x2c1c21a408387b2 0x147c32786af0106) (w 0x20e3ab874b0e9a 0x2baa356c6ad0869 0xf3c352474d85ea 0x1d3421a86ad07b2)) (q (w 0x36c3a288710106 0x15ec0d28a890e96 0xff43308ae5058a 0x36c3a281a50e96) (w 0x1932041c759058a 0xd62330c68b061e 0xb24430835d0cf2 0x13d41da86610702))) (q (q (w 0x1d6406d8745169a 0xebc325835c89eb 0x2c4c5b382bb16e6 0x192e27786530946) (w 0xdec4ff4653811a 0x15ec06d87450ca6 0x189450d87588ca7 0x1cda330c48f0cca)) (q (w 0x154a329c7590ca6 0x240433046798ab2 0x17ea27ac4f50af6 0x143410f8a6b0196) (w 0x2bac17b8ac110fa 0xe0415b8259000e 0x1b4401f8903029a 0x32e32786af146e)))) (q (q (q (w 0x21ec1ae8af514ad 0x32c28f84a505ee 0x1abc368803f1206 0xadc15a864f146e) (w 0x20c32984f50702 0x1d140d28a890e96 0x20e162857b01b6 0x32e06d8a710e89)) (q (w 0x14542528acf0575 0x32c16a84ef011a 0x2362bd80db0e8a 0x108c06c87510da1) (w 0x12941148a4913f2 0xea456786170aa6 0xaec32686650ad2 0x2341b0837b0922))) (q (q (w 0x192a046c0db0e8a 0x27ac55240cb8a12 0x9662bd89010a2a 0x11242a980bb12c5) (w 0xd7452b83ab1192 0x171227ac2bb0ad2 0x2b6414086f10902 0x14e4103873f054a)) (q (w 0xe842a784a5097e 0x15a427a82bd07ce 0x1d0406582590576 0x18943a380db0e8a) (w 0x210432d88bd0cca 0x234480848f0cba 0x20fc529408d8af6 0x2341bd82bb0ad2))))) (q (q (q (q (w 0x792046c0db0e8a 0x1cfc35783890196 0x1d142bd808d0c9e 0xec452b408d81b6) (w 0x5241fc89d5130a 0xe0415a82c906ba 0x32e06d8745011a 0x294c3a0892d0bf9)) (q (w 0x15ec480808d0702 0x32e06d87450196 0x294a0f2c38115d5 0x32c0f282f7110a) (w 0xb14041808d0702 0x1d2c06d8745034a 0xcd44ce40839512 0x32e3468492811b))) (q (q (w 0x2da41af41a58a4a 0x196c45e886c83cb 0x2a1c1b0874b0926 0x36c3a2808308a2) (w 0xb161d6844884b3 0x18a41d6c4db1619 0x4561db811489eb 0x1d6422583191699)) (q (w 0x1bc408980db0e8a 0x1d6422984610e92 0x147e04184510e96 0x29222fdc3cf0779) (w 0x17f616a83f90172 0x192e05e80b513f1 0x13041fc81c31575 0x1304180885e8c9b)))) (q (q (q (w 0x194e50784928c9f 0x165a330c2b91615 0x1a96271868b84ea 0x20c228831903c9) (w 0x79606d874505aa 0x2d5a356c97f0351 0xe9c1d982bb061a 0x70c17e82d50d5a)) (q (w 0x12a433384cb16da 0x1d1453982d503ca 0x2a4448041e581b6 0xc6412c8aed07fa) (w 0x1d1404184510e96 0x1d1c28f8a7301b6 0xb2c58d41e583ca 0x1d540f28a928ccf))) (q (q (w 0x114418c8b2683cb 0x147c53980db0e8a 0x79604181e5094e 0x2a4a356c33d0575) (w 0x25220f2c75503ca 0x6c25b46af8a8e 0x27e43258a508037 0x23d407983fa8c97)) (q (w 0x155c21d80bb0592 0x108c32584a5159e 0x23ac224885d061a 0x2a0c1d88b03088a) (w 0x147c0f2808308a2 0x192e06d87451432 0x192c3a3825914a5 0x1a3429542599432))))))) (q (q (q (q (q (q (w 0x1cfe1bb89bf0e6f 0xa723a0c2cd06b9 0x1714599827303f2 0xda44e985930da2) (w 0xff448084090ac6 0x79432582590e8e 0x20c228874b0a3e 0x9662118abe83cb)) (q (w 0x23d228fc10f0295 0x2c1422580e70636 0x1b440a681130296 0x286406d8745146e) (w 0x1d2c0f2808308a2 0x1d143a581e501ba 0x79456b86f101b6 0xb241fa40838e96))) (q (q (w 0x22a45b140dd8762 0xbd44128a5683cb 0x16e42c7464b856a 0x11a45438a528de3) (w 0x2a2c1bf8a351432 0x20e06d87450106 0x22a206dc5710b25 0x1d2624e849b085a)) (q (w 0x1d2e15d83410a65 0x145429985870b81 0xce619c80708e9b 0x5f23a8c4a310bd) (w 0x1c4a3acc0290172 0x16843ad483f821e 0x21c620f83f890db 0x140247ac2710ee1)))) (q (q (q (w 0xf3c43249018946 0xb5c481c3f910cb 0x44441f42d7931e 0x104c1388af6907f) (w 0x9bc14782a2925b 0x82410685ce84df 0x11f423c82ba8413 0x3c0068712851f)) (q (w 0x57c3ae49638012 0xf641e7854e933b 0xee24fcc4a313d7 0x9242e249ff879e) (w 0x25f61eb897c941f 0x286622580bd0889 0xc9a50dc3cf14c1 0x238c1a64a258666))) (q (q (w 0x2840e389ee945f 0x133c53349ef813a 0x215425d4a358422 0x7d42e348558b0a) (w 0x128c53d4a3783e2 0xc0415d4a4b9596 0x128c4fc8b1d14a3 0x29660f8853694a7)) (q (w 0x1a4c11885a10ac1 0x1492305c23f0c16 0x190c1b2834b065a 0xd9641886850ce6) (w 0xd62349c8c90891 0x1d641fc4a618702 0x66442d4a6787ea 0x29ae26084cb099a))))) (q (q (q (q (w 0xe6a303c6070405 0x22d41534a718666 0x29ce0798724916b 0x2d2a53ac0b70301) (w 0x29ee227844b07a2 0x2a0e2ab8b010a9d 0xb7a512ca2506b9 0x2a1e1fd83f705ea)) (q (w 0x155a544c3b10aad 0x2a2e1d8854f0496 0xec454582350aad 0x265e4c389969517) (w 0x1c8245ac2691169 0x6a2546c0f301e2 0x2a4626084cb0386 0x1b7a481c90307f5))) (q (q (w 0x46c4924a9382be 0x24260448908924b 0x2a961fb89d5132d 0xb3c5484aa98766) (w 0x14045a884fa9563 0x1b7407886ce9577 0x2b3616a84ca957f 0xd6c53dc2f314f5)) (q (w 0x11d409a4ad786be 0x2b9616782ba95bf 0x1402574c2d51521 0xd042424aeb8632) (w 0x1aca57ac5c50b86 0x84445a4af78426 0xe7e19d839e95f3 0x293a117c22f04b5)))) (q (q (q (w 0x17fc0ff4a4f8422 0xc0417b83f88bff 0x1874307825a9607 0x2aa608c8aa8960b) (w 0x164c4e9824d04ed 0x9401384ca960f 0x2c6e16783f89617 0x2c8e08984750895)) (q (w 0x2c9e002800b01e9 0x255a599c1a10fd9 0xeac3494957859a 0x136c2614b358576) (w 0x2cfe16588a89673 0x14ca5a5c2690ec9 0x29442c84b4d89ca 0x2fc3518a5190fe))) (q (q (w 0x2d462b185510a9e 0x2d5e2878a5b0b85 0x2d5c35189eb16a1 0x158c2a8854f017e) (w 0x153c05f8a5096a3 0x1402528c9eb0aa2 0xb725abc4fd066e 0x145b38a9107de)) (q (w 0xcf428584ed03b6 0x8d40ca8193056a 0x76a5afc0bf16ae 0x2d7c27d8b63862e) (w 0x8d443f81950b22 0x153c05f8a5116ae 0xdbc2954a518aa2 0x6961b581a496bf)))))) (q (q (q (q (q (w 0x124a599cb330ecd 0x25e2517c36b145e 0x256c04149798626 0x2da6230848e92b7) (w 0x1a8a5b6c50d09f9 0x15442a780bf14a2 0x2dc61b5834c94a3 0x29142ecc5d90c7d)) (q (w 0x243194b738582 0x2438b4b75801a 0x160a5bbc00f001a 0x128c2654b798d36) (w 0x1e6c160879296f7 0x2dfe25184c296fb 0xee25c0c8310971 0x257c2bb4b8387a2))) (q (q (w 0xddc3e145758aea 0x1154385495f86da 0x143447c4b8588a6 0x1f9c20986de970f) (w 0x2e2e4d885389713 0x2e361fb858b0aa5 0x14d25c7c8e10699 0xed45434b918a12)) (q (w 0x1bf423087e8950f 0x158c2e14b85970a 0x2e5602c89749727 0xdc085891f0205) (w 0xd0428e491f81d6 0x215e2048856972f 0x121e15a82b7090d 0x26da22bcb8508ad)))) (q (q (q (w 0x2e5c2e24b85890e 0x2c141504b978b86 0xe341c982ba9733 0x22a446484849737) (w 0x2e761ee8aad0676 0x4e17780130065 0x14d2019c2b90735 0xdac24842ef838a)) (q (w 0x27ac4e28494973f 0x94412385509743 0x84426785269747 0x130417988f6974b) (w 0xd2a5d3c4e90986 0x2522462c3e7118a 0x171a54dc5091536 0x14d25cec5c3173a))) (q (q (w 0x26c424a4ba989b6 0x2eb628485c29757 0xb7a5d7c3950575 0xb7e1de8ab5000e) (w 0x29425d8c2990b89 0xbd44244bb38946 0x13c45864bb58602 0x1c1dc4bb78322)) (q (w 0x18141014bb985ba 0x23fe20688fe8c0b 0x2eee28584dd0575 0xd6a5dec4510b8d) (w 0x103436a4bbf8632 0xbf42784bc18f16 0x101c20686e09787 0x1bac20487f4978b))))) (q (q (q (q (w 0x104c36e4bc5978a 0xae41ce4bc78f9a 0x2f1c3ec4bc9856e 0xc542234bc7978a) (w 0xbdc46c444788ce 0x27dc44b4bcb87ea 0x2dc5804bcd856a 0x27ac1d483f70a9e)) (q (w 0xbdc2cb4b0194aa 0x239425e4bcf87ea 0x2f4e28785c697a3 0x2f563b6836b0ec1) (w 0x12725ebc46b110d 0x15cc15d4bd99316 0x654483833d0b8a 0x171419e89888ae7))) (q (q (w 0x241e17d882b173a 0x22724c4c11315bd 0x25f244ec28702b2 0x3ac389497d8836) (w 0xa742e34adf81ce 0xd161a2806b17b7 0x12825eec16d0935 0xfc450d44a183ea)) (q (w 0xce602983389437 0x28e2009c1b30025 0xe3c5a041b38ad2 0x1bbe00786ee9473) (w 0x2d322a0c5410c15 0x10641f1460b8702 0x192e17d864a87c7 0x2e1a5a0c421179d)))) (q (q (q (w 0x64c48f4b878322 0x28a615a8a28923f 0xf8a1a2c06d0689 0x1c48f43e38902) (w 0x24b60af892c923f 0xd3a1a2c3430689 0x2f3e160836d00ee 0x15e652a85790aa1)) (q (w 0x278a54fc023153d 0x29ba4f1c8490946 0xc6456b4a6f800a 0x1f241b686ca97bf) (w 0x2f8e16084ba97c3 0xc8a5f2c66b032d 0xb044064be78666 0x54c37b4be98f92))) (q (q (w 0x130c57f84f097d7 0x2cd4464882e97db 0x13ec02f81da905f 0x17c5624bef89fa) (w 0x135a562c8dd1596 0x2244ab4aef95de 0x95612a859097e3 0x2fce35f836f0f79)) (q (w 0x2fd627e8b570a41 0x2fde40484cf1039 0x24006800f0cb1 0x1418e85cc97f3) (w 0x1a6e34d858497f7 0x15d628b85751685 0x7f223ec47d1315 0x3c0c1406f80de)))))))) (q (q (q (q (q (q (q (w 0x5f25fec009001a 0xdbc3e24bff801e 0x17c430c4c018d8e 0x13b417e81b68c33) (w 0x300e2678580836f 0x28b2602c3b10a9d 0xbd44c04c078762 0x12e2604c3f707f6)) (q (w 0xb040564c0b899e 0x303618c8a2a815b 0x9b420680df10b5 0x16c02f897490b7) (w 0xf940798abe981f 0x304645582a0957f 0x24006800f0d9d 0x277e4ef85c49827))) (q (q (w 0x3c00680090cc5 0x3c004817e982b 0x34004871c982f 0x6843b0471d801e) (w 0x20d41014c198f7e 0x306e2b18590906b 0x1f12037c1df00dd 0x168c3c241df80ee)) (q (w 0x19c260fc5a7183b 0x3400846718342 0x2dd60078b748023 0x30863b881a11015) (w 0x2a92611c3890a71 0xc044114c258762 0xbec4114c2785ee 0x29d41fb4c2985e6)))) (q (q (q (w 0x30b62ff82a09857 0x14fe2c0853f0971 0x21d425c85591365 0x210444c89770b02) (w 0x30be10882a49367 0x1a52618c22d04c1 0x11d42e2460d8c1a 0x1f6c3e586fb0d2b)) (q (w 0x2594413879e9867 0x30de0e28222986b 0x88a61cc00b0469 0x30ee050809d038e) (w 0x2536134894d149d 0xd3a61ec3d90871 0x5ac4464c3f8582 0x31063128ab2911b))) (q (q (w 0xa82621c2711565 0x11643184c459086 0x1044504445988ba 0x311e03a8bbe9413) (w 0x141a624caff0575 0xc6450c45078662 0x313618c8a309897 0x1fe03f831b06b5)) (q (w 0x13fa627c4db0b21 0x13fa628c50b061e 0x2e6a629c50b0626 0x11e624e849908f2) (w 0xee262ac21b16bd 0x28a262bc55714aa 0x2e6c24e4c5986f2 0x317626f8b9098b7))))) (q (q (q (q (w 0x14a424885031779 0x188431188fd1122 0x24662ac891898bf 0x1252630cac31191) (w 0x66412d4c6386fe 0x319e2728b8a98cb 0x126424d84291735 0x31ae2d587d298d3)) (q (w 0xd6a636c5630b89 0x1f5a1cfc82d073e 0x24ec56b4c6f8b4e 0xc6455d893b8236) (w 0x12f40eb819698e3 0x39400a8019040a 0x8b410485f50bd2 0x96c12f822f0456))) (q (q (w 0x16843bd4c738342 0xd0415d4c758fb6 0x22b263bc53711f6 0x74c0ea819f0336) (w 0x17545f284d298f3 0x250a269c22d115a 0x24b448e850908a2 0x7fc1088c730faa)) (q (w 0x212c30788311082 0x1f4c0d0861d0c3e 0x1f3c38f87cd0b56 0x2b0c4e18b34915b) (w 0x1f5437d85090226 0xa8c103821102b2 0x9fc43a49438542 0x250c30e88ad0c1e)))) (q (q (q (w 0x169c3e987cb0fae 0x1f6446385ab0b5a 0x1d8c0d087930f9a 0x2f965c887d4915b) (w 0x1f545a784e51721 0x306a639c2070422 0x12e44a184cd04c6 0x180442589770c3a)) (q (w 0x9fc2a98c7303fe 0x1d8c0d087cd0452 0x127c2b185ad0f96 0x1f5c2d587d316a2) (w 0x31d43c988ad0b4e 0x2cf2300c77b0e8e 0x1f542848b9109ca 0x2cf2639c2070422))) (q (q (w 0x1b742198b1f0a1e 0x2e64131826911a6 0x1f2c3eb860118e6 0x16ac2d685a70fa6) (w 0x1d8c3bd81a1115a 0x18063c98c750e8e 0x82400a85e901c9 0x7fc102825f123a)) (q (w 0x187c425860f1082 0x15442ac89430c3a 0x8a4115822d04fe 0x1d1c3b1871f0f9e) (w 0x16b43e587cd18ea 0x1f442d587d30946 0x1f6446385a70fae 0x21d43bd87930c02)))))) (q (q (q (q (q (w 0x250c30e860f0ec6 0x16b43e585a70fae 0x231c3ec85ab0fa6 0x1d1c63a87cd0f26) (w 0x15a451340e58ef6 0x3940cc8aff0576 0x1f2c3eb84a313f6 0x16ac2d685a70fa6)) (q (w 0x18043e88c750ef6 0x8b62b7883c81cb 0x1f5c2f4c4a316a1 0x3942d585a70fa6) (w 0x31d43bd86010fa2 0x154448c84c281cb 0x26a443a46018946 0x21d23e6c1a1174a))) (q (q (w 0x2bfc0cc86118c22 0x8443e687d10946 0x142428787d50576 0x17142e385690a06) (w 0x1f4c3e587d708ea 0x16b42d3827b04fa 0x1d1c3b187d90b56 0xa1c37d828118ea)) (q (w 0x1bee3c9877b01ca 0x169c61985630fad 0xa0414386fb0b5a 0x16bc3bd879301ca) (w 0x133c5f240e598ea 0x80c25d8207099a 0x158200cc0150032 0x74c0ff46918d22)))) (q (q (q (w 0x1f3605f82348df7 0x14da456c5690b89 0x1aec1cb891d8a12 0x81c108820f0faa) (w 0x134c00c825e8d77 0x74c425860f1062 0xa84616861d03aa 0x1f3c3d487d30d76)) (q (w 0x180200cc1a10e3e 0x3122269c6bb188a 0x31da300c4a30ad2 0x22a424c471f87ae) (w 0x153c1db82348f9f 0x1f440cc84d29287 0x8a413f8019185a 0x1f4c35d85a70fae))) (q (q (w 0x89c59a40198b56 0x31c457f89fb14a6 0x6640d087d10946 0x16ac3e987470ec6) (w 0x31d423485a70fae 0x3943bd85ad0f96 0x1aec00c8b9889a7 0x184200cc5ab0fa6)) (q (w 0x134c00c827b04fa 0x1aec3b187d9118e 0x1dec2d587d30f26 0x663a38c7501ca) (w 0x13dc4cc82270895 0x645a883690a1e 0x169c3eb85ab0fa6 0x16b43e58c7508d2))))) (q (q (q (q (w 0x13fa00cc0e50ef6 0x2c52072c1e903ea 0x134e29b85390a32 0x134c28cc38f175d) (w 0x94412685c289a7 0x31b41808aac8c23 0xd3235dc8d31836 0xe544ac474780ee)) (q (w 0x180628786008ec7 0x1f2e26e83950a71 0x31a2274c4e90575 0x1dc100417582ea) (w 0x231e2cd87e48fb3 0x308a4d4c20f1279 0xab41f64a2789be 0x85c1534b158552))) (q (q (w 0x186414b421784ce 0x18662cf88c6852f 0x2942463c2c11265 0x2ea22a5c54b0a9a) (w 0x27d22a6c1f903e2 0xafe15f840506ce 0x257c35c836b0d89 0x1fa42d2881e92bf)) (q (w 0x16743f746198c32 0x2e662ce8772966b 0x253e13480df129d 0x16441eb8301086d) (w 0x87c29c4ba58b26 0x24ac47a86d2975f 0x24ac4b686d691eb 0x25b60068c169257)))) (q (q (q (w 0x2f962b882730b25 0x305e2d285a91021 0x196a611c1bd1619 0x87c3774c2d9702) (w 0x16a43f74c33843a 0x1f042d187c4988b 0x83c03b892098d3 0x1b2413586b09243)) (q (w 0xa94151820f18e7 0x28ee1088a3a98eb 0x31de3c880770d69 0x31ee51d868d173d) (w 0x1a365cf868d1409 0x1cde1b58737173d 0x31f65cf889310d5 0x31fe22f845b0c61))) (q (q (w 0xa8c318828d0bad 0x320e13e82009903 0x30fa41ac8350975 0x1fa2302c1a10c0a) (w 0x12b42bf47e98b42 0x6f429a44b18962 0x321e26d8596990b 0x16c62db85b11161)) (q (w 0x4d222ac4550e0d 0x3c00845b780d2 0xa040fe40118012 0x206c2d0878683fb) (w 0x322e2d387c49913 0x4ca2dbc29b0b6d 0x1fa2646c0d10532 0xf8c15d47e98b5a))))))) (q (q (q (q (q (q (w 0x144414d8b9287c7 0x289e10f8a26991f 0x32460ac81610d55 0x2b647088bd0159) (w 0x16125f1c1a117c5 0x4c2649c26b080e 0x9ac3e34c959056 0xa645bb4c978ec2)) (q (w 0x56437c4c998536 0xa7c0fb81308df3 0x32762d387749937 0x72464fc1e912d9) (w 0x2ddc2d58c149943 0x1e242d588109947 0x16ac3e04ca5983e 0x16ac40947c18ef2))) (q (q (w 0x16a43f34ca78f16 0x6a45f64ca99026 0x315e3778c569957 0x1e32656c5a10f09) (w 0x1daa657c5ab0b3a 0x203a658c75b0b56 0x1e1a659c78703ae 0x1fa444d4af795ee)) (q (w 0x2ddc2d0873a9137 0x32de2d0881e996b 0x166c3c44cb98b4e 0x1e7a65cccb90f1a) (w 0x1e2265dc6e702be 0x1f9265ec5a50b5a 0x32fe65e877d0b4e 0x330636f85ad0da9)))) (q (q (q (w 0x330e3b285ad0eb5 0x315e0078bfd18ad 0x1f1a662c2c1100d 0x1e2a663c6db0826) (w 0x7bc5654cc98826 0x332436a4ccb9202 0x1bb420487da9993 0x331c1b5883a999b)) (q (w 0x20ee245848f0922 0x4bc09a83df01a9 0x32b66578cac998f 0x236a667c3191575) (w 0x13ac21b4cd18dde 0x334e60d88d313d6 0x203c66ac5ab0f0d 0x33662848bee99af))) (q (q (w 0x20566578cad1029 0x20163c185ab1009 0x2e3a656c3611149 0x336e32d8b8f86da) (w 0x1dea66ec2d507f1 0x245ff4c6b98d6 0x16b43dd4bff801a 0xbd421d4cdf8ef2)) (q (w 0x1b6a21dc3f707f6 0x84c2954ce186d6 0x1b92671c4cf06ee 0x33042d58475165a) (w 0x84c39f4ce58daa 0x339e637877a8e7f 0x1f52674c17f0a01 0x1dea675c6e70812))))) (q (q (q (q (w 0x3092676c6d50812 0xbfc0234cef8236 0x1f1a678c09b0142 0x1b1a679c6c900ee) (w 0x3b455f41df83be 0x2bbe2568aee957f 0x319a2bac1950ae9 0x12bc2834c67856e)) (q (w 0x5e60bc8c788a0f 0xd32269c21d09a5 0xadc0194c7986da 0x7be0f7896c8067) (w 0x33d63c182c10ef1 0x1aca67bc5591685 0x33ee3638cf98b4e 0x1ba467ec5a70da9))) (q (q (w 0x1b942d586d499ff 0x1acc2d686bc9a03 0x32cc10986c29a07 0x214c21c4cb383ae) (w 0x214e4da839d093a 0x2bc24dacbc10ef5 0x126a5e0c4990852 0x1ea2460c8a91182)) (q (w 0x10343724b15962a 0x11a424d47d38fa6 0x1dec203877e9a0b 0x1fdc20387da8ef7) (w 0x1e2c34d877e8fb7 0x2e14614849c8d37 0x262c46c4b858836 0x1112683c3b10e1e)))) (q (q (q (w 0x262c48b4d098762 0x1f7a48bc38d1736 0x2dd2685c7830b5a 0x1e0a686cb770b4e) (w 0x34464048d0f8b4e 0x344e3bf85a70fe5 0x1e1a68ac0751271 0x346640b8d178b4e)) (q (w 0x20643ea84070fe1 0x34762d3878a9a37 0x31bc3bd4d1f903a 0x31be6898d1f080e) (w 0x1f4a690c77b0f15 0x1f4e4da8ca70b56 0x1dfc691c5ab0fdd 0x349e05a817e9a4b))) (q (q (w 0x2fd2694c31f12e9 0x57435a4bf582fe 0x1dd40af86d482bb 0x34b62d487949a57) (w 0xa922e4c5030b91 0x9c466045ff8bfe 0x11442ae4d2f946a 0x1576227844b0742)) (q (w 0x1de2065c0cb0a55 0x57436b4c8b9916 0x1c5c2d6872082bb 0x3240b781029a63) (w 0x34ce1d4855282df 0x34d63ba85ad0f29 0x112269bc5a70ef1 0x16b43f14d3988ea)))))) (q (q (q (q (q (w 0x2d9269ec7871a77 0x101c3eb4b6580be 0x1cce39982ba9a7f 0x33644a081eb0ae9) (w 0xad419b84ee9a83 0xa726a1ca5706b2 0x64c0c8838f07c6 0x14dc47c8ac31a06)) (q (w 0x23546608207041e 0x20cc2848d35125a 0x33621c7c2811136 0x31821f1c94103d6) (w 0x92c5074c618b7e 0x283e5be87908497 0x35160c6818b1945 0x33d26a3c83d06b1))) (q (q (w 0x1bda67acbe90b42 0x1732230c7a508c2 0x155a6a4c05d00aa 0x1f2205ec0bb017a) (w 0x57c3544d4b8b42 0x2c0c4424d4d82c2 0x5643244d4f8e66 0x1bdc0ab86b49aa3)) (q (w 0xe2403f4d539922 0x277c14e85c480ff 0x2aec16c84a69aab 0x355e00283191272) (w 0x356615a850f1485 0x1252699c5691a65 0xea44b84d5b9152 0x11124b8c37906fe)))) (q (q (q (w 0xf540824d5d862a 0xb1608c82c49abf 0x2bb22fcc11b0bf1 0x112a6b0c2b9066e) (w 0x22aa6b1c31b12f6 0x90a455c86b0422 0x60c5664243810e 0x17f616a85fd14ce)) (q (w 0x262a566cd5d13c1 0x106c0f24d5d861a 0x229418e85fc9acb 0xcd42f74d6790c2) (w 0x2d940ed45ef914a 0x40446984869ad3 0xa543c6410182e2 0x35ae0aa86a8890f))) (q (q (w 0x7944c583b10e1d 0x56c3554d6d882a 0x3c44974d6f82a2 0x35ae6b586cc925f) (w 0x60a5fac18d17e9 0x2fb26b8c4a51212 0x24246b9c17d0316 0x2c0a6bac9090306)) (q (w 0x60c5fa4d778282 0x2b6e08d8ada97eb 0x28c6bcc1f300e5 0x50c5df4d7b813a) (w 0x2b9657288229afb 0x164c4e989ab0aa1 0x1de462a87869aff 0x262c4514c558d66))))) (q (q (q (q (w 0x360e08d86329b03 0x3526c2c33d06d1 0x93c06b4d878166 0x35aa6c4c1050216) (w 0x54437a4d6b9ade 0x24ac3ae4d6f8daa 0x9c01183f89b17 0x1e440b086b89b1b)) (q (w 0x5843ca4d8f8f7a 0x2a4c3ca4d918d7a 0x364e0798a749527 0x2482535c26d14d5) (w 0x12426cac6bd03ae 0xdb403b8cdb99b6 0x1b840ad86be9b2f 0x1d1c3654d4d9a9a))) (q (q (w 0x1cba3a3c7c917c2 0xd04277472f8676 0x3943974d998676 0x2dc43f4d9b866a) (w 0x367e10880829b3b 0x2a0a6d0c1db09fd 0xbcc12c4da3925e 0xe4c5114da5911a)) (q (w 0x3be16880ee9447 0xaea6d3c33b0a65 0x27641a08acf1562 0x2cc2558c6a70946) (w 0x2b0a6bbcb091aee 0x2b3c2424da98a12 0x36ae35384a30682 0xdbc24e816d1a05)))) (q (q (q (w 0x8441388a9706c2 0x1f8c04186df099e 0x2ac46bb8da50fbe 0x11dc23d88a90f76) (w 0x1f9c3ca87dd1136 0x2dba3efc8330b5a 0x2e7c3f14b6f856a 0x188c07688911a9e)) (q (w 0x9ac49682a30dbe 0x1e5437e8765050e 0x11442d687bb0fce 0x23641e884850676) (w 0x226c4198dab16de 0x2923b2c7df0916 0x42c094890f186e 0x9645c4838e8253))) (q (q (w 0x260c56086810106 0x20a1c7c7e70a12 0xe3c3f18b8998fa 0x337c66187e704d6) (w 0x2ac45568d350b5a 0x120c3ef883308a2 0x1af21c7c89b0eca 0x127437e8b9b02aa)) (q (w 0x1e543ee847708fe 0x226c1c7814d0b5a 0x1e540ac86fc8d7b 0x1d9635e838f0b5a) (w 0x87c0868d4d02b9 0xa6c5fe81c5038e 0x36a434082990256 0x142442882bb1306)))))))))) (q (q (q (q (q (w 0x1204241848b029a 0x1f7e10882a08257 0xfc43c81290209 0x16b45498d9101da) (w 0x1af43b2812b155a 0xe3c0a688331136 0x1d240808d7e8253 0x138417e8b03094a)) (q (w 0x4062b1858f1152 0xfe412680ed04ed 0x236c69984bf15ea 0x274c2c788d310fe) (w 0x15421c7c92f0ac6 0x24bc1c784a510fe 0x4a408088d30ac6 0xed443f41019136))) (q (q (w 0x13842528bcb0aa2 0x163c4698101155a 0x40644d81290ac6 0xbf458181410e91) (w 0x158c2c788a9071f 0x934482829c8d7b 0x1af45b78af5011a 0x1af61e888d30ac6)) (q (w 0x1e5c3f88bf3152d 0x34d454b89d68ecb 0x1e5a3b2c76512be 0x1d940aecd4d02ba) (w 0x4440978065186a 0x9dc0c18299049e 0x3cc041814116a2 0x2c0c1da826304b2)))) (q (q (q (w 0x120c55684e505ee 0x17a45e586bd08fe 0x13344e988d30202 0x226c09485630b1e) (w 0xb3c3268afe8203 0x260c15d41298946 0x22a20a0c5090d02 0x1be43c8464d8836)) (q (w 0x2dbc6d58d988d03 0x193424288330d7b 0x1be644d810107ae 0x1be424189851065) (w 0x1e7a37cc1011136 0x367c56c476590de 0x1e543ee86fd0fc6 0x226c228864d0b5a))) (q (q (w 0x21be37c810107fa 0x2a4c36f82711711 0x1e543ee87e30846 0x120c2d687bb0fce) (w 0x114437c886f08fe 0xa9a37cc1011136 0x120c35e486f91ea 0xdac65d492f930a)) (q (w 0x18945a58ab29527 0x11443ca848f0cca 0xf5c57a828107fa 0x1bf40a9889b0ac6) (w 0x16b43ee84250dbe 0x2ab408086f9083a 0x40437c84211136 0x1be643489ac8203))))) (q (q (q (w 0x21a610e821f16ed 0x26ca56cc49f1575 0xf5c46c49b384d6 0x6843b64b4b87a2) (w 0x9a463e4cbb900e 0xf744d64d4f82be 0x1e142d4877c9b23 0x31545118d6e9b4b)) (q (w 0x26cc30f8687054e 0x35dc3c384cf0422 0x20c09487830342 0x1dd43ad878b04d6) (w 0x158c1c7858e8253 0x193445484770252 0x40444d8da508fe 0xa041348c408253))) (w 0x123c57a86d50cca 0x11441fe83d7084a 0xe3e3bf86f502b2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,810742502202146832),(9,1188999232510689289),(11,827042477460455760500823244872),(12,1753174),(13,886463599420017561080559157320),(25,1008923428546789520),(55,4787228084062333346866659438231690),(63,1085487920612253835),(65,46),(70,121510196502728),(86,562165413741641321675455296180960576946210),(94,133605830647955),(101,34155991763778153507848224),(109,1139547609419415733),(110,8966104026902922125513),(114,129206173704365),(119,968386083560824967),(123,1121530463808970968),(128,8966113035201688485947),(138,1094495670428213395),(148,8966131051249666810062),(149,2821375062122531266103595366654162522285547553),(160,42041764588989783207700376048128065724),(174,123155504037921),(183,55616380669045303061651592),(186,123709823328401),(188,247607957310063223079140941863),(190,91819019944070),(191,94018043199622),(192,98416089710726),(193,124804368777350),(196,14905419600110310195234),(197,92918531571846),(198,95117554827398),(199,99515601338502),(203,194621209395299),(210,34156139369260888915304480),(212,11275657350),(213,15436415143),(217,1139544312226996437),(218,7302553858654636807934968194465862),(219,8855486620551492485288),(237,11544125578),(238,15704883371),(239,8929151952371149299727),(242,76473708765686172778922184),(247,130304208887976),(254,8707655931444491026493),(260,117269494144196338226946082),(267,11806208971389213605905),(274,16107577488),(275,123709823844507),(278,9335174032310597722319),(279,11437499272096421175334),(280,11289920815357093109778),(282,12081062034),(283,16241819827),(289,129206576603275),(293,139102986346675),(298,1121523863249158325),(300,118211191816345),(311,11806479223652350337056),(324,11806479192865622065184),(325,702630265642000443),(327,123709890822301),(331,2515266397298923014271456770277404),(345,14794739153262386675778),(351,3579060206902842753046),(353,1121529913046376658),(354,120960977641619),(355,12027736550504451858438),(363,968387729405624455),(367,4908912642396202648349303235002568),(375,1085497268139139241),(389,12175328519691929477130),(412,111611974123661),(418,1139523417747366029),(434,13245271208861257801798),(436,1139547611231781084),(441,2515308503280075497729613917339700),(446,116562259992721),(447,123709286916303),(455,2821383229397574760540421808502465766017679415),(463,72543814313632103021019278),(466,12470512453668838203410),(470,1121528813870399656),(480,282282369181081207639739269186),(497,1139543212648317117),(523,136903762043084),(529,119311441690777),(541,74961665925842512922214550),(547,8302021236950171861131),(554,8928926755895965884507),(555,1135030266030686301),(556,123315045737123898500644930),(560,1134992874514653248),(561,2515266406971510306941989988876316),(567,121510733349021),(572,1013428674152865937),(574,1013431426757615773),(579,1134942844319383581),(587,13208413754460270772294),(592,130307833077937),(594,15705358563),(595,16242229475),(596,16242262243),(597,1090000867430719627),(600,206716307021912),(610,1040455772025438313),(617,1121528812594897041),(618,2271889873848535090615370251567138),(619,13282196222757367775272),(620,13282196226605859799080),(628,1085495617529675945),(631,9150670557827942711496),(634,1121528813870399704),(642,9187564043225576104141),(643,307042076882487431396084695084),(652,132505379938449),(655,720662262109593742),(663,1544791853705740358),(671,931039112868091513011654033446),(672,1819518576525467666),(677,1121529913650340019),(678,1121528813870096557),(686,542278793642921171429886263318),(688,13724936101522781667380),(697,72544293924475519219761333),(698,9335169527061702738093),(700,9298276039463032750258),(702,1020099166546597742856454406176),(728,37783396393906147640672288),(731,76472675437228434505547921),(740,1139544860908814445),(741,14351864145614343323654),(742,8486466158039661658246),(743,14315123789751604543522),(744,2312442300355490579888528234397714),(745,14942159955973048975366),(746,15089733908562725388294),(747,15089887040847405711394),(748,1508763056686546982),(749,3023169),(750,1932159145617358880),(751,3547439),(752,3350793),(753,3481873),(754,3547409),(756,1139547611231772903),(757,3514649),(758,3547417),(759,70730683838633239379574991),(760,14794739135668052885538),(761,2515288693821595256373964144181282),(762,3187043),(763,3187015),(764,120960977592459),(765,1089990971155439762),(766,8523368657784717525126),(767,19647258394225192691089440),(768,76473598089726430331855014),(769,3481903),(770,255041945181199821217651351566),(771,34155991687194967395319822),(773,1121528814205788361),(774,3055923),(775,3383607),(776,139104060121269),(779,3547447),(780,16913416410),(781,1035908187906162790),(786,3547457),(787,1085496717980950733),(788,1121523315976634537),(789,879038377109672928293121785926),(790,3318099),(791,14942313105852063088706),(792,15052993570294320398402),(793,1089951383434608754),(794,3187019),(796,1080944184179867760),(798,15237519564973598654534),(800,3481935),(801,3514703),(803,3187027),(804,702641815480746012),(805,9335137988668561154249),(807,9150666051479267909830),(809,36574286156395326617550880),(811,827043686533867342118183862342),(812,1116972981198831736),(816,9335169527061703000269),(817,1053922586415644778),(819,1121523315976560841),(822,2941281),(823,2941263),(824,31435871654542306642878486),(828,133604757094517),(831,11142297321521979711530),(832,927827291655487521),(833,1013428677374484683),(836,8671005660219488985293),(837,1121523865060974745),(838,34156139369260889183739936),(840,14757953769650516557876),(841,1139531116342476954),(842,1139544860841705629),(843,111229477380744083554574439),(845,614085963168784182463458377760),(846,114363102478481),(849,1121530462130823314),(850,1121523315305160857),(851,73450951463264434129682638),(854,130306356682952),(855,76473524293741836190318803),(861,9335174031207529119901),(862,2821381868102298412940850185595832734234288284),(871,684627416971264024),(887,98968060395688),(888,9335174027911947329752),(892,41377150588621748051389470325377417416),(893,11142099159290017587238),(902,1058459725644046478),(903,1058469622188753101),(905,80273610948662),(907,80273610948666),(909,118207634554944),(910,927840490828922958),(911,1085489020795486384),(912,981864992377716826),(914,1008886590141939808),(915,11806208973589243494429),(917,9003105606939157643476),(919,132505983885488),(921,76473708761179823500034248),(923,34155991763780352463994912),(925,1135006073687965820),(927,34155991763778151293124625),(928,936862535436583047),(931,827020116169976890161529176111),(932,1139547610023592096),(933,8892375600151817486536),(934,76473745654662473696542925),(935,1085485721589465289),(936,74962367014719950362837190),(937,1058460275534569670),(939,1117015867454570701),(940,116009685147786),(945,1085497268072161425),(946,1080949679992578107),(957,1008923972396064826),(992,15705161806),(997,1085494517279621265),(998,14161445043),(999,1139534415280013472),(1001,1117021364810874969),(1004,11142189231282564972561),(1005,9298167937122211668057),(1007,11806425149670160793647),(1012,16913219643),(1026,15705358438),(1034,2064618),(1041,1094495120471548102),(1042,1139543212648243401),(1043,9664602161),(1044,12322934001327489499206),(1045,14832836817),(1046,113813011112078),(1047,9335146996416430424203),(1048,3383655),(1049,1917146),(1050,31435871654537908059422734),(1051,9150621011627119288416),(1052,2810177),(1053,871584749913088801011032358944),(1054,132505379938511),(1055,86322065752118),(1056,3449209),(1057,3088705),(1058,36574286156377732283760672),(1059,1612413468148555846),(1060,1094503917638443206),(1061,3383599),(1062,36574286124865180886564896),(1063,13872496542763753201752),(1064,8707921672962785788108),(1065,5030631860934444735308793803636880),(1066,36573843430029008950460454),(1067,29319845718421472788291606),(1068,3481959),(1069,4464580488031405129753),(1070,1058466873409683663),(1071,9150666051479267770566),(1072,972895730972352647),(1073,119311240405195),(1074,977397131509285006),(1075,3023183),(1076,1085466478122246202),(1077,11806425149669892284448),(1078,1024054),(1079,11807033183448947097632),(1080,1013428126947156118),(1081,1785963),(1082,11437526296992653131814),(1083,309519164374091654748703113254),(1084,118211527385238),(1085,9298276039463033012434),(1086,72846340956976084891861126),(1087,12416606354),(1088,139104596893867),(1089,995363693812990016),(1090,1139543212648366288),(1091,1013430877135569050),(1092,1121523864993988761),(1093,1139547611231568050),(1094,123709018415257),(1095,1121530463808848073),(1096,3514721),(1097,2892097),(1098,9187573052624927908041),(1099,1085491219751575712),(1100,3449143),(1101,2064602),(1102,29319845686888028321480733),(1103,1134987379708313724),(1104,80273610948672),(1105,1139534415280070816),(1106,1040449725382910154),(1107,1139534414675706009),(1108,139103322218696),(1109,34154552733070276633559054),(1110,1139544311153205436),(1111,121510599155912),(1112,36574286084320138514333728),(1113,1400655221998616608),(1114,19647073926779507122053142),(1115,2810167),(1116,76472860111866094232944800),(1117,3449175),(1118,3383639),(1119,3088727),(1120,626472622208456084261025775776),(1121,136355885326525),(1122,26599578134329822517215302),(1123,108202661326189092844003375),(1124,139103053766856),(1125,1117015867252219958),(1126,2892119),(1127,136354475016249),(1128,14315123807345938333762),(1129,1139547611231617208),(1130,29319845722916825407553568),(1131,80273946034240),(1132,8486475169637500305608),(1133,1139547611231699122),(1134,1094504467595583658),(1135,19647258394225192422604814),(1136,3383631),(1137,2892111),(1138,2941271),(1139,1139547611231748312),(1140,1139544312227045589),(1141,990912328639307915),(1142,1134992872366907451),(1143,1035913683047817277),(1144,1089956879381569597),(1145,13208413754460270542886),(1146,136349642924089),(1147,132505111175335),(1148,9150670557827942449320),(1149,132505715417264),(1150,3481969),(1151,4464634531228745654297),(1152,1094503917571096746),(1153,968387732626915470),(1154,129206173802669),(1155,139102785249468),(1156,127007553347719),(1157,11806208971939372072977),(1158,120410080493651),(1159,16644513965),(1160,1035947767102824487),(1161,986406530055766216),(1162,4103505916690493054526937070523963172245274690),(1163,8302003221998886633617),(1164,1693488165703065656),(1165,78620316352528),(1166,1139543212648169648),(1167,6789163015433541066887),(1168,23878683284360327426474001),(1169,936862532081139847),(1170,1008926723457204320),(1171,9298167940976341516444),(1172,1441255788969918496),(1173,136349642858551),(1174,4464548965583463874585),(1175,344406966321081349235943626171366434857166),(1176,13872496542762075086873),(1177,13208332681418425950255),(1178,1103514963975757970),(1179,129207784136843),(1180,1058466322848465038),(1181,8670987648569691422859),(1182,11806461178466844147744),(1183,13872496541113814548536),(1184,1139543212648317098),(1185,9003105606939224473779),(1186,34156139261156903524630560),(1187,8357145114802306061043868258205728),(1188,1139544862318485724),(1189,1139531116342493384),(1190,279794095952431733781381193750),(1191,26296534923593984359268377),(1192,139102985822317),(1193,9187573055923731357912),(1194,139104060407989),(1195,1085481323139809415),(1196,1085497268072218825),(1197,1396172513092231218),(1198,132506722107441),(1199,1080977169931051089),(1200,1085491220020134095),(1201,98967590600758),(1202,1080943079768596527),(1203,113813011087495),(1204,2292179711696996176202508521848911),(1205,123709555343503),(1206,98967590625448),(1207,1040445877025054862),(1208,8966131047950527881366),(1209,1013428127551529110),(1210,1094495120404332698),(1211,3449191),(1212,1058469622188712090),(1213,114363102093451),(1214,1013431426891849943),(1215,118211594215559),(1216,121510599164104),(1217,9335137998014275797193),(1218,1139543212648243404),(1219,120410617782426),(1220,9335038892980258971788),(1221,123709622509772),(1222,103915929870492),(1223,968389382498336903),(1224,123709823778973),(1225,116562259968199),(1226,68010194893611054520688790),(1227,986407629500252314),(1228,136904298930380),(1229,119311240364231),(1230,53329938096153),(1231,123709890977992),(1232,13872496542762007986201),(1233,123709555343511),(1234,101716906614936),(1235,123709823844503),(1236,96718529974000387191210001),(1237,101716839432344),(1238,9187577558973267247304),(1239,1013428677710078103),(1240,132506252378321),(1241,1042418959786412277015595376678),(1242,1117010365533331514),(1243,123709823721632),(1244,139104060383445),(1245,954875282531164297),(1246,977398780709625990),(1247,12987016787981636993041),(1248,1094495120471548054),(1249,1139539913039519898),(1250,133605831188693),(1251,1094498968963555482),(1252,1058466322915647686),(1253,1013430326775750810),(1254,12986944727638752886809),(1255,1139544861244612796),(1256,1121530462063894697),(1257,136905573990569),(1258,118211594494102),(1259,1080982122229792827),(1260,127008090284167),(1261,127007620407462),(1262,1099011915513651410),(1263,139104597278893),(1264,8634067138824709456076),(1265,73450914556265487358607560),(1266,11806479192865420607517),(1267,8855450584058294812829),(1268,1135037413930541228),(1269,133605831155925),(1270,34155733486843123370377230),(1271,62871485144761566481203340),(1272,1121528813870252208),(1273,1544788004408262688),(1274,29319698144468883111936022),(1275,123709622419609),(1276,1094503917571219669),(1277,1139539913509396685),(1278,114363102445713),(1279,981904030141407378),(1280,8486479672687237652682),(1281,29319698112943136233275424),(1282,13577312604388730871887),(1283,623993417178057513059625566343),(1284,12987052816778052313120),(1285,8560329705974331457736),(1286,534854176828936409132123234440),(1287,1035945575864393792),(1288,1950088878576943126),(1289,1085495067505270953),(1290,9187577559523492823249),(1291,9298240006267967611082),(1292,120960977551507),(1293,119861331779735),(1294,12013871250),(1295,123709823844505),(1296,3514711),(1297,1013428676904296593),(1298,70730204160228680669446282),(1299,1085494517682217105),(1300,8486488679886492393677),(1301,8486466158589753508040),(1302,118761685926023),(1303,34155733468823776722681870),(1304,114363102478471),(1305,968389382498762887),(1306,299615645461891771489036132384),(1307,139102986313901),(1308,1085495067303846033),(1309,111225344855148633803726895),(1310,1121520017039089872),(1311,120960977617047),(1312,132506990280809),(1313,1139544861982859464),(1314,100949475365906288218857546),(1315,103915862712458),(1316,1040450275608510671),(1317,76171292834334579537576138),(1318,1121528814205984976),(1319,96718234826095207838384153),(1320,1121530463943221474),(1321,73450914551754191149842636),(1322,133605831123122),(1323,8634058125577939419334),(1324,1085497266528559277),(1325,12685041810),(1326,9335151511563212128460),(1327,8966158070098450620623),(1328,1085481323207401670),(1329,123708816728209),(1330,1445722007819452472),(1331,972895730300936330),(1332,596758433233301074223644999712),(1333,571996609764109550677863374870),(1334,40546382714877364928629657437309501462),(1335,119857237680263),(1336,8265082710607321956496),(1337,8265109701964690702432),(1338,98416425255046),(1339,123709823844509),(1340,454634856505781752285016908601761049657410),(1341,986403230916862106),(1342,12618009843415447429145),(1343,76473450479738995181469900),(1344,849303339624973870246088081440),(1345,133605831098514),(1346,1058466322848006215),(1347,73450730012249808406995078),(1348,1094498968963571890),(1349,1094498968963571858),(1350,981902926401323098),(1351,1058466323519676623),(1352,127008761233542),(1353,8855121755855695503393),(1354,9335174027361318961352),(1355,34155991687204313848217632),(1356,13208337187768711700559),(1357,1139543212648267957),(1358,9335169527061367455956),(1359,118211594018951),(1360,1062978719844114637),(1361,29319845722916825407553565),(1362,986406529988247702),(1363,63475173277808086433841299),(1364,120410952876179),(1365,118761685926041),(1366,139103053611165),(1367,9335169527061367455961),(1368,5132051339615880605609152290152654),(1369,11806353092076122865689),(1370,8929206035155875692742),(1371,1085494518957547718),(1372,8966203116541158547657),(1373,129207784521866),(1374,8929215044004330725581),(1375,118207634554904),(1376,132506990485703),(1377,132506990485680),(1378,1094504467595583665),(1379,2908499),(1380,76171477315286115515269330),(1381,1094504467595583690),(1382,8634067138824709456011),(1383,1139544311555875029),(1384,1504253408134668358),(1385,8296332496021207130562548075782162),(1386,846853145309220565352855535686),(1387,986402131404865678),(1388,129206173384803),(1389,129207382007947),(1390,1058466873409249419),(1391,84122774093878),(1392,120960977617053),(1393,1094503917638443079),(1394,73450766923757856256327884),(1395,62871706699349633019265160),(1396,1040455773166624902),(1397,1058470171944542378),(1398,8929215044004330766538),(1399,297137347494716228791800496162),(1400,1085491220020101280),(1401,76473524293741835720483018),(1402,76473561110659443088392348),(1403,1080943079298834479),(1404,279794095952418218034696757270),(1405,1085491220020125856),(1406,14352192925980401221638),(1407,127008761258150),(1408,133605831139541),(1409,128107534688406),(1410,1445686270402904102),(1411,1121530462130905240),(1412,9335137998014946812064),(1413,127008760782983),(1414,127558852821160),(1415,1139544862318362829),(1416,1121523866068074712),(1417,1085496717980852429),(1418,188030850195478),(1419,11544125595),(1420,1058470171004977307),(1421,1040450275608436886),(1422,8560329705974532849870),(1423,136903761952921),(1424,8892389116998885998797),(1425,139102919409821),(1426,1139539913106604205),(1427,117657945956491),(1428,11806479192865622130720),(1429,1139540462862180509),(1430,1139539913106366621),(1431,9335174030111171870889),(1432,9335137998015416770772),(1433,1035951066040360999),(1434,128657893859424),(1435,53199119357155448965939336),(1436,1121528813870399654),(1437,9187573052624995147992),(1438,9335174031210750632136),(1439,9335092956520846581959),(1440,1121514518809747640),(1441,1139544862318100653),(1442,12416606363),(1443,1058462474557808840),(1444,76473745663681218024734920),(1445,8486497687635838484680),(1446,1121528814205796553),(1447,76473745663681217957617864),(1448,1139547611231772898),(1449,9335174029561080512725),(1450,134704336044232),(1451,129207784546474),(1452,103916265373852),(1453,113813011087511),(1454,1103511116020621519),(1455,13577312602188029493265),(1456,986399382491603098),(1457,1058458625998422187),(1458,114363102224523),(1459,1058470171206344843),(1460,12987070831177165439005),(1461,11275657359),(1462,1085496717980573866),(1463,1008927827197239452),(1464,12322934001327489499150),(1465,279805884750272098667825020966),(1466,1089970077414260850),(1467,98967590600762),(1468,36574286124867380446691360),(1469,1094503917571063974),(1470,1035945567341568064),(1471,1094503917638443174),(1472,1860043827621675046),(1473,995415378779332754),(1474,76171292766769587997114524),(1475,9150670557278186635437),(1476,34155733486838174628380704),(1477,1085495068646342832),(1478,75264598357019869989716118),(1479,15237447497483620065294),(1480,1139543212648366256),(1481,1139547611231781052),(1482,8966104026349072146571),(1483,9335151511563211866284),(1484,16912310326),(1485,123709286916241),(1486,1139540462124204220),(1487,12987016787981905813536),(1488,1094498969366208720),(1489,133605830893749),(1490,75264635291046463315312792),(1491,1085494518957547689),(1492,1121528814205984944),(1493,1085491220020134100),(1494,1139544862318485692),(1495,1085495067505139857),(1496,1139544860908757149),(1497,1121530463943221479),(1498,1094503917571219657),(1499,9150666051479267770541),(1500,65894353330339971014918343),(1501,8892398125847945208020),(1502,139104060145757),(1503,1058466322915647630),(1504,1085491220019675289),(1505,1117024664621293736),(1506,1117015863091470423),(1507,1117015867252736089),(1508,1080981022584717456),(1509,8597218685024632193230),(1510,1085491218744606873),(1511,100949106403997718168330257),(1512,1544791303614152742),(1513,1139539913106628796),(1514,1080977166776803382),(1515,1013430323420307610),(1516,1013428127618662560),(1517,9335115471767452614812),(1518,123709823778961),(1519,1058466322848104590),(1520,9298086833846011830353),(1521,108202698242195238399959087),(1522,1139547609419391129),(1523,981899631557959818),(1524,9298194954321929101383),(1525,702614872478982169),(1526,9150666051479267508390),(1527,129758144512172),(1528,132505044328583),(1529,8265069165717538734161),(1530,9298240006262598221958),(1531,9150675058121249792105),(1532,1116991675178483832),(1533,8671005660219421343883),(1534,124806650757288),(1535,98967590600871),(1536,8929151952371149840465),(1537,13872496542763753201720),(1538,1099011914909573335),(1539,1094495120471548039),(1540,995413729243398294),(1541,13208413754460270772262),(1542,71032878391039350506381512),(1543,1094495120404078731),(1544,19647258430254539801411598),(1545,810742502202212376),(1546,1053941280395296874),(1547,16242262107),(1548,1035941169227751463),(1549,1139547611231748280),(1550,15704416314),(1551,1917043),(1552,1117019159478525991),(1553,1044962122311016615),(1554,1094495120403939478),(1555,1094502817254269129),(1556,1094495120404390089),(1557,7969961829223145488518),(1558,1589827849979445286),(1559,11806425149670160719904),(1560,11437247068317056942099),(1561,1085466478256726161),(1562,131951059410991),(1563,131953811923116),(1564,12081062027),(1565,72543223797119520225738892),(1566,9150688561780017922200),(1567,12322888959833724805134),(1569,11806461196059701379097),(1570,128657893621851),(1571,1058466322915647503),(1572,1040455772965273766),(1573,1058466873409659027),(1574,1058466322915647623),(1575,1121530463808970936),(1576,1085496716705767594),(1577,1085496717511073962),(1579,8966099522201434030248),(1580,8486515704233438339277),(1581,1013428677642551441),(1582,9335137998015349260457),(1583,794833976715789493584905240608),(1584,9335137990317962666160),(1585,1013430876934668495),(1586,1396207697464320050),(1587,1121528813467541680),(1588,133056612122702),(1589,15705227350),(1590,1139547611231649980),(1591,1117025763528982617),(1592,129207784661199),(1593,1116971876787626000),(1594,96723215802784978410266656),(1595,927820692370874383),(1596,12322861933837510909966),(1597,279807093454708262015361998880),(1598,279803768724178326555694850080),(1599,123314123386407213708361757),(1600,29231147898225489307122973059942490050185186770973),(1601,11142108172536653406222),(1602,1085497268139008167),(1603,1121528813870317752),(1604,16913399920),(1605,16242032718),(1606,76472675473257231524511897),(1607,9335174031210683146397),(1608,702640713217089569),(1609,113643491624268673533354039),(1610,65591937173778705698422924),(1611,1117005962520567865),(1612,1139514620849135674),(1613,623988277693590458920372224148),(1614,942144),(1615,98967926169768),(1616,128105185681579),(1617,128654941454504),(1618,1982698),(1619,16644915320),(1620,136355147104376),(1621,9150666051479267508358),(1622,1040449725315760209),(1623,2064491),(1624,1916982),(1625,72544182901655031775617067),(1626,138550546104488),(1627,138554706378811),(1628,2064626),(1629,1080990361922691111),(1630,1982555),(1631,1982682),(1632,14630977560),(1633,1785910),(1634,8855473044873370263623),(1635,465519862336850895076083253388),(1636,1116976276981882938),(1637,1094503917571096749),(1638,9298122867041077305433),(1639,1058470171944542346),(1640,76473745663672969002844328),(1641,5132066197314019215469570044534936),(1642,16107044971),(1643,16108044400),(1644,1139543212648317100),(1645,240188175867049786649616719886),(1646,1040450275608486038),(1647,14631419982),(1648,7600743167640612773912),(1649,111225640025575111036100625),(1650,1139505824017874968),(1651,16242098262),(1652,8670987639219748421766),(1653,8855401009271242760281),(1654,963853889651286074),(1655,1094495120403906699),(1656,435805674616520401644369838214),(1657,9150512881256066572303),(1658,1135033563759697991),(1659,1139543209493766261),(1660,9664618512),(1661,16241524752),(1662,10201489432),(1663,16241590296),(1664,15704719384),(1665,14630912016),(1666,1139534415481405600),(1667,601709891971112877298493800648),(1668,1094495670428688586),(1669,15436824678),(1670,133052987965608),(1671,15435980902),(1672,16242229350),(1673,16242180192),(1674,1058466322848464911),(1675,16107069552),(1676,16242311280),(1677,9150666047630171045977),(1678,16643981427),(1679,16644980856),(1680,1117015867252219962),(1681,128657893621819),(1682,15705309280),(1683,770200758566076550),(1684,8966176086146227060875),(1685,83569393745953),(1686,14630608960),(1687,4421941663942182379446405500887072),(1688,119856566452358),(1689,1139544310817661106),(1690,1785920),(1691,13825368142),(1692,1139531116342124698),(1693,131956025983035),(1694,16107913328),(1695,8929187968523784953945),(1696,9335169527061703123170),(1697,614091105900292572028834799814),(1698,1053941278650220678),(1699,1085484072322023622),(1700,8486466158036507517062),(1701,138552290164795),(1702,1008889889078911009),(1703,279803768724178326555627741209),(1704,47153494035810483368894497),(1705,85771571437601),(1706,1139544860908748956),(1707,8929282597998270988423),(1708,1139544861915750605),(1709,1139534415280079048),(1710,8302021240799134081227),(1711,65289853522512868277403784),(1712,8929291605748087439565),(1713,990912328505090187),(1714,626472622208501127405266198740),(1715,8671010164919097753807),(1716,114363102232747),(1717,702645114417717281),(1718,626472621950201671078523887816),(1719,702645109116059681),(1720,8634098657974585278602),(1721,74962256293718157952106630),(1722,74962256293708266441162890),(1724,918831641232777354),(1725,515044717463179285298995609736),(1726,1058466322915647649),(1727,9187577560622266253464),(1728,9335065929424584671392),(1729,8929210505215767265394),(1730,9335174031209676808397),(1731,954879131560116373),(1732,534854175943384603354314457224),(1733,136349642915897),(1734,118761685377159),(1735,1008919575892967457),(1736,75264487744115471537578184),(1737,118209513709706),(1738,36224383817068255530060829392864927776),(1739,29319845682389375690997777),(1740,9150670554528803823816),(1741,1085496717645291693),(1742,12416606359),(1743,7583834161),(1744,1062978718233100426),(1745,1094498968762245330),(1747,1085497268139434189),(1748,1139543212648112304),(1749,42041764574133294031844151901581590684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2397854,get4 s2397854 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2397854 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103c20886251901 0x1a6c33282150432 0x1e1c2678b9f0e6e 0x1c5422883290d7a) (w 0x1e2c3bb87810ef2 0x1e0c3bf86f502b2 0x856080889b1b56 0x36ac10a8b4b0909)) (q (w 0x20cc094889b16de 0x1e2c3ad877504d6 0x2ed455842158202 0x235210cc89b155a) (w 0xa0410382591992 0x5046d48ac10256 0x120c3ba84510a12 0x226c0808aad0902))) (q (q (w 0x14ac4d986868257 0x1e1c1b584cf0422 0x1de404181a10256 0x8643c187750f16) (w 0x34ac697412b8202 0xff449784230f0e 0x1e2c3ad812b0106 0x1e0c44d84830eea)) (q (w 0x1dfc41982150432 0x2472095c1010252 0xa8c0f886230bba 0x2e4c3088281053a) (w 0x234c4d682630a12 0x2dbc37a838f02b2 0x1dd42b1877f08a2 0x34ac34687868283)))) (q (q (q (w 0x9cc26684e50a06 0x2ff4469858f0c22 0x2ab4647841713a2 0x1d6c22881410906) (w 0x17a45a885630efe 0x1de409488330256 0x1272080c89b0202 0x181a094c39302da)) (q (w 0x1ad461a836f00ee 0x1a043de412b8f3e 0x1c140ac87f08283 0x86624f8c2c842b) (w 0x96637285a90dbd 0xca62848b9d09dd 0x14ca1c7cbfd19a1 0x2d2c16f448389ce))) (q (q (w 0x1bc216fc10111b2 0x2dd22eec4e5085a 0x177424a4607838a 0x2dd22eec42d169a) (w 0x274c2c985c5049a 0x145428b82bb0ade 0x356c3a689988c9b 0xb7a2eec5dd1152)) (q (w 0x19342e042df933e 0x28542e0464d8ade 0xadc213864c8d37 0x1af650886748c9b) (w 0x882297c52f07cd 0x223c5a446f182da 0x71462b474d8ac6 0x7d42c785970ace))))) (q (q (q (q (w 0x223e6338b4d09ca 0x24be28680e50a6d 0xf442c989ab0aa5 0x5b436549ab8aca) (w 0x9c00e830693a3 0x22a44cc888e803b 0x11dc23d84691362 0x163c27288a8911f)) (q (w 0x223e2b1888f083a 0x28461c5852d10a1 0x2ac63128b29103d 0xd3a5a4c25104ed) (w 0x77c0414b4b857a 0x310603b8082985b 0x31563d08a4f0ea9 0x2d52640c8930925))) (q (q (w 0x2d562cb859309ca 0x13b2647c3330731 0x317c1534cd19606 0x181e0f4860698bf) (w 0x3da697c51714b1 0x238c2484d5b8ade 0x29340fa89f09aef 0x36ae640890a9b4b)) (q (w 0xa82577c1bb15dd 0x174c0c482650506 0x66c0cf81d303aa 0x18942ef82030402) (w 0x2dc46d48816833f 0x4c418482bb012e 0x11d459182c51386 0x191465f8cb9194a)))) (q (q (q (w 0x2143e28075021e 0xb1428c891c83a7 0x32fc65c8ca508ea 0x67c1038211102e) (w 0x43c0a5807503a6 0x1ed43ff80a70192 0x1d543c4876f0e62 0x56438381610d8e)) (q (w 0x67e0a6815f0dd2 0x74e040807d0c65 0x32fa0eac4cd1925 0x74c0a582018226) (w 0x1c1c0b086c7033e 0x2c8a0cfc14d02b2 0x32e465281d3863e 0x3ac3198dad997e))) (q (q (w 0x1ba4383819f01ce 0x67e3d0815f02b2 0x66425a84c91011 0x77c1018b5f069e) (w 0x36be3e286c70426 0x10bc0aa8a230d8d 0x1fcc23f88a90e0e 0x18626d8c7a1033e)) (q (w 0x36c465c461988d6 0x67c0ba87f29b63 0x230465c4db39b62 0x1c1c19f813101a2) (w 0x26dc6d986c702aa 0x1264218842913ee 0x67c3f98db1029a 0x1fcc0a6849b0f42)))))) (q (q (q (q (q (w 0x1c1c1008db1033e 0x1e846d986c702aa 0x172614085c881a3 0x544383847f0c31) (w 0x1fcc3d080d10dd2 0x4440984619833e 0x44c69c48c180ca 0x36c61e78cb9197e)) (q (w 0x11e430c849b1736 0x56c0a886c70e0e 0x1fcc3d080d10dd2 0x692068c14d033e) (w 0x59403841a597ee 0x692038c1370266 0x262c20b87f30982 0x13dc03880b30776))) (q (q (w 0x34459685c70a06 0xaec18082f507fa 0x320209bc985102e 0x207462181a586d6) (w 0x262c20b86e90fe6 0x30b223cc3fd0846 0x28bc03a814b02ca 0xeec05c89910fe6)) (q (w 0x4dc14087a108f2 0x34e43e28985102e 0xc64184831310c6 0x32e46528b230226) (w 0x36c41fe80d1197e 0x11e630e8946826f 0x32fa30cc19309e1 0x4dc652894795ba)))) (q (q (q (w 0x28be08c8632826f 0xc6456b81191b05 0x2146528cbf1aae 0x21ac135876e985b) (w 0xdac24986650c4a 0x20740688c2d0f8a 0x2b4463e4c2d8eaa 0xaf42d58a7904d6)) (q (w 0xfe43c48cbd0ede 0x1ffc1b5857d11c2 0x3b410880d10f6a 0x46c16b8a2e95a3) (w 0x1f14042814b197e 0x1ba4076816915a2 0x104c20784110fae 0x207461683fd080e))) (q (q (w 0x12543f944118eaa 0x35923aac36106d6 0x2c940ed4a2f883a 0x28ba568c50909fe) (w 0x172451d4a2f882a 0x197c31288fd054a 0xdac10884930cca 0x8c2616c19f0b93)) (q (w 0x32fa2b0c5610c1a 0x18361e783d710ba 0xff446a813708a9 0xf5c10885c50502) (w 0x2a3c652445587b2 0x30b43e284550fca 0x67c1fe83d907ae 0xd845ee8c00833f))))) (q (q (q (q (w 0xa8431088fd0a52 0x1834281828104e2 0x2abc2e2881d0dd2 0x1fcc213842914ba) (w 0xae42918211033e 0x32920cfc3d907ae 0xf640cf88171292 0xa54617419f87ae)) (q (w 0x180c3208dae852b 0x101c6b387d688ab 0x20e4559460387fa 0xbec17a89c88c1b) (w 0x20e645e83e88fcb 0x219c1a648d58742 0x30b61b68cda9567 0xe2c59084df0e65))) (q (q (w 0x2cc2621c2b50572 0x7dc05244e989d2 0x37c3ae4cbd83e2 0x359619a832299b7) (w 0x25b26b3c2030105 0x164c12689d303d6 0x295e59f8a569b07 0x2cfe13a827312d9)) (q (w 0x8d2509c4e71425 0x336c36b4daf8496 0x23d647a8d8a99b7 0xaec4c583011639) (w 0x5b45cd849a963b 0x11fc0b984989b17 0x5b409487ce9b63 0x15c412689ce9b67)))) (q (q (q (w 0x36de0d080829b6b 0x1f3a53bc47f14ed 0x3940ed47cf912e 0x12a427a4db989fe) (w 0x26c45264dbb8a12 0x2cae28b8b2a9b7b 0x239c3148b2f0951 0x356c6de4b2f89ce)) (q (w 0x22445de84909b7b 0x363c3a2890b0c46 0x36f41b086b90f7a 0x145c6d284d30a9a) (w 0x2cbc6ad87910e3a 0x321c13180f70ae2 0x145433382ba8a9b 0x20f46d28a4d17fa))) (q (q (w 0x356c59785710a9a 0x168c5ba454d81ee 0x284c2b88c150b47 0x14cc2cb858f0a2e) (w 0x168a333c8e7110a 0x1bbc60a85a391b6 0x139c28b850917fa 0x1bbc2d146b98cce)) (q (w 0x25b44a0866317fa 0x2ff4007800d0012 0x32922d1c66709ce 0x2e4c509c4a71282) (w 0x14dc2d181e91a5e 0xcd451845a38d72 0x29362848ca48d73 0x1842597c8c90b89))))))) (q (q (q (q (q (q (w 0x168c2b88593149a 0x2ab44548af4949b 0x2cbc5268c6d1356 0x15c45f28593049a) (w 0x199c27284e70b46 0xaec46482c48b47 0x168e2a685a28ccf 0x1e5c3bf87270dfd)) (q (w 0x139c17785989357 0x236c4a08c1685df 0x1bbc4b688c90e42 0x2ff4004800d001e) (w 0x2412685928013 0x16fc2de82ef0702 0x362d687dc8013 0x34d2007c77f1192))) (q (q (w 0x124433286250546 0x13fc1aa814b029a 0x129411a80bb1b3a 0x20f41e889c50aa6) (w 0x16fc4698b3d04c6 0x240f5800f032a 0xe041b082810b7a 0x240f58a13070a)) (q (w 0x8b450a8b9c8013 0xbbe2848b9c801f 0x261c08009001d 0x24007c22d0d35) (w 0x24228800e8013 0x2142004c54d0b46 0x2322007c4fb0666 0x8b62c785c109ca)))) (q (q (q (w 0x25046cd81eb0b8d 0x2f943e643558a2e 0x158c6bf854f0aa2 0x168e5a88c8a8b33) (w 0x129c2b1822d19bd 0x153400485090b46 0x12942cc8c68845b 0x8b62a68009045a)) (q (w 0x2e022a6c5a30f81 0x149c34285999832 0x168e24f87bf0a06 0xa0415085990c39) (w 0x1e4410885a31726 0x98c253849f0f7e 0x234c4738745099a 0x8b43e1854d094e))) (q (q (w 0x1f042f48c8a8a9b 0x84454b454d8a9a 0x282c17984c08b33 0x168e64b87908983) (w 0xa440d880630be5 0x80c04985290482 0x1a1414a886b054a 0x238431285df0bca)) (q (w 0x113a031c1550c8a 0xa3c5e040938632 0x94413c41b1979a 0x26464a458b8b16) (w 0x17ce06481308b7b 0x88a12ac24d04a9 0x5fa34dc193032a 0x2d242cb472185b2))))) (q (q (q (q (w 0x2c7c46947458b1e 0x25b60b588a68f9b 0x1242505c3d30891 0x10bc511437786ee) (w 0x284e0ba88a9085f 0x2e5a50ac36b0925 0x2e2a511c1950ae2 0x11de454847709ba)) (q (w 0x6c226ac1b909a9 0x1334422417182e2 0x6c629b8533040e 0x14ea422c5e118fd) (w 0x127c5c0453b8a32 0xc241a64a4d8c3a 0x8146598af6967b 0x24fc3b44af78406))) (q (q (w 0x2b4c31d493f8ee2 0xf9c15883a30cae 0x16ac47088bd015a 0xb04249865b0b5a) (w 0xac61c8899e815b 0x1dd21d1c41b1ad9 0x88a31dc78b04d6 0x1a72569c18d0316)) (q (w 0x9ac435469d870e 0x2d263b787a1103a 0x2e0644d80931029 0x27a60fc85bf13d1) (w 0x2e5e0c8851711f1 0x6a5dec21103fd 0x65c301880917ee 0x17dc2fa84071022)))) (q (q (q (w 0x1ffc3da840f11a2 0xdac3e2837105d2 0x329200dc361103a 0xe92174ccbf177e) (w 0xdc61f583ed0786 0x3444df84110d8d 0x13dc18c8b1c8787 0x28bc5578aed1ac2)) (q (w 0x20241e187f308d2 0x9ac1fe819f146a 0x32fc3c485a1103e 0x22443b787a1194a) (w 0x15ec0418b490c46 0x2f2454e460381a2 0x14a422585030632 0x125424c8361027e))) (q (q (w 0x207c10884691b66 0x23f43d087890b42 0x20c40b8b490c42 0xe9c54e481181a2) (w 0x1ba422885031556 0x6c20983770a52 0x10441e186c718de 0x224430188110fe6)) (q (w 0x32942d5883111fa 0x18743108623197e 0x16845a48211103e 0x1e2404180d1102e) (w 0x1ba200dc57b0f42 0x101c20987d71556 0x156414083d31162 0x3444a485c7153a)))))) (q (q (q (q (q (w 0x1e843b7826b0af6 0x123a1bbc01b0a12 0x1ba44488aab1a7e 0x23c4393892d0c46) (w 0x34424083d10e0e 0x1e843b7826b0f12 0x369c15d43c388a2 0x24b2208cac1097e)) (q (w 0x3b423a86e911e2 0x11443d083f9156a 0xddc25383c30822 0x6c284857b1a82) (w 0x189448586c68823 0x123c53486650a32 0xf0c20887d7080e 0x344284837708a2))) (q (q (w 0x1e843b7826b0106 0xdde65c8ca50036 0x32e465f8a0b1291 0xf0e5d58499027e) (w 0x104665c8469197d 0xddc3f9801b0786 0x25245584377994a 0x213424985590cca)) (q (w 0xf0e1fe83611056 0x180e53485091971 0x9ac3c480d10786 0xff400d87a10ede) (w 0x180a1e1cca506ee 0x1e843b7826b01a2 0x32941bb83fd0036 0x26c40cf8cb88c07)))) (q (q (q (w 0xddc1e187f30c06 0x6e3d080830036 0x168440f88a90c99 0x20743c483911362) (w 0x177440e43778036 0x1e2465b83770036 0x2b446d6829c86ef 0xcec5ce895503e2)) (q (w 0x22144128b910666 0x136c65289850a12 0xe4600d881d1972 0x32944c2835519b1) (w 0xe4665c8391094e 0x171c1918da91191 0xf8c02f81e906aa 0x14244a08cd909f6))) (q (q (w 0x8b41a484a7194a 0x32e400d881d0722 0x18741848b8e8787 0xa9c27f86c703be) (w 0x12a410386070a32 0x14d4299826304a2 0x321c27a80f71b76 0xd241e18d5b09b6)) (q (w 0x1fcc65c8391045a 0x1e8404180d106ee 0x165a128c01b103a 0x2a5c0f884cd186e) (w 0xdde041821118be 0x1cdc1118451146d 0x98c2cb84cd09c6 0x36cc3f9836b06ee))))) (q (q (q (q (w 0x207c108801b103a 0x1e2406888170b42 0x94411287a10106 0x2c7c1898cbe8447) (w 0x1fca1bbc01b103a 0x22441898999142a 0x1ba462a8623197e 0x20743b780d106ee)) (q (w 0xff412888170036 0xfbc4a58cbe86ef 0x6f426489bd05ea 0x76c64f800509c6) (w 0x168440f801b103a 0x394128869b0f12 0x143c4cd84c88723 0x2dd427f84e3037a))) (q (q (w 0x67c1bb80e50722 0x6c40e869b0446 0x1e2412885a1103e 0x88e1a487a10106) (w 0x31541c8c5db1475 0x2c7c4cc86e90fe6 0x20743b785030a1e 0x205c2d0881f0036)) (q (w 0x20c3c480d104a2 0xbec04f43c38f42 0x32fa27ac2bb1376 0x1e242d0881f1386) (w 0x26f40d484c88bb7 0x1442ed841709ea 0x2074002807d0956 0x67c11183490036)))) (q (q (q (w 0x1e843c485a1103e 0xddc1e184ff0106 0x1ba46a787f280a3 0x32fa0cfcb1f1332) (w 0x1dbc228819f08e2 0x168440f801b103a 0x20c3c48251102e 0x1440ed419f8f42)) (q (w 0x161c1bb84ff164a 0x168440f819f0b82 0x6c40e83c30f12 0x23f45a5845480a3) (w 0x77c30e862111c2 0xa040288c2f1802 0x67c2e085c70b0e 0x207c00d881d0786))) (q (q (w 0x34412888170b42 0xd243d080830f12 0x238459e84fe80a3 0x30bc490861d03a2) (w 0xa92111c5c70502 0x1a3c31285df1906 0x77c11185030a52 0x168440f82110d8e)) (q (w 0x1e240688251102e 0x77e1a487a10106 0xa9465f8b2311e1 0x13dc294868f0c4a) (w 0x168440f82110a06 0x1e240688251102e 0x135a1bbc7a10106 0x18bc283867b030e)))))))) (q (q (q (q (q (q (q (w 0x2e7c19882ed0792 0x2244294852b0926 0x30bc310862311fa 0x1fcc1bb85c70502) (w 0x1ed43aa81df1b66 0x207c108801b0ffe 0x34412888170b42 0x13cc3d080830f12)) (q (w 0x22445cf87f2830f 0x114461786230822 0x31f4577873683bf 0x29dc55687f305c6) (w 0x77c47882850506 0x1cc4028818708a2 0x168440f82110036 0x1e240688251102e))) (q (q (w 0x14625987a10106 0x207c0ef8aad11e1 0x2dd20c3c7890b42 0xa942b888f1165a) (w 0x1a3c13186250b26 0x61c3aa852b0b32 0x2c4431484cd09c2 0x207c108801b103a)) (q (w 0x34412888170b42 0x1443d080830f12 0x171c0f584fc8037 0xf0c0cf8bef030f) (w 0x168440f80510036 0x17e4667401b8f12 0x51c6ab863280a3 0xc642fc844b1432)))) (q (q (q (w 0x67e00d87c5197e 0x1c1c4e483611139 0x232423a87f30596 0x11443c48cbf0822) (w 0x84400d87c5033e 0x94440b85a1103e 0x6e3d080830f12 0x32920cfc1fb0b8d)) (q (w 0x9f433f401b8036 0xcc631285df054a 0x140c1bbc7550a51 0xa0447885c7026e) (w 0x1443e285a1103e 0x1a3c65284a7197e 0x84400d88090662 0x1e243d08251102e))) (q (q (w 0x4de06880830ede 0x13f428183c306ed 0x1a3c09b85ff03a2 0x32fc02887c50662) (w 0x3294253878901a2 0x1dbc00d88090342 0x94440b87a10422 0x1d417440518106)) (q (w 0x124446f87c506c2 0x1fcc33288f1173e 0x32fc208833108ea 0x205c2d0881f0422) (w 0x1e843c480d104a2 0x20c00d88090342 0x6e02884510ede 0x20f44648b5d1291))))) (q (q (q (q (w 0x13c03940518702 0x13e01e80a3014a 0x358c0138a190315 0x1ce4e48bbf0632) (w 0x14a209bc3191275 0xccc57342519566 0xdde4f983e885d3 0x2d844a4831913cd)) (q (w 0xe061e98cbf194a 0x124a1c8c391185d 0x279c1cc43c391c6 0x24740e488848793) (w 0x11d45e982ba8393 0x11d41e98ae088ab 0x329422a85c5197e 0x1e0a22accbf08ea))) (q (q (w 0x231415e82c110be 0x31bc689877906d6 0xc6427b89d319ce 0xf3c1d383810612) (w 0x11d469c844b0742 0x32942848787197e 0x326465f85bb0226 0x34e41e985c08703)) (q (w 0x32fc23a83810402 0xe0600d85a708aa 0xe0415d81131385 0x4221c0ccbf194a) (w 0x22241dd80b90166 0xad40218b1f04ea 0x2a74021c4eb056e 0x3cc01740b3856e)))) (q (q (q (w 0xb4420b8a671b1a 0xad438b83bb0076 0x183453e403b856e 0x165c689875b04c6) (w 0x3204617445594ee 0x1e1c695836b0957 0xff421688251a26 0x33fc652808308aa)) (q (w 0xec1d98ce709d6 0x1dd414082b7153a 0x112c18c87790742 0x80469c80b3194a) (w 0x6c2d383811932 0x1c201dccbf08ea 0xec2e340718226 0x20b201dccbf08ea))) (q (q (w 0x95c03840b38632 0xadc59682b50aee 0x329465f84750702 0x26da100c03b0b76) (w 0x361c69c425782ce 0x2cb415a811300e2 0x11d46528381056e 0x15c401d85bb197e)) (q (w 0x2c7c34540718402 0x15c468684eb00e2 0xe0459682b50402 0x1a546528cbf08ea) (w 0x9ac56f4071997e 0x18940a58d1f0542 0x34ac34780750086 0xe4451d8251029a)))))) (q (q (q (q (q (w 0x344c1b580830422 0xa043ba8c9904ae 0xc2418c877900e2 0x1e1c0898b231a72) (w 0xe0401d85030a12 0x329423a801b0b4e 0x22cc43a403b997e 0x2e443f1404384d6)) (q (w 0x41c181898080e3 0x211400942018206 0x254248849305ce 0x178c4488203069e) (w 0x1884311884b11c2 0x317a009c36d0c3a 0x29f2128c36b0422 0x253430e8545117a))) (q (q (w 0xdf44b74257949e 0x1334267807085cf 0x19d4350853e80e3 0xd8c1e084b68703) (w 0x190442c834f06ce 0x112c493844e8783 0x135e415871e88ab 0x1ba227ac4090d51)) (q (w 0x14fe37685078b36 0x33822a2cceb0fe1 0x8443d2457782be 0x2fcc3f845999036) (w 0xbf464745db92be 0x140338cf08bbb 0x1fbc23a8b2c80cf 0x16b42d587f70fba)))) (q (q (q (w 0x168440645e38b42 0xdbc1a745f98f06 0x181e06f83ea8c07 0x146a4460d8812) (w 0xd7c199835c8c67 0x126c32588a88c9b 0x192e1c288a31a0a 0x2af233dc3a107cd)) (q (w 0x2c14435468b88e2 0xadc2b78b2e8d2b 0x1b1e203848e8adf 0x1b0a374c4070925) (w 0x844107880f0a76 0xadc1d386928a77 0x3ec09082a28e0f 0xd2420b80088243))) (q (q (w 0x1dd42d5879c8013 0x1cc66918d208e3f 0x1cde0b584690931 0x15ec00c84070e61) (w 0x277c27088c88e63 0x15a41d585528eab 0x84466a853a8f13 0x1acc2d586c28a77)) (q (w 0x1ed6228848e8d87 0xdda3e2c51719ad 0x1f5e6358d250e62 0x20cc40a87891949) (w 0x1fce135871e8fc7 0x84c0cc84c50a55 0x2014041807715ee 0x23f41f382bd0582))))) (q (q (q (q (w 0x1a6434f85df117a 0x151c3f985830d42 0x1b0c00c8a430ab2 0x34241d0833d19ae) (w 0xaec5788b9b0f82 0x1f8c1bf88631172 0xd846588ca5194e 0x11a424c83fd136e)) (q (w 0x2662262c8151066 0x11a424c84c51b0a 0x13164198815194a 0x147415d88fb0e99) (w 0x1e244ef833d0942 0x2054652856306d2 0x58438f44a19066 0x1e2628c874d8d86))) (q (q (w 0x1ffe19e881514ba 0x243c0af8a0d1a01 0x20540a689890e3e 0x1e2428e81fb1066) (w 0xbfc3ff856b0b76 0x329419e82bb05f6 0x20a0fdc8151a4a 0xa8410385190a76)) (q (w 0x160c36186a10c4a 0x101c38f826b02c2 0xaec17e8c290032 0x34946588833194a) (w 0x17042ac85c70502 0xf413c453b902a 0xfa406c8105020e 0x1fcc2c18699117a)))) (q (q (q (w 0x20cc40a8b2301ae 0x329c65888ff1a02 0x329c6928407029a 0x6421a83a10e9a) (w 0xccc68484451432 0x17042ac853b056a 0x205465281fb12aa 0x1f8c6538d251066)) (q (w 0x7ee0a684c50942 0x14ee37a85ab0e05 0x7ea2ddc1590e3d 0x20542dd853b08ea) (w 0x5342628d251066 0x62c042874083f7 0x1ac03282bb064a 0x20403e8ad28e83))) (q (q (w 0x1d04052809d043e 0xeac6468ca3007a 0x44c59184490b6e 0x11d46528115029a) (w 0x20cc40a85bb0a76 0x57c38f474d8e9a 0x34923a6c74d1a02 0x20cc0fd874d1a0a)) (q (w 0x1f720fdc14d102a 0xae4590474d988a 0x1ffe2b1854e8f13 0x2302330c4710cc1) (w 0x23ac566480982ca 0x3be15a80ee9023 0x3662033c19100cd 0x12b426a4817856a))))))) (q (q (q (q (q (q (w 0xb9e15b82e689ab 0x4821e4c2b70791 0x1dc009412182a2 0xe8e20e83a28027) (w 0xf221c2c3851421 0x55c00943c98572 0x55e5cc876a8027 0x1e7240ecb350fed)) (q (w 0x2a42b0481f9a5a 0x3ec12e823f079a 0x103406f826d1262 0x1a6432a86170bda) (w 0x1ed46924561917a 0x1ed641989cf0b8a 0xff4422c5830ab2 0x3ac00380d70212))) (q (q (w 0x218c3a0833890bf 0x58c59181350216 0x20cc42f811308ea 0x217e0c880eb000e) (w 0x221c04487570649 0x58c591814b0216 0x217c14e811308ea 0x187c31188411122)) (q (w 0x20cc10381c5054e 0x64465380eb000a 0x22261b6849290bf 0x349439887c10d86) (w 0x224444380890102 0x11d40b186230296 0xa0414e82a30226 0x22ce0c880eb1066)))) (q (q (q (w 0x52c19c80990e81 0x11d40b18b23026a 0x222219cc1910226 0x22431187c11122) (w 0xbd4361802f1352 0x34943ab8435009e 0x64465380eb1a0a 0x247c0df88330106)) (q (w 0xbec21a404f87fa 0x7ec082804f098a 0x1f8c0758cb1102a 0x21044488844809f) (w 0x20c4d4861f0c46 0x5ac0b487310d86 0x22cc19c80d7009e 0x20cc40a81fb10be))) (q (q (w 0x9ac3f180eb000e 0x1f12027ccb1194e 0x1d5c448806f137e 0x35c4d481090c46) (w 0x58c69287310d86 0x1c002816b02d2 0x2622037cca701d6 0x40c06b8475033e)) (q (w 0x3ac003883300de 0x123c22885c080df 0xff42c18d250ab2 0x424420889102d6) (w 0x35c30f86230206 0xa0414d81f90546 0x89467b8582833f 0x40c084816907fa))))) (q (q (q (q (w 0x35c0b189888213 0xa9c30f88410212 0x20c037820703e6 0x13c13c8ca3033e) (w 0x20cc1f2881503f6 0x9ac3f180eb000e 0x335a027ccb1194e 0x290c5878d25137e)) (q (w 0x20cc46485830ab2 0x188c448861f1082 0xff439b873080df 0x26a404141099066) (w 0x328c15d851b00de 0xe401a80370d86 0x9ac3f181fb009e 0xf9465381091962))) (q (q (w 0x23244aa4037902a 0x5ac682404f9066 0x201448487c080df 0x34940418a350b92) (w 0x335c027833d00de 0x7ec46482bb161e 0x15ac658826b1066 0x40a027c815194a)) (q (w 0x112c1268253027e 0x32942b588330b8a 0x1c5416084d4833f 0x1c9c1f385850522) (w 0x22f442082a3054e 0x199432d865d0c4a 0x67c4f487b5044b 0x1f041928b230a76)))) (q (q (q (w 0x20cc28e852317e2 0xf9408480eb000a 0x32942b58239032a 0x67e01c82e3056a) (w 0x14ec6928225091d 0x1f0414c845108d2 0x148c5f885c30b82 0x32942b582391066)) (q (w 0x5ac4db422585c6 0x21ac041423988d2 0x28543328625064b 0x18bc2a043398f82) (w 0x2ac15483cb065e 0x12c42c1848f0926 0x224443a825f07ce 0x188c30788bd1082))) (q (q (w 0x664192861d0c3e 0xce404482cd005e 0x89466b82391a4a 0x13c1718039033e) (w 0xdc2b585530742 0x329c3f1826b0212 0xf9440a81fb194a 0xde07588331962)) (q (w 0x124c3e083611ae1 0x21ac3118891142a 0x3da027c007000a 0x4262b18b4f0866) (w 0x17242508d710f81 0x13c13187cd08e2 0x20c003800503f6 0x236c252810919ae)))))) (q (q (q (q (q (w 0x205441985630aa6 0x10c439b4109994a 0x1a943aa8bfc833f 0x4241fe8be511ce) (w 0x158c252819f1a4a 0x2054652803711b6 0x9344d240379066 0x313c07b88fb0f6a)) (q (w 0x22f466b865b169e 0x9a42048a7d009e 0xe842b18cb11a02 0x20cc65284a50106) (w 0x18741fe8838809f 0xa0425082a3092a 0x13c69289cf08d2 0x236c2b185530742))) (q (q (w 0x20cc40a81fb194a 0xdc680826901be 0x85c2f8404f9962 0x1e0411886250c12) (w 0xa3414882870d42 0x156429d89a11162 0x154c0bb80af0226 0xe8412f825d0892)) (q (w 0x362c1f4860f0d86 0x14f42348a8108f2 0x20cc40a81fb194a 0x32c4680826901be) (w 0x13c3e987e3194e 0x14ea057c3e5006e 0x17b422481210226 0x1a841d084510c4a)))) (q (q (q (w 0x20cc4d088ff16f2 0x97207bc26901be 0x189430b82a304f6 0xe841f486550ac2) (w 0x349407b85590aa6 0x13c65387d3015e 0xdc68080df04d2 0x16bc0fd8ca50a7a)) (q (w 0xde65883e5102a 0xbac0c487770c5d 0x9ec11e832f0796 0x160c2c28177035e) (w 0x97c12e848f0962 0x22f430b865b0d32 0xf943eb83e90caa 0x13e0f184070916))) (q (q (w 0x1c5c057cafd0b9d 0x2bc33140f78e2a 0x2be07b85ab0e52 0x52a07bc20d0105) (w 0x45c0b18b2300b2 0xa0c14687170a76 0x16ac3c041099066 0x13c15341178ff6)) (q (w 0xfa432a86250546 0x1dda027c40704d6 0x5de3d881218b56 0xb9419783cb06e5) (w 0xf9c2c1848f0926 0x188c45e88411122 0x67e203861d0c3e 0xa9c0f180f7015d))))) (q (q (q (q (w 0x329429e819f0546 0x60a057c177022e 0x18c426385d50092 0xb94266832f100a) (w 0x124c0cc84b5057a 0x96c1f38585091e 0x183c45e88411122 0x187c311855f047e)) (q (w 0x42415188b10c3a 0x38c68080af030a 0x13c06c80df01c2 0x16bc65283a1076e) (w 0x9ac0bb81171066 0xa1c38b4049880e 0x112408981190a76 0x22c45bc84511022))) (q (q (w 0x101c02485530ab2 0x20cc40a81fb194a 0x32c4653826b006e 0x15ac08c8d448093) (w 0x32942a984491022 0x13e419881508d2 0x20540b584c500dd 0x2a041f4406f9066)) (q (w 0x1bc68087d301be 0x3494234804f0742 0x7ec653826b0092 0x20cc65883e5102a) (w 0x24a46364049806e 0x157432a843f0c4a 0x349468080df14fa 0xff42168b1f04c6)))) (q (q (q (w 0xad427088e71836 0xedc0c1811b105e 0x158c2a984a50742 0x329401b804911b6) (w 0x20cc658881503f6 0x101c5bc40378e3e 0x22c41d886788093 0x640fd82871066)) (q (w 0x60a027cca5006e 0x2d40c1406f85b6 0x2b94349894b062a 0x208c1fb84a5059e) (w 0x34cc1d88a89180e 0x329401b8019102a 0x3de1358cb0815f 0x30941fd811900dd))) (q (q (w 0x1742037c3b119de 0x34040d780fb0152 0x364076825f04ba 0x32c408b871500de) (w 0x18942f68617054e 0x22c4350828d0522 0xff42ac804f0b06 0x2a240578553094a)) (q (w 0x640fd853d0762 0x13e07b8ca5006e 0x2be4ec82db0c9d 0x1bf2027c04f1065) (w 0x14ea07bc7030b52 0x3c40c1811b1a72 0x2a24252806f01e6 0x6440a88330762))))))))) (q (q (q (q (q (q (q (q (w 0x1c7c0278ca5006e 0xec44458ca6809f 0x329401b8019102a 0xd6a027c04f1066) (w 0x2782084c82d0d5a 0x2bc41c583cf130a 0x16843bf41859a0a 0x176461f419f8fee)) (q (w 0x2da432441af8582 0xccc19041fb913e 0x1eec6ca8794844b 0x33d425b42318fc2) (w 0x114c36f42399062 0x124c2488409199a 0x34ac3bf423d87ca 0xa0e12586ee847f))) (q (q (w 0x3c29b8ca10a65 0x4ca172cb570a16 0x321426142eb9936 0x30e40ed431589be) (w 0x29e0538a828643 0xda219cc63b0eb5 0x2ca20fccc6d03f2 0x121c37a437384d6)) (q (w 0x15ac5d8443591da 0x121e16083e688a7 0x21d4135860f08f1 0x13ec0f7850088f3) (w 0x13bc20d849483df 0x46c08c88a08943 0x12d666287c28963 0x13163ad85a70edd)))) (q (q (q (w 0x16c0f5803b0539 0x270c27f85c712aa 0x32fc189850f08e2 0x20a263ccb9194a) (w 0x33fc11f80df04ae 0x2c7c6738d130f0e 0x131c20b8999130a 0x169c65c8ca50eea)) (q (w 0xea12bc4c50036 0x329465f8475128e 0x169c695403b9972 0x322c68c868d01a2) (w 0x114417e82f71392 0x2cbc5d685031a26 0x18446da84cd0b8a 0x2f9406d858f049a))) (q (q (w 0x15c412b8ca5197e 0x144414e40db9972 0x135615d8a950ade 0x32fc208849505fa) (w 0x131c12b8cb9194a 0x32fa28dc0db0076 0x131c65c8ca509aa 0x131226ac0db0076)) (q (w 0x144427e451d8342 0x129c65c8ca51a1a 0xecc079818c8a47 0x76465f8bcb19a2) (w 0x27c67d4541994a 0x6ba2afc07500ee 0x1504673855f0a3a 0x20c2918c9f03da))))) (q (q (q (q (w 0x27246868c8b06d6 0xbdc18284eb1a22 0x344c26a84e105fa 0x329465f84cd0a36) (w 0x135668c80db04ae 0x1bd43ba815918f9 0x6c131851b8b4e 0x346401d82570b2e)) (q (w 0x37c42b451d89aa 0x1e8447881de8a47 0x114401d851b01a2 0x32fc65c84691a26) (w 0x95c2cb826303bf 0x322c28dc4d51a32 0x14440f585c70106 0x32e465280db1a1a))) (q (q (w 0xb2c5b584c88a83 0xc644168ccf094e 0x2a5426a81d90a82 0x329406d8d0d0a22) (w 0x76665f84c71972 0x50c0ef8cbd0b8d 0x132400e82f90116 0x322c2888b6b13b6)) (q (w 0x50e0418cb9194a 0x27c0ac822319f5 0x7dc1b587750abe 0x125451b85c71a26) (w 0x1bd465c8ca50a22 0x77e01d801b0b4e 0x1144234851d1a25 0x95c17982f903be)))) (q (q (q (w 0x322c2638a951a32 0x14440ec84ff0632 0x329465c80db1a1a 0x4143a241df997e) (w 0x35c28d8449027e 0x299c00380290776 0x77c26481a9003e 0xec12b80830286)) (q (w 0x2a5415b84d51a32 0xc64645831f098e 0x343428881d909fe 0x32e46528cbf01b6) (w 0x76425384fc803f 0x36c6868511003e 0x7e1318cb9194a 0x50e3ba85a70f41))) (q (q (w 0x135412b801f0b2d 0x123c1648cec803f 0xdac44883071916 0xa9c62f862306c2) (w 0x11a4689815f08a2 0x367c67f8cbf1972 0x171c0a1801b0b4e 0x2c5c22541d99972)) (q (w 0xd8403941df89f2 0x8441288c5f1916 0x32e46528cbf0106 0x33ec10d89448447) (w 0x344c24a839306c2 0x169c6b742238446 0x88a068c03b01a2 0x95c68c85c70a06)))))) (q (q (q (q (q (w 0x2d642b782bb04c6 0x32e465f803b0322 0x9d40a180d1098e 0x16e40ec4223803e) (w 0x135468c82570b1e 0xaec0e5827504c6 0x7c0c88b590ade 0x131c65c8cbf0076)) (q (w 0x95c26a85970446 0xa9c1318596803f 0x114424886650c4a 0x344c648898d0b8e) (w 0x2cc41b08519040e 0xadc2728b4d1586 0x7c2848143152a 0x95c263803b01b6))) (q (q (w 0x7e65f8ca51972 0x1894153820709ad 0x31ac0af89cd0cca 0x108438f8d251a02) (w 0x239c13189850866 0x114400f8c1b111e 0x32d206dc4e5056a 0x2d340e281438a1a)) (q (w 0x26641588c670b2e 0x205444d84e5056a 0x178c3bf41cb81b6 0xa9c1a5879083b3) (w 0x199432d862511c2 0x21b43b942238922 0x18fc4bb88c704a3 0x7641118d8f0696)))) (q (q (q (w 0xd84614801919ea 0x14cc04183090bf2 0x39446e849f0c16 0x327c10e8b6d03ea) (w 0x7c13181c5196a 0x81c40a889b09ca 0x7d62d087a483b3 0x17e2111cd4d047e)) (q (w 0x310461f834f15c6 0x95e248865b11c2 0x205400f8be10f92 0x7642cb42b18d96) (w 0xadc3f2883d0a72 0xc1e40a889b09ca 0x2d041fa81d910f9 0xec420b8a2d112a))) (q (q (w 0x139415b82b5003e 0x32d21c9c8151136 0xadc2698395175e 0xdb412b44d589ca) (w 0xac42d086b30ef2 0x2b0a12bc815003e 0x165c0ec82750286 0x6412b8223163e)) (q (w 0x139415a83070726 0x122426a819f102a 0xadc15a84510396 0x231c3b9414381b6) (w 0x8fc2d080830f92 0x22f442c865b091e 0x33d41d083e70ca2 0x67c00c8553093e))))) (q (q (q (q (w 0x1f941238ba30bf2 0xff4219842d0842 0x159c2c785911766 0x36c44d88150286) (w 0x36e228801f09ca 0x50e1eb882b0e95 0x159424483411b4d 0x50c2c7899f08de)) (q (w 0x32d20a1c89b003e 0x15942b382bb1b36 0x50c2738815003e 0xa9c4e686d68397) (w 0x8e40a6861d0cb6 0x16c02b80190296 0x88403f8c0f164e 0x81c24f81db167e))) (q (q (w 0x1cbc6cd862718a6 0x17e427384cd08a2 0x50c4cf819f09b6 0x36c44d801f102a) (w 0x242c359407f84c6 0x4142d0814d0eea 0x30cc13b80450e8e 0x1c1238d9d04c6)) (q (w 0xd2c340404590fe 0x11404141d98922 0x190c0ec83610a6e 0x12dc30e865b0ce6) (w 0x115467a82390612 0x2ec28680190126 0x91c43f86ef07ee 0xb0c2a9849f1b3a)))) (q (q (q (w 0x1fc15d83ab07be 0x139c26684510b26 0x67c26d85f908de 0x72c44d8143133e) (w 0x11606d801f102a 0x1fe2fc8cf50a5d 0x16c4c383a10032 0x127c0ed8b65181e)) (q (w 0xaec072862718a6 0xf5c26b88af1056 0x133426d804507fa 0x7c44d88150286) (w 0x35a4628404581b6 0x2eb40f880091056 0x158c464810109ae 0x4044198349045a))) (q (q (w 0x7c02280db1192 0x2c43f888a8013 0xd2427f8d65011a 0x142411688d31b06) (w 0x27fa02dc563175a 0x9242a981db0016 0x2ab4457898d09fe 0x2eb402d84d703e2)) (q (w 0x158c06d88330a12 0x2324004801f008a 0x13b2004c0db008a 0x1160c982550bd2) (w 0x20cc0228aad0539 0x16e00f80091192 0x23744d688af1209 0x20cc004805b1102))))))) (q (q (q (q (q (q (w 0x16fc00f85631192 0xf444ee8b5280b7 0x22a402d8af507ae 0x244648833155a) (w 0x2ff202dc01f0ac6 0x36e3ff888b048e 0x37c25b88e507d9 0x40466f80190582)) (q (w 0x330424f84f7036e 0x241398b511986 0x16c2708d0b099a 0x20cc28880db0742) (w 0x50e4e9838f003e 0x14444cc88e711a6 0x7c2b1883316de 0x149a0dbc05b056a))) (q (q (w 0xfb42a28cdb1b3e 0x20c4510868507ce 0x72e16084b70ce6 0x1fb438081590d19) (w 0x127c0e588070f36 0xe3c139854d16a2 0x36c00c89c90742 0x309c27082fd05ee)) (q (w 0x239c46989d3099a 0x157206dc01f0ac6 0x1ef43b086db01be 0x2a4c24641cb8282) (w 0x5444d541d9891e 0x76437f87970dc2 0x195445e86250cb6 0x1da406f86e28447)))) (q (q (q (w 0x72c111848707d2 0x2d1422741cb8882 0xe840e542239116 0x98c5a884f70446) (w 0x10843f28019174a 0x36c1fe8bb50866 0x158c00484510a22 0x11a4281805b003e)) (q (w 0x29f465840db836e 0x72e4e6865b117a 0x72c00c83b11811 0xad402784511b3a) (w 0x349429d85bb00b6 0x2e4c06d81b708d2 0x309c5d241cb803e 0x88e23485631836))) (q (q (w 0x185c2648c651961 0x2734473866505ea 0x3024252801909c2 0x36740e583a10ffe) (w 0x1144680822304c6 0x13c114805b056a 0x11a4692853b0b76 0x7c5c980db036e)) (q (w 0xedc25287fe8397 0x10cc473823509c2 0x36c0278a230396 0x2e4c02d8009036e) (w 0x9d41c740db803e 0x239a0dbc43317ca 0x14442b186bb0286 0x2e4c06d84751066))))) (q (q (q (q (w 0x231c0414143803e 0xfac32888590397 0x330c66f80df0582 0x1cac24f84f706b2) (w 0xbec17a84210032 0x6dc660814307fa 0x20cc2f485111a16 0x2e4c06d84750d76)) (q (w 0x16c15b801f0ac6 0x37c6a68a6c81b7 0x33046618d35014a 0xa7423a8127025a) (w 0x7c2b1838f038a 0x16fc30882630502 0x2940c88276814b 0x10b421083030032))) (q (q (w 0x16c1fe843305f6 0x29606d85bf0c22 0x283c5cf866d096d 0x2d444e4849f0a9a) (w 0x1e7c441871f0f36 0x239c26685af08a2 0xf02093c43d003e 0x1ecc40384b500ea)) (q (w 0x176c1b5809f0ffa 0x27e27989c90a9a 0x7c02784a51285 0x12441ff809e825b) (w 0x2a643f6409f891e 0x188c4188891013e 0x49c151861d0c42 0x239c26684510a7a)))) (q (q (q (w 0x2d4424f801908d2 0x27e4e4854d003e 0x1bfc3cb81550d7d 0x53465e81279aa6) (w 0x11a4613812d013e 0x138413182810012 0x239c18282f705fa 0xe3c0fb81f10536)) (q (w 0x18442b180a513a6 0x36c00f805b0b7e 0x2dbc0b58b06813f 0xa6c04f8b6f0e92) (w 0x239c4e982fd071e 0x7c2b18611014a 0x27e06d85bf00b6 0x306c052c30111a5))) (q (q (w 0x16e00f805b013e 0x27e37685a10da9 0x164a06dc1d90f21 0x57c06d41438602) (w 0x1d8206dc409139a 0x113c184876d1052 0x18341f383a10226 0x36c32d88e1117a)) (q (w 0x114424584090912 0x33d415b82b50012 0xbdc40a82fd1392 0x138444d8c270032) (w 0x36e02d809f003e 0xfb41b883a1014d 0x211a053c01f0a7a 0x18b431780a706ca)))))) (q (q (q (q (q (w 0xdbc09486b2814f 0x19cc1b2864314f2 0x29c3348197096e 0x14f43c087870ef2) (w 0x226c21e8caf003e 0xdbc4e841b785c6 0x19cc1b2864314f2 0x29c3348197096e)) (q (w 0x1684401881b0f92 0x2c541f58403036e 0x10f4657801f0a7a 0x94406f82e31136) (w 0x36dc25d40a78032 0x944053865110b2 0x67c24e805b0012 0xc04266809f01b6))) (q (q (w 0xbf44e48cf50bf2 0x309c00c82f7102a 0x16c00f84e11136 0xc7c48683ec814f) (w 0x3ac339818d1442 0x42c25d80b101b2 0x58c08981a1021a 0xad444684890106)) (q (w 0x16843c040b1856e 0x2c412840db9006 0x50c2b38cb5014e 0x17e44e4801919ea) (w 0xbdc18284eb184e 0x133418084e105fa 0x16c40a889b003e 0x128c25b85f8814f)))) (q (q (q (w 0x7d2058c815093e 0x50e04f823f02be 0x58e3cf836b0f21 0x33d400c84211045) (w 0x226c00f82bd1092 0x352c3bc41b7902a 0x7de053859683b3 0x148c111c36b1911)) (q (w 0x108404f819f0032 0x11440fb8433085a 0x76405381b70012 0x7de02d825100b6) (w 0x29c0fb87e50b2d 0x29e02d88151136 0x154c27680bb1439 0x11541d583dd0b2a))) (q (q (w 0x285c23784a30576 0x349c1fb41f78632 0x28c45b283b112ea 0xd0419d868909fe) (w 0xc6450b84a303ee 0x8e608c8bf483ef 0x2804518897512f6 0x285c25181f71056)) (q (w 0x226c004801f0632 0x7de02d80a7102a 0x25fc25e8cf50031 0xf9a123c5f90332) (w 0x364212bc48d119a 0x166444e427787ae 0x67c644836b0f4a 0x20c2d0870b03b2))))) (q (q (q (q (w 0x29c44d845108de 0xac602d81f70012 0x1e3404182950ee9 0x2e7c33286250dea) (w 0x27943ba42959912 0xc1e21a877485eb 0xa560ec8295033d 0xa541b8c1590ee9)) (q (w 0x7dc158846f0dea 0x226c0048451033e 0x26b20fbc0a700b6 0xeac1eb83dd13ba) (w 0x2440a801f0912 0x16c44d899f08de 0x2d405d8b8c852b 0xec4607897517ea))) (q (q (w 0x2b2c6068a3109fe 0x189439387a48563 0x98c2d08b9f0cca 0xe4c0ac87a48727) (w 0xd0419d82b103b2 0x67c0fb82950626 0x7c237899f0e16 0x322440a889b08a2)) (q (w 0xa5602d85a10012 0x52c040807d17e9 0x3fe08980ff0192 0x7c46088075166d) (w 0x68407f812f0502 0xfc03480830422 0x1b2c39d82510226 0x50c0b0827504e6)))) (q (q (q (w 0x205444d814d0f4a 0xac60cf82631912 0xac43d282631711 0xac60cf85a11912) (w 0x8a430b825b04a1 0x66441485570c8a 0x6dc5bf8309087e 0x17e427084a31496)) (q (w 0x7c0cf84890562 0x322440a889b08a2 0x98c15b82b50012 0x16c0ec8295014e) (w 0x7c2708b3a8563 0xac414a842d102a 0xdbc302439380b6 0x1b2c41380831882))) (q (q (w 0x322460480190252 0x10b40ec82b50012 0x17e42d082b1052a 0x16c44d843f0726) (w 0xd2c1b089a28783 0x184c2c48641036e 0x3646ce825d0aa6 0x29c131801f0782)) (q (w 0xac414a842d03b2 0x16c44d843f0612 0x1e940aa89208783 0x9ec09486cb0106) (w 0x10b40ec83c104fe 0xac4235870b052a 0xf062d0805b1136 0x30245c2813b12e9)))))))) (q (q (q (q (w 0xdbc30280190762 0x1b2c04182131882 0x24644801f0252 0x11ac0ec82b50b42) (w 0xa54158842d1136 0xf0402d83930bf2 0x33d441180188277 0x942158c89b057a)) (q (w 0x127209dc05b0276 0x1f9415b837f1afa 0x205409d889b052a 0xedc44f439380b6) (w 0x44c04480871702 0xc6441683930912 0xa5415a82b70276 0x205444d801f0b42))) (q (q (w 0xedc5fa413b80b6 0x226c0438b810112 0x10841584295902a 0x238461f834f0032) (w 0x7641b58b9f0cb6 0x322400f8075052a 0x2e243ba43938966 0xf0405987788783)) (q (w 0x6dc184863c8783 0x2e7c2708a4b0cb6 0xa541c981d90bf2 0x11cc23781130782) (w 0x205444d8451003e 0x67c09d80091912 0xe4e0fb826300b6 0x2e7c332862505e9)))) (q (q (q (w 0xa5217ac78d03b2 0xbd404380890472 0x322440a889b003e 0xdf425182768473) (w 0x2efc1cf882d142e 0x226c004801f0632 0x8e417a805b102a 0x322422883930dea)) (q (w 0x16c0cf813b0012 0x2cda11cc1f704c6 0x39c0f8871700fa 0x1a4082812f01d6) (w 0x1acc65a803f01fe 0x584219827504e6 0x11bc08987750286 0x8e40a683710dea))) (q (q (w 0x4ec40a889b0012 0xfe0fb805b033e 0x180c5af84cd036d 0x25ac059406983b2) (w 0x181412840ff86fe 0x188447e806883ef 0x32bc3ba89e500c6 0x1bd43c6871501b6)) (q (w 0x7641b780830426 0x76462081290d66 0x205409486b301fe 0x119423580091912) (w 0x29c13184671332 0x16c44d803f133e 0x98276 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,16711917600),(6,123159932829755),(7,8707921672962785812686),(8,810742502202146832),(9,53337301812014360908795231627752177681),(11,827042477460455760500823244872),(12,1753174),(13,1982578),(14,8560262142083443318919),(15,2040050),(25,1008923428546789520),(27,15704932439),(29,1982621),(31,16711942365),(33,36572404367797585294180384),(34,626472924476872042704532906165),(36,36574286124867380379582496),(39,1917106),(40,9335137998014544224463),(45,16980582621),(51,53199119357152700186869899),(55,8966158076146033025174),(56,626468692313877894762253312090),(57,8670960626971994349737),(63,623991300634986486338262065234),(65,46),(70,121510196502728),(73,1058466323049865370),(79,16912678936),(82,9335174031210549158072),(86,1271282688770091462077457424766480533688680471),(87,9150666051479267893383),(88,13209003797488033660998),(89,1058466322848489614),(94,133605830647955),(101,34155991763778153507848224),(104,133051108040737),(109,2064485),(110,8966104026902922125513),(114,129206173704365),(119,118210990121095),(123,128657491460124),(128,1094496220117393614),(132,1067469673812541582),(138,1094495670428213395),(139,1917029),(144,876611),(147,123155772473377),(149,72540862307588775084417062),(150,9187577555674732388532),(155,1058470171944542347),(157,16711917627),(160,1008919576698273825),(161,1135030261601017889),(171,16913350710),(174,123155504037921),(177,1080977166776803392),(183,55616380669045303061651592),(184,132506251927705),(186,123709823328401),(187,1916995),(188,247607957310063223079140941863),(190,91819019944070),(191,94018043199622),(192,98416089710726),(193,124804368777350),(194,626470505961059946005140193440),(195,9335115480016877224109),(196,14905419600110310195234),(197,92918531571846),(198,95117554827398),(199,99515601338502),(203,194621209395299),(207,16913268832),(210,11843318655411645177888),(212,11275657350),(213,15436415143),(215,31435871731116696058249230),(216,596758433233301089616807788576),(217,1139544312226996437),(218,7302553858654636807934968194465862),(219,9298280537014004162631),(228,1139543212648169641),(229,13208332681419566997559),(233,1139539913039126667),(234,113647623771502378138214455),(236,16913121358),(237,11544125578),(238,15704883371),(239,8744815157811736838315),(242,76473708765686172778922184),(247,1058470170803470504),(250,16911958075),(251,623952912849780535479989821454),(252,1139547611231649965),(253,7140032149418681856698464980369440),(254,8707655931444491026493),(256,66800678634040638034854036),(260,117269494144196338226946082),(266,8855446047466539458593),(267,11806208971389213605905),(268,1589895470011703334),(273,1135039054002921551),(274,1053962173599563979),(275,123709823844507),(278,1139547611097399374),(279,11437499272096421175334),(280,4746623651376612082807099439308832),(282,12081062034),(283,16241819827),(286,871585958027008451779867836448),(287,123155503333409),(289,129206576603275),(291,886441238941416141554826928226),(293,139102986346675),(296,2064438),(298,136904768463029),(299,29319845722928921512116294),(300,128657491427352),(311,11806479223652350337056),(321,1139531664017686696),(324,11806479192865622065184),(325,702630265642000443),(327,123709890822301),(331,2515266397298923014271456770277404),(344,9298253514317399441479),(345,14794739153262386675778),(351,3579060206902842753046),(353,1121529913046376658),(354,120960977641619),(355,12027736550504451858438),(363,968387729405624455),(367,69521536658088626178605256),(370,72846451619429427644571828),(371,1040445326866129038),(372,7564079388915934544008),(373,76170444013849974603464852),(375,9335137998013873062076),(387,138548934582330),(389,12175328519691929477130),(394,1085497268072366249),(400,98968060395691),(402,1441214007528063008),(404,76473708761182573486997692),(408,1072087206259336866963938205728),(412,16643473465),(418,1139523417747366029),(426,9335137998015013953709),(434,13245271208861257801798),(436,1139547611231781084),(441,96718677800160054364004384),(443,29319698144469983294652438),(446,116562259992721),(447,123709286916303),(448,130568453148416927244681254),(450,72846451650959024357851345),(455,9335174031206992150696),(456,279807093454649707523289243680),(465,9335110970919221928151),(466,12470512453668838203410),(470,1121528813870399656),(481,1508759207389298720),(484,8855410050012112601245),(497,1139543212648317117),(520,16242188509),(523,136903762043084),(529,119311441690777),(535,123708548259985),(538,138548934615101),(541,74961665925842512922214550),(547,8302021236950171861131),(553,1139544311152943261),(555,1135030266030686301),(556,123315045737123898500644930),(560,1134992874514653248),(561,2515266406971510306941989988876316),(567,121510733349021),(571,9335137995815923720368),(572,5131994359914411147643331310567456),(574,1013431426757615773),(577,1121528814205796521),(579,12618036865563303231567),(587,13208413754460270772294),(592,614091105974079552172769075408),(594,15705358563),(595,16242229475),(596,16242262243),(597,279803768576608877565914243104),(600,120406926213184),(602,8855473096552094556231),(608,8560329705974331482318),(610,1982518),(611,1982669),(617,1121528812594897041),(618,9298280541961470771345),(620,13282196226605859799080),(628,76473450479738445022986409),(631,9150670557827942711496),(634,5608458770086332391440),(642,9187564043225576104141),(643,133051108532248),(652,132505379938449),(655,720662262109593742),(669,15704752156),(671,138554706690072),(677,1121529913650340019),(697,72544293924475519219761333),(698,9335169527061702738093),(699,62265288029311899844223009),(700,9298276039463032750258),(702,1020099166546597742856454406176),(709,134704738541736),(721,136353266909241),(728,37783396393906147640672288),(731,76472675437228434505547921),(734,537329149327595157081480634511),(741,14351864145614343323654),(742,8486466158039661658246),(743,14315123789751604543522),(745,14942159955973048975366),(746,15089733908562725388294),(747,15089887040847405711394),(749,1080987069696835665),(750,8855486617253091852491),(751,3547439),(752,3350793),(754,3547409),(757,3514649),(758,3547417),(759,70730683838633239379574991),(760,14794739135668052885538),(761,66496823744058005826723980),(762,3187043),(763,3187015),(764,16913317990),(765,1089990971155439762),(766,8523368657784717525126),(767,19647258394225192691089440),(768,76473598089726430331855014),(769,12322933991431280402446),(770,255041945181199821217651351566),(771,12617969311017995788313),(774,12618009843414642122777),(775,3383607),(779,3547447),(780,1117024664621220021),(781,1035908187906162790),(786,3547457),(787,1085496717980950733),(788,1121523315976634537),(789,879038377109672928293121785926),(791,14942313105852063088706),(792,15052993570294320398402),(793,1035945575932190859),(794,3187019),(796,1080944184179867760),(800,3481935),(801,3514703),(803,3187027),(804,702641815480746012),(805,1139543211977072800),(806,113813212414094),(809,36574286156395326617550880),(811,827043686533867342118183862342),(812,1116972981198831736),(816,9335169527061702992077),(817,1053922586415644778),(819,1139531115939823763),(823,2941263),(824,31435871654542306642878486),(829,1540347076943732806),(831,11142297321521979711530),(833,1013428677374484683),(836,8671005660219488985293),(837,9335142492817743012045),(840,14757953769650516557876),(841,1139531116342476954),(842,279794095989347741577211330592),(843,111229477380744083554574439),(845,16107610289),(846,123708951314577),(849,1121530462130823314),(851,73450951463264434129682638),(855,76473524293741836190318803),(860,995409880751382663),(862,1616822506151526422),(865,15704653840),(867,12987052816778924843040),(871,684627416971264024),(884,12987052816778589241376),(887,98968060395688),(888,1013407234481520801),(892,41377150588621748051389470325377417416),(893,11142099159290017587238),(899,1139531116678127770),(902,1058459725644046478),(903,1058469622188753101),(905,80273610948662),(907,80273610948666),(909,118207634554944),(910,927840490828922958),(911,1916992),(912,8523328116589562314890),(914,1008886590141939808),(915,11806208973589243494429),(917,9003105606939157643476),(920,1053965472469295193),(921,76473708761179823500034248),(923,1139534415481471129),(927,34155991763778151293124625),(934,128657894621280),(935,1085485721589465289),(936,74962367014719950362837190),(937,1058460275534569670),(939,1117015867454570701),(940,116009685147786),(945,1085497268072161425),(946,1080949679992578107),(957,1008923972396064826),(964,1085496718383653069),(992,15705161806),(997,1085494517279621265),(999,1139543211977146528),(1004,11142189231282564972561),(1005,9298167937122211668057),(1007,11806425149670160793647),(1010,1058466323519627465),(1012,16913219643),(1017,128650981089335),(1026,15705358438),(1028,990878239617589387),(1034,2064618),(1035,1117025214175879373),(1038,138554170409056),(1039,15705260096),(1041,1094495120471548102),(1042,1139543212648243401),(1043,9664602161),(1044,12322934001327489499206),(1045,14832836817),(1046,113813011112078),(1048,3383655),(1049,1917146),(1050,31435871654537908059422734),(1051,9150621011627119288416),(1053,871584749913088801011032358944),(1054,132505379938511),(1055,86322065752118),(1056,3449209),(1057,3088705),(1060,1094503917638443206),(1061,3383599),(1062,36574286124865180886564896),(1063,13872496542763753201752),(1064,8707921672962785788108),(1065,5030631860934444735308793803636880),(1066,36573843430029008950460454),(1068,3481959),(1069,4464580488031405129753),(1070,1058466873409683663),(1072,972895730972352647),(1073,119311240405195),(1074,977397131509285006),(1075,3023183),(1076,1085466478122246202),(1077,11806425149669892284448),(1079,11807033183448947097632),(1080,1013428126947156118),(1081,1785963),(1082,11437526296992653131814),(1083,309519164374091654748703113254),(1084,118211527385238),(1085,9298276039463033012434),(1087,12416606354),(1088,139104596893867),(1089,995363693812990016),(1090,1139543212648366288),(1091,1013430877135569050),(1093,1139547611231568050),(1094,123709018415257),(1095,9335174031211086225629),(1096,3514721),(1097,2892097),(1099,1085491219751575712),(1100,3449143),(1101,2064602),(1102,29319845686888028321480733),(1103,1134987379708313724),(1104,80273610948672),(1105,1139534415280070816),(1106,1040449725382910154),(1107,1139534414675706009),(1108,139103322218696),(1109,34154552733070276633559054),(1110,1139544311153205436),(1111,121510599155912),(1112,36574286084320138514333728),(1114,19647073926779507122053142),(1115,2810167),(1117,3449175),(1118,3383639),(1119,3088727),(1121,136355885326525),(1122,26599578134329822517215302),(1123,108202661326189092844003375),(1124,139103053766856),(1125,1117015867252219958),(1127,136354475016249),(1128,14315123807345938333762),(1129,1139547611231617208),(1130,1860102650487037974),(1131,80273946034240),(1132,8486475169637500305608),(1134,1094504467595583658),(1135,19647258394225192422604814),(1136,3383631),(1140,1139544312227045589),(1142,1134992872366907451),(1143,1035913683047817277),(1145,13208413754460270542886),(1146,16644243513),(1147,132505111175335),(1148,9150670557827942449320),(1149,132505715417264),(1150,3481969),(1151,4464634531228745654297),(1152,1094503917571096746),(1153,968387732626915470),(1154,129206173802669),(1155,139102785249468),(1156,127007553347719),(1157,11806208971939372072977),(1159,16644513965),(1160,1035947767102824487),(1161,986406530055766216),(1162,4103505916690493054526937070523963172245274690),(1163,8302003221998886633617),(1164,1693488165703065656),(1165,78620316352528),(1166,1139543212648169648),(1167,6789163015433541066887),(1168,23878683284360327426474001),(1169,936862532081139847),(1170,1008926723457204320),(1173,136349642858551),(1175,1085496716772851885),(1176,13872496542762075086873),(1177,13208332681418425950255),(1178,1103514963975757970),(1179,129207784136843),(1180,1058466322848465038),(1182,11806461178466844147744),(1183,113648177664725744968204342),(1184,1139543212648317098),(1188,1139544862318485724),(1189,1139531116342493384),(1191,26296534923593984359268377),(1192,139102985822317),(1193,9187573055923731357912),(1194,139104060407989),(1195,1085481323139809415),(1196,1085497268072218825),(1197,1396172513092231218),(1198,132506722107441),(1200,1085491220020134095),(1201,98967590600758),(1202,1080943079768596527),(1203,113813011087495),(1204,2292179711696996176202508521848911),(1206,139103322103961),(1208,8966131047950527881366),(1209,1013428127551529110),(1210,1094495120404332698),(1211,3449191),(1212,1058469622188712090),(1214,1013431426891849943),(1217,9335137998014275797193),(1218,1139543212648243404),(1219,120410617782426),(1221,123709622509772),(1222,103915929870492),(1223,968389382498336903),(1224,123709823778973),(1225,116562259968199),(1226,68010194893611054520688790),(1227,986407629500252314),(1228,136904298930380),(1230,53329938096153),(1231,123709890977992),(1233,123709555343511),(1235,123709823844503),(1236,96718529974000387191210001),(1237,11806925099258993901600),(1238,9187577558973267247304),(1239,1013428677710078103),(1240,132506252378321),(1241,1042418959786412277015595376678),(1242,1117010365533331514),(1243,123709823721632),(1244,139104060383445),(1246,977398780709625990),(1247,12987016787981636993041),(1248,1094495120471548054),(1250,133605831188693),(1251,1094498968963555482),(1252,1058466322915647686),(1253,1013430326775750810),(1257,136905573990569),(1258,118211594494102),(1259,1080982122229792827),(1260,127008090284167),(1261,127007620407462),(1262,1099011915513651410),(1263,139104597278893),(1264,8634067138824709456076),(1265,73450914556265487358607560),(1267,8855450584058294812829),(1269,133605831155925),(1270,34155733486843123370377230),(1271,62871485144761566481203340),(1272,1121528813870252208),(1273,1544788004408262688),(1274,29319698144468883111936022),(1275,123709622419609),(1276,1094503917571219669),(1277,1139539913509396685),(1278,114363102445713),(1279,981904030141407378),(1281,29319698112943136233275424),(1282,13577312604388730871887),(1283,623993417178057513059625566343),(1284,12987052816778052313120),(1286,534854176828936409132123234440),(1287,1035945575864393792),(1289,139103321661585),(1290,12987016787981637378080),(1291,9298240006267967611082),(1292,120960977551507),(1293,119861331779735),(1295,123709823844505),(1296,3514711),(1298,70730204160228680669446282),(1299,1085494517682217105),(1300,8486488679886492393677),(1301,8486466158589753508040),(1302,118761685926023),(1304,114363102478471),(1305,968389382498762887),(1306,299615645461891771489036132384),(1308,1085495067303846033),(1309,111225344855148633803726895),(1310,1121520017039089872),(1311,120960977617047),(1312,132506990280809),(1314,100949475365906288218857546),(1315,103915862712458),(1316,1040450275608510671),(1317,76171292834334579537576138),(1318,1445780281935847462),(1320,1121530463943221474),(1321,73450914551754191149842636),(1322,133605831123122),(1323,5132029055486026288220689879654604),(1324,1085497266528559277),(1325,12685041810),(1326,9335151511563212128460),(1327,8966158070098450620623),(1328,1085481323207401670),(1329,123708816728209),(1330,1445722007819452472),(1331,972895730300936330),(1332,596758433233301074223644999712),(1333,571996609764109550677863374870),(1335,119857237680263),(1336,8265082710607321956496),(1337,8265109701964690702432),(1338,98416425255046),(1339,139103322177693),(1340,454634856505781752285016908601761049657410),(1341,986403230916862106),(1342,12618009843415447429145),(1343,76473450479738995181469900),(1344,849303339624973870246088081440),(1345,133605831098514),(1346,1058466322848006215),(1347,73450730012249808406995078),(1348,1094498968963571890),(1349,1094498968963571858),(1350,981902926401323098),(1351,1058466323519676623),(1352,127008761233542),(1355,34155991687204313848217632),(1357,1139543212648267957),(1358,9335169527061367455956),(1359,118211594018951),(1360,1062978719844114637),(1361,29319845722916825407553565),(1362,986406529988247702),(1363,63475173277808086433841299),(1364,120410952876179),(1365,118761685926041),(1366,139103053611165),(1367,9335169527061367455961),(1371,1085494518957547718),(1372,8966203116541158547657),(1373,129207784521866),(1375,118207634554904),(1376,132506990485703),(1377,132506990485680),(1378,1094504467595583665),(1379,2908499),(1380,76171477315286115515269330),(1381,1094504467595583690),(1383,1139544311555875029),(1386,846853145309220565352855535686),(1387,986402131404865678),(1388,129206173384803),(1389,129207382007947),(1390,1058466873409249419),(1391,84122774093878),(1394,73450766923757856256327884),(1396,1040455773166624902),(1397,1058470171944542378),(1399,297137347494716231541116469282),(1401,76473524293741835720483018),(1404,279794095952418218034696757270),(1405,1085491220020125856),(1407,127008761258150),(1408,133605831139541),(1409,128107534688406),(1412,9335137998014946812064),(1413,127008760782983),(1414,127558852821160),(1415,1139544862318362829),(1417,1085496717980852429),(1418,188030850195478),(1419,11544125595),(1420,1058470171004977307),(1421,1040450275608436886),(1423,136903761952921),(1425,139102919409821),(1426,1139539913106604205),(1427,117657945956491),(1429,1139543211641249949),(1433,1035951066040360999),(1436,1121528813870399654),(1437,9187573052624995147992),(1439,1121498023584948377),(1441,1139544862318100653),(1443,1058462474557808840),(1446,1121528814205796553),(1448,1139547611231772898),(1450,9187564034978970435768),(1451,129207784546474),(1453,113813011087511),(1457,1058458625998422187),(1458,114363102224523),(1459,1058470171206344843),(1460,12987070831177165439005),(1463,1008927827197239452),(1464,12322934001327489499150),(1465,279805884750272098667825020966),(1467,98967590600762),(1468,36574286124867380446691360),(1469,1094503917571063974),(1470,1035945567341568064),(1471,1094503917638443174),(1473,995415378779332754),(1475,9150670557278186635437),(1477,1085495068646342832),(1480,1139543212648366256),(1481,1139547611231781052),(1482,8966104026349072146571),(1483,9335169526511208628397),(1485,123709286916241),(1486,1139540462124204220),(1487,12987016787981905813536),(1488,1094498969366208720),(1491,1085494518957547689),(1492,1121528814205984944),(1493,1085491220020134100),(1494,1139544862318485692),(1498,1094503917571219657),(1499,9150666051479267770541),(1500,65894353330339971014918343),(1501,8892398125847945208020),(1502,11142342363015744405542),(1503,1058466322915647630),(1504,1085491220019675289),(1505,1117024664621293736),(1506,1117015863091470423),(1507,1117015867252736089),(1510,1085491218744606873),(1511,100949106403997718168330257),(1512,1544791303614152742),(1514,1080977166776803382),(1515,1013430323420307610),(1516,1013428127618662560),(1517,9335115471767452614812),(1518,123709823778961),(1519,1058466322848104590),(1520,9298086833846011830353),(1521,108202698242195238399959087),(1523,981899631557959818),(1524,9298194954321929101383),(1525,702614872478982169),(1526,9150666051479267508390),(1527,129758144512172),(1530,9298240006262598221958),(1532,1116991675178483832),(1533,8671005660219421343883),(1534,124806650757288),(1535,98967590600871),(1537,13872496542763753201720),(1538,1099011914909573335),(1539,1094495120471548039),(1540,995413729243398294),(1541,13208413754460270772262),(1542,71032878391039350506381512),(1545,810742502202212376),(1549,1139547611231748280),(1550,15704416314),(1551,1917043),(1552,1117019159478525991),(1553,1044962122311016615),(1554,1094495120403939478),(1555,1094502817254269129),(1556,1094495120404390089),(1557,7969961829223145488518),(1558,29319845682389374684241934),(1559,11806425149670160719904),(1560,11437247068317056942099),(1561,1085466478256726161),(1562,131951059410991),(1563,131953811923116),(1565,72543223797119520225738892),(1566,9150688561780017922200),(1567,12322888959833724805134),(1568,5301739535),(1569,76473708761182573151494313),(1571,1058466322915647503),(1572,1040455772965273766),(1573,1058466873409659027),(1574,1058466322915647623),(1576,1085496716705767594),(1577,1085496717511073962),(1579,8966099522201434030248),(1580,8486515704233438339277),(1581,1013428677642551441),(1582,9335137998015349260457),(1584,9335137990317962666160),(1585,1013430876934668495),(1586,1396207697464320050),(1590,1139547611231649980),(1592,129207784661199),(1593,1116971876787626000),(1594,96723215802784978410266656),(1595,927820692370874383),(1596,12322861933837510909966),(1597,279807093454708262015361998880),(1604,16913399920),(1606,76472675473257231524511897),(1609,113643491624268673533354039),(1614,942144),(1615,98967926169768),(1618,1982698),(1619,16644915320),(1620,136355147104376),(1621,9150666051479267508358),(1622,1040449725315760209),(1623,2064491),(1624,1916982),(1626,138550546104488),(1628,2064626),(1629,1080990361922691111),(1631,1982682),(1632,14630977560),(1633,1785910),(1635,465519862336850895076083253388),(1636,1116976276981882938),(1637,1094503917571096749),(1641,5132066197314019215469570044534936),(1643,16108044400),(1644,1139543212648317100),(1645,83568722706455),(1646,1040450275608486038),(1647,14631419982),(1649,111225640025575111036100625),(1650,1139505824017874968),(1652,8670987639219748421766),(1655,1094495120403906699),(1656,435805674616520401644369838214),(1657,9150512881256066572303),(1658,1135033563759697991),(1660,9664618512),(1662,10201489432),(1663,16241590296),(1664,15704719384),(1665,14630912016),(1666,1139534415481405600),(1667,601709891971112877298493800648),(1668,1094495670428688586),(1669,15436824678),(1671,15435980902),(1673,16242180192),(1674,1058466322848464911),(1675,16107069552),(1677,9150666047630171045977),(1678,16643981427),(1680,1117015867252219962),(1682,15705309280),(1684,8966176086146227060875),(1687,1139543210836074669),(1688,119856566452358),(1689,1139544310817661106),(1690,1785920),(1691,13825368142),(1692,1139531116342124698),(1693,131956025983035),(1694,16107913328),(1696,9335169527061703123170),(1697,614091105900292572028834799814),(1699,1085484072322023622),(1702,1008889889078911009),(1704,47153494035810483368894497),(1706,1139544860908748956),(1708,1139544861915750605),(1710,8302021240799134081227),(1711,65289853522512868277403784),(1713,990912328505090187),(1715,166029477330958),(1717,702645114417717281),(1719,702645109116059681),(1721,74962256293718157952106630),(1722,74962256293708266441162890),(1723,1508759207657734176),(1724,918831641232777354),(1725,515044717463179285298995609736),(1728,9335065929424584671392),(1732,534854175943384603354314457224),(1733,123709823811729),(1735,1008919575892967457),(1737,118209513709706),(1739,29319845682389375690997777),(1741,1085496717645291693),(1744,1062978718233100426),(1745,1094498968762245330),(1748,1139543212648112304),(1749,240186966941167111731060932625),(1751,139102986330258),(1752,1139534415279661201),(1753,139103322177681),(1755,6912663591),(1756,1062978718233141386)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2397854 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x316c35981550ee9 0x266437a8009029a 0xfc235846708ca 0x2602d889b0276) (w 0x139426a85670b1d 0x18a40f7403f803e 0x314c2ed405b8946 0x1a241a3806d03da)) (q (w 0x18e289831306c2 0x1a615e896719e9 0x21da036c035024d 0x1bd4385870504fe) (w 0x56451c895b0342 0x1634230812704a2 0x20c036810304c6 0x185c32d8493029a))) (q (q (w 0xf9c12b8655117a 0x634075806300d2 0xe84089811b01ae 0x242228a190896) (w 0x109400c842b07fa 0x332c2fc8431033e 0x226c58f8313003e 0x16843594063902a)) (q (w 0x142c241406997c2 0x534089891e814f 0xdac45e865b0926 0x17e434481d9090e) (w 0x6400281db1202 0x3fe44d88150626 0x322407f811b0315 0x286413a801f014e)))) (q (q (q (w 0xc4c22283a10896 0x29e44d8009102a 0x3fe58b84ff1029 0x32d422580a7067a) (w 0x10941fe800900c6 0x2c7c1898431033e 0x112a031c89b102a 0xcf444d800901fe)) (q (w 0x65444d88150626 0x13b40588626814f 0x164440a889b099a 0x33d4243865110b2) (w 0x7c2b381930bf2 0x205418984450742 0x3fe0ec889b0012 0x3fc251854b0aa1))) (q (q (w 0x111400f85670866 0x109400c806304e6 0x205458f831307fa 0x63a07fc89b0012) (w 0x286407f8a311ac6 0x2c7c1898063014e 0x18e40a889b0012 0x28a456581df1201)) (q (w 0x2a3c15d843706f2 0x2942053c3190fca 0x72c12840ff8ace 0x121c32888590253) (w 0x3fc24f84a30bf2 0xae421b870f0742 0x29c0ec83fd056a 0x205403183e5032a))))) (q (q (q (q (w 0x4ee00f80091136 0xc40da85e10cf9 0x124c07e82bf06da 0x16441318143142a) (w 0x12f4266819d0346 0x17b442c865b0162 0x183432a8651117a 0xff406d857b01be)) (q (w 0x17e40ec8567013e 0x6540538a5319ea 0x2444d806307ca 0x127c09d8999033e) (w 0x94400f881501fe 0xaec6658c588063 0x1f9454780a7086e 0x127c09440a78632))) (q (q (w 0x226c18981d903de 0x30ba094c8150322 0x31dc3558151086a 0x246208d8b0226) (w 0x4a209dc89b03b2 0x121c32888590062 0x266438783a10bf2 0xf9405381d907fa)) (q (w 0x2444d881500c6 0x4ec1014129803e 0x8ec64485d70416 0x98412f86270cd6) (w 0x68424f817b032e 0x32bc00f853d118e 0x226c4bc81d901b6 0x27c04180df102a)))) (q (q (q (w 0x185c2ef8625084e 0x121c32888590caa 0xff44cc870f0742 0x18c1f280a703b2) (w 0x7c004889b102a 0x9440188cb5035a 0x2c62094c5f90252 0x25e418981290946)) (q (w 0x205444d801f1332 0x154c16282348253 0x4a421b83ab07b2 0x226c03183e50062) (w 0x2f42094c01f0012 0x2a0c30681a1093e 0x6dc224811904a2 0x67c5da85f90602))) (q (q (w 0xf940538129085a 0x27c00f8009102a 0x1a209dc89b00c6 0x23145228c8909aa) (w 0x76424386510c82 0x1acc2d086ca80d3 0x53403a8d7a8287 0x32241b58a15187e)) (q (w 0x44c08d814309aa 0x2f3c03483090896 0x194445e86410cb6 0xff409d83a1090e) (w 0xc0c15a81d90062 0x6dc216819f05f6 0x18c1f280a70602 0x2ed42fc80091136)))))) (q (q (q (q (q (w 0x20c00f88150252 0x342418984168063 0x2400f80310032 0x155a018c8151136) (w 0x112453a80b50306 0xec4516831f07ee 0x2451f40639a12 0x36dc12840699136)) (q (w 0x291431f8977097a 0x18c00c8495033e 0x17e400481d90612 0x226c40a83190562) (w 0xba053c031003e 0x18fc4bb8247028e 0xd8417f82f30696 0x11240ec8309014e))) (q (q (w 0xc418c82b10012 0xc4c00f85650576 0x60c24f889b102a 0x7c2a984a3063e) (w 0x1a6034889b102a 0xd8462081f70105 0x2b0c5a68143040e 0xaec0348c8909aa)) (q (w 0x642a985650ace 0x764189800900c6 0xc6425185f909ee 0x7c018889b102a) (w 0x1a42a486a280d3 0x88a034c031003e 0x12540a1819f007e 0xd2c1a883611882)))) (q (q (q (w 0x76418480310012 0x29e44d88150632 0x6467a84e1036d 0x226c40a803100c6) (w 0x2a0a094c01f0012 0x112408c801f00d2 0x942034c89b0012 0x18fc45d83ed01be)) (q (w 0xc40318019014e 0xaec09483a10012 0xc4c00f80690756 0x27c44d88150632) (w 0x13845f185f88277 0xc40318019099a 0x7c004889b102a 0x80c1088774833b))) (q (q (w 0x68426885d70456 0x1e410181b909b2 0x19ac2fa85d30cee 0xabc0cb825b0cd2) (w 0x2f8c0d081e102f6 0x9d42fc8cb5118e 0x165c59d856704c6 0x38c041819d0b1e)) (q (w 0x25dc1f6825101c2 0x18fc2ef86171176 0x4a409d80a70c8a 0xe841d582bb05c6) (w 0x32bc29e857b00d2 0xc4031801901b6 0x764189801f0012 0x1a644d88150632))))) (q (q (q (q (w 0xeac15d88151632 0x2164058889b003e 0x11141d083e70ca2 0x67c20480690896) (w 0x205401880630032 0x27c00f80091136 0x190431540a7899a 0x23143288197065a)) (q (w 0xe841f3807f12d2 0x27240ec836b088a 0xbdc17e85f91912 0x133405384e109ca) (w 0x1a421e8caf0a7a 0x18c00c819f0812 0x2444d88150062 0x1c2a03fc09f003e))) (q (q (w 0x206a053c6f50b42 0x76450a8be1007e 0x2efa01fc4930062 0x7ec1b0803f003a) (w 0x29c0a98b690926 0x22f4089811b0cb6 0x111450c83a107ce 0x6420480690896)) (q (w 0x226c40a803100c6 0xaea00ec01f0012 0x14cc2c7850b0aca 0x7c1b0836b1912) (w 0x27ca01fc031102a 0xe8405383e702a6 0x226c22584450226 0x5fc48040b18812)))) (q (q (q (w 0x30346b18a191462 0x2c41b0803f03b2 0x640cf807f003a 0x226c40a803100c6) (w 0x27c034801f0012 0xf9c07c83ec803b 0x179445d8827012a 0x310430186450c7e)) (q (w 0xdfc644814303b2 0xe841d58bab1736 0x12642228361029a 0x18c00c801d092a) (w 0x2444d88150062 0x7604f8069003e 0x212426d8b191495 0x2245fa403f8946))) (q (q (w 0x27241af883d00ff 0xeac01f82b10c66 0x25622584451432 0x18c00e82bd00d2) (w 0x2444d88150062 0xaf404a401d803e 0x226c40a803100c6 0x256034801f0012)) (q (w 0x20541af8d4700fd 0x9c08486f880ff 0x18cc03f8bf5059a 0xeac40a803100c6) (w 0x226c50c844b088a 0x1fe00f80690012 0x1cc058c18f1969 0x1fc41e892f1462))))))) (q (q (q (q (q (q (w 0x112c01880630c66 0x1a422283ab1432 0x205444d801f0012 0xfc09b872080e7) (w 0x7c03984a31202 0x226c50c844b102a 0x2aea01fc00900d2 0x205400f84a3126e)) (q (w 0x24034889b0896 0x1a455d881480e7 0x3e601889d280ff 0x11142a380310b25) (w 0x7c44d800900d2 0xd40b4809a8213 0x81403a80770286 0x231c0d086750bbe))) (q (q (w 0x327c12881ed0106 0x3e40848273167e 0x74403f849f0a8e 0x205401880630032) (w 0x1a4222801d003e 0xfc0ec889b0012 0x41203fc0730bf2 0x29e207cc03502d2)) (q (w 0x4a61a5832b0556 0x10141ff836d0922 0x50c50f819f024e 0x36408980d701f2) (w 0x288444883e707da 0x10f406d8caf0c86 0x205401880630032 0xe8450c844b012a)))) (q (q (q (w 0x2403484450756 0xfc0ec889b003e 0x72a00ec01d04e6 0x424128801d0ce6) (w 0x205401880630032 0x1cc2fc803f03b2 0x7c44d8009093e 0x1a440a807f0a02)) (q (w 0x62c0c680b0803b 0x1a444d8a19003a 0x226c225811b0012 0x7ba00ec0690012) (w 0x1af425c403181fe 0x342c66180df0342 0x8d405d844d1982 0x138c096403f8452))) (q (q (w 0x13c12586ef1836 0x158c004883303f2 0xa72034c01f003a 0x92c034887f022a) (w 0x31b40fc8833009e 0x1a600e8009003e 0x33040af800d047d 0x235444540739a6a)) (q (w 0x253c15182290c3a 0x330c69a80df00e6 0x2d4427b8b231982 0xa040fc8263053a) (w 0x2c7c1fe819318da 0x274c20b80191332 0x158c1b480690a1e 0x1fe00e8009003e))))) (q (q (q (q (w 0x640c9803f0105 0x222c24f84e3099a 0x306c18082bb079e 0x266403f8cd309ee) (w 0x143c4e98b1f082e 0x7c2b1836900d2 0x11201fc01d0012 0xe3c1268255014a)) (q (w 0x31b40348509007e 0x2400e81f906d2 0x16b43f34009803e 0x116200ec0090f16) (w 0x7e247849306ce 0xff42038c070031 0x2e6c1cb83c8807f 0x1165318bd91316))) (q (q (w 0x114531838717b1 0x1a6433852a808b 0x181203fc4cf187e 0x204a04ac0770426) (w 0x2963ce876b127a 0x412058c26b0361 0x274a06bc10b049e 0x23a427441098ac6)) (q (w 0x844294412d8a12 0xd7402c85fc826f 0x124209dc861114a 0x23f444885290b6a) (w 0x54e15386210c46 0x1bac3648a130fe9 0x6760a8815502b2 0x1b220d1c9750201)))) (q (q (q (w 0x2a1a0d6c7f502c2 0x1bec2e741b5800e 0x6de13282670412 0x1cda0e5c0e11861) (w 0x14440c341d193ee 0x424126838e830f 0x2f2084cc6d11a6 0x10641fb41df8946)) (q (w 0x299c57f41ed8752 0x7be25182cf176a 0xea452a89eb1855 0x7ee24088ac83ef) (w 0x1b5a102c62705c9 0x82636686e102b2 0x2612105c1510dfd 0x1f9415d42138cc2))) (q (q (w 0xa3c4c84223951e 0x24740e482208457 0xedc08c80928443 0x1d8a049c79111ae) (w 0xd443cf8a0f0a12 0x12c211cc34916e2 0x68e0d183b1153e 0x128c02b8b0b0115)) (q (w 0xd240d18a0f1202 0x22e2d0877480af 0x49c59181a38f4a 0xd3c470865b0922) (w 0xdb4228807500ae 0x68a02bc7970d6a 0xc24616812708ea 0x114403a86b500ae)))))) (q (q (q (q (q (w 0x30cc6d440578f2e 0x1e4c20389ed0f3e 0x8ee11980b7184a 0x1e4c11c866f118d) (w 0x91e38d8c248473 0x127c251879b0472 0x232411d875d0aae 0x242d087a30f4a)) (q (w 0xedc22783090eea 0x1f445084b10106 0x114403a80570102 0x8e604980578f2e) (w 0x8e4245808b1105 0x2543ae408b887a 0x8e635a879f06de 0x1e5c20380090f45))) (q (q (w 0x22ec24383fd1756 0x2df411c83510c7e 0x9c04084cb0f36 0xeac4508083004a) (w 0x112418483a1076e 0x1e4c03a808b0896 0x11a402b408b8126 0x15c357844880af)) (q (w 0x8e43ba85a10f4a 0x1404584a30f36 0x204041800711ae 0x2dec3cd408b8f26) (w 0x12c45ca82468473 0x68a11dc3b1153e 0x164225824780ae 0x91c224424d8126)))) (q (q (q (w 0x22c12688a1076e 0x214a045c23b0126 0x7444db8499130a 0x31e420383c2848f) (w 0x91c3cb812706da 0x1e4c1a483090626 0x8e2123c7a30d6a 0x1e7c61a836f00fe)) (q (w 0x15c123844515e6 0x1ad42d087a30f4a 0x2043ba80090106 0x4f40898025004e) (w 0x8ec3c9808b0962 0x267a012c0750126 0x7e40844057885e 0x14245508a7e8117))) (q (q (w 0x2ea40de83ac8127 0x2ed415d41099672 0xcec222413d93f2 0x30a41d8839b14e2) (w 0x204075814a837b 0x35412981348473 0x41206ac00b00ca 0x101c1f34135879e)) (q (w 0x202c37487ec8477 0xc3c55d42478fa2 0x93e19d86b8849b 0x7f2129c0231245) (w 0x7f615382a3040e 0x4d212ac83d1a85 0x24146d0413587aa 0x32e10880ca84af))))) (q (q (q (q (w 0x21aa006c00d0efd 0x986138840d14ca 0x99e36f859f0dd9 0x1c5c2d58aeb0cc5) (w 0x13fa139cd310306 0x351a13bc31d16ca 0xfd45aa83d30622 0x130c0e68bec852b)) (q (w 0xc140e784f08563 0xafe2d686fc839f 0x2a2a0d2c1a510d5 0xb16612806f0232) (w 0xb3652d88c30aa5 0xb96088807d0295 0x2a0a17ac5ad0f15 0x2ce217dca9107e6))) (q (q (w 0x22ba180cbff17fa 0xd6409d85ef176a 0x297a09dc10105aa 0x40409d883d1056) (w 0xb5613b81da8277 0x3144187892f03b5 0x46c0c141db86f6 0xb144c380f301e2)) (q (w 0x59417242c58762 0xfd425f8da285cb 0x12fc05b83fa8623 0xc42195c54f0aa6) (w 0x112188c32b0b0e 0x267c5e0404582e6 0x104c6d54173979a 0xfaa138c15f04e2)))) (q (q (q (w 0xd32196c2c1080e 0x112418484511aee 0x34bc2ba4347889e 0x9b412f42218442) (w 0xd3e2068606869b 0xbba1b8cc611291 0x418542ef9b52 0x17dc31a82c7002e)) (q (w 0x117c48a88d114f2 0x124c2488a09081e 0x188c47088fd1122 0x61b5861d0c42) (w 0xa3a00bc2ef1239 0xb5427f428f912e 0x1bb4454850f164a 0xfbc38786df0b3e))) (q (q (w 0x262c20d830f0ea6 0x357468442c78db6 0x1b6c20d88a91066 0x1bb42ce86e485ab) (w 0xb1c65282d505df 0xb1e20a86db06fe 0x53434386970935 0x23d40d08a351366)) (q (w 0x1b5c37584cf0da6 0x10744c583fd0106 0x341c16383490202 0x1b8c16383490836) (w 0xb540f2853e85ab 0xb5620e84150836 0x26c440b850b0941 0x262c20e82d50dce)))))))) (q (q (q (q (q (q (q (w 0x142c56242d5882a 0x1b5414486d68617 0x156c2bf86a10c4a 0xc2c00d81e50dda) (w 0x106c1fe8afb029a 0x1e24266841d0dd6 0x262c2858537040e 0xa2616a84151362)) (q (w 0xa24454899f04cd 0x166c00d42678836 0x267c1a086ed0d4e 0xfbc56442899152) (w 0x10742d785070ea2 0x99c16a84150836 0x23740c38b6284cf 0x79428784a309f6))) (q (q (w 0xa2420a82670dda 0x1074163834905aa 0x61e680841b1316 0x1b6a133c5a10dd9) (w 0x24843728cc117be 0x1b3435482870b56 0x16843768a771b66 0xa2636a86d7030e)) (q (w 0x1b9467f8d291981 0x1b54368828903ae 0xa26614899e83af 0x269c24e80d11982) (w 0x61c0eb814d0296 0x46c66040d18dae 0x25d466040d181a2 0x34402c805519fe)))) (q (q (q (w 0x33fc4e08cc080ab 0x1560c38055157e 0x10e2068c2890201 0x61e28488251372) (w 0x20220ebcb7b0035 0xf6c06a42c781aa 0xb9206ac1111012 0x1ac4f742d5964e)) (q (w 0x35641580d48617 0xdf415d82c913f9 0xe1e21e807286f3 0x44c0428bdf1a01) (w 0x353410483870dbe 0x34e43578bee871f 0x3394680850908ea 0xe4e089803b013e))) (q (q (w 0x52c371875916f5 0x231404082bd0582 0x45418483a10d9e 0x11d45918d39178a) (w 0xec04f8d010012 0x44c1c986e70aee 0x1b7416a83870dbe 0x5346a686e10412)) (q (w 0x1b3a1c7c38f0db6 0x2a940a583b30102 0x11d41334393957e 0x8fc1c98d0115ba) (w 0xe1c36f8113071e 0x8260a68d4d0412 0x1b5a133ca890035 0x11a452b43878412))))) (q (q (q (q (w 0x2ec05f8448871f 0x13c234824b046a 0x6143e743939066 0x202a0c2c4690c96) (w 0x1dc43e38cf30c0a 0x14545ce8536872f 0x11a4224439b856a 0xeb62ab801a873f)) (q (w 0xece29b8ac31739 0xda21e0c6a70035 0xdbc04a43c38202 0x6d60da801a812b) (w 0x336a1b7c47b071d 0x278a1c7c0df0412 0x27721edc4a3070a 0x6a201cac90ada))) (q (q (w 0x15645d6440d91ba 0xec61d8801a8833 0x6a119c2330035 0x154400d441b8ad6) (w 0x109e2a7801a884b 0x6a215c5530035 0x128c00d442d8aaa 0x10c629e84a8885f)) (q (w 0x6a219c5490035 0x14f41de44378a8e 0x10e62b1801a877b 0x6a220c5690035) (w 0xeac00d43a98752 0xebe1d7801a8757 0xefa1ddc53d0775 0xedc00d43bf8a7a)))) (q (q (q (w 0xed61da801a876f 0x6a11bc53d046d 0x25d400d444d8aca 0x115629e8934889f) (w 0x6a22cc53d094d 0x21ec00d4461938e 0xda61b4801a88cf 0x6a235c8e90035)) (q (w 0x14f454e44739592 0x120e567801a8903 0x6a244cab90035 0x271400d44a19092) (w 0x129e52a801a8947 0x6a0d9c1b30035 0x2b2c00d44a992a6 0x12ee411801a896f))) (q (q (w 0x792261c72b0035 0x14f455741e58a7a 0x13563a8801a89a3 0x6a26bc9eb0035) (w 0x45400d40dd81ba 0x1366545801a822b 0x6a26dca510035 0x294c00d44e39496)) (q (w 0x139e5d0801a89cb 0x6a274c5790035 0x301c00d44eb93c6 0x13ee602801a89db) (w 0x6a280c53d0ae9 0x2c0400d45079726 0x1456541801a8a27 0x6a28dcc290035)))))) (q (q (q (q (q (w 0x309c00d451d984a 0x149e636801a8a47 0x6a294cac50035 0x180400d452f9202) (w 0x15064ee801a8a7f 0x6a2a2c53d1971 0x33bc00d45479a0e 0x153629e8d128a93)) (q (w 0x35022a7cd330035 0x14f433045518a7a 0x15564b8801a8aa7 0x6a05ec0bd0035) (w 0x342400d41018202 0x156e572801a8aaf 0x6a2aec9b30035 0x315c00d454b8a96))) (q (q (w 0x1586447801a8abf 0x6a208c53d0821 0x14f4345456396fe 0x159e29e85fa8acb) (w 0x6a2b4c53d197d 0xb0c00d406f80de 0x131e29e84c68587 0x6a0fcc1f90035)) (q (w 0x4b400d406380c6 0x16e02d801a825b 0x6a229c4530035 0x14f426240ff81fe) (w 0xee29e803a898b 0x6a01fc03f0035 0x4ec00d40318062 0x7ee0fd801a8277)))) (q (q (q (w 0x6a0f7c1ef0035 0xcac00d41df83be 0x4f609e801a8657 0x6a012c0250035) (w 0x14f411042cd859a 0xbee17d801a8443 0x6a045c08b0035 0x270400d41f783ee)) (q (w 0x7b60f6801a8ad7 0x6a0dec1bd0035 0x14f410942c5858a 0xc46188801a8427) (w 0x6a144c2890035 0xf0c00d40d181a2 0xf6e1ed801a8787 0x359a00dc4030035))) (q (q (w 0x31cc35a4403904e 0x330c135801c8a7b 0x15e02b81748adb 0x10620bac7650f0d) (w 0x5443ae44198502 0x15c650986b08adf 0x2f5a2bac16b11e9 0x15e60b385778226)) (q (w 0x232c0ac82870955 0x122c59185570de6 0x291426780688957 0x146c25080190ed2) (w 0xe643b085dd05e6 0x1db418483330632 0x2272034c48b06c2 0x2c8c25586f308a2))))) (q (q (q (q (w 0x1314108877100d2 0x2465882511986 0xd843b6875d0eb6 0xe662b786f280d3) (w 0x1b4c4ce876708fe 0x5542b887668957 0x12ac2b7c75d02b2 0x2740328ade8957)) (q (w 0x11d466145718296 0x1c4a255c4ab0de6 0x1f4040883f0be6 0x1a439e40998132) (w 0x34c28c8a130ece 0x258c0e2810280d3 0x202414c829b15be 0x26404d80690272))) (q (q (w 0x49448380f880d3 0x2b7c0a5883f0246 0x1a604c806900ca 0x40c2e281c50b15) (w 0x48c0928adf01f2 0x2742b88065107e 0x1fa04cc0690146 0x1db43b4836b0422)) (q (w 0x14e43b880190992 0x7340358423137a 0x4140e28275037e 0x3240b789630262) (w 0x20fc38985b7191a 0x20439e876115be 0x26403a808500fa 0x1d74509876700d2)))) (q (q (q (w 0x16dc646896280d3 0x1a401a803d107e 0x1bca01ec4ab029a 0x1b4a01ec03d0ade) (w 0x330a034c03d0732 0x57c3b3807f8af2 0x1a401e86d30eba 0x218c5918cc2807b)) (q (w 0x1b4c24d8a770852 0x1d740b0815b0ece 0xf435884ab029a 0x1bcc0aa875c80d3) (w 0xf601e86b100d2 0x1a615c83df0401 0x94204cc1f1053d 0x146461b403d807a))) (q (q (w 0x24fa081c09b013a 0xc64591410591ea 0x7ac4a08832824b 0x22a43a641398b8e) (w 0x24c18a8b0d09ba 0x25041b7874c82df 0xecc0b78c9f107a 0x230c18a841b0882)) (q (w 0x2c4654416f8872 0x2ab409380b1903e 0x327c4ac8941038b 0x15641d9883d043a) (w 0x230c18a841b0882 0x7360b7848b0872 0x2c3426e85310389 0xecc0e6821d0126))))))) (q (q (q (q (q (q (w 0x230c2ac816f0916 0x106c18a86ef0272 0x3182049c3ad0872 0x4e60fc850703e2) (w 0x5be291851b0a65 0x194c2d1836d0a79 0x6c20e2c4070092 0x13340e28797119e)) (q (w 0xdb41cb41c58a66 0x7143fa86c90f8e 0x2b044ac84a51392 0xda100cac3040e) (w 0x9d61cb8037885e 0x31dc506813f068d 0x124135892b0b46 0x91a18ac083024e))) (q (q (w 0x188c3028891006e 0x1afc3de81fd00ee 0x9d418a8797119e 0xd8441e882b05fe) (w 0x10cc0b780190402 0x20c2e18559086e 0x7c40f98279024e 0x2b0c103821d193e)) (q (w 0x145c0d98191032a 0x2324234847508a2 0x34943f98048806f 0x25042e18559194e) (w 0x87464f81f1024e 0x114428b8191032a 0x64561846908ea 0x5bc01b88c90a2e)))) (q (q (q (w 0x2e5a01bc5171192 0xdc2e3804983e2 0x1cc4329416f8a2e 0x49c2ab8ca71a4a) (w 0x14644d88a71099a 0x34bc29a8361107a 0x15640b7840d1586 0x2cac4ef81f103d6)) (q (w 0x145c0d980370b8e 0x140201bc5170272 0x4e601b80090092 0x34720b7cc1f006d) (w 0x41c5e38c9d1162 0x1a4c09f8145030a 0xa040c8819504f2 0xf4c1f085590426))) (q (q (w 0xdc456185530576 0x14040f8816f0a2e 0xce2083c0370012 0x35bc3ba413f8b4e) (w 0x60c0a285a701f2 0x61409386670d26 0xfd409f8107029a 0xdc415d83e107a6)) (q (w 0x13f4109831f097e 0x2b0c29a816f09fe 0xa6c0f881eb0272 0xdc00485530a02) (w 0x67438440378a2e 0xa6c28041078f46 0x4fe01b85688273 0x340a0b7c1ad0f45))))) (q (q (q (q (w 0x61669a800d02c2 0x145c1d9419d806e 0xaea0cec19d043a 0x54412c41ad88f6) (w 0x2c245e680f7103e 0x11040ce847f035a 0xdc28b85c70b86 0x14da07bc13f029a)) (q (w 0x145c235819d9362 0x2dc0348072835b 0x17041e882cd0856 0x49c52c85190882) (w 0xa6c0f88279035a 0x6440ca813f01ee 0x1a60a680370a2e 0x1dd437a81590efd))) (q (q (w 0x1a6004806881ef 0xdc28b85690a0d 0x2b0455b41ad8536 0x4e60d6813883d7) (w 0x320f9c0371065 0x188c1b088910922 0x34d413582a70362 0x16b4132829683fb)) (q (w 0x189463a8217054e 0x14cc26684b90cea 0x30846cb87c7107a 0x1f9c40587f50d92) (w 0x7f440087350f46 0x20c4a0840d093e 0x81c10e8c9f0612 0x16bc0f9801701ca)))) (q (q (q (w 0xdc0f08191032a 0x7ec0d6811f00d2 0x15642e3847f08a2 0x145c14d81390b86) (w 0x160442182a281cb 0x2e44266813984d6 0xdc00e88331a6a 0x71417a41ad80d2)) (q (w 0x351a0e2c0830462 0x1a40e281cd097e 0xcd46cd8451043a 0x13bc09d80190a66) (w 0x4fc5b785070676 0xdc2e183dd090a 0x145c0d681f10b8e 0x290409c413b81ca))) (q (q (w 0x145c2e3878b03e2 0x1504024413980d2 0x121422083d1175a 0xdc09c81f31b36) (w 0x1dd409d813f01ca 0x20ca024c0090276 0x7c44408b97081a 0x15645a18517006e)) (q (w 0x126004813f0092 0x2e5a09cc56103f1 0x4fc024813908ee 0x34d42b681b08273) (w 0x15640348037003a 0x145c09c81f10b86 0x12428b846b1362 0x7c40ce4139827e)))))) (q (q (q (q (q (w 0x145c23581390b8e 0x34d2024c13f0092 0x29344a04139806e 0x13344058c21054e) (w 0x22140d88207193e 0x145c0c88195170e 0x1a401b81390162 0x22a44ac80830ab2)) (q (w 0x171c2e183dd1362 0x145c02482810a0e 0x22344954069827e 0x141c45489b100d2) (w 0x171c2e183dd027e 0x1a628b80490502 0xf742428d9b1065 0x171c01b80690b86))) (q (q (w 0x145c024828101ca 0x1a623a85688093 0x2744f7830307e9 0x3960788a728163) (w 0x1e5a09cc15f0415 0x4e61c3813917d6 0x1a409c84690ad1 0x1e6c0ac870080d3)) (q (w 0x156427d413b8fda 0x1da424b884f093e 0x4fe25d855b057a 0x4fc09e84230209) (w 0x11c41d889830eda 0x196c41888c908da 0x1144247865d1082 0x1472082c771007a)))) (q (q (q (w 0x136413380bd016e 0x1db44c28250817b 0xc4c3b38a0306d6 0xb6c3b084a50a8e) (w 0xfec4c782bd05a2 0xc2405e83b1007a 0x3cc27683fd0aae 0x4fc08c8712827f)) (q (w 0xec42ab844900ba 0x4fc4648250827f 0x9440828cb0833b 0x10841fe897d0ece) (w 0x60a082c13f033a 0x46c389419d81e2 0x4142b584ed016a 0x113c18f819c816b))) (q (q (w 0x15ac27680bd016a 0x23240ab40b5820a 0x12ec05e84a5059e 0x2d605a813f020a) (w 0x14240d981eb0575 0xa5a082c42f0c4e 0x32c0f381bb0482 0xdac51d886b185e)) (q (w 0x197c47e86650c4a 0x92411b413f942a 0x6766a888a082af 0xa8a0d6c4f50d7d) (w 0x189415041b184d6 0x46408d87168377 0x10d414587a4838b 0x6c444986c6839b))))) (q (q (q (q (w 0x79e1b0852483c3 0x2e7a0f9c41f1555 0x22fc2c241f988a2 0xeac15d41fb87d2) (w 0x94c326843113b6 0x7f601184cb1272 0x14e029805d0261 0xc1a100c7db1041)) (q (w 0x10bc54841cd839a 0x84e41e82528417 0x85e1bf83cf135d 0x127424d899f13fd) (w 0x2e407a816b111a 0x85c1f889a28463 0x8dc1298230846f 0x6b41bb4217842e))) (q (q (w 0xe841b0838902ba 0x31c08f89aa835b 0xf3405485f10bce 0x9740dc81e3048a) (w 0x185c43781b101f6 0x7ec32a86250bda 0x2f143fa83e911fe 0x1fac39183a101b2)) (q (w 0x1d9c370879704d2 0xf3c1168a5c8153 0xeec2b2843f0632 0x8b2063c349077e) (w 0x6e61a48213079e 0x31a0f1c43f1705 0xc6452e40c788aa 0x22c2e089ff066e)))) (q (q (q (w 0x1fdc0dc80c70872 0x31e05c81e3042e 0x16bc10b83191039 0x167c3ee41fb818e) (w 0x3d405480c703f6 0x2a610b80b907ca 0x31e18d831d1065 0x85c054801901ca)) (q (w 0x3961b089f28153 0x2f1c0fdc25307d2 0xe8406c801901ea 0xbba116c2170172) (w 0x3d41168a7d0372 0x6e605c83a10032 0xfc41f984bb1065 0x97430a8a210372))) (q (q (w 0x36460f804f0452 0xc6c41941b98152 0x2e407987130463 0x3d420481fa846f) (w 0x6e436982370032 0x2a405c83a101b2 0x19341e78b548373 0x3d4044802b0426)) (q (w 0x9a436741fb8172 0xfcc2c982950e26 0x23d40fd80f307e2 0x6e605c81b904c6) (w 0x7ee1318b5511e9 0x84e0dc82310e35 0x102453e80e504a5 0x1d74109801901ea))))))))) (q (q (q (q (q (q (q (q (w 0x2e41d081b90dae 0x242c36b40e58152 0x7ec1f480830812 0x199432d8625117a) (w 0xd840d68949047a 0x78c1dc825307a6 0xe8406c801901ea 0xc3c05482170172)) (q (w 0x6b607283191436 0x60c4a0859f113d 0x6b40798a8d02fe 0x2e40728319063a) (w 0x20c0d08af881cb 0x17f455f87130c36 0x2e406c86390e36 0x39406383f101e6))) (q (q (w 0xa40fe8a24818f 0x3d4593802b0112 0x22d20d6c0c70172 0x20343d286ed0342) (w 0x9a40a941b98ee6 0x16743b586e50f3a 0x54c2ce880e82a7 0x22c1be8c350372)) (q (w 0x26b20a9c3610756 0x54c1dd8455056e 0xd7411688650106 0x2240f180a901b2) (w 0x6b405c80f50056 0x31c593832701ca 0xae418683b882a7 0xf4c4d6822c835b)))) (q (q (q (w 0xefc1dc81d7056e 0x6b40a9831910ca 0x3d401480890056 0x2e405480e5018e) (w 0x62c0c7855e8153 0xc6418e83bf031a 0x2a407680eb0172 0x13a072c833018f)) (q (w 0x31c072831b14ea 0x2b5a054c0a901d6 0x2a4063c1450292 0xfcc1f6801881cb) (w 0x3d61d080d9057a 0x5160278daf1029 0x15ca0a4c0e51065 0x296c0c98b0d0a5a))) (q (q (w 0x5fc2538b67046a 0xadc297842f096e 0xadc170814902a7 0xac5c183bf0772) (w 0x39405480b907e6 0x9ca054c0a916b6 0x3d2072c0b902fe 0x85c03940f59442)) (q (w 0x5120a4c0eb0152 0x78c0a4844317be 0x22401580f306be 0x14a072c0b901ca) (w 0xe0c1bc808d07aa 0xd74326815d0272 0x85c59383f306be 0x39404380a9029a))))) (q (q (q (q (w 0xd7c18e814480a7 0x54c0a2408d810e 0xadc04682e106a6 0x2e41df83b91706) (w 0x14c07680e5000a 0x2a618d80c6811b 0x2e0c04682430289 0x39402980ed0152)) (q (w 0xef408040538172 0x2a65898204811b 0x337205cc0df0699 0x5a063ca4900a6) (w 0xa9c0d882070502 0x6545f740e584d6 0x144c15d850b0152 0x4843d8842f0912))) (q (q (w 0x6b62d687aa8293 0xaec11a80bb08c2 0x65402480a909d2 0x10bc0f5810917de) (w 0x2a609087b10eee 0xb742b1835311ed 0x2a4429784df174e 0x13a450383210dde)) (q (w 0x14342858509085e 0xeac2cf87aa8213 0x64c00d8b0d1776 0x1ee409e84a90212) (w 0x10bc05485090a16 0x6e0a481210f62 0x14244c2850509a1 0x169c00d40a9818e)))) (q (q (q (w 0x24641b8401b8eee 0x14241038535002e 0x1edc3dc87ab03fe 0x242d085ad04fe) (w 0x185c34c825b0eee 0x12f433a88310bbe 0xabc15487430342 0x1eda00dc01b0f5e)) (q (w 0x6c3c7826b0012 0xaa4499401b82ee 0x5b46824109855e 0x1dc1b086b70f5a) (w 0x20a41a587b900ef 0x19cc32185a106a2 0x2f421787af0212 0x1d0c15582a9035a))) (q (q (w 0x1ec43bb801b0f66 0x5263bb85a70242 0x1eb20bbc5a70eed 0xff420386d90e6e) (w 0xab415483e7069e 0x1dc1a541958f52 0x194432083511052 0x1edc3dc87ab032a)) (q (w 0x52400485a10b5a 0x1ecc3a182ab0552 0x31c203bc7770036 0x1ebc3d58149885e) (w 0x5dc08487b10b5a 0x1e9c3bb87430242 0x656328885900ee 0x1eac23483190aad)))))) (q (q (q (q (q (w 0x1ddc2d085ad0f72 0x1ec40bb80770f4e 0x16843dc41ad8242 0x2c5406f86d912da) (w 0x1ddc0ca81ad0f52 0x8ea0d6c0770f4e 0x2ba20dcc2ad0552 0x252a057c42f015e)) (q (w 0x2141d883190166 0x16b43dc86b70f56 0x20c434285a119c6 0x1ea405787af0212) (w 0x1ec400487b70372 0x1d0c0908177032a 0x1e9c3bb801b0f66 0x6e0d687ad00ee))) (q (q (w 0xc644a587e501b9 0x20945d540778762 0x105a057c2b708d2 0x22e21c808b161e) (w 0x376063882b1149 0x145200dc01b0ebd 0x1352084c42f000e 0x129c273854b070a)) (q (w 0x486250842f056e 0xe2c5dd85290a6d 0xee40f782bb09aa 0x1c25081090242) (w 0xccc3414109800a 0xc422685870576 0x10bc08484db09c2 0xc60eb84a10386)))) (q (q (q (w 0x82a084ca9b17fd 0x16e424a40318062 0x2c1dc85148243 0xaec16582cf0646) (w 0xc42178b570a5e 0x129c2a582c282ef 0x13aa0cac42f02ee 0x13c4016817d063a)) (q (w 0x10bc290819117da 0xc8c00282dc805b 0xebc1d4802d12c2 0x2d5c09e852f081a) (w 0x5dc25182b70062 0x1452016c195085e 0xb6016817d885e 0x2c191835309cd))) (q (q (w 0xc45ab852f005a 0xa72016c42f02ee 0x92c24a835313ce 0x250428884410b8a) (w 0x5dc25384a3005a 0x10342978b57027a 0x3552016c031085e 0xe7415d8db10882)) (q (w 0x5de24a824b05e6 0x128c2dc81010985 0xebc0a9417782ee 0xaec45484410a82) (w 0x10bc0bb82d90596 0x4f4284802d09f2 0x4820a9c0310a1e 0x54c21284a71326))))) (q (q (q (q (w 0xc4217850f027a 0x3e1bf800e8243 0x12540a9c3ef1771 0x3c42883c1056a) (w 0x10bc018812108d6 0x6561658b4682ef 0x5dc2e38a470759 0x12dc02f81950782)) (q (w 0xc4217812108d6 0x161c2754121805a 0x54c2138473147a 0x12540908031085e) (w 0x21441e082b502a7 0xc4217800f032a 0xd4c24a400f896e 0xae426b84a310a2))) (q (q (w 0xc421784b7001e 0x5de21784e6801f 0x25840bb851307b5 0xae426b84a309c6) (w 0x13e4090842f056e 0x2c320bbc02d001e 0x65611a842f0326 0xaec1a0833d02a5)) (q (w 0x2e2a0a9c177001e 0x2bfc17b84e31846 0x484018842f056a 0x5dc016800f09f2) (w 0xcf45b3824c805b 0xb40a9842f0576 0x14da007c177001e 0x8342eb402d8a32)))) (q (q (q (w 0x3cc078889e8063 0x54e18c844e8243 0x13a20bbc9131811 0x15dc3fb41ad885e) (w 0x5340a8815f0e16 0x262a0dcc89b0f4a 0x70e1d880630e1e 0x10bc2b189190849)) (q (w 0x97c1148199009e 0x7ae44c884104ba 0x60402e894b1029 0x27541fd80bb05b6) (w 0x20cc02783b10a3a 0x15ac4fd813c80bb 0x4f458d40bb885e 0x2edc5f741ef8576))) (q (q (w 0xed42a08cc30126 0x12dc18783c3056a 0x120c0f780bb0a1e 0x422049c05d085e) (w 0x13540eb84df06aa 0x24c0bf82db0942 0x17c18783350786 0xad42878b57096e)) (q (w 0x10bc24180bb03de 0x226c05dc05d0127 0x42616d83fb0762 0x2c1da81f708e5) (w 0xdcc3c341f7885e 0x206c3cf876d1032 0x8d430c819483f7 0x13a40c98caa832b))))))) (q (q (q (q (q (q (w 0xea40f782b5032a 0x4240fb842f0a2a 0x7f61d483f6832b 0x6520f7c13d03de) (w 0x17c25b81ef0a16 0x2d5c08481f702fe 0x16a02fc42f03de 0x2a4428a83ef01fe)) (q (w 0x7bc084800b062e 0x16e049805f085e 0x8cc0d481910641 0xed418883ad0ac6) (w 0x42402f805b02fe 0x24c21781ef16ae 0x1ec03c85ca80b7 0x59428f405f8036))) (q (q (w 0x8a42ac84248127 0xa416d81d681ff 0x3c428e40298212 0x34e40ba41098232) (w 0x1db43cf81fb03c2 0x206436386650c4a 0xedc08c844908a2 0x2408487f10faa)) (q (w 0x112469c8469042a 0x1e7c64483b70232 0x5d60428bde8213 0x52a084cd170211) (w 0x16a0bfc169010a 0x42469d419581e2 0x6a60d080b88213 0x126a084c1090f0d)))) (q (q (q (w 0xa0ebcbd908f6 0x6c2ea40038036 0x7de00d846283df 0x18ba0fdc01b0565) (w 0x6c46841ff8036 0x82e00d8630840b 0x5e2106c01b0b95 0x6c05641798036)) (q (w 0x4e00d8012815b 0x200fc01b003d 0x2345c140018036 0x2364b9899e8037) (w 0x46c043831b15ad 0x84c6258ce88427 0x85e50c82130306 0x812116c3b10891))) (q (q (w 0x83c3ec420d841a 0x142c13b81da8463 0x156445841db86f6 0x160c2a1825c8467) (w 0x2984515423784d6 0x5ce0b581728477 0x85a11ec4691535 0x24a10bcc4d0632)) (q (w 0x12d41a7424581ce 0xbb4577424d8dce 0xa941538a150482 0x1c2a120c61d0cb6) (w 0xfda129c6cb029e 0x13a212ccd891abe 0x14720c0c1830302 0x21c409381850076))))) (q (q (q (q (w 0x3cc0408027028e 0xfe42b383fa804f 0x1b040b087ec828f 0x44c0c242658f36) (w 0x3cc013814b024e 0x276416f4267829a 0x3be077841f143e 0x48c0818009121d)) (q (w 0x3e40858259026a 0xd40a580071556 0x9c16b80ef04ce 0x26a07cc14d01e6) (w 0x512081c0a3067e 0x1419e833b1b72 0x155c5374123800e 0x48c04e806b0686))) (q (q (w 0x108c1748103098e 0x99c01a814b01f2 0x3cc01382d701de 0x16c02e4027829a) (w 0x307c1d1823e80bb 0x1740a385450b4e 0x3cc00389d905b6 0xe8c24c40ef804e)) (q (w 0x5342a2856900d2 0x9c0408c1f02ba 0x3e64be849c80d3 0x11448b811d0936) (w 0x8aa022c007000a 0x44c0a38be705a2 0x4760798007000a 0x35ac35a814f0ded)))) (q (q (q (w 0x9c0ae8055023a 0x307c55d82d70296 0x1a40778459000a 0xc8a08ec14d01e6) (w 0x44c0a38be70616 0x2aec08e80450272 0x1a40a582d7183e 0x1c002814d08b2)) (q (w 0x1e077802701e6 0x11409c811300e5 0x3cc0a680810296 0x56c69a4045804e) (w 0xccc2ab80699a06 0x2bec02a8879073a 0x1c079855501a2 0x1140a6802702ba))) (q (q (w 0x126c127810081a3 0x1140ae800717b2 0x4760a680d1004e 0x107420a84a508cd) (w 0x15ac1d8897d0386 0x57406881d7023a 0x9c0778007008a 0x2aa2003c14d01e6)) (q (w 0x166c129402781e2 0x127423282891736 0x11602a814d0932 0x362c2238d6b1141) (w 0x11420a898b12fa 0x272c1cf8027000e 0x152022caa501da 0x12c4324815103e6)))))) (q (q (q (q (q (w 0x1c022811b0226 0x169c0e24045804e 0x34602283b1000e 0x54460980570021) (w 0x63c0c6818b02aa 0x4601380070c92 0x1641fc8a7b0939 0x166076841f0296)) (q (w 0x3be5cd80f917b9 0x53400880591ad6 0x53c07786b48023 0x1bdc450805900aa) (w 0x53401380070022 0x1141d380d117ae 0x6744924011829a 0xdf41ad40458226))) (q (q (w 0x7740f4806680b3 0x1f403280ed00c2 0x11a030c11105ca 0x11e04e80a1038e) (w 0xaea068c111058d 0x3a40da40ef93aa 0x12641c6898a81d3 0x360408040f98936)) (q (w 0x15a403480f908f6 0x53400880551136 0x8b423a81b880ab 0x8fc089803b0b42) (w 0x15403983870272 0x14742a4804480ab 0xde2022c007004e 0x3da034c0850e1a)))) (q (q (q (w 0x3a469882e5057e 0x340ac818500d2 0x17402288331a6a 0x154076800703da) (w 0xec2d380f6800f 0x287a003c007008b 0x226c2b488a70202 0x5340038011083e)) (q (w 0x63c0c0400780aa 0xec05e8d308023 0x1c42ae40558306 0xa8c2ff861f040e) (w 0x13c00e827f04f6 0x96c11487e90b5a 0x52c0898007045e 0x684040816501e6))) (q (q (w 0x20cc0728d3c80d3 0x1874435889b003a 0x44c00380690c1e 0x2040b280f30296) (w 0x3cc0a581130ada 0x20c02a808102ca 0x3cc0a581131986 0x34d402a808102ca)) (q (w 0x594079814b0226 0x342a034c0550102 0x44c034803b00ba 0x2040b280f30296) (w 0x51c02e406980aa 0x1cca038c0f305b6 0x21a4045851911f6 0x1e3409f84530f0e))))) (q (q (q (q (w 0xfec1fe83cf0b3e 0x1c5408f800707f2 0x48c04e40738f02 0xaec03582e90206) (w 0x8404081650752 0x39400e408b85a2 0x4fc33a87870c4a 0x12942cf84bd0f1a)) (q (w 0x28b428a83fd093e 0x40403982bd0116 0x1df43c08715000e 0x47c03887830342) (w 0x52c08982d70ef2 0x1d6c040816501e6 0xba419140738106 0x11640108c1d1576))) (q (q (w 0x1dfc0388073028e 0x52c08980690eea 0x15404080f305ae 0xd04098402182ca) (w 0x14e458182bb00d6 0x6d202ac519005a 0x3c404980850076 0x8401d83b480d3)) (q (w 0x30cc124812e80e3 0x156077805500d6 0x27c4269821f0601 0x334067843b0a32) (w 0xcac29c40738192 0x4cc0988157012e 0x16f402a83d707b2 0x24c0b280730182)))) (q (q (q (w 0x15607883f7021e 0x92402d8a5d05d5 0xf5c1ec813302ae 0x55c08040738572) (w 0x3bc0358131025e 0x1ae1fb80c100e6 0x32406780090875 0x1a4038805500d6)) (q (w 0x2140878165004e 0x8601080f10126 0x352013c0b1008d 0xf54068404782ca) (w 0x6a02ac1651012 0x1541e8803b0762 0xb94076800b00a6 0x11bc11640698042))) (q (q (w 0x2c0be8061044a 0xb9407680270222 0x594002807d00ca 0xe541c488d90076) (w 0x140b28069004e 0xb94076806500fa 0x11c01340618042 0x1f4002816507e2)) (q (w 0x9e17280ed00ca 0x331a023c02100c2 0x28461d869b03e2 0xf2423a801a80c3) (w 0xb94005805300aa 0x34401d854e8037 0xfd41798055955a 0x18401380990036)))))))) (q (q (q (q (q (q (w 0x444663823500fa 0x59417280ed0016 0x10402a401b80ca 0x19c678809b053e) (w 0x1411a8cc70036 0x2c03e811100ca 0x2e17280ed02ca 0x2c0c9869b19e1)) (q (w 0xb9403280ed008e 0x594010800500fa 0x11d408a8144800b 0x307c41988150017) (w 0x6e3ce81590e06 0xbc419781fb0d21 0x24c42c280c50186 0x3f4249848f16d2))) (q (q (w 0x17ac448869901f6 0x8a412e86150c1e 0x104c136804f183e 0x9e1b08a688043) (w 0x27d2020c2850549 0x8dc1f44047815a 0x15642088991176 0x18656a86470409)) (q (w 0x19620d82991759 0x19e0cb81ef0cd5 0x372034c45112a9 0x31c0548825115e) (w 0xff40638d2080d7 0xdac120852a80e3 0xd8c22e849080e7 0x1244228848080fb)))) (q (q (q (w 0x33e4110836d0066 0x15142848d370a9a 0x21a462e8b768067 0xdc3b188c91536) (w 0x224437440378a12 0x61b586230002 0x1874020868500e5 0x1ce1b08c468083)) (q (w 0x22e02888c9042d 0x79418f875913b5 0x1c1c2258449132a 0x11ca049c3a3092a) (w 0x10bc2328a1703c6 0xeac0ef817c812f 0x130204cc42f08c2 0x4f415d849505fa))) (q (q (w 0x26e217846913f6 0x1dfa050c47503e9 0x2812054c78b0d8e 0x7a056c4ad095e) (w 0x1f4504820b081e 0x36bc4ab88c8803f 0x17453a8023016e 0x140c0f340238426)) (q (w 0x26345cb829c80bb 0x1f6057823d0652 0xff42e0805d0929 0x23f460185850ab2) (w 0xa8c30f86211082 0x310c096405d899e 0x171c21b83e2815f 0x1cca058c5091292))))) (q (q (q (q (w 0x120c41e82550592 0xbdc27740b7894a 0x26140fe82ba8183 0x2dc48181db0592) (w 0x14240608884816f 0x14244c184ee8183 0x31623481c28187 0x26c453880b10889)) (q (w 0x36a448e802d1192 0x30a016c5090366 0x114403140c7837a 0x18e50a8b9f07fa) (w 0x1ba42288361042d 0x189439340c98d8e 0x2de42d981e0819b 0xec406340cf8b62))) (q (q (w 0x144560823a818f 0xc6403b85090116 0xec44ea854680a3 0xaf456c84968117) (w 0x6cc28c40d186b2 0x27ea06ac5090392 0x208206ecd59086e 0x1c3a074c78b0b42)) (q (w 0x7a400b40dd81ba 0x5e1f1894119b2 0x3be28a81df0891 0x26a078c3931029) (w 0x1d5c09e40f98132 0x6e00d87ee81f7 0x10bc04c86270575 0x19e0bd806681fb)))) (q (q (q (w 0xdf41c183ab1295 0x32432d883101a2 0x302068c2130632 0x2de05b83f906ae) (w 0x15a2081c05104a1 0x88a087c45918e2 0x2b4094411198b2 0xffc1b58b9f0582)) (q (w 0x86405e40ad880a 0x114441d411d80c6 0x1bc16280ed13c2 0x1be05e83b1094a) (w 0x44208fc2c1008d 0x8d42124111818a 0x4a6267885a8247 0x4b60d484cf0dcd))) (q (q (w 0x4be57d847d051d 0x62098c1831ae5 0x23c1014133800e 0x21c5fd408f8122) (w 0x34f40948cc0810f 0x4a61d58c628123 0x1bd407b80010649 0x1e1c3bc803b0b4a)) (q (w 0x327413587810efe 0x43c2d784f30b4e 0x4f622c85511a3a 0x34603b80d10031) (w 0x1dd4435855d0c3d 0x6843c584cf0672 0xd741b0852a827f 0x215434f82bd11fa)))))) (q (q (q (q (w 0x1dec649891b028f 0x4fc003813302c2 0x133c04181a10422 0x1e1c3c587750672) (w 0xd2409e877f0f06 0x1ad4203873e829f 0x34d403b80d10f26 0x4d402c4155899e)) (q (w 0x49c036894b0056 0x2c8c416835f0b9a 0x1b5c69a8319004a 0x534003813310b6) (w 0x133c04181a102aa 0x1e6c3d187970f3e 0x22f433d402b827a 0x24e432d894b057a))) (q (q (w 0x101c18c80c90166 0x342c267855c80b3 0x342a036c0771222 0x32420380b3946a) (w 0x188c448806d0032 0x1b6135886b0c3e 0x6431c808900b1 0x42469e80770426)) (q (w 0x53c09e85ad00da 0x3202cc0830056 0x8444558a9700e6 0x1643f88b33106e) (w 0x166041802b04d6 0x6840428a8510a9 0x2c8c09d8127099e 0x51c2c2406d8632)))) (q (q (q (w 0x342c0c284cf010a 0x9ac108806d1222 0x34f4092821480db 0x4cc20385ad00da) (w 0xa1c0dd867480db 0x2c8c24f86ff0972 0x844006831918e2 0x1fb43f88b33106e)) (q (w 0x9ac041805900da 0x237a02cc02b029e 0x12f414382bd1a2a 0x19d4591849f0e12) (w 0x74198831918e2 0x72036c8190422 0x91432c82390226 0x57c04380850412))) (w 0x534003816f020e 0x202c0418c2100da 0x53c01580590fea 0x57))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,436943164614871021813957627692631556620317),(1,1787947744971800582),(2,123159732002961),(3,1761313),(4,249),(5,1139539363283312754),(6,15034171488),(7,1058472921126355058),(8,9298275986130812846194),(9,6510901100099409209559073666826257),(11,139104396075234),(12,1753174),(13,128657893703713),(14,1785976),(15,1010265462141227400649450840096),(16,4746383458970722347661785047441430),(17,626470506182416369090332876914),(18,1058466318552809536),(19,596758430023418982762189094944),(20,1058472920454586482),(21,626472622134714153859676758071),(22,76473450479735146085220466),(24,1012665177679242374300905603106),(25,7140022271591325148261409576869920),(27,626470506330044367070399250487),(29,1286259),(30,442401),(31,8080281956762583310425),(32,560805281397808215825753889620395223695392),(33,36572404367797585294180384),(34,15033327649),(35,155185875094005305429377127048888541528096),(36,139104395567159),(39,1917106),(40,76473450479741194271842418),(41,14161666199),(42,1042382087327481035551121268758),(43,123709756219537),(45,1058472920454709362),(46,42041399453588977567467017059187490848),(47,14351922699557398528015),(48,56826809262115181792102282274938617926),(49,7139990078500473355283763900833824),(50,9335137998011993661554),(51,4206335084793312657414),(52,139104060088413),(53,76473450479741743759220851),(55,58491062446399953120104928790971162656),(56,9150625515233054761018),(62,626472622171607642007163068572),(63,15100780598),(65,46),(69,581901340000777810079151997042),(70,8302030249097900449942),(71,11142198237931459846161),(72,594277110922506719834904387622),(73,42041865986181312327085256735385141363),(74,34155954825249060334985233),(75,343045836792535510081774765780566616981618),(76,1058472920723660914),(77,5132031531366104849971841668333682),(79,16912678936),(80,995415924708737083),(82,11807033228531675299872),(83,16912711708),(84,106394622720004827216560160),(86,4103816289599820338179000673535831432927764512),(87,76473708761182573151199346),(88,9335137998014611349618),(89,4665493987271188027163419802460192),(90,120410952581174),(91,344406966280501673236790202793354083876978),(92,11437526309087280939033),(93,1139537713747378290),(94,124259512541298),(96,76473708761182573487063239),(97,626472622171607642006491906256),(98,9335110970919221911666),(99,344406966280501673237011577233037413449842),(100,871580820129416288927610495008),(101,279805884528870633537433624608),(102,15975173134247602159645),(103,2535600811265664009480567834206240),(104,344404805838726161132707208900233568985120),(106,76473450479735143601938546),(107,7969808679346279465096),(109,2064485),(110,9335110970919221829746),(114,792358098593123057195991621664),(116,16913465464),(119,71032915316055994590183538),(120,1917153),(122,235859405758615),(123,123155771768865),(124,626468692793713970943828279410),(125,74962071826276326110314610),(126,8892389116448727433330),(127,124252666609715),(128,995415378846400626),(129,72846451637444375976230966),(130,9335137998015349612658),(131,1139547055636545569),(132,16107331696),(135,129208052998259),(136,626468692756820482796610510962),(138,990912325082046578),(139,1917029),(142,319901816883067116997650871360172327223328),(143,18943588268311194510422012578471624736),(144,1135025313731919996),(145,1099002565973131378),(148,68010194907122403091538034),(149,72540862307588775084417062),(150,6288141234294520544311937390272559),(151,1085491219684130973),(152,9150666051473898553478),(153,704545),(155,13577312604387119996975),(156,123155772538913),(157,1035951070067343393),(158,76473708734158226540355639),(159,614052718040835696590951145504),(160,1008919576698273825),(161,16912613392),(162,15705276562),(164,1058472920723611762),(169,8670956121173276180594),(174,123155504037921),(177,1080977166776803392),(183,1117015862554853409),(184,132506251927705),(185,132506252435609),(186,1058466322848104593),(187,8154447287109207785622),(188,30225322453892447301099559),(190,1058472920119132274),(191,932329795529916561),(194,123159933222945),(195,76473708761182572614697112),(196,14905419600110310195234),(197,92918531571846),(202,1058472920454684786),(203,194621209395299),(207,16913268832),(209,2064448),(210,279803768576604373966018437152),(213,15436415143),(214,76171477279255116050219122),(215,31435871731116696058249230),(216,11806461178467179749408),(217,1139540462795399282),(219,64473683330876377718920003313610309666),(225,8670983145520625279090),(226,120406926213178),(229,11437373171306787553299),(230,16912711741),(231,136355549880457),(232,1139534415481372825),(233,1139539913039126667),(234,113647623771502378138214455),(236,16913121358),(237,132506923425997),(240,299610809352780439751368302624),(245,127247965455200005283831830),(251,307039356319764441765379637276),(252,12987503185538090393632),(255,1824012830304206920),(256,9298276029016866521177),(258,1747451636638908488),(260,1008889883777048600),(262,247613398103517339262421909510),(265,14698537099),(266,8855446047466539458593),(275,123709823844507),(280,11142189240628413808657),(281,74051170959814380025741344),(282,12081062034),(284,720660613043462279),(286,9335137998014946959541),(287,123155503333409),(289,129206576603275),(290,707149264002883726),(291,871584749544235018415329902624),(293,139102986346675),(294,6937178365188563638535128731017271),(296,2064438),(299,1062978718233239690),(304,299615645498780756036223762457),(306,1035951069262037025),(311,11806479223652350337056),(312,36573585072016539659739153),(321,1139531664017686696),(344,9150666051479267647654),(362,963856642121801867),(370,86321730297995),(371,1040445326866129038),(381,69823804979423094368157810),(406,103367622153040725921095702),(408,1072087206259336866963938205728),(412,16643473465),(418,1139523417747366029),(434,13245271208861257801798),(436,1139547610761887858),(448,130568453148416927244681254),(451,123155503128600),(455,8264825939997686505495),(456,279807093454649707523289243680),(461,1139543210634739888),(465,9335110970919221928151),(466,12470512453668838203410),(472,120410953375858),(475,120410684416114),(513,1360166259886702606),(520,15101304947),(524,1139543212647424061),(530,134155586650226),(534,1099002567986659442),(535,129208120270962),(551,986406529451376754),(555,1135030266030686301),(565,1139540463198052466),(569,76171477279255118197964914),(572,5131994359914411147643331310567456),(579,12618036865563303231567),(592,1058473471284658290),(594,15705358563),(600,120406926213184),(610,942134),(611,1679475),(626,71032915275520298536501362),(630,986407080079450226),(631,9150670557827942711496),(643,1139547610761625714),(652,132505379938449),(659,1139547609687883890),(669,15704752156),(671,76473598062703732787036274),(672,1099007517198532722),(674,2064499),(679,1139528917520367730),(683,990912328974811250),(689,1058473471284396146),(692,1785971),(698,136354542657593),(700,15101288605),(702,1020099166546597742856454406176),(721,136353266909241),(749,1080987069696835665),(751,3547439),(764,16913317990),(767,19647258394225192691089440),(770,255041945181199821217651351566),(775,3383607),(779,3547447),(781,1035908187906162790),(786,3547457),(796,1080944184179867760),(801,3514703),(811,827043686533867342118183862342),(812,1116972981198831736),(819,1139531115939823763),(824,31435871654542306642878486),(831,11142297321521979711530),(842,279794095989347741577211330592),(845,16107610289),(846,123708951314577),(865,15704653840),(867,12987052816778924843040),(884,12987052816778589241376),(888,1013407234481520801),(907,80273610948666),(910,927840490828922958),(911,1916992),(914,1008886590141939808),(915,11806208973589243494429),(920,1053965472469295193),(921,76473708761179823500034248),(927,34155991763778151293124625),(935,1085485721589465289),(940,116009685147786),(946,1080949679992578107),(957,1008923972396064826),(992,15705161806),(997,1085494517279621265),(999,1139543211977146528),(1007,11806425149670160793647),(1026,15705358438),(1034,2064618),(1048,3383655),(1049,1917146),(1050,31435871654537908059422734),(1051,9150621011627119288416),(1054,132505379938511),(1056,3449209),(1061,3383599),(1062,36574286124865180886564896),(1066,36573843430029008950460454),(1068,3481959),(1069,4464580488031405129753),(1070,1058466873409683663),(1077,11806425149669892284448),(1081,1785963),(1082,11437526296992653131814),(1090,1139543212648366288),(1091,1013430877135569050),(1096,3514721),(1097,2892097),(1101,2064602),(1103,1134987379708313724),(1105,1139534415280070816),(1112,36574286084320138514333728),(1115,2810167),(1118,3383639),(1119,3088727),(1123,108202661326189092844003375),(1124,139103053766856),(1125,1117015867252219958),(1142,1134992872366907451),(1143,1035913683047817277),(1145,13208413754460270542886),(1146,16644243513),(1148,9150670557827942449320),(1150,3481969),(1156,127007553347719),(1157,11806208971939372072977),(1159,16644513965),(1165,78620316352528),(1177,13208332681418425950255),(1191,26296534923593984359268377),(1192,139102985822317),(1198,132506722107441),(1202,1080943079768596527),(1206,139103322103961),(1218,1139543212648243404),(1227,986407629500252314),(1236,96718529974000387191210001),(1240,132506252378321),(1242,1117010365533331514),(1243,123709823721632),(1244,139104060383445),(1247,12987016787981636993041),(1258,118211594494102),(1259,1080982122229792827),(1277,1139539913509396685),(1287,1035945575864393792),(1289,139103321661585),(1290,12987016787981637378080),(1296,3514711),(1299,1085494517682217105),(1305,968389382498762887),(1333,571996609764109550677863374870),(1339,139103322177693),(1344,849303339624973870246088081440),(1352,127008761233542),(1361,29319845722916825407553565),(1363,63475173277808086433841299),(1373,129207784521866),(1379,2908499),(1389,129207382007947),(1407,127008761258150),(1412,9335137998014946812064),(1414,127558852821160),(1433,1035951066040360999),(1465,279805884750272098667825020966),(1480,1139543212648366256),(1502,11142342363015744405542),(1505,1117024664621293736),(1507,1117015867252736089),(1511,100949106403997718168330257),(1514,1080977166776803382),(1517,9335115471767452614812),(1521,108202698242195238399959087),(1524,9298194954321929101383),(1526,9150666051479267508390),(1527,129758144512172),(1532,1116991675178483832),(1534,124806650757288),(1535,98967590600871),(1541,13208413754460270772262),(1551,1917043),(1559,11806425149670160719904),(1561,1085466478256726161),(1562,131951059410991),(1566,9150688561780017922200),(1572,1040455772965273766),(1586,1396207697464320050),(1592,129207784661199),(1595,927820692370874383),(1597,279807093454708262015361998880),(1604,16913399920),(1606,76472675473257231524511897),(1609,113643491624268673533354039),(1614,942144),(1619,16644915320),(1622,1040449725315760209),(1623,2064491),(1624,1916982),(1629,1080990361922691111),(1633,1785910),(1636,1116976276981882938),(1643,16108044400),(1647,14631419982),(1658,1135033563759697991),(1662,10201489432),(1664,15704719384),(1665,14630912016),(1666,1139534415481405600),(1669,15436824678),(1671,15435980902),(1675,16107069552),(1677,9150666047630171045977),(1678,16643981427),(1680,1117015867252219962),(1682,15705309280),(1690,1785920),(1694,16107913328),(1706,1139544860908748956),(1719,702645109116059681),(1722,74962256293708266441162890),(1724,918831641232777354),(1735,1008919575892967457),(1737,118209513709706),(1753,139103322177681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2397854 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x16603180ad0031 0x4743c98407023d 0x1e4426781a11a6a 0x1e6c3cb879f02c6) (w 0x1a52036c7750e32 0x68409f867f04fe 0x21ac30e884b0422 0xdac031824680e7)) (q (w 0x224403987bf1a16 0xac09e886b0c46 0x33433a40638106 0xaf408989330e0a) (w 0xfec4ea849f132e 0x275c05e84ed01e6 0x42431c8d3d0f0e 0x4b445b824c80ef))) (q (q (w 0xd146bc4087900e 0x27405181130d36 0x3ac01a81690296 0xd842ed8081010e) (w 0x64160811f10aa 0x9ac31c803f00ee 0x201c084872d0f0e 0xd669e87c31976)) (q (w 0x113c3b281e10031 0x2b6c18f845108ea 0x1e1c69e80350236 0x4f4036826b00c6) (w 0x1fc201ac0830056 0x9ac01a87ed00e6 0x20c015813d00da 0x72c0018636806b)))) (q (q (q (w 0xd9430b86430cae 0x13403d86750ce6 0x2dcc0d788f30b5a 0x1e4450784cf0342) (w 0x1e6c3cb879f02c6 0x21d2001c7750e32 0x1de43ef803f84f6 0x1a8416086250c2e)) (q (w 0x133c0d08c9310aa 0x186a026c40704d6 0x44c56d81150472 0x99409d8d0b08ea) (w 0x8e431c4063829a 0x1b1423a811315b6 0x13408482151a7a 0x5840af820900c6))) (q (q (w 0x1c0998003029a 0x4f40158083006a 0x102c106406d89e6 0x38c03c83650802) (w 0x20d45f1885501c2 0x20dc10882c10ce2 0x1fb43f88b330f7a 0x9ac03687230fd6)) (q (w 0xd400381330006 0xe041802b09e6 0x199434780591429 0x742d683310c8a) (w 0x202c3e3878b09e6 0xd63d188190422 0x44c56d82390cb1 0x1d4122801d08ea))))) (q (q (q (q (w 0x41c0af86050412 0xd40a6813302de 0x2064405836b0422 0xc3d187f50f8e) (w 0xe09e802b0106 0x9e20380270dd1 0x30a015c0511a69 0x6cc06383b10a32)) (q (w 0xf1410240358a12 0x72c24386c700be 0x22441b183670406 0x47c2ef86171442) (w 0x231c20386750ce6 0xb410380350032 0x68401587911a6a 0x1e643cd87a30f2e))) (q (q (w 0x127c09e87750e32 0x1660018083002e 0x30c114854f1079 0x2dc06c805304ba) (w 0x14e0ed898500a2 0x14c00c80270019 0x9ac284813d00a2 0x188c448861d0c1e)) (q (w 0x14e001805901ca 0x1b615e80d907f5 0x68449980b104be 0x4f401a8d0b0202) (w 0x20c0018017093e 0x1fb446387bc80eb 0x14c03a8019004e 0x188c30788311122)))) (q (q (q (w 0x1424072826b0c3a 0xc0418017093e 0x14400e405380b2 0xcc433a88c680eb) (w 0xb401a82070032 0x202c03a87c7003a 0x4f402c80530f16 0xc0418017093e)) (q (w 0x12c4182802e806b 0x221406084ef0356 0xb428c821f0296 0x1ad406c80250366) (w 0x28845e7832d1a6a 0x1e4446386730c86 0x1e6c3d187970056 0x5c24f8509027a))) (q (q (w 0x4cc0a680030106 0x3041ae402b806a 0x1440c28389010a 0xbe0018035027a) (w 0x363c032821f0e39 0x10642c140518282 0x20c431286990542 0x81c02888c70cea)) (q (w 0x14613581330092 0x133466f82c110a9 0x6840288b91005a 0x57c203820900c6) (w 0x5c24f813304d6 0x185c01f82a080a3 0xb433a82070c4a 0x2ccc3de800d118e)))))) (q (q (q (q (q (w 0xbc028877f0fda 0x5c24f813d04d6 0xd409980030106 0x35400e402b8056) (w 0x5bc083806517f2 0xc02480350056 0x22440644003827a 0xbe00181a28057)) (q (w 0x17e401ac0730105 0xbc13585451912 0x44c0ba403f8006 0x5640b080a70286) (w 0xfc0d1819f1136 0x13404140518006 0x1440cf8c890bf2 0xc01f81330346))) (q (q (w 0x115a01fc00301d2 0x1c9c0f086230056 0xae135870b11da 0xec40a98a330389) (w 0x1dec067404d8632 0x1e3402680518032 0x13644d854504d6 0x76c3a781770aad)) (q (w 0x14e10983190242 0x5d4312890b0285 0xac06481130cca 0x1342d080530032) (w 0xc2a2889b0106 0xae017826b007e 0x24ca026c26b00a1 0x183c418825f00da)))) (q (q (q (w 0xa4c01840518342 0x6c4153826f003e 0x20c028861d0cb6 0x13405e83b1093e) (w 0xbc13587150f1a 0xac0ec80db0a8a 0x7e001889b0bf2 0x242c0e680050285)) (q (w 0x127c028861d0362 0x151413580bd0762 0x22f403040059136 0x784458861d0796) (w 0x10a018c26b0362 0x1334018827b12ba 0x21541b0836306ce 0x641008be9023e))) (q (q (w 0x1ce404181a1000a 0x226c21e801f0b42 0x151406d81d90bf2 0x9ac01f80030056) (w 0x16001819f005e 0x227c00fc3b7154d 0x97c11480d905ca 0xae089826b10ea)) (q (w 0x3841e38ac70749 0xfac1f38583032e 0x21645108699118e 0xc630986150c1e) (w 0x1684172801f0e2d 0x97c015822901b2 0x76467a803110ea 0x10f4089823902ea))))) (q (q (q (q (w 0x226c05381430342 0x82404185450bf2 0x9ac0ac816102be 0xc2798407005e) (w 0x67c0028133029a 0xe00180e90006 0x59c0978171030d 0x4ac3c8400594ee)) (q (w 0x216c36b896d1426 0x68426780c50032 0x1e6c3cf8d35193a 0x4440598d3c803f) (w 0x302a015c10f07fa 0x12c055878700ce 0x80c12f827f002a 0x212c0d0867f0086))) (q (q (w 0xa9c30e88310c1e 0x4a442e401584d6 0x30d400a8d0b08d2 0x13cc087802b1b66) (w 0xe02015c01f04d6 0x345c267886b0c4a 0x2a041268018805f 0x284c23480c507fa)) (q (w 0x8444b28d3d1b66 0x13cc0d0802f002a 0xbe015801f04d6 0xd844588951026d) (w 0x11a424c8d0507fa 0xc6435862111fa 0x2e44a781790461 0x5ac0b686e30d82)))) (q (q (q (w 0x23bc425860f0062 0x3142bc861d0032 0x343c68587bf10d6 0xbc3c187f9100e) (w 0x20c00f826b0056 0x1bc4584402b8006 0x11ac47c89b10e66 0x1403e8569015e)) (q (w 0xc01580490a12 0x322410880148057 0x22a00ac1a30a8a 0x6406c81c3011a) (w 0x187430780b904be 0x15e404f81cd0362 0x20c0d0801502e6 0x17e444d81a304d6))) (q (q (w 0xc279802b0a8a 0x228c0888090802b 0xae0d0810f12da 0x15a401d81d11add) (w 0x10b2017c4c70b4e 0x3554222824909ee 0x30f41e7846b0b8a 0x26dc06e81d10576)) (q (w 0xc623485790932 0x215468183fd1b65 0x337c26782c1012a 0x7c13581a10056) (w 0x5340188d0b1a7a 0x7c0178133000e 0x7e00180150106 0x1f3c4dc89b109dd))))))) (q (q (q (q (q (q (w 0xc00f85091612 0x14aa00fc015029a 0x20c42ef8685011e 0x1a7425c81430cea) (w 0x226c6388319093e 0x50a015c1a30422 0xac0ec809500ae 0x684267885b013e)) (q (w 0xc2fc889b1912 0x20c00f80150266 0x27c0a880a68057 0x226c0d181730af2) (w 0xc00a801f0056 0x212c33f8082802b 0x253c10d861d04fe 0x1bac36482870e4e))) (q (q (w 0x5ac0b685750e12 0xc42bc8019029a 0x3474074801d018a 0x1e8c3c580031032) (w 0x1f200fc0151016 0x7c074801d000a 0xe0048003002a 0x5600c8893004d)) (q (w 0xc642498cad0031 0x43bc80710192 0x1e2c3c084f30efe 0x89a000c6231122) (w 0x15200fc0930746 0x7c00c89b501be 0x104426381d119fa 0x166c30f86f50002)))) (q (q (q (w 0x15142b4803b0b4a 0x1dd419c878710d6 0x169c00180830f16 0x401d80f68003) (w 0xbc2a2401f8b4e 0x3274000801f004f 0x15a401b80328003 0x39403586231122)) (q (w 0x39400a878b0006 0xce43bf85450a12 0x327400085a70f16 0x104411e8bda802b) (w 0x12428480050ad2 0x62a280150002 0x9c3ba4005808a 0x62d380050002))) (q (q (w 0x332436a83f314d5 0x65406c80ed02fa 0xc000842f00b6 0x2fc0c540058f16) (w 0x150421289090486 0x13342ac8361161a 0x324c2c184930ef2 0x34844208891034a)) (q (w 0x1430f86230032 0xce43c3877f10d6 0x10bc04180170eea 0xbea002c0030002) (w 0x10bc014805b032a 0x10bc6388d34802b 0x2bfc1148c64803f 0x156430b82bb084a))))) (q (q (q (q (w 0x2134332809913f6 0x1e440b18a151a6a 0x10bc00b879f003e 0x5400c8797080e) (w 0x7a013c0030002 0x2a4200fc0030002 0xa6085803905f2 0x3ac1f582bd1521)) (q (w 0x31dc201402b81b2 0x664015802902d2 0x177c45e82bb15fe 0x199432d809913f6) (w 0x7c3c88a151a6a 0x101c013826311ea 0x10bc00b879f0f2e 0x20c00a80fb0032))) (q (q (w 0x17fa00fc0010006 0x84434a827b04fe 0xcbc1e581f6804f 0x124c36387270b06) (w 0x183c448861d0d32 0x8cc212402f8c2a 0xbc43a822904f6 0x9c3fe87f11a36)) (q (w 0xaec1718aff0332 0x16bc21e809913f6 0x5400c842f002e 0x1400180010106) (w 0x158a017c01f04d6 0x187c0cc884103aa 0x34f4006886b004e 0x5c00f826b005e)))) (q (q (q (w 0x20c00a8019085e 0x1600280030002 0x2644fd81991891 0x20643c5801d004e) (w 0xc000842f002e 0x80a00fc7a30106 0x6640db81cb00be 0x10457f884b0c1e)) (q (w 0x2644fd85a30576 0x84400f801d0292 0x1cd440088190fea 0x12cc002878b0f46) (w 0x10bc00b80150032 0x1600180010106 0x14007814901f1 0x160008003002a))) (q (q (w 0x763c381a50ef1 0x101c64481a503b1 0x7e135819f0032 0x68c00f8c711135) (w 0x40418015085e 0x1407480050006 0x64c11a81ac803f 0x11cc26e83b7161a)) (q (w 0x9e217809901fa 0x1400f802f9136 0x125200fc0030002 0xb4c0d384a11786) (w 0xc4c27282bb15fe 0x25c56d8abb0022 0x2640138473076e 0x5400f800f0292)))))) (q (q (q (q (q (w 0x4001842f000a 0x96c07f8582800b 0x199432e86171082 0x1d64221814a8023) (w 0x10bc0778adb1576 0x98c0158028802b 0x4e432d8011117a 0x5422880a1091a)) (q (w 0x58c15d8aff0332 0x52404c89fb004a 0x3ec2178017029a 0x1dd40008003000e) (w 0x140998797080e 0x158c0e08b0c8023 0x34d200ac42f039e 0x2ffa008c7a30022))) (q (q (w 0x42c06b890f037e 0xac45b825e803f 0x960cc801f01b2 0x42c64988bf0055) (w 0x942b182b1099a 0x10bc0af8407070e 0x9ac00a8133029a 0x2a4407a8614804b)) (q (w 0x39c075825f02fa 0x5340cc801f01b2 0x10bc00b8015000a 0x48a00fc0030002) (w 0x42c5f780e70a7e 0x2fb415881930322 0x54002814d003e 0xc000842f002e)))) (q (q (q (w 0x4541698724803f 0xc4c04c84750576 0xb545358abb001a 0xe3c0ae8139178e) (w 0x9ac012801f070e 0x3ec21780170266 0x40018005000e 0x74c1dc400d8022)) (q (w 0x3ac069817d0262 0x98c085810d01ce 0x41c0af8387003e 0x3ec008800d0fea) (w 0x540028007029a 0xc000842f002e 0x34018800e801b 0x1c0a680010006))) (q (q (w 0x460d1800d800a 0x1c07d8025033d 0x40068011000a 0xbc00680e90006) (w 0x4600680030002 0x2b6c55d8443110d 0x9c23983b7012e 0x34008800f0132)) (q (w 0x10bc002814d000e 0x95a000c0030002 0x11c418985c715b6 0x2400040038a1e) (w 0x203c10880a48003 0x1e0008c1e800b 0x7ac109865d00dd 0x1c05d80d91b26))))) (q (q (q (q (w 0x240008ca7009e 0x24240e2817e801b 0x26fc1b08d010d66 0x36437480df003a) (w 0x7ac44880191a42 0x21cc30f8623001a 0xce409f886b0f06 0x20c00087850f16)) (q (w 0x1c3bf87750f0e 0x22440fc8368801f 0x30bc1c886230a06 0x11442818c7a8023) (w 0x4414085270a0e 0x2054004800e8023 0x4078400f8002 0x8d2007c00f002b))) (q (q (w 0x11d40898115191a 0x4419804f195e 0x1c11f80f7029a 0x5400780010f0a) (w 0x9ac00d8034801f 0x329c66b85ab100a 0x1c00780010e3e 0x5fc08c8d74802b)) (q (w 0x26fc68083610d86 0x84c06c80df0dd2 0x188c3e081eb1122 0x20c00281a50c3e) (w 0x6c00680190e62 0x335c2d5883304d6 0x5438f8ca71a4a 0x24003800f0002)))) (q (q (q (w 0x40788001102a 0x1e000871e800b 0x460f800b1065 0x114444886c68017) (w 0x1cc443a84790c2a 0x201405e81a10032 0x34940418007094a 0x13c1148c1f1066)) (q (w 0x92c6aa400d8002 0x22c40f0855908a2 0xa0a007c00704d6 0x246c51382e71192) (w 0x20cc02780490d86 0x561a48001000a 0x116c22f837503fd 0x66c36386e90312))) (q (q (w 0x83c31180431122 0xa4414680151352 0x8c0388019001e 0x34940418007000a) (w 0x13c1148833022e 0x307c006800b0a76 0x340200ac7150002 0x2ec06c80ed0042)) (q (w 0x2c29d8c1f022e 0x23240a2401d8002 0x20cc1cd87cb0cce 0x2a200fc001000a) (w 0x92c31184511122 0x7c1038c33054e 0x40278007000a 0xdb41388012800b)))))))) (q (q (q (q (q (w 0x1436189a9041e 0x9ac04180150ef2 0xa0429d8117000e 0x743988019001e) (w 0x13c692800b001a 0x1cc400782870002 0x14ec006801d0032 0x40278d250016)) (q (w 0x160008ca7000e 0x6c00585ab01ed 0x407880050002 0x600088150012) (w 0x1cfc3584005898a 0x20c3b380d11196 0x2d43b884cf007a 0x74436940078002))) (q (q (w 0xc00c8261000e 0x1dcc0028cc3016a 0x1dc43b485a1099e 0x1d743ad803d0eda) (w 0x32c2001c0830002 0xe00180078002 0x330c65884c50205 0x330a001c0030002)) (q (w 0xc00080050292 0x1d72001c009000e 0x412840078002 0x405a8cc28017) (w 0x44465400d800a 0x2f543b4811f0016 0x1d743ad87110ec2 0x20c00280030002)))) (q (q (q (w 0x2a007c00d0032 0xc00087610022 0x66413e8bbc8023 0x212c3128563185e) (w 0x15f433284cd1962 0x232c3b88a150196 0x43ad876117aa 0x340078003000a)) (q (w 0x3604180070422 0x20c00380050021 0x1d9c000876d001a 0x15d402e40078002) (w 0x2423480310ee2 0x169c05a800b1962 0x1fc37982870ed2 0x43b6875d0eb6))) (q (q (w 0x360008cc3000e 0x131404c80b50135 0x2c2d5876b1986 0x3400380010eb6) (w 0x1e000803d0006 0x112408a80b10289 0x14003811308ea 0x3e0008cc2801b)) (q (w 0x4007800d04a1 0x2ff40348aa2801b 0x5c06a8207043a 0x1ac4658802d0a12) (w 0x232c160804706da 0x1c4400380b50032 0xa1c3b380030ec2 0x1d6c3ae800d0de6))))) (q (w 0x3c12880050002 0x1f465840038002 0xc03f800704a2 0x466180010ed2) (w 0x2c0828cb08007 0x40038003000a 0x401e80011986 0x12))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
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
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h55 h59 h61 h79 h95 h97 h114
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u79 Z1589 79) 95) 127)
  have u93 := (R u127 (R u95 (R u79 Z1595 79) 95) 127)
  have u91 := (R u127 (R u95 (R u79 Z1598 79) 95) 127)
  have u87 := (R u127 (R u95 (R u79 Z1599 79) 95) 127)
  have good : Claims4 f s2397854 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4149,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1153 u31 31) u55 55),Z2226,Z3539⟩,⟨(R u79 Z331 79),Z1500,Z2374,Z3817⟩,⟨Z597,(R u98 Z1839 98),(R (R Z2752 u119 119) u125 125),Z3955⟩,⟨(R u82 (R u65 Z864 65) 82),Z2043,(R (R Z3093 u59 59) u64 64),(R Z4057 u93 93)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4167,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1229 u87 87) u96 96),Z2257,Z3617⟩,⟨Z403,(R (R Z1628 u31 31) u64 64),Z2513,Z3864⟩,⟨Z690,(R Z1899 u97 97),(R Z2805 u114 114),Z3998⟩,⟨Z935,Z2064,(R u63 (R u61 Z3128 61) 63),(R Z4076 u96 96)⟩⟩,⟨⟨Z186,(R u18 Z1299 18),Z2309,Z3684⟩,⟨Z455,Z1763,(R (R Z2641 u119 119) u123 123),Z3912⟩,⟨(R u95 (R u79 Z756 79) 95),(R u98 Z1948 98),(R u61 Z2919 61),(R (R Z4019 u87 87) u96 96)⟩,⟨(R u82 Z999 82),Z2117,(R (R Z3224 u125 125) u128 128),Z4109⟩⟩,⟨⟨Z244,(R (R Z1367 u31 31) u59 59),Z2345,Z3762⟩,⟨Z528,(R Z1796 u97 97),Z2681,Z3931⟩,⟨Z797,Z2011,Z2990,(R Z4038 u91 91)⟩,⟨Z1076,(R u98 Z2163 98),Z3359,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4155,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1184,Z2230,Z3559⟩,⟨(R u79 Z344 79),Z1504,Z2381,Z3829⟩,⟨Z615,Z1852,Z2781,Z3959⟩,⟨(R u18 (R Z900 u2 2) 18),Z2047,Z3112,(R Z4062 u93 93)⟩⟩,⟨⟨(R u65 Z128 65),Z1235,Z2262,Z3632⟩,⟨(R u1 Z414 1),(R u34 (R u1 Z1663 1) 34),(R (R Z2539 u97 97) u114 114),Z3895⟩,⟨Z715,Z1905,(R (R Z2883 u55 55) u64 64),Z4007⟩,⟨(R (R Z964 u87 87) u91 91),Z2093,(R u63 (R u61 Z3138 61) 63),Z4081⟩⟩,⟨⟨Z194,(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),Z3704⟩,⟨Z486,Z1777,(R (R Z2645 u119 119) u123 123),Z3916⟩,⟨(R u95 (R u79 Z767 79) 95),Z1958,Z2947,(R Z4024 u87 87)⟩,⟨(R u82 Z1009 82),(R u34 Z2128 34),(R Z3228 u125 125),Z4113⟩⟩,⟨⟨Z287,Z1400,Z2358,Z3773⟩,⟨Z542,(R u34 Z1810 34),Z2692,Z3937⟩,⟨(R u79 Z808 79),Z2017,Z2997,(R Z4044 u91 91)⟩,⟨(R u82 Z1103 82),(R (R Z2193 u47 47) u59 59),Z3422,Z4132⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4159,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1191,Z2240,Z3575⟩,⟨Z373,Z1514,(R (R Z2459 u47 47) u64 64),Z3847⟩,⟨(R u79 Z646 79),Z1882,Z2788,(R Z3983 u91 91)⟩,⟨(R u82 Z906 82),Z2054,(R (R Z3119 u123 123) u128 128),(R Z4067 u96 96)⟩⟩,⟨⟨(R Z164 u2 2),Z1260,Z2268,Z3641⟩,⟨(R u65 Z434 65),(R u34 Z1723 34),(R u34 (R u18 Z2561 18) 34),(R Z3901 u91 91)⟩,⟨Z719,(R u34 Z1922 34),Z2904,Z4011⟩,⟨(R u18 Z972 18),Z2102,(R u61 Z3183 61),Z4093⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1329 82),Z2329,Z3721⟩,⟨Z497,Z1781,Z2654,(R Z3922 u87 87)⟩,⟨Z789,(R (R Z1984 u47 47) u55 55),(R (R Z2960 u123 123) u125 125),(R Z4029 u87 87)⟩,⟨Z1023,(R u98 Z2148 98),Z3324,Z4118⟩⟩,⟨⟨(R Z296 u66 66),Z1413,Z2363,Z3789⟩,⟨(R u79 Z551 79),(R u34 Z1815 34),(R Z2699 u114 114),(R Z3943 u87 87)⟩,⟨Z816,Z2025,Z3004,(R Z4048 u91 91)⟩,⟨(R u82 Z1113 82),Z2200,Z3489,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4163,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1200,Z2253,Z3602⟩,⟨Z383,Z1545,(R (R Z2484 u111 111) u128 128),Z3858⟩,⟨(R u79 Z657 79),Z1892,Z2795,(R Z3987 u96 96)⟩,⟨Z917,Z2058,(R Z3123 u128 128),(R Z4071 u96 96)⟩⟩,⟨⟨Z176,Z1288,Z2273,Z3668⟩,⟨(R u65 Z447 65),(R u98 Z1739 98),(R (R Z2616 u55 55) u59 59),Z3906⟩,⟨Z723,(R u98 Z1938 98),(R (R Z2910 u119 119) u128 128),Z4015⟩,⟨(R u18 Z983 18),(R Z2112 u97 97),Z3220,Z4101⟩⟩,⟨⟨(R u65 Z233 65),Z1349,Z2341,Z3756⟩,⟨Z512,Z1791,Z2673,Z3926⟩,⟨Z793,(R (R Z2005 u111 111) u119 119),Z2965,(R Z4033 u87 87)⟩,⟨Z1059,(R u98 Z2157 98),Z3333,Z4122⟩⟩,⟨⟨Z316,(R (R Z1442 u91 91) u96 96),Z2368,Z3794⟩,⟨Z574,(R u98 Z1829 98),Z2736,Z3949⟩,⟨(R u18 (R u1 Z838 1) 18),Z2039,(R Z3017 u114 114),(R Z4053 u93 93)⟩,⟨(R u82 Z1120 82),(R (R Z2221 u111 111) u123 123),Z3496,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4151,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1154 u31 31) u55 55),Z2227,Z3540⟩,⟨Z333,Z1501,Z2375,Z3823⟩,⟨Z612,(R u98 Z1840 98),Z2753,Z3956⟩,⟨(R u82 (R u65 Z866 65) 82),Z2044,(R (R Z3094 u59 59) u64 64),(R Z4059 u93 93)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1230 u87 87) u96 96),Z2258,Z3618⟩,⟨Z404,(R (R Z1629 u31 31) u64 64),Z2525,Z3866⟩,⟨Z702,(R Z1900 u97 97),Z2859,Z3999⟩,⟨Z937,Z2068,(R u63 (R u61 Z3135 61) 63),(R Z4077 u96 96)⟩⟩,⟨⟨Z187,(R u18 Z1303 18),Z2320,Z3686⟩,⟨Z471,Z1766,(R (R Z2642 u119 119) u123 123),Z3913⟩,⟨(R u95 (R u79 Z758 79) 95),(R u98 Z1949 98),Z2922,(R Z4020 u87 87)⟩,⟨(R u82 Z1000 82),(R u34 Z2119 34),(R (R Z3225 u125 125) u128 128),Z4110⟩⟩,⟨⟨Z262,Z1394,Z2354,Z3763⟩,⟨Z532,Z1799,Z2682,Z3934⟩,⟨(R u79 Z804 79),Z2013,Z2992,(R Z4039 u91 91)⟩,⟨(R u18 Z1087 18),Z2166,Z3395,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4156,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1186,Z2231,Z3560⟩,⟨(R Z349 u87 87),Z1510,Z2435,Z3830⟩,⟨Z616,Z1877,Z2782,Z3960⟩,⟨(R u82 Z901 82),Z2051,Z3113,(R Z4063 u93 93)⟩⟩,⟨⟨(R u65 Z129 65),Z1236,Z2265,Z3635⟩,⟨(R u1 Z420 1),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2551 18) 34),Z3896⟩,⟨Z716,(R u34 Z1910 34),(R (R Z2884 u55 55) u64 64),Z4008⟩,⟨(R (R Z965 u87 87) u91 91),Z2096,(R u63 (R u61 Z3139 61) 63),Z4083⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1323 82),(R (R Z2326 u111 111) u125 125),Z3706⟩,⟨Z488,Z1778,(R (R Z2646 u119 119) u123 123),Z3917⟩,⟨(R (R u79 Z772 79) u111 111),(R (R Z1979 u47 47) u55 55),Z2948,(R Z4025 u87 87)⟩,⟨(R u82 Z1010 82),(R u34 Z2134 34),Z3317,Z4114⟩⟩,⟨⟨Z288,Z1401,Z2359,Z3774⟩,⟨(R u79 Z543 79),(R u34 Z1811 34),Z2693,Z3938⟩,⟨(R u79 Z810 79),Z2019,Z2998,(R Z4045 u91 91)⟩,⟨(R u82 Z1107 82),(R (R Z2195 u47 47) u59 59),Z3437,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4160,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1192,Z2242,Z3577⟩,⟨Z377,Z1515,(R (R Z2460 u47 47) u64 64),Z3848⟩,⟨(R u79 Z648 79),Z1886,Z2789,(R Z3984 u91 91)⟩,⟨(R u82 Z907 82),Z2055,(R (R Z3120 u123 123) u128 128),(R Z4068 u96 96)⟩⟩,⟨⟨(R Z165 u2 2),Z1271,Z2269,Z3642⟩,⟨(R u65 Z441 65),(R u34 (R Z1729 u2 2) 34),Z2594,(R Z3902 u93 93)⟩,⟨Z720,(R u98 Z1932 98),(R (R Z2906 u119 119) u128 128),Z4012⟩,⟨(R u18 Z973 18),Z2103,(R u61 Z3184 61),Z4095⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1331 82),Z2332,Z3722⟩,⟨Z498,Z1782,Z2656,(R Z3923 u91 91)⟩,⟨Z790,Z1985,(R (R Z2961 u123 123) u125 125),(R Z4030 u87 87)⟩,⟨Z1025,(R u98 Z2151 98),Z3325,Z4119⟩⟩,⟨⟨(R Z298 u66 66),Z1436,Z2364,Z3791⟩,⟨(R u79 Z556 79),(R u98 Z1826 98),Z2700,(R Z3944 u91 91)⟩,⟨Z818,Z2028,Z3010,(R Z4049 u91 91)⟩,⟨(R u82 Z1114 82),Z2211,Z3491,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4164,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1202,Z2254,Z3613⟩,⟨Z400,Z1546,(R (R Z2485 u111 111) u128 128),Z3860⟩,⟨(R u79 Z659 79),Z1893,Z2799,(R Z3988 u96 96)⟩,⟨Z922,Z2059,(R u63 (R u61 Z3125 61) 63),(R Z4073 u96 96)⟩⟩,⟨⟨Z177,(R u18 Z1290 18),Z2275,Z3670⟩,⟨(R u65 Z449 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2619 u55 55) u59 59),Z3907⟩,⟨(R u79 Z751 79),(R u98 Z1942 98),(R Z2911 u128 128),Z4016⟩,⟨(R u18 Z985 18),(R Z2114 u97 97),Z3221,Z4104⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1363 u31 31) u59 59),Z2342,Z3758⟩,⟨Z516,Z1792,Z2678,Z3928⟩,⟨Z794,(R (R Z2008 u111 111) u119 119),Z2966,(R (R Z4034 u91 91) u93 93)⟩,⟨(R (R Z1070 u87 87) u93 93),(R u98 Z2158 98),Z3335,Z4123⟩⟩,⟨⟨Z319,(R u61 Z1454 61),Z2369,Z3799⟩,⟨Z588,(R u98 Z1836 98),(R (R Z2747 u119 119) u125 125),Z3950⟩,⟨(R u18 (R u1 Z840 1) 18),Z2040,Z3071,(R Z4054 u93 93)⟩,⟨(R u82 Z1121 82),(R (R Z2222 u111 111) u123 123),Z3498,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4153,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1155 u31 31) u55 55),Z2228,Z3542⟩,⟨(R u79 Z335 79),Z1502,Z2377,Z3826⟩,⟨Z613,(R u98 Z1841 98),Z2757,Z3957⟩,⟨(R u18 Z887 18),Z2045,(R (R Z3096 u59 59) u64 64),(R Z4060 u93 93)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1232 u87 87) u96 96),Z2259,Z3619⟩,⟨Z405,(R (R Z1630 u31 31) u64 64),(R (R Z2537 u97 97) u114 114),Z3868⟩,⟨Z705,(R Z1901 u97 97),(R (R Z2880 u55 55) u64 64),Z4000⟩,⟨Z938,Z2089,(R u63 (R u61 Z3136 61) 63),(R Z4078 u96 96)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1306 18),(R (R Z2323 u111 111) u125 125),Z3688⟩,⟨Z472,Z1768,(R Z2643 u119 119),Z3914⟩,⟨(R u95 (R u79 Z762 79) 95),(R u98 Z1950 98),(R u61 Z2931 61),(R Z4022 u87 87)⟩,⟨(R u82 Z1007 82),(R u34 Z2122 34),(R (R Z3226 u125 125) u128 128),Z4111⟩⟩,⟨⟨Z275,Z1395,Z2356,Z3764⟩,⟨(R Z534 u15 15),(R u34 Z1800 34),Z2690,Z3935⟩,⟨(R u79 Z805 79),Z2014,Z2994,(R Z4040 u91 91)⟩,⟨(R u18 Z1089 18),Z2170,Z3399,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4157,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1187,Z2233,Z3561⟩,⟨Z361,Z1512,(R (R Z2456 u47 47) u64 64),Z3831⟩,⟨Z617,Z1880,Z2783,(R Z3981 u87 87)⟩,⟨(R u82 Z902 82),Z2052,Z3117,(R Z4064 u93 93)⟩⟩,⟨⟨(R u65 Z130 65),Z1247,Z2266,Z3637⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2557 18) 34),Z3899⟩,⟨Z717,(R u34 Z1911 34),Z2897,Z4009⟩,⟨Z970,Z2097,(R u63 (R u61 Z3140 61) 63),Z4085⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1325 82),(R Z2327 u125 125),Z3716⟩,⟨Z491,Z1779,Z2647,Z3918⟩,⟨Z777,(R (R Z1982 u47 47) u55 55),Z2958,(R Z4026 u87 87)⟩,⟨(R u82 Z1011 82),(R u34 Z2137 34),Z3318,Z4115⟩⟩,⟨⟨Z289,Z1404,Z2361,Z3784⟩,⟨(R u79 Z545 79),(R u34 Z1813 34),(R Z2696 u114 114),Z3939⟩,⟨(R u79 Z812 79),Z2020,Z3001,(R Z4046 u91 91)⟩,⟨(R u82 Z1108 82),(R (R Z2196 u47 47) u59 59),Z3439,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4161,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1197,Z2250,Z3578⟩,⟨Z378,Z1516,(R (R Z2482 u111 111) u128 128),Z3849⟩,⟨Z651,Z1887,Z2793,(R Z3985 u93 93)⟩,⟨(R u82 Z910 82),Z2056,(R Z3121 u123 123),(R Z4069 u96 96)⟩⟩,⟨⟨Z172,(R (R Z1282 u91 91) u93 93),Z2270,Z3661⟩,⟨(R u65 Z443 65),(R u98 Z1735 98),Z2604,(R Z3903 u96 96)⟩,⟨Z721,(R u98 Z1936 98),(R (R Z2907 u119 119) u128 128),Z4013⟩,⟨(R u18 Z974 18),Z2106,(R u61 Z3185 61),Z4097⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1332 82),Z2333,Z3724⟩,⟨(R Z509 u66 66),Z1789,Z2670,(R Z3924 u93 93)⟩,⟨Z791,Z1988,(R Z2963 u125 125),(R Z4031 u87 87)⟩,⟨Z1037,(R u98 Z2152 98),Z3327,Z4120⟩⟩,⟨⟨Z300,Z1440,Z2365,Z3792⟩,⟨(R Z562 u91 91),(R u98 Z1827 98),(R u61 Z2705 61),(R Z3945 u93 93)⟩,⟨Z821,Z2029,(R Z3013 u114 114),(R (R Z4050 u93 93) u96 96)⟩,⟨(R u82 Z1115 82),(R (R Z2217 u111 111) u123 123),Z3493,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4165,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1224,Z2255,Z3614⟩,⟨Z401,(R (R Z1547 u93 93) u96 96),(R (R Z2486 u111 111) u128 128),Z3861⟩,⟨(R Z669 u93 93),Z1894,(R Z2802 u114 114),Z3994⟩,⟨Z926,Z2060,(R u63 (R u61 Z3126 61) 63),(R Z4074 u96 96)⟩⟩,⟨⟨Z184,(R u18 Z1293 18),Z2276,Z3680⟩,⟨(R u65 Z450 65),Z1746,(R (R Z2620 u55 55) u59 59),Z3908⟩,⟨(R u79 Z752 79),(R u98 Z1943 98),Z2912,(R (R Z4017 u87 87) u91 91)⟩,⟨(R u82 Z997 82),(R Z2115 u97 97),Z3222,Z4105⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1364 u31 31) u59 59),Z2343,Z3760⟩,⟨Z521,(R Z1794 u97 97),Z2679,Z3929⟩,⟨Z795,(R (R Z2009 u111 111) u119 119),Z2977,(R (R Z4035 u91 91) u96 96)⟩,⟨(R (R Z1071 u87 87) u93 93),(R u98 Z2160 98),Z3337,Z4124⟩⟩,⟨⟨(R u79 Z328 79),(R u61 Z1456 61),Z2370,Z3800⟩,⟨Z590,(R u98 Z1837 98),(R (R Z2748 u119 119) u125 125),Z3951⟩,⟨(R u82 (R u65 Z859 65) 82),Z2041,Z3091,(R Z4055 u93 93)⟩,⟨Z1126,Z2223,Z3506,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4154,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,Z2229,Z3543⟩,⟨(R u79 Z341 79),Z1503,Z2380,Z3828⟩,⟨Z614,Z1850,Z2778,Z3958⟩,⟨(R u18 Z890 18),Z2046,Z3111,(R Z4061 u93 93)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1233 u87 87) u96 96),Z2261,Z3620⟩,⟨Z406,(R (R Z1631 u31 31) u64 64),(R (R Z2538 u97 97) u114 114),Z3881⟩,⟨Z713,(R Z1903 u97 97),(R (R Z2881 u55 55) u64 64),Z4006⟩,⟨Z953,Z2091,(R u63 (R u61 Z3137 61) 63),Z4079⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1316 82),(R Z2324 u111 111),Z3697⟩,⟨(R Z484 u2 2),Z1770,(R Z2644 u123 123),Z3915⟩,⟨(R u95 (R u79 Z764 79) 95),Z1955,Z2946,(R Z4023 u87 87)⟩,⟨(R u82 Z1008 82),(R u34 Z2125 34),(R (R Z3227 u125 125) u128 128),Z4112⟩⟩,⟨⟨Z276,Z1399,Z2357,Z3765⟩,⟨(R u79 Z539 79),(R u34 Z1803 34),Z2691,Z3936⟩,⟨(R u79 Z807 79),Z2016,Z2995,(R Z4041 u91 91)⟩,⟨(R u18 Z1094 18),(R (R Z2191 u47 47) u59 59),Z3417,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4158,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1190,Z2235,Z3572⟩,⟨Z362,Z1513,(R (R Z2458 u47 47) u64 64),Z3832⟩,⟨(R u79 Z645 79),Z1881,Z2787,(R Z3982 u87 87)⟩,⟨(R u82 Z903 82),Z2053,(R (R Z3118 u123 123) u128 128),(R Z4065 u96 96)⟩⟩,⟨⟨Z139,Z1248,Z2267,Z3639⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2560 18) 34),(R Z3900 u87 87)⟩,⟨Z718,(R u34 Z1916 34),Z2901,Z4010⟩,⟨(R u18 Z971 18),Z2100,Z3177,Z4091⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1328 82),(R (R Z2328 u111 111) u125 125),Z3719⟩,⟨Z492,Z1780,Z2652,Z3921⟩,⟨Z788,(R (R Z1983 u47 47) u55 55),(R (R Z2959 u123 123) u125 125),(R Z4028 u87 87)⟩,⟨(R u82 Z1012 82),(R u98 Z2145 98),Z3321,Z4116⟩⟩,⟨⟨(R Z295 u66 66),Z1407,Z2362,Z3787⟩,⟨Z547,(R u34 Z1814 34),(R Z2697 u114 114),Z3942⟩,⟨Z814,Z2021,Z3003,(R Z4047 u91 91)⟩,⟨(R u82 Z1109 82),Z2198,Z3488,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4162,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1199,Z2252,Z3579⟩,⟨Z382,Z1525,(R Z2483 u111 111),Z3854⟩,⟨Z653,Z1888,Z2794,(R Z3986 u93 93)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2057,(R (R Z3122 u123 123) u128 128),(R Z4070 u96 96)⟩⟩,⟨⟨Z175,(R (R Z1283 u91 91) u93 93),Z2271,Z3665⟩,⟨(R u65 Z446 65),(R u98 Z1736 98),(R (R Z2615 u55 55) u59 59),Z3904⟩,⟨Z722,(R u98 Z1937 98),(R (R Z2909 u119 119) u128 128),Z4014⟩,⟨(R u18 Z981 18),Z2109,(R u61 Z3187 61),Z4099⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1334 82),Z2339,Z3745⟩,⟨(R Z510 u66 66),Z1790,Z2671,(R Z3925 u96 96)⟩,⟨Z792,Z1991,(R (R Z2964 u123 123) u125 125),(R Z4032 u87 87)⟩,⟨Z1038,(R u98 Z2154 98),Z3328,Z4121⟩⟩,⟨⟨Z310,(R (R Z1441 u91 91) u96 96),Z2367,Z3793⟩,⟨Z571,(R u98 Z1828 98),Z2732,(R Z3946 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2031,(R Z3015 u114 114),(R Z4051 u93 93)⟩,⟨(R u82 Z1119 82),(R (R Z2219 u111 111) u123 123),Z3495,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4166,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1227,Z2256,Z3616⟩,⟨Z402,(R (R Z1548 u93 93) u96 96),Z2488,Z3862⟩,⟨Z671,Z1898,(R Z2804 u114 114),Z3995⟩,⟨Z934,Z2063,(R u63 (R u61 Z3127 61) 63),(R Z4075 u96 96)⟩⟩,⟨⟨Z185,(R u18 Z1297 18),Z2307,Z3683⟩,⟨(R u65 Z452 65),Z1751,Z2623,Z3909⟩,⟨(R u95 (R u79 Z753 79) 95),(R u98 Z1944 98),(R u61 Z2917 61),(R (R Z4018 u87 87) u93 93)⟩,⟨(R u82 Z998 82),(R Z2116 u97 97),Z3223,Z4108⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1366 u31 31) u59 59),Z2344,Z3761⟩,⟨Z522,(R Z1795 u97 97),Z2680,Z3930⟩,⟨Z796,(R (R Z2010 u111 111) u119 119),Z2981,(R Z4036 u91 91)⟩,⟨(R (R Z1075 u87 87) u93 93),(R u98 Z2161 98),Z3339,Z4127⟩⟩,⟨⟨Z330,(R u61 Z1465 61),Z2371,Z3813⟩,⟨Z594,(R u98 Z1838 98),(R (R Z2750 u119 119) u125 125),Z3952⟩,⟨(R u82 (R u65 Z862 65) 82),Z2042,(R (R Z3092 u59 59) u64 64),(R Z4056 u93 93)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2224,Z3536,Z4147⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
