import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2399673 : Store4 := (node (node (node (node (node (lf 155655) (lf 106113677861009) (lf 127008023109831) (lf 136904768684216)) (node (lf 81605370651179753903570950) (lf 11611234445) (lf 114912858316945) (lf 3359031)) (node (lf 99516339658901) (lf 100617462112403) (lf 1117012018962530504) (lf 3375473)) (node (lf 1946378259) (lf 101717107875993) (lf 925805) (lf 131953073193006))) (node (node (lf 13356032135) (lf 56628540203047) (lf 14027399305) (lf 3162371)) (node (lf 113811198697607) (lf 97318524510375) (lf 14295916691) (lf 3473729)) (node (lf 47830836371463) (lf 16443187381) (lf 14832730268) (lf 3391869)) (node (lf 85837127663781805736280084) (lf 172627352502314) (lf 132506789224625) (lf 136353267253326))) (node (node (lf 11476770955) (lf 1035927981531652230) (lf 14027432139) (lf 3244303)) (node (lf 97317584773263) (lf 35737416622097) (lf 16443416725) (lf 3162451)) (node (lf 100615985488007) (lf 11437512781245968695318) (lf 128108608643271) (lf 1179664)) (node (lf 10551960966121102983190) (lf 1581121) (lf 134155586912434) (lf 10551960966121102983190))) (node (node (lf 112711552966797) (lf 3154485291) (lf 12322848423038629232654) (lf 3326245)) (node (lf 5570453523) (lf 132504104607919) (lf 118761685827734) (lf 3162467)) (node (lf 101715094462601) (lf 35737953558553) (lf 136905372803303) (lf 113260167282716)) (node (lf 18144022437905) (lf 106115221553312) (lf 2039929) (lf 18144022437905)))) (node (node (node (lf 1204363) (lf 368681) (lf 963883583378350214) (lf 1711438234930348092)) (node (lf 113809185431691) (lf 15906250925) (lf 132505178579089) (lf 3506487)) (node (lf 954862087250813074) (lf 100067639189650) (lf 6241804315) (lf 3482023)) (node (lf 2080595979) (lf 136902151184565) (lf 7584194637) (lf 1490998))) (node (node (lf 92919001325703) (lf 10847144912192706764806) (lf 8560262142083443769480) (lf 3260675)) (node (lf 7600842263877932630150) (lf 792729753094504590) (lf 6241820755) (lf 3178821)) (node (lf 87421443301523) (lf 9002857885867424759956) (lf 6376054863) (lf 3383707)) (node (lf 103914386137229) (lf 1548349) (lf 132506990543024) (lf 136353804124246))) (node (node (lf 13624270987) (lf 7046832169) (lf 14832771277) (lf 3490073)) (node (lf 114910844559497) (lf 62125695672337) (lf 103367511432038939215151174) (lf 3359063)) (node (lf 6715326495144419672198) (lf 101717107957911) (lf 127558852821190) (lf 86871619387416)) (node (lf 88521357615255) (lf 11806492703664571351088) (lf 1675405039931916340) (lf 88521357615255))) (node (node (lf 25839664226311) (lf 352267) (lf 936862535504150670) (lf 3375405)) (node (lf 10403111059) (lf 132503030833297) (lf 66526426882121) (lf 3424615)) (node (lf 119309428007061) (lf 35737953542169) (lf 136904835915945) (lf 131951865233436)) (node (lf 35736342732825) (lf 1679561) (lf 113643749955258445950943320) (lf 35736342732825)))) (node (node (node (lf 9597689991) (lf 1482921) (lf 7047094345) (lf 974943)) (node (lf 96217938927759) (lf 8707709976289488486540) (lf 1080978823360086160) (lf 3440955)) (node (lf 17044108140563) (lf 7852204085) (lf 1558297153620230170) (lf 3252619)) (node (lf 221195) (lf 136902151184537) (lf 16108069036) (lf 113262583201856))) (node (node (lf 900812294652502150) (lf 127005875314855) (lf 5302214667) (lf 3416479)) (node (lf 44531361898509) (lf 96768768655502) (lf 14832804051) (lf 3342661)) (node (lf 100615985504407) (lf 65424767508531) (lf 23757373539) (lf 3506559)) (node (lf 8117414157133615939724) (lf 532541) (lf 2007251) (lf 131956831289446))) (node (node (lf 7453250302387237781643) (lf 12416589993) (lf 14832738445) (lf 3408159)) (node (lf 7674638247921714299016) (lf 91882494582086001678942224) (lf 103367511432038389123694614) (lf 3342681)) (node (lf 1253401) (lf 101167352135830) (lf 127008761233574) (lf 117657945423896)) (node (lf 87971601793174) (lf 106115557171377) (lf 136905641074869) (lf 87971601793174))) (node (node (lf 43433863553039) (lf 1417261) (lf 1712209) (lf 3457327)) (node (lf 14161240211) (lf 132504104607889) (lf 12691760790363645214744) (lf 3211625)) (node (lf 7969822190145161576596) (lf 66524816023577) (lf 1117020816129196200) (lf 113260301500446)) (node (lf 88521357631633) (lf 1630279) (lf 136905641238745) (lf 88521357631633)))) (node (node (node (lf 11208351879) (lf 30239724216359) (lf 15638012103) (lf 1056833)) (node (lf 113810124955787) (lf 1360113478899417126) (lf 5839151123) (lf 3350935)) (node (lf 47832447000599) (lf 12148170901) (lf 761885) (lf 3539321)) (node (lf 86871888846986) (lf 9150418326558640242840) (lf 13577380161132188991536) (lf 136352327729216))) (node (node (lf 5033287691) (lf 127005875298439) (lf 13826089098) (lf 3547567)) (node (lf 44533509529617) (lf 26941189365777) (lf 16443449557) (lf 3457359)) (node (lf 118209782161559) (lf 65424633258007) (lf 65427989127239) (lf 95667175669776)) (node (lf 18144022454295) (lf 106115557138589) (lf 1859795) (lf 18144022454295))) (node (node (lf 95118293049483) (lf 15637881001) (lf 43435743043599) (lf 3522847)) (node (lf 1204243) (lf 106114751783081) (lf 118211661586583) (lf 3490139)) (node (lf 101715094462613) (lf 35737953558581) (lf 66527500754985) (lf 136349643374616)) (node (lf 1318945) (lf 869298094524989600) (lf 8121147447) (lf 1318945))) (node (node (lf 25840603750407) (lf 7315365933) (lf 62127843434513) (lf 3162419)) (node (lf 15944596496403) (lf 1466419) (lf 119311441666201) (lf 3457387)) (node (lf 1269787) (lf 136901614297269) (lf 199018853187626) (lf 131951999451166)) (node (lf 106113677910161) (lf 127007486189767) (lf 136905574121688) (lf 106113677910161))))) (node (node (node (node (lf 141838208024582) (lf 725166411895472272) (lf 118211393151111) (lf 7852630109)) (node (lf 81605370723237347941498886) (lf 15906218155) (lf 132505178595529) (lf 3408183)) (node (lf 117108525703317) (lf 12282405043) (lf 977398781112287384) (lf 3408241)) (node (lf 237595) (lf 136901614297257) (lf 7584194637) (lf 105565330604086))) (node (node (lf 7305658333200028598407) (lf 56628003266567) (lf 15638143177) (lf 3187075)) (node (lf 113811198828687) (lf 97318524510351) (lf 14430134419) (lf 3506497)) (node (lf 47832447049751) (lf 12685058197) (lf 778327) (lf 3416479)) (node (lf 121506840682651) (lf 172627352502298) (lf 132506990739664) (lf 1753174))) (node (node (lf 13624254603) (lf 3288670247) (lf 14832738507) (lf 3522833)) (node (lf 114909770817679) (lf 62126769446959) (lf 9003002018649834406036) (lf 3277139)) (node (lf 118208171532423) (lf 11437512781245968597014) (lf 128108608643239) (lf 126453501706256)) (node (lf 10551960966121102983182) (lf 35738222010401) (lf 2007157) (lf 10551960966121102983182))) (node (node (lf 918828891648401546) (lf 368683) (lf 114912858300615) (lf 3211559)) (node (lf 10403094675) (lf 132503030849681) (lf 118211594469526) (lf 3309923)) (node (lf 119307280507017) (lf 66524816023607) (lf 132506789404873) (lf 117658213859356)) (node (lf 35736342749209) (lf 630857) (lf 66528440393833) (lf 35736342749209)))) (node (node (node (lf 9799024774) (lf 434217) (lf 1035941177416278150) (lf 1711438234393477180)) (node (lf 87420906365063) (lf 12684992653) (lf 132505178546321) (lf 3522871)) (node (lf 954862087519248530) (lf 3825639475) (lf 1558297154291384394) (lf 3539313)) (node (lf 2080595979) (lf 136901614280857) (lf 7584194605) (lf 126456051843126))) (node (node (lf 92919001391241) (lf 100617059377319) (lf 1663051) (lf 3293443)) (node (lf 7600842271574581174410) (lf 96768768688294) (lf 7852433491) (lf 3195205)) (node (lf 100615582834835) (lf 1499191) (lf 6376054815) (lf 3408255)) (node (lf 6936696433977169445004) (lf 4362575925) (lf 132506722107568) (lf 1884262))) (node (node (lf 11476885643) (lf 11879653543) (lf 15906513101) (lf 3391773)) (node (lf 114910844690577) (lf 35737416572945) (lf 103366625961301253300994070) (lf 3424599)) (node (lf 7895918115861830975622) (lf 101717107859607) (lf 127558852821158) (lf 100065759117336)) (node (lf 88521357615247) (lf 11806492703664571351072) (lf 16712114389) (lf 88521357615247))) (node (node (lf 43431850270727) (lf 96218878664843) (lf 114363102478478) (lf 3359023)) (node (lf 12013723795) (lf 106114751733905) (lf 66526426882073) (lf 3457383)) (node (lf 119309428072601) (lf 66524816023605) (lf 136905372803273) (lf 136349911810076)) (node (lf 35736342732817) (lf 1745097) (lf 113643749955258445950943288) (lf 35736342732817)))) (node (node (node (lf 11208302727) (lf 1482925) (lf 7047028745) (lf 210015311806558)) (node (lf 113810124972175) (lf 1433647) (lf 1080978823225868432) (lf 3473723)) (node (lf 17044108140551) (lf 93091568025198314593337364) (lf 1810525) (lf 3375481)) (node (lf 87421711769747) (lf 136901614182553) (lf 15906472108) (lf 1572928))) (node (node (lf 1138699) (lf 100617059360903) (lf 614411) (lf 3449251)) (node (lf 26939175854089) (lf 96218677297294) (lf 16443416787) (lf 3359055)) (node (lf 118208171548823) (lf 65424767508519) (lf 1884387) (lf 3539327)) (node (lf 8117414155484147122316) (lf 499765) (lf 2007219) (lf 136354877866086))) (node (node (lf 9887797121271134789642) (lf 11879653513) (lf 15906480269) (lf 3440927)) (node (lf 7674638256168252850316) (lf 106114751783085) (lf 119311441748167) (lf 3359067)) (node (lf 84628054252200188107210760) (lf 101167352037526) (lf 1908841) (lf 1245208)) (node (lf 87971601793166) (lf 106115557171361) (lf 136355885252788) (lf 87971601793166))) (node (node (lf 25840603750411) (lf 3288703019) (lf 62127843434573) (lf 3506479)) (node (lf 14161436819) (lf 7084346957107568115856) (lf 136903762043093) (lf 3359083)) (node (lf 7969822186296669536392) (lf 66524279021593) (lf 1117024664621220008) (lf 117658348077086)) (node (lf 106113677910173) (lf 43435608825863) (lf 136905641238713) (lf 106113677910173)))) (node (node (node (lf 13355835527) (lf 56628003282983) (lf 13490512009) (lf 8658034801)) (node (lf 113811198697611) (lf 1360113478899417102) (lf 1522263958689046546) (lf 3375425)) (node (lf 30238650327059) (lf 16443154611) (lf 6241820701) (lf 3187075)) (node (lf 85772310036618) (lf 4093992987) (lf 13577380161132188794928) (lf 1687630))) (node (node (lf 2885902347) (lf 819750800968704134) (lf 1679437) (lf 3383707)) (node (lf 82209907356971112272592904) (lf 62125695688749) (lf 14564368533) (lf 3490127)) (node (lf 100615985488019) (lf 65424633159703) (lf 65427989127207) (lf 100065222246416)) (node (lf 18144022454287) (lf 106115557073053) (lf 1859763) (lf 18144022454287))) (node (node (lf 112710479093899) (lf 15637749897) (lf 12322848423588720623686) (lf 3178789)) (node (lf 3422740499) (lf 97318524493969) (lf 118761685926086) (lf 3539291)) (node (lf 119307280507029) (lf 31339772813337) (lf 66528037642313) (lf 86871887822876)) (node (lf 18144022470681) (lf 106115490054320) (lf 7986798679) (lf 18144022470681))) (node (node (lf 43432789794823) (lf 90673421238059478307651596) (lf 62127843385361) (lf 3309875)) (node (lf 29139004497941) (lf 3691421747) (lf 136903762043033) (lf 3506539)) (node (lf 2080612379) (lf 106115288719529) (lf 199018852991018) (lf 136350046027806)) (node (lf 88521223381137) (lf 113812943986823) (lf 136905574121656) (lf 88521223381137))))) (node (node (node (node (lf 1138823) (lf 864779649745617040) (lf 127007486173319) (lf 1711438234930479196)) (node (lf 87420906365067) (lf 12685025453) (lf 114912858284177) (lf 3424567)) (node (lf 117110136316053) (lf 12148170899) (lf 1117012018828214424) (lf 3441009)) (node (lf 2080595987) (lf 136901614297241) (lf 893005) (lf 113261912113206))) (node (node (lf 22541666230281) (lf 56628540137479) (lf 14564270217) (lf 3195139)) (node (lf 6420178585566483398790) (lf 97318524477583) (lf 117661972979858) (lf 3522881)) (node (lf 47832446984199) (lf 16443220149) (lf 778319) (lf 3539325)) (node (lf 103914386186389) (lf 172627352436762) (lf 132506990739632) (lf 126458199326806))) (node (node (lf 10403045515) (lf 7046766631) (lf 15906480331) (lf 3211543)) (node (lf 97316510998665) (lf 62125695688721) (lf 1761367) (lf 3293523)) (node (lf 118209782210711) (lf 11437512780695877238806) (lf 128108608413863) (lf 131951059927056)) (node (lf 10551960966121102950414) (lf 35738221944865) (lf 8121131093) (lf 10551960966121102950414))) (node (node (lf 1171471) (lf 3154468875) (lf 114912858267791) (lf 3309863)) (node (lf 12013707411) (lf 106114751766673) (lf 1777753) (lf 3342691)) (node (lf 119309428007063) (lf 31339772715033) (lf 132506789404841) (lf 1277980)) (node (lf 35736342749201) (lf 696393) (lf 66528440393785) (lf 35736342749201)))) (node (node (node (lf 1543626759) (lf 160532187676712) (lf 1035945575462789254) (lf 1056887)) (node (lf 96216999387271) (lf 15906349229) (lf 941365585509941392) (lf 3359035)) (node (lf 954862087519273109) (lf 4094074931) (lf 1558297154291384346) (lf 3309941)) (node (lf 253979) (lf 106115288604825) (lf 132507057627309) (lf 131953610063926))) (node (node (lf 110511187435657) (lf 127005338443943) (lf 5302231115) (lf 3326211)) (node (lf 7600842271574581174406) (lf 792729753094504590) (lf 7852499029) (lf 3227973)) (node (lf 118207768879251) (lf 31339772796967) (lf 6375989279) (lf 3441023)) (node (lf 8117288054694580748428) (lf 4362575917) (lf 1085497268139327664) (lf 1966192))) (node (node (lf 13624369291) (lf 12416524455) (lf 14027432077) (lf 3490077)) (node (lf 6493974569610265067656) (lf 62126769446953) (lf 103367511432038939215151126) (lf 3490135)) (node (lf 7896026202252887867526) (lf 100617327796375) (lf 1044962122311188646) (lf 105563317338136)) (node (lf 88521357582479) (lf 11806492703664571285536) (lf 16712114357) (lf 88521357582479))) (node (node (lf 25840603766799) (lf 11678351531) (lf 114363102445710) (lf 3408175)) (node (lf 14161207443) (lf 132504104607913) (lf 66526426865689) (lf 3539303)) (node (lf 6789122479188201341064) (lf 35737953443865) (lf 136905372803241) (lf 100066161770526)) (node (lf 35736342700049) (lf 1745101) (lf 113643749955258445950812216) (lf 35736342700049)))) (node (node (node (lf 13355786375) (lf 12081004712) (lf 14027399367) (lf 1056889)) (node (lf 113811198713999) (lf 26941189349415) (lf 1728595) (lf 3506491)) (node (lf 30238650343447) (lf 12416622771) (lf 761941) (lf 3424633)) (node (lf 87421711769739) (lf 7084382990303170461848) (lf 1974385) (lf 126456722931776))) (node (node (lf 1812062219) (lf 127005875364007) (lf 113813212455051) (lf 3482023)) (node (lf 44532435656719) (lf 1450033) (lf 14295916693) (lf 3408207)) (node (lf 100615582834823) (lf 65424767508503) (lf 1892455) (lf 85771570872336)) (node (lf 8117414157133615890572) (lf 499757) (lf 16443531475) (lf 136355548954736))) (node (node (lf 86321394720907) (lf 15637815465) (lf 8707854109071898132620) (lf 3473695)) (node (lf 7674638256168252850312) (lf 97318524526737) (lf 119311441748119) (lf 3391835)) (node (lf 88520954929301) (lf 100617260679318) (lf 66528037642343) (lf 126454038577176)) (node (lf 87971601760398) (lf 106115557105825) (lf 8121147495) (lf 87971601760398))) (node (node (lf 43432789794827) (lf 7315234859) (lf 62127843434569) (lf 3522863)) (node (lf 7748434236364146507923) (lf 8855234388183685070992) (lf 119311441764505) (lf 3391851)) (node (lf 7969822190145161576584) (lf 106115288719541) (lf 7315480619) (lf 1294366)) (node (lf 88521357598865) (lf 56630687948871) (lf 136905641107641) (lf 88521357598865)))) (node (node (node (lf 11208417415) (lf 56628540153895) (lf 14564335817) (lf 8658034753)) (node (lf 96217938911367) (lf 1360113478899384334) (lf 14430150867) (lf 3408193)) (node (lf 47830836371475) (lf 12685090997) (lf 14832795852) (lf 3219847)) (node (lf 86871821664394) (lf 3422904347) (lf 13577380161131920359472) (lf 126457662455886))) (node (node (lf 5033385995) (lf 1035923583082487942) (lf 5436448843) (lf 3293453)) (node (lf 97316511015049) (lf 35737416622121) (lf 16443482325) (lf 3539279)) (node (lf 118208171532435) (lf 11437233557518980268054) (lf 65427854647335) (lf 105562780467216)) (node (lf 18144022421519) (lf 105565801316524) (lf 1728691) (lf 18144022421519))) (node (node (lf 95118293082253) (lf 8560118009301034123400) (lf 12322848423588720623630) (lf 3195173)) (node (lf 5570224147) (lf 132503030849705) (lf 972895731106496662) (lf 3318163)) (node (lf 101715631349911) (lf 66524279136309) (lf 66528037642281) (lf 100066027552796)) (node (lf 18144022470673) (lf 106115490054304) (lf 7986798647) (lf 18144022470673))) (node (node (lf 43433863536647) (lf 11879686315) (lf 12396576851988690042896) (lf 3326259)) (node (lf 86321931657363) (lf 3691405331) (lf 136903762026649) (lf 3539307)) (node (lf 2080612379) (lf 106115288719513) (lf 199018181902378) (lf 105564793733166)) (node (lf 106113677893785) (lf 127008023060679) (lf 136905573990584) (lf 106113677893785))))) (node (node (node (node (lf 1204359) (lf 864779649611399312) (lf 127008023044231) (lf 1711438234930479164)) (node (lf 96216999387275) (lf 11879686285) (lf 132505178595473) (lf 3473719)) (node (lf 954848893111279762) (lf 12282388627) (lf 6241804363) (lf 3457393)) (node (lf 2080595987) (lf 106115288703129) (lf 892973) (lf 117659958689846))) (node (node (lf 84122371432583) (lf 10847144907794660253702) (lf 15638012041) (lf 3227907)) (node (lf 7600770206283894702214) (lf 96218744414351) (lf 1744981) (lf 3547567)) (node (lf 84023517546404981246148614) (lf 16443154581) (lf 778271) (lf 3359103)) (node (lf 121508719730843) (lf 172626681348122) (lf 1085497268139327664) (lf 131955757547606))) (node (node (lf 11476787339) (lf 3825606697) (lf 13758980237) (lf 3424537)) (node (lf 114910844559501) (lf 62126769446957) (lf 47834326425623) (lf 3342675)) (node (lf 118209782145159) (lf 101717107957927) (lf 127008828350631) (lf 136349106503696)) (node (lf 10551960965571011592206) (lf 35737953509409) (lf 8121131061) (lf 10551960965571011592206))) (node (node (lf 25839664226315) (lf 385067) (lf 114363102478534) (lf 3326247)) (node (lf 14161191059) (lf 132504104607917) (lf 66526426882133) (lf 3359079)) (node (lf 119307280490633) (lf 66524279136281) (lf 136904835915977) (lf 126454307012636)) (node (lf 18143888220177) (lf 178126521466952) (lf 66528306077753) (lf 18143888220177)))) (node (node (node (lf 2617368583) (lf 1417385) (lf 5973286983) (lf 1056863)) (node (lf 113809185431687) (lf 15906218125) (lf 1080978823360118928) (lf 3391803)) (node (lf 1237015) (lf 7852171315) (lf 1558297154291318810) (lf 3342709)) (node (lf 221203) (lf 136902151184553) (lf 16108069068) (lf 136351656640566))) (node (node (lf 900812294115631238) (lf 100616656707719) (lf 647243) (lf 3350935)) (node (lf 1187857) (lf 96768768688270) (lf 14564368595) (lf 3293509)) (node (lf 87421443301511) (lf 31339772796951) (lf 1859683) (lf 3473791)) (node (lf 8117414157133615939732) (lf 4362575901) (lf 2007267) (lf 2031736))) (node (node (lf 13624500363) (lf 15637749927) (lf 15906611405) (lf 3359007)) (node (lf 7674566190327676371080) (lf 62126769446929) (lf 103367511432038939215052822) (lf 3539287)) (node (lf 7896026205551422750854) (lf 101167352135846) (lf 127558852591782) (lf 113259898847256)) (node (lf 720663361889681550) (lf 11806492703664302850080) (lf 16443416757) (lf 720663361889681550))) (node (node (lf 43432789811215) (lf 11544125578) (lf 113813011087502) (lf 3440943)) (node (lf 12013756563) (lf 132503030800529) (lf 66526426767385) (lf 3178857)) (node (lf 7969714099905612644488) (lf 66524816023593) (lf 1080992019110232232) (lf 105563719991326)) (node (lf 88521357631641) (lf 14228750536) (lf 113643749955258445145505848) (lf 88521357631641)))) (node (node (node (lf 10134610055) (lf 1368103) (lf 14564270279) (lf 1056881)) (node (lf 96217938911371) (lf 26941189349391) (lf 5839167571) (lf 3522875)) (node (lf 47830836387863) (lf 12685058227) (lf 761933) (lf 3449251)) (node (lf 86871888846994) (lf 9150449853405433594024) (lf 13577380161132188991568) (lf 131954281152576))) (node (node (lf 2885804043) (lf 127005338427527) (lf 13691871370) (lf 3514795)) (node (lf 44533509398543) (lf 35737416622125) (lf 14832836821) (lf 3440975)) (node (lf 118207768879239) (lf 65424633258023) (lf 57731273482279) (lf 86871082516496)) (node (lf 1302559) (lf 499741) (lf 16443400371) (lf 1302559))) (node (node (lf 112709673787531) (lf 12416524425) (lf 1695823) (lf 3490079)) (node (lf 7674638256168252833928) (lf 132503030849709) (lf 119311441649815) (lf 3473755)) (node (lf 84122774184073) (lf 1515577) (lf 66527500755017) (lf 131951596797976)) (node (lf 87421510402190) (lf 106115288670369) (lf 8121147479) (lf 87421510402190))) (node (node (lf 43433863536651) (lf 4094042157) (lf 44535523123217) (lf 3211569)) (node (lf 1220629) (lf 8855301943827363070096) (lf 136903762043081) (lf 3441003)) (node (lf 7969822190145161560200) (lf 101717107974297) (lf 199018853187658) (lf 126454441230366)) (node (lf 106113677910169) (lf 118211393167559) (lf 136904835801273) (lf 106113677910169)))) (node (node (node (lf 13355901063) (lf 30239724199943) (lf 15638077641) (lf 8657969217)) (node (lf 113810124955783) (lf 1360112928808026126) (lf 118211795902611) (lf 3440961)) (node (lf 30238650327047) (lf 12416622741) (lf 14832795804) (lf 3375485)) (node (lf 51131384569883) (lf 1414163271698956314) (lf 132507057856689) (lf 131955220676686))) (node (node (lf 10403029131) (lf 1035927981128999046) (lf 6241787981) (lf 3211535)) (node (lf 114908697059465) (lf 62125695688745) (lf 14832803989) (lf 3244369)) (node (lf 118209782145171) (lf 11437512781245968695334) (lf 13208400238713586106406) (lf 113259361976336)) (node (lf 17044242358287) (lf 103915929829532) (lf 15235440819) (lf 17044242358287))) (node (node (lf 112710479126669) (lf 1400875) (lf 12322848423588720590862) (lf 3309861)) (node (lf 3422773267) (lf 106114751783057) (lf 118761685926038) (lf 3514795)) (node (lf 119307817394327) (lf 35737953558569) (lf 13282196222757367775272) (lf 105563585773596)) (node (lf 35736342749213) (lf 106115489988768) (lf 7986667575) (lf 35736342749213))) (node (node (lf 43433863667727) (lf 12684992683) (lf 132505178595533) (lf 3424565)) (node (lf 99516339626131) (lf 1378131176279400466) (lf 136903761928345) (lf 3285391)) (node (lf 1946378259) (lf 136902151184567) (lf 1941613) (lf 1425454)) (node (lf 106113677893777) (lf 118210990497927) (lf 1121530463204868280) (lf 106113677893777))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ede3a082c50efd 0x1df616282cf0ef9 0x1df439c82c30e79 0x1df620e83ee8e73) (w 0x1ee6237841508d5 0xa6a3ddc3f109b5 0x1ca432747bd80da 0x7043dfc69b0c9f)) (q (w 0x1f0e38b866e8f83 0x1f163d585550f5d 0xf323e3c7290d35 0x6340e047c98f7e) (w 0x254240846a8f97 0x1a9631c86a48f9b 0x1a7c3e7c7170e29 0x1c5438b87048fa3))) (q (q (w 0x1c5620e85048e0b 0x19aa3e9c4f907dd 0x17542f447d58e52 0x1c9c30947d78aaa) (w 0x1ca438947d98c76 0x1f7639487268fb7 0x1baa3efc7290d19 0x1f7438947e18c6a)) (q (w 0x19ae3e3866a8fbb 0xd423edc7db0d01 0x93c2b947e386ae 0x1f9e220877c8fcb) (w 0x1ca438047e988da 0xfba3f6c7270fd7 0xfba242c481090a 0x18e432c47ef886a)))) (q (q (q (w 0x1fce11082988fe3 0xf3a3fac7d50e01 0x1cc430947f78586 0x184c31c87328e63) (w 0x1c2432a46598cb2 0x43c1a847f98ce2 0x1ff609b84e08ff7 0x1ffe2ea85d70f49)) (q (w 0x1ffc3d985db0f51 0x148e29187a28fff 0x1e3a400c18d0385 0x1e1a401c5d70bbe) (w 0x1ea640187a90bb2 0x1e2a3f4c7e908dd 0x1eca401c5d50bb2 0x1ece401878f0bba))) (q (q (w 0xa6a401c5270ee9 0x7943a0480584ce 0x196c38d8678900f 0x75a33cc20d05fe) (w 0x15142b84809828a 0x10d4233480b8832 0xf22407c47f101b 0xc842e948118762)) (q (w 0x171c1d986069027 0x15742cc48158c2a 0x10742704817857e 0x1fac3734819882a) (w 0x17bc38285988dcf 0x175430a85810aaa 0x102c23f83ee8e0b 0x1fe40e1481b882a))))) (q (q (q (q (w 0x207e18a8308903b 0x1e4a410c7df0d35 0x15842d2482383fa 0x1ab638886ac904b) (w 0x74a413c13303a9 0xe040b648298146 0x1ae638486b89057 0xbb41f0482d8e5e)) (q (w 0x1aee36f86ba905f 0x1a72418c6330d09 0x1b4a419c7210e46 0x18dc34a48358e52) (w 0x20e6391868e906f 0x20dc36c483b8ca2 0x20f641a871e906f 0xf741f08285077d))) (q (q (w 0x210631786b0907f 0x119a421c66107ce 0x1cb430948458802 0x1f4e27a87d28e5b) (w 0x1e6a423c6350ce1 0x1e8a424c00b0132 0x4a409988490a52 0x212e0fb81d303a2)) (q (w 0x1e6c426c0a30efd 0x6640048196909f 0x6663948680832f 0x1a22340c3430d36) (w 0x214632b83430c6e 0x1b22365c7170d95 0x20c432946c98e52 0x1e842ec878490a7)))) (q (q (q (w 0x19c4384872e90ab 0x215e14e86718c26 0xaba33ac6390ce9 0xb4c1ef485984d6) (w 0x217611a835490b7 0x195a42fc7230e41 0x13ec2fe46378c6e 0x218612782148caf)) (q (w 0x1e4c431c3630f5d 0x175c3d748658f12 0x74a434c7a310cf 0xb4c10a486b8132) (w 0x21be05182ae90db 0x21c63b685d90ef5 0x18be106862f0cc1 0x742330c09703a5))) (q (q (w 0xb6443648738252 0x18042e6886090db 0x25c0eb48618bfa 0x21de05181d690eb) (w 0x21e63c185d90f31 0x1e2443dc5d90f5d 0x21fe17083da90fb 0x1aca440c8390d05)) (q (w 0x1c8c36a48838e52 0x221e374853e910b 0x117c444c6b90ca9 0x18ce31988869117) (w 0x1a12443c6150f5d 0xb9c1ef46858f86 0x119c02480a48f87 0xc5c1a7488d88da)))))) (q (q (q (q (q (w 0x153a447c23510da 0x8d41594891846a 0x11ac206804f1127 0x1c9a44ac09b08da) (w 0x1c9e30983cd0f8e 0x14fa44bc3af0ecd 0xc6408548998aaa 0x22760be87649137)) (q (w 0x227e14e87f90389 0x169e23f858d0b4d 0x127e27a849f09bd 0x16a42d2841f0ae1) (w 0x196632c81c49143 0x228e20e84230b55 0x1074452c4410925 0x1c1a453c46d08de))) (q (q (w 0x14643b248a98c6a 0xfac1f684929157 0x1ca639486f2915b 0xe92457c40508d9) (w 0x22ce1db88b184ce 0x22d610782130731 0x169245bc2c1079d 0x112c2c948b98afe)) (q (w 0x22f62d585a51177 0x1f1c37948bf84b2 0x1f1e12882f28de7 0xefa460c2590851) (w 0x1c4c2f748c3863a 0xf2c41083a2918b 0xa7c342833e918f 0x1a16342829e9193)))) (q (q (q (w 0x1882465c5250f35 0xc32d88cd8e36 0x99c14f48cf841a 0x212c1b3875291a3) (w 0x212e19587af10ca 0xf32469c425005d 0xec446ac29b0cd6 0xa46bc60f0582)) (q (w 0x1032310c6230c42 0x217c3814623882a 0x236e00f846c91b3 0x17ba46ec5c30c0d) (w 0x11aa3edc3430fb6 0x9ba311c46f0c46 0x1c8c33648df84fa 0x1d62471c68f11c3))) (q (q (w 0xe923acc36106c6 0xefc1ed48e59042 0x239e107821105da 0xa7a474c48307dd) (w 0x18e434b48eb8442 0x1a5e2bf860a8c73 0x1c7a476c10f03ad 0x27c0ea48ef8fbe)) (q (w 0x23ce31a868691e3 0x21941b381f70ea5 0x1aca47ac7af0656 0x18d435046b38fd6) (w 0x4b426e47078e0e 0x1c2437c44dd8fa6 0xaba3f5c6930e13 0xaba47bc27f050a))))) (q (q (q (q (w 0x23cc37548f98496 0x23ce133857a8dd7 0x1fae2bd87eb0749 0xe8247dc7230de9) (w 0x1fd414d48fd8c72 0x1bd647086f48feb 0x232c22b809f1091 0x1aa438d86c091c3)) (q (w 0x1e0416087448d83 0xd0a3c0c2930586 0x160430548ff842e 0x240e1b387989203) (w 0x166a482c3f709c1 0x1c5c37449078b02 0x8f412683508dd3 0x242e200846e9213))) (q (q (w 0x1d7a486c04508d5 0x12dc1f7490f876e 0x244e051846a9223 0x245600c802108d1) (w 0xbda48bc3f708cd 0x9542b842f78426 0x138a48cc5a30b52 0x12c41f7491b8806)) (q (w 0xa6429b8578923b 0x1c0433686f90b32 0x1a4c31d86310c6a 0x16041d2868d0d1e) (w 0x14de133860f076e 0xd0a318c4eb0bd9 0x15ba31ac53f0dd6 0x1a362fc85fd04b2)))) (q (q (q (w 0x183c2ce86e70a7d 0x954300468f8c22 0x1bae384857a8dcf 0x8f237cc0a308dd) (w 0x24241aa491f849a 0xf8418e83de9213 0x18ec38f860a9243 0xc46686a88c77)) (q (w 0xc5c1ee46a987ce 0xbec17e88ce919b 0x249619285d29247 0x249e02c83bb0355) (w 0xf7c1ee82510731 0x24ae04281d29253 0x832496c3bb0369 0xa141ee48439086))) (q (q (w 0x60c3b1492f87c2 0x160428c860a9263 0x105c20449338c1e 0x147c1f68520926b) (w 0x1486026846e8a3f 0xaba3fec7d30ff9 0x45c0e0493785be 0xc041a849398a56)) (q (w 0x24ee39186508603 0x17b630987dd0bd9 0x142c3eec8850e55 0x10c4354493d8c26) (w 0x10542a7442d885a 0x20ec1d24431883e 0x25060bd8939127f 0x214e1a088530389))))))) (q (q (q (q (q (q (w 0x1b4a4a1c44f0b25 0x130a31dc50b0c76 0x15da261c4d909ae 0x106c01846d38b02) (w 0x15842d54945802a 0x25260fe83dc928f 0x1f2c36ac93b0da9 0x1afa49dc18d0a1e)) (q (w 0x11f623e83e70d5a 0x1aa624c84970d51 0x16ac2d182891285 0x2c13582148d5b) (w 0x70235fc237045a 0x1004271494b82f6 0x23e647c82b2929b 0x752486c04d1219))) (q (q (w 0xbac1f0494f83ea 0x254e125823c92a3 0x1caa4aac72b0c25 0x181430987210e46) (w 0x1ac635883e68c0b 0x181a390c02702d9 0x20cc305472b8e3e 0x255e0ec81d09067)) (q (w 0x1cca366c6df0d99 0x184c1d389598c72 0x2576477860a92b7 0x1ccc345c6a70d15) (w 0x137a4afc6130682 0x119a4b0c4db003e 0x136a4b1c46b0036 0x10324b0c9610816)))) (q (q (q (w 0x8f24b2c46712c6 0x259e1a78351003a 0x184a4b4c1230381 0xdec1a747ed8fda) (w 0x152c010840892d7 0x1f942a8496d8a92 0x15842fc47e58a92 0x25c600c846c92df)) (q (w 0x15ba1d3c18d074d 0x6342874973849e 0x138c09c850492eb 0x1abc1f3497789b6) (w 0xf9c42086668d5f 0x1b0636083e68ccf 0x1b62420c4fd0bf9 0x256430946d98dbe))) (q (q (w 0x25e6091834092b3 0x14324acc9590745 0x116a3eec6130fba 0x100426d497b87ea) (w 0x25fe477860892fb 0x184a4c0c5610b45 0x1bc0e1482d905a 0x26161b083ce9307)) (q (w 0x222e037888b0385 0x226a4c3c37f0bf9 0x238440140e581ca 0x238625e89249137) (w 0x127a3ebc61b0fad 0x149c3e5449f825a 0x205e30d88168f97 0x222a447c3d1111d))))) (q (q (q (q (w 0x18ac001488b8a5a 0x18b631680028c57 0xa312c6250005 0x18a400146278c4e) (w 0x18a632d820c8007 0x83232dc65d0419 0x19a413d420d8cbe 0xc4e33f831284f7)) (q (w 0x184a1f3c6ab07cd 0x1cbc309465d8e66 0x192e391864a8c27 0xc4a323c7170c8d) (w 0x1b7c32443138e2e 0x193636f864c8c93 0x1b82321c6a70c85 0x1c74312465f8e36))) (q (q (w 0x196e38e865a8c4b 0x189a1f3c71d07cd 0x1bfc00146278e22 0x18f636e863c8007) (w 0x18aa334c6dd0d89 0x1b74357462b8dba 0x19f634c867c8cff 0x202a316c6990c59)) (q (w 0x18644084699849e 0x1aae29589688d4f 0x2252357c5271275 0x76c4a046c5800a) (w 0x13440df84608dbb 0x221436586b90a22 0x1b7e4aa872d0c26 0x1ad2370c42f12f5)))) (q (q (q (w 0xd2440f46ff910a 0x1c5e00d840a8e23 0x16a238dc3af0795 0x1c8e1eb871d889e) (w 0x155e2ab85591085 0x156600380ed1211 0x166a397c7d90d35 0x1c1c2cd47338fda)) (q (w 0x204626a83509017 0x225617f862b0cf5 0x74a49dc8890385 0x2506287806502f2) (w 0x119c4b4c049086d 0xa242c9497b88da 0x143a4c4c5a30b56 0x14640c1860b107a))) (q (q (w 0x172c4b7498b876e 0x50409d800a931b 0x26461dd83de931f 0x1b4a4c9c0ed0949) (w 0x202c1e649958a5e 0x265e39783ce9017 0x1f461e787d10bdd 0x66a49dc93b08b9)) (q (w 0x11e449d4999800e 0x98c421493b80de 0xc1c09d83509337 0x267e2b086ac933b) (w 0x1cca3f1c2f90fc5 0x92c1a747338b02 0x1cc431b81c09343 0x26961d483de9347)))))) (q (q (q (q (q (w 0x10bc31d49a7856a 0x15fc2d449a98b02 0x11b24d5c2b50c16 0x26b60248005081a) (w 0x1fea4d7c0190015 0x22c0ea47fb85f2 0x26ce0a081d49363 0x210a4dac10f03a9)) (q (w 0x8f22c4c58b0b12 0xa1417a458b86f6 0x165a17ac3e107ba 0x1c1c2ce47ed8fda) (w 0x14642864843879e 0x3cc2ac49b782fa 0x6c407181088ab3 0x6c27149b9836a))) (q (q (w 0x1b06360849a9377 0x137a49ec42f1279 0x1c5c0ea49bd8266 0x158c2a4471789c2) (w 0xbc41ef49bf87fa 0x270e1fe85489383 0x1b8a4e2c13309c1 0x271e298849b0cd2)) (q (w 0x8524e4c13909c1 0x111c06749cb8772 0x273e1f884e0939b 0x5ca12ec02b04b9) (w 0x10642a540e581ca 0x101c27049d18aa2 0x275634d83ce93a7 0x1c9a4ebc0ef06a1)))) (q (q (q (w 0x48421649d98762 0xfa42b189888243 0x158e17883e0885b 0xf6a4edc14313a5) (w 0x1940e949dd86fe 0x1524010823a93bf 0x12bc3f349e18a96 0x278e1ab85fa8fcf)) (q (w 0xfba4f2c56b07dd 0x270a4f3c4f709e6 0x105c4b649c38ace 0x13f41f749e98a92) (w 0xe441f044ff89fe 0x12dc224877c93d7 0x27b61c886008efb 0xf324f7c3b10795))) (q (q (w 0x198c11349f18762 0x27ce2a98548844f 0x5d24fac3790bf9 0x5e40e849f78056) (w 0x27d62e689f493f3 0x7024fdc41d0859 0xe142fe49fd822a 0x280602e80cc93ff)) (q (w 0x1522501c65f0c51 0x24c0e94a058802 0xb4432d8676940f 0x19de044846e85a3) (w 0x2a504c4b307dd 0x28360478a0b8112 0x283e2b685610479 0x2532508c04708d5))))) (q (q (q (q (w 0xb343174a13827e 0xc2c33c42c7858e 0x154c15a8598942b 0xf7250bc5fb07b6) (w 0x1c342e44a1986fe 0x110c488470d8cfe 0x28762a9854e9437 0x137a50fc06508d5)) (q (w 0x168a510c4a3027e 0x15844228a23888a 0x12bc2814a2588fe 0x28a623f88e8944f) (w 0xfbc241856b1311 0x245e24189169457 0x16aa516c4a309bd 0x25a42364a2f84a2))) (q (q (w 0x1f624b4c401108a 0x1340e94a318baa 0x90c1134a3388de 0x28d61fb897a844f) (w 0x262251bc3170611 0x7cc1ef4a239446 0x28ee09883509473 0xfa44bd84191311)) (q (w 0x110c48e4a3d8906 0x28fe1f884ce923b 0x153a520c0bd005d 0x25f2521c239080a) (w 0x291620084e101da 0x291e07880e91299 0x29262a484230fc9 0x2712525c24b0475)))) (q (q (q (w 0x7424e2c4010fa6 0x20dc1d24a4d8276 0x293e17c834e906f 0x214a528c1150d5d) (w 0x1aec37d4a53822a 0x295631c83a48df7 0x17ea52bc38f0c01 0x4c40ea4a59864a)) (q (w 0x297604981d494b7 0x2a52fc1830a19 0x298e00e8a6181da 0x2a532c40309c1) (w 0xdc43c74a678326 0x29ae025800a94d3 0x29b62378481086d 0x1fa2537c3b70c15))) (q (q (w 0x246c20184e1095e 0x29ce0ca8a6694e3 0x241a53ac83313e1 0xaf43144a778e0e) (w 0x23944f84a79856e 0x292a53dc3b111cb 0x2532525c019054a 0x14bc4f94a7d8946)) (q (w 0x23604682b093e7 0xac253fc2e3055d 0xaba540c5430b42 0x26c2374a8385ae) (w 0x2a1e25784a4950b 0x2a2647c823f0565 0xaca070c0e10cf1 0x1702545c2b111be)))))))) (q (q (q (q (q (q (q (w 0x9bc1554305860a 0x2a3e17182b0951b 0x10da4c9c4af1325 0xe341f04a918882) (w 0x2a5617289909527 0xac254bc3b907b9 0xeec4e54a99812a 0xb0c2aa87d09537)) (q (w 0x6c407181b48fa3 0x2a7e127823e953b 0x2a860ea801b09c1 0x16a2551c1f907c1) (w 0x60c4594aa5850a 0xe1c1c68214954f 0x2aae29381c29553 0x13ec3a9417d82fa))) (q (q (w 0xe92556c36110ca 0x23bc4804aaf8752 0x11a2477c3b71166 0x11b2558c403011e) (w 0x1382559c403011e 0x228255ac4db14c6 0x1fd255bc20f05ae 0x232a3fac90704ce)) (q (w 0x2a55cc8030146 0x745454abb81d6 0x83c1374abd800a 0x12c5458a89047e) (w 0x2a442364abf9512 0x81a560c6f91523 0xfb43e6850506fe 0x12e42e047cd82d6)))) (q (q (q (w 0xfdc23187cd07de 0x3423e6c5231196 0xde4103821505aa 0xfb4223850506fe) (w 0x25143e6846b086e 0x8ac1a884df02d6 0x2afc0c980ef01e2 0x10041fb800b0a66)) (q (w 0x148c4658ac10806 0x2ae440181d503ae 0xe141eb820681a3 0x1f362d985fa82d7) (w 0x1a3c3e2816b06a2 0x5ae15a87ad0ade 0x13d4082837702e5 0xb8416b8207042a))) (q (q (w 0x1eac017816b1036 0xfc420080cb047e 0x206437c82af11f2 0x2434026804b08e2) (w 0x85c0688005032a 0x7540eb85231196 0x2a2a068cab91006 0x344082c2b30096)) (q (w 0x34655c880303ae 0x11b40b5c7e709c1 0x18e41db83a48d1f 0x18043e2859d0e16) (w 0xb841eb856f0f5a 0x1d94103818305b2 0x97c15a81330c1e 0x1be426b83f70802))))) (q (q (q (q (w 0x13c48980cb08e2 0xacc02581d30562 0x2af4291813d0016 0x2ae440188cb01a2) (w 0xeb42c386068fcf 0x18842e086290b86 0x89417c82fb05fa 0x217c1a18341043a)) (q (w 0xf3c34d869d0332 0x1f9c0f9879306c2 0x100426c87ab0a66 0x13c0e986f903b2) (w 0xac415982b50096 0x1d4c08786110c1e 0xcc0a287890266 0x148c401813d0016))) (q (q (w 0x2ae446580d1157a 0x66434d89ee8fcf 0x7cc3c983610686 0x183c0ca81d303b2) (w 0x4cc3a9810f0c22 0x4f400581450f12 0x34455e85231006 0x244e3f382171572)) (q (w 0xebc1b086810795 0x1eb2340c6110c1e 0x97c15782e11266 0x2ae441c885f074a) (w 0x1d4c0ec86810f26 0x1f9c10b810f0266 0x1e2448987650306 0x148c40180d1028a)))) (q (q (q (w 0x218420088a69267 0xa8417082d31512 0x218426b86f8928b 0x2514157826b009e) (w 0x1a0c1a1835711ea 0x4f400586111266 0x7e455c88cb157a 0x1d940ec86810f26)) (q (w 0x1e243f382171226 0x148c0998753028a 0xedc40180d1021e 0x2a223f3c9130eca) (w 0x13402586f90802 0x4f400587e703a6 0x148c0688abd028a 0x3464018ab91196))) (q (q (w 0x138c26f84170815 0xb3c53b89f08df3 0x218611a83528fcf 0x11ac200804f1511) (w 0x26451948f588da 0x1544127823a9227 0x2abc1ef423b8a92 0xe92499c2b5052e)) (q (w 0x99c14c894591c6 0xf841ee82b50752 0x74c0bc80d10efe 0x24cc4754a339006) (w 0x211c41c82670532 0xd5c1a186870d06 0x21240e981791466 0x148c3088143027a)))))) (q (q (q (q (q (w 0x88440188cb08ae 0x1eb2499c0d10efe 0xad43db85530b56 0x211c3f0829d0a7e) (w 0x28ce068877f0c22 0xd5c1ee83a91161 0x28cc34386930686 0x3c427183f108ca)) (q (w 0x19444d809302f2 0x184449981d503a2 0x88440185231196 0x1dfa499c0d10efe) (w 0x1a4c1db80d11162 0x138c1f884651466 0x5e40c980f10eca 0x744032889b0126))) (q (q (w 0x884499810f03aa 0x3443bf85231196 0x291c0e848b19006 0x50c0ea4933827a) (w 0x244c499889b0016 0x148c46588030802 0xd442c583549267 0x74444d809f01de)) (q (w 0x232c068814503aa 0x162e40189330a46 0x1eac2c588b10f11 0x7a4340458b9266) (w 0x1e240ca82210eca 0x4cc0a2800b0ea6 0x7540e9810f0286 0x1dfc29188031136)))) (q (q (q (w 0x1eac2c5879301a2 0xd543c446819266 0x1f5414e82170442 0x7ac1d783cd0d36) (w 0x3bc3a087650582 0x74403280930326 0x1eac340813d03aa 0x232c401860f1266)) (q (w 0x1e4c068877f0a46 0x2ab43c4458b8b16 0x246c25784e08d03 0x121c3a048b18806) (w 0xb0c16087ad1267 0x26ce04f89b29467 0xe8253bc09f115d 0x1bd42bd48e391c6))) (q (q (w 0x2ab609e81d08deb 0x8ea557c4010aa1 0x7e43c94ab98802 0x162c40187b70586) (w 0x14da55ec0d10efe 0x6543b2877f02f2 0x2af440180d10016 0xedc4ae45378f5a)) (q (w 0x25763078aa70a32 0x14fc111821b119d 0x68407d80f90aae 0x1ebc3a987e10c9a) (w 0x1a4c34a85870b0a 0xedc4ae84f309ea 0x127445584df154e 0x11bc40d83f1094e))))) (q (q (q (q (w 0x242c3d58537121a 0x654026877f0eca 0x764308800b0066 0x3442c581c902f2) (w 0xedc4bf40fb9006 0x170445585c3154e 0x3443bf860f0a66 0x64c07780f10eca)) (q (w 0x29c440180fb148e 0x3ee2c588030392 0x3443bf858112b9 0x75c401421b8eca) (w 0x7cc10d422381f6 0x1a6c1e7821b8f26 0x184430783430332 0x88455e858b03b2))) (q (q (w 0x1dfc07d88090f12 0x14de401810f01a2 0x1d4c29b83610435 0x20243c4858b0266) (w 0x3ec0eb880301f6 0x1124249421b9006 0x155e33a82988a6f 0x25f22c2c2c31309)) (q (w 0x1e4c0fc88a70b72 0x15f437e86a50b0a 0x16540ec860f04ce 0x11044e287530856) (w 0x8ec297858b08da 0x200c07d88090286 0x1eac48580d10802 0x3443bf423b8436)))) (q (q (q (w 0x8ec0b5894c8c9b 0x242c23687890c9a 0x202410d87ab0802 0x25320b5c80301f6) (w 0x86e200890b0d1e 0x23a211dc66b0531 0x11aa335c46d101e 0xfdc40d83ef086a)) (q (w 0x233a335c66b0802 0x1a3e13388eb00d2 0x99c34782b90531 0xbf43c981f90e82) (w 0xd141b0836506b6 0x1bb433a868b0686 0x10043d582210a7e 0x20243c4861107e2))) (q (q (w 0x162c087864d01f6 0x2c01981330ea6 0x200c1118143027a 0x127426d42b98aa6) (w 0x2c33582b906b7 0x200c1118143027a 0x200a15cc16b0f5a 0xd961ab86011096)) (q (w 0xa640f982c10f25 0x121c13387650e82 0x162c4018989154e 0x10042a7468f8c9a) (w 0x193410b82210f56 0x211c1f6868e8ddb 0xd0c34188390d0e 0xd94308810f0dda))))))) (q (q (q (q (q (q (w 0x2c33587890572 0x1eb41118143027a 0x200c07d880902d6 0x23ac05982988573) (w 0x211c324815304ce 0x8841a186870d12 0x43c32681d90c22 0x13cc3d7836709ca)) (q (w 0x4cc3a9858b0cd6 0x2c07d88090f12 0x1d044018143027a 0xae426b846d090e) (w 0x2ce0b587ad0446 0xd0c2f785530dd9 0x1bf437b868b0f9e 0x2ae429782670afa))) (q (q (w 0xd9c21580b30f56 0x139426b87af08de 0x183c33582b909e6 0x20243c480d10c22) (w 0x5ac3d6864d01f6 0x2c0998753021e 0x200c1118143027a 0x108c20c84e08167)) (q (w 0x2ce05988ca81f7 0x273a0b5c8e3053d 0x6c2a8422389ca 0x3cc26f42b98032) (w 0xd9644d80b281e7 0x183e1f488191469 0x3d425c83270219 0x17ec3d740f58b82)))) (q (q (q (w 0x154c19f835706ce 0x19bc41886e90a7e 0x1934308822111d6 0x4341838788821b) (w 0x1d4c07a82f90b66 0x235c3c981f303ee 0x128c27184df07e2 0x72c03281d904ce)) (q (w 0x14cc1b2858b039a 0x232c04987410c9a 0x3d63d588030166 0x1542086c2c113e1) (w 0x3d4200894d0b72 0x2cc465858b039a 0x29f400540f59006 0x734465809f0132))) (q (q (w 0x72e059858b1006 0x72c12083071211 0x26407a800b01a2 0x162c40181cd013e) (w 0x532059c0b31196 0x148a068c0050012 0x85c52740b38166 0x19d431c82990742)) (q (w 0xd3c0a08aba81eb 0x8843d5414d86a6 0x262420c846c8397 0xecc1d042418906) (w 0x1064206432785f6 0x120e0ca81d286cb 0x3e60c080f90341 0x606038807f0e6d))))) (q (q (q (q (w 0x6043b8806d0e7d 0x148e1fa845e8303 0x19622c5c4790b39 0x72c3c4461180fe) (w 0x19260bd87688397 0x48c429464d8ef2 0x1a2630b85968cd7 0x1972319c6330d6d)) (q (w 0x1ade1d8868f91fa 0x1bb63c8807f0edd 0xaac3e7c27f04dd 0x203e04e81d49007) (w 0x1144d7481b825e 0xd52425c2af0556 0x2a429c233026a 0x232e04b889b813a))) (q (q (w 0xaac158826b1135 0x2744204489b85ae 0xd540778a4c91af 0x94412682aa91d3) (w 0x23f60fa89b091d7 0x12924aec4b10949 0x2740eb497f89c2 0x3ee07d8570930b)) (q (w 0x18bc372c6e50a61 0x116e217845a935f 0x1be24e2c1931559 0x8cc1aa49cf8946) (w 0x214045800a946b 0x29f605481d6949f 0x152a34bc85f0d2d 0x94c0b64aad8aa6)))) (q (q (q (w 0x6bc2288062957b 0x740ea40638356 0x2b0e1c783e0957f 0x2b1600b801d0561) (w 0x17f4563c42312e5 0xfa42484ac98bf6 0xfb4246448f891e 0xa86150834e8923)) (q (w 0x23ac158804704dd 0x936128824d041e 0x5ba475c5550b31 0x15b45174acb805a) (w 0x2b36217850e945f 0x1dda567c48b07dd 0x16043f647778ac2 0x108c2b947ed8c2e))) (q (q (w 0xbfa211c5f704b2 0x199433d82290416 0xe9400780df0c56 0x1f7c14c829b0742) (w 0x99c1e4869b0faa 0xa6c01a83a48417 0x82c34d87d50fbe 0x15e2105c2670792)) (q (w 0x15a42a5466584ce 0x2b4e026819c95a3 0x1e4a56ac1d907c1 0xdfc1a74ad78c32) (w 0x2b6e0108ab495b3 0x228256ec41f0ae5 0x9fc1554adf851a 0x2b8e1bf860095c3)))))) (q (q (q (q (q (w 0x1ebc572c4eb0ea5 0x2ba61bd83e095cf 0xaba474c13b11d1 0x2bae20f856f0b42) (w 0xd3a576cae70f45 0x10644b04aef8636 0x11c155441989b6 0x23d604d88f495e3)) (q (w 0x852578caf10561 0x2bd61768af385ce 0x1db443885dd0eed 0x95412782b08eef) (w 0x2be609e800a95ef 0xd961b28aeb08d9 0x1ee2120c3e90481 0x22f257dc3e9086e))) (q (q (w 0x76c4fe4afd8ada 0x13943008aec93fb 0x157c1f386f095ff 0x106c01743e7848a) (w 0x201e40387748de3 0x28c63eb8a310e25 0x2c0617282eb0429 0x1e12581c10102ed)) (q (w 0x170c1944b0580fe 0xe8c30480f705f2 0x192c41c885f0342 0xfb428141a1876e) (w 0x13544c94b0787d2 0x201e40387929327 0x27c2572cae50f45 0x149c4ba49f18c32)))) (q (q (q (w 0x241e30b890692eb 0x23f2480c6171201 0x51c51a48fd825e 0x1b8629286e0946b) (w 0x260a4dbc527136d 0x149c40049838a5a 0x1a061e086809003 0x23ba47ac00511e9)) (q (w 0x187c3f348ef8c2e 0x2bf61078afc8fcf 0x24ea518c61b1461 0x14b436f493b8a5a) (w 0x2ac00280ac8dbf 0x2b630c8a7a8157 0x1612086c6190219 0x149449e45858c3e))) (q (q (w 0x29ee0518ac0927b 0x1ada4ecc61913b1 0x187c3e846b78c32 0x1fd630b87f48fa3) (w 0x20a1b2c8f906c9 0x26ea041c6270c82 0x17dc2d24627802e 0x1f3e3e782a88c83)) (q (w 0xee407f819300c5 0x29641ee40638012 0x19447640ff8712 0x23e6002899891db) (w 0x237a4ddc8b507b5 0x11ac15882b3009e 0x842a28a9e91bf 0x2c26141826e9583))))) (q (q (q (q (w 0x2bc45844b0b809e 0xfa42c94b098556 0x2c3e2dd82b8961b 0x15c2588c01706a5) (w 0x64c5264b0d961a 0x2c5611a8ac89627 0x4ec58bc30706a9 0x2c6e57d840c9633)) (q (w 0x13c3114b1d94f6 0x2c8658a8352963f 0x15ca425c04b1095 0x1e8a4e8c54b13a2) (w 0x275c5264b2387ea 0x2542364b258276 0x2ca609881d0964f 0x2a595c1f3152d))) (q (q (w 0x2a596c14d0466 0x11e43cd4b2f8282 0x26c0054b318e82 0xdd410a4b338142) (w 0x235e46b8550966b 0x263c43b813b13ad 0x114c4c449d7965a 0x173c2e044538b46)) (q (w 0x173e24382028b47 0x2cde158869908d9 0x162259cc13906a1 0x8d44e84b3b88f6) (w 0x2cfe28c876a967b 0x2d061c782d907b5 0x241a089c1130c59 0xd4a46cc90111b2)))) (q (q (q (w 0x645884b43803e 0x107c20e86009623 0x2d161628736883f 0xd42586cb0d1179) (w 0x8d41a74b47827e 0x13ac08c87da9693 0xe3c2fd47db86ce 0x2d361c482149697)) (q (w 0x8525a5c5fb1696 0x2cda5a7c3790706 0x14e42c54b378146 0x18dc44588a90e62) (w 0x11e4400818d0caa 0x8843c2453980de 0x1bd44024b518f3a 0x15844f046f584ce))) (q (q (w 0x1fae13387ea93c3 0x1aba5a9c42f0f35 0x8fc57846af885e 0x1d425abc00b16ab) (w 0x18d23a8c123022a 0x2b6a31ac2210bba 0x6343ad4adb800a 0x45c3c3475b8306)) (q (w 0x1d023a8c7510e96 0x1fe44004b5983c2 0x2d760368b5b8536 0x16aa2abc5570cb9) (w 0x185c3094b5f890e 0xfd403f846096c3 0x2d96091834296c7 0x27f25b3c35707b1))))))))) (q (q (q (q (q (q (q (q (w 0x7e41ef49fd82f6 0x2dae25c881296d3 0xf2a5b6c2c30799 0x1e8a5b7c36103c6) (w 0x17742ed8789028e 0x2dce2b48a5696e3 0x141c583790291 0x1fc3cd4b758012)) (q (w 0x172433e870e96ef 0xba33ec30f05fe 0x1e5a05fc421017e 0x20ca5bcc7810e72) (w 0x1992419c6a70c32 0x17644cb4b7b8b02 0xb7c1ef499786c6 0x2dfe0488a7e96fb))) (q (q (w 0x82a41bc8370a1d 0x175430683ab06d6 0xa240694b818bb2 0x85c4e84b83851e) (w 0x63403681c2970b 0x2d761338b5c970f 0xc442e482c70e1d 0x238e47182989713)) (q (w 0x8e45c5c13506a5 0x2e3e3718530971b 0xa6414d800f0451 0x152c57b89d09723) (w 0x16642f386069727 0x21ce0c988728bcf 0x22ba5cac10f0381 0x2440e94b97811e)))) (q (q (q (w 0x2e6e38485789733 0x2a2a5cec09b055d 0x6544954b9f8142 0x2e860c486209257) (w 0x2b425d1c5610bf5 0xa0c45e4ad1845a 0x2e6c5b04ba5904a 0x295432e4b9b8b02)) (q (w 0x2e9e15a86a694ab 0x162a5d4c4e51319 0x2cc3ec4bab859e 0x2ebe1e5869b175b) (w 0x15d42874bb18c32 0x97c49b45758c16 0x2ece1dd8214926f 0x2ed61dc83871291))) (q (q (w 0x2ede1d2883b038d 0x2ee62e683890bf9 0x18825ddc3891655 0x97c156411f823e) (w 0xc5c18a887e855b 0x2efe00c8a9e977b 0xe8a5e0c4bb0369 0x11aa5e1c3cb0662)) (q (w 0x2a4a29bc7b90a6e 0x1fc44c147b983ee 0xa6419b83a0978b 0x2f2621787ea978f) (w 0x2f1e3ea87df178d 0x1a9c198833311c5 0xcce1d88bc70d36 0x16a4451844f07dd))))) (q (q (q (q (w 0x2f1e1788b5e91c7 0x6fe14f81bf0689 0x18a40c2c1851741 0x6fc1da821f0432) (w 0x19d44ad83a1064e 0x6fe32e86390d16 0xf7208dc11b023d 0x99c347411f8712)) (q (w 0x1e4039862a876b 0x2e863a887728d1f 0xa6a471c4b711c5 0x2cc32e4bcb8ff2) (w 0x16ac2c689e4979b 0x12245674bcf8b52 0xe825e8cbcf159f 0x37c50a4bd384ce))) (q (q (w 0x34a50ac3a50742 0x2b1455d4bd580ba 0x8d4430834f15e2 0x1f2c3fd83a297af) (w 0xf3434d864f0fbe 0x2bc45464bd9831a 0x2f6e095800a951b 0xd3a5eec42b08d1)) (q (w 0x27625efc317063a 0x1fc4004be18586 0x38618580e097c7 0x2012479c42f11e5) (w 0x259a4a2c267128a 0x2f961bf856105c2 0x1fe60e287f9053d 0x23525f3c0a10561)))) (q (q (q (w 0x1040d94be98582 0xa34142882497d7 0x109e213802e97db 0x1eb22b4c5690a9d) (w 0x176c3c54bef8c2e 0xbbc2d5478b8bbe 0x1db25f8c4870ada 0x29a43a54b05960a)) (q (w 0x240c3a6474b8eb2 0x4643a447598eb2 0x712481c4c50ea2 0x8ac1584a6980fe) (w 0xb0c3934bf385b6 0x1774110885697eb 0xba4177821490af 0xb0403888d497ef))) (q (q (w 0x1bb616186ec97f3 0x1d825fdc18d1345 0xa5c4004bfd8306 0x1cc44ec8a550c6e) (w 0xd4a14bc18d0762 0xa741e7821706ae 0x1d742ec876a97ff 0x30062b086008ebb)) (q (w 0x6725eac2e917a9 0x2f52601c005000e 0x17c0d64c05890e 0x30260178176980f) (w 0x302e22a8a9d15a5 0x27da606c10102d9 0x191409349f78702 0x20e434d8bc2824f)))))) (q (q (q (q (q (w 0x2ce2322c6510c9e 0x1c325e1c3770606 0x186414b470d8822 0x303e02a80ce852f) (w 0x6c25fac61f17e9 0x10bc3b04c0b9816 0xe2c2e685fc9823 0x12dc25f816e9827)) (q (w 0x1e141b187a0897f 0x1e942ee8786982b 0x19406947878f16 0xa3445e478b856a) (w 0x43c1a147a58b4a 0xa4260cc217182f 0x17342fd42918896 0x307613383a69837))) (q (q (w 0xf7260fc28d0b49 0x9f410a4c2183ee 0x2d165a2877884fb 0x1daa611c20107bd) (w 0x31422a4c25954e 0x1c43fa4c278192 0x30a63cd87411662 0x39609c80e51671)) (q (w 0x1de2615c2010ac5 0x99c0b54c2d8fea 0x1e7c162873e82d7 0x1dd40bd89828e7f) (w 0x7640fe81f70eca 0x1a5e34b85a88f3f 0x2da2617c1dd0ec9 0x173c2d44c3185ca)))) (q (q (q (w 0xbac0ff8ac29867 0x30de1bd882e986b 0x30942eb8aa70ec5 0x1e9c2eb87b49873) (w 0xd443288b949877 0xf620d0c17b0342 0x158a5cac1ff05ca 0x12e426f456383fe)) (q (w 0x2e561dd8b94987b 0x16c42de8811130d 0x17ec2a185c09023 0x136c2f88548987f) (w 0x135c2a28ae29883 0x2b6461f85af1882 0x154261fc81106a2 0x138a620c34d09ae))) (q (q (w 0x17ec62083530a8a 0x30fc2dd85b3130e 0x307c1ed48119022 0xbb457e4c3f85ce) (w 0x310e22285a89883 0x121c1788969108a 0x7fc4e583dc988b 0x29242704c47972a)) (q (w 0x3126224851c9493 0x1f9254ac1ff1529 0x2534200860f0b72 0x312e1f685048fcb) (w 0x4fc626c1470015 0x29262008a48989f 0x2312628c40109c1 0x105c28248c58fb2))))) (q (q (q (q (w 0x2312629c4df09c6 0x92c1ed4c558aaa 0x1fa262bc34f12ce 0xdfc4084c598802) (w 0xbb42b288bc9023 0x135c49a4c5b841e 0x14bc5c24935803e 0x2e161338b9b0aae)) (q (w 0x2b8a180c12b0601 0x16f426f4b9b8ac2 0x22ca62ec1391672 0x117a62fc6511072) (w 0x220c3ec829d0a7a 0x162c38587010cea 0xefc4ee453d858a 0x3186010823c8b17))) (q (q (w 0x152a302c5810c09 0x2542631c23104aa 0x207414d4c658402 0x27ec2e58502903b) (w 0x20465cd8ba31022 0x318e4b585bb18c5 0x319e17a823107c2 0x1d8a435c19510d5)) (q (w 0x2a634c7670bb6 0x7540ca8c6b9622 0x2cbe4ce8b2f03a2 0x31b600582390299) (w 0x16442c7844b1705 0x31be0a089b08b1f 0x31c6527814503a9 0x1532639c0990435)))) (q (q (q (w 0x307c1ef45bf8b7e 0x10840184c1f85ce 0x1f0a018c0cd01a6 0x6540e844218776) (w 0x1d1c03887a08f87 0x31de04c81d698eb 0x2de205fc011017d 0xcac4814b798526)) (q (w 0x148e29485229207 0x2eaa22dc52508b5 0x7c44954bab8c3e 0x18e10980629257) (w 0x2d92294c52916c5 0x175c3184b638bbe 0x1fde30f87f68c63 0x23aa5b2c56d17c9))) (q (q (w 0x177c4bc48eb8c36 0x1f462ea87d092f3 0x19aa3edc5d90fb5 0x14b4308452b8a56) (w 0x18461078b568a5b 0x2b32031c1f300c5 0xec4419466b8a4a 0x14ae2ef852a9067)) (q (w 0x265a293c527170d 0x185c399461d8c3a 0x265e1748bd08e67 0x1242292c5250a71) (w 0xa0c10a449187d6 0x11b4452846e8a73 0x2b361758ae8914b 0x7540228b2518d5))))))) (q (q (q (q (q (q (w 0x2cea574c14503a2 0x16742e385c506e6 0x17a62f485ef0b32 0x2cee32e8639154d) (w 0x21a45abc1f30eca 0x1d4c4118764970f 0x268a5e8c11702f6 0x7fc3a04be5913a)) (q (w 0x45c32c8be500da 0x21a43d181d90ea6 0x70a5f2cb870eea 0x31ae398863702f6) (w 0x208c3a0876500da 0x21a43ba8be50402 0x2e1e5c381d90782 0x76432c8bd10385))) (q (q (w 0x1b45e8c7310c6e 0xf043a08b570eea 0x45c4a54b578f46 0x1dd43a9876517cb) (w 0x2d5c0fc820103fe 0x1e8c0ec87310c6e 0x31e6455890096af 0x1eb43db80f50e4a)) (q (w 0x7dc3b28811076e 0xa4c13381f303f2 0x1edc5e54c7b86fe 0x204408b87ad038a) (w 0xdfc14982670ea6 0x70a08bc74100da 0x208c3b2817b18be 0xf043a0806d022e)))) (q (q (q (w 0xedc36e411783b2 0x8040ff87530eca 0x99c63d8775022e 0x1e8c5ab85db0f56) (w 0x2c444574117970e 0x1b76495800a8387 0x17ea408c1db1295 0xdfc18b832516ca)) (q (w 0x45c1bd83dc96af 0x23145c287c4970f 0x1ebc43487ad15da 0x10f43334b85856a) (w 0x99c483857b1722 0x156c2e2843d8b02 0x211c384855d0aaa 0x2d8446285ed1152))) (q (q (w 0x2e462c088ea8ccf 0x2dec40b8815135d 0x28fc2a749af8b02 0x1b2c27588c50aa6) (w 0x11e42914a3f8e5a 0x1fd623c87f498f7 0xdf41ab8b871709 0x2e1608b83dd07be)) (q (w 0xf741ef837515e5 0x2e1608b8b87170a 0x92c4b582f90769 0x1d924b5cb850752) (w 0x25ac10a8b3b0772 0x318a4b5cb85050a 0xa625c3c7ff0496 0x30e4349884704ce))))) (q (q (q (q (w 0x8541dc8bdf042e 0xad44b58b871873 0x1c124b5cb85050a 0x1c163d587af15ca) (w 0x1c1429a89af0f5d 0x23ec3ec871f0e02 0x2cd4138835712aa 0x25ac1f0837d06f6)) (q (w 0x277c3264705822e 0x99c1d2880502f2 0xea459a83bb0e0a 0x211c4aa883906f6) (w 0x45c4b583e10c26 0x37c33c464d970a 0xed413383a5102a 0x20e43ec871f0b02))) (q (q (w 0xeec612470592aa 0xaec382837b042a 0x24841d4832b057e 0x45c1f089551072) (w 0x92433c4705970a 0x13ac2e380df118a 0x1d5c31883a504e2 0x1e9c13383b5042a)) (q (w 0x20e432687050f6a 0xcac3ec89550e26 0xdec1ab89210752 0x45c4b583e106fa) (w 0x146447740df970a 0x19363b189310c63 0x1dac59f818311dd 0xeec61d864d0bae)))) (q (q (q (w 0xdec49080df042a 0x2e1408b896b07c2 0x2b943e288c481bf 0x99c07a464d8ffe) (w 0xf8415a83a90cba 0xad41428c39022e 0x45c61b8b8507c2 0x2a9c3b2470581be)) (q (w 0x20e410a84210ec7 0x37c08b8c3712aa 0x37e434870506ea 0x228208bc1830ecd) (w 0xdd41ee4705961a 0xb6410a888f0f4f 0x30bc3ba481585a6 0x1f142f4488f8e82))) (q (q (w 0x1d043a987010e26 0xb7c3ff87d90f5a 0xad406f8aed0efe 0x1dfa4b5c7af1263) (w 0x6843bc49df90da 0x22ac2e186050ed2 0xc0c1a881550652 0x1ffc1eb81d913be)) (q (w 0x25ac0fe81f701be 0x8d42dd834e82ab 0xf5c16c8155167a 0x5561ea80df0efe) (w 0xdf43d7864d0f59 0x6860aa83db06ae 0x18dc3a98be50ee9 0x25ae3d187650e62)))))) (q (q (q (q (q (w 0x83421f847b0cfd 0xdcc48087ed0592 0x7e43a087530bd2 0x1c7c38081d912d6) (w 0x1fb2164c7d90e26 0x1dd42f48bd1016e 0x7cc3d187410ea6 0xc442e282c903fe)) (q (w 0xf042aa864d1462 0x1f6438987010752 0x1eac3d78aed0ffe 0x2dc47542c98f5a) (w 0x68616481a08623 0x1fb463585810621 0x15543a087650eea 0x1f6438081d90f56))) (q (q (w 0xc460fb87748593 0x7f40fb82010591 0x1ffc0d087af0f5a 0x1dec51f87488343) (w 0x263c43486590ee6 0x2cf42dd8355021e 0x2f5c1ab837d06f6 0x8d41588af100ca)) (q (w 0x1dfc0ec81550342 0xb7c4d2415581be 0x55449883e08343 0xb241ab864c8593) (w 0xb4c4e542c98f5e 0xdce1f083dd05b2 0x216a164c2c90f59 0x2bc440145e98776)))) (q (q (q (w 0x193640a823507be 0x129454383eb1811 0xc8c18088530b82 0xb641ee83250606) (w 0x8541be83e105be 0xdf41f082d905a6 0x55432685330592 0x1c120aac0df0efe)) (q (w 0xb8443f88e715be 0x22ac53787648593 0x1ffc3ec871f0603 0xb241bd88a10afe) (w 0x93c546467f85c2 0x22f43b9c7050e93 0x1e8c5e887749007 0xf0433f842103e6))) (q (q (w 0xa0c15780650ffe 0x1dfc1708803156e 0x226a33fc15501be 0xd52429c98f162e) (w 0x8d41588ac5161e 0x7143ba485b85c2 0x1eba38cc7190fe2 0x43c43487190bde)) (q (w 0x2c183835515da 0xf7c0ec885310b6 0x1942a9835704fe 0xac42d28bd704de) (w 0x8d458482ab15e2 0x37c33f877f05c2 0xeec401467f82aa 0x1dfc170887f0592))))) (q (q (q (q (w 0x1dfc1708bd68593 0x55433f837d0592 0x1edc3d640df81be 0x1d9233fc1f902ab) (w 0xea463c471983b6 0x1dd405b88009143 0x2de0ff81f30e82 0x7642aa87ed1142)) (q (w 0x23ac15a83e107b6 0x1fc4380871f0b02 0x22863d5865d0fb2 0x2284473c5d50f55) (w 0x1c045c848a18f5a 0x82421e49318fb2 0x199c4d784ef09da 0x1c7c47d89310eaa))) (q (q (w 0x1f644aa86750e02 0xcac436877f0cba 0xad41be837506ae 0x2da104c8e71142) (w 0x1fb42c0830103b2 0x24045d988aa816f 0x166405b83df0752 0x1f6445487f10e3e)) (q (w 0xdd42c08b610cba 0x155410488a106f6 0x1ebc3d688e70f56 0xeec16983da816f) (w 0xc0603288008413 0x23ba21ec2c50fe9 0x1d943ba817b1156 0x1dc423c8c2c89db)))) (q (q (q (w 0x13be0c08b450e6e 0x19761db817b0745 0x19fc3d687e51851 0x1dfc276814503f2) (w 0x199e3d680df016e 0x2f5c2dd82d913a1 0xd5233fc235069e 0x2cf457885bb189e)) (q (w 0x8d433f837b07ae 0x199e05b80df0cce 0x2ba4276c4ed0f59 0x1144cc47558efe) (w 0x22865b585c08feb 0xc1c27188e78a8e 0x2c25188e91442 0x7440ea80450fea))) (q (q (w 0xd2c3f247f5828a 0x13b23f2c4010a9e 0x37c3bf87550fea 0x230a3aac667016e) (w 0xf841ef82ab04fe 0x199c3aa8235102a 0x1edc5ae4667816e 0x1d563ba87ad0e82)) (q (w 0x76440ac1ff03e6 0x852461c77f0cce 0xd523d3ca9b0f4e 0x8e420384230b7e) (w 0x754005862713a6 0x2ba458981d1032a 0x13bc3bc4423828a 0x2b741f4896889df)))))))) (q (q (q (q (q (q (q (w 0x30a42dfc7e50ae6 0x2dc06f8c6706f6 0x6345e447e58efe 0x1cfc1ef83a90b02) (w 0x16fc27787e5056a 0x37c2118c6706f6 0x2d723f2c77f016e 0xeec0f083df056a)) (q (w 0x1f9410a87570e8a 0xdf41bd85bf09de 0x108c3bf8c6706ea 0x1e9a0f0c0df016e) (w 0x230c0f08acd152a 0xb645eb41e18cce 0x2bc4627437d86f6 0x19fc1aa864d07ae))) (q (q (w 0x8d41be8b3d0b76 0x2de05b80df03c2 0x2a5a0f0c5270e81 0x175459d442386ea) (w 0x13be3bf87ab0eca 0x1cc42dfc6370a4d 0x1eac3ba87410baa 0x1dfc27781ff03e6)) (q (w 0x1eba326c7af03b2 0x10843d344ef89de 0x193461b84ef0ccf 0x125452f44ef816e) (w 0x1a545a986d9129a 0xedc0c18aa7106e 0x7cc3b288ab04ce 0x782326c77f028a)))) (q (q (q (w 0x1a545a98637188a 0x99c1db8aa7106e 0x1dd43b288ab113a 0x78632681d90efe) (w 0x19e433180010451 0xc3412180018cb6 0x30741d2829f04ee 0x20e44238267100a)) (q (w 0x149c114c6510caa 0x1dd43a0818d00da 0x76432681e103fe 0x7863bf85350656) (w 0xdd43fa84210429 0x149a121cc5b15d2 0x18dc6228741111e 0x99c41b869516a6))) (q (q (w 0x22ac44e83b7154e 0x9de3bf87750eca 0x9da114c18d0451 0x316c0f082430cce) (w 0x78605b80df09de 0xfbc24e8c3d0b81 0xd1c07d85ab1032 0x2adc2c68b090696)) (q (w 0xb24299880306f6 0x784170829301be 0x128c50940fb816e 0x214c00580a70487) (w 0x16a41ef80c310b6 0xdd410a853904fe 0xac4578837d17ae 0xb8407d82350556))))) (q (q (q (q (w 0x2de06f80b703c2 0x307206fc9a112cd 0xb641f040fb85f2 0x1eac2ea87ae83c3) (w 0x1fc1148be284ef 0xd1e46584828593 0x2bc21a5c04f055d 0xc1c5a3437b8456)) (q (w 0x149e1b887d089df 0x193614c86ed053d 0x23a232dc1f11499 0x253a331cb25123e) (w 0x24c52d46678122 0x8ee11d83cc8cff 0x1bb607e81fb02d9 0x1d5e0b888d302d9))) (q (q (w 0x6ca3d3c02d019d 0x1bfc22d43198632 0x1f460f78b288dff 0x2842397c72f116d) (w 0xb741bd47e5809e 0x1fd6514846686f7 0xc2c12382730cf1 0x13402286228cf3)) (q (w 0x216e4508b4690a7 0xe8a461c09514fd 0x1a8c34a83cb0fc6 0x1f8e1198b9e8d47) (w 0x852469c04908d9 0x168a42cc86d10b2 0x4240d945a38606 0x3961c280e491df)))) (q (q (q (w 0x2a48fc9430b51 0xb0c2cc4931948a 0x240e4818ba0929f 0x248a4b5c0710879) (w 0x50c4d84025804a 0x268609986669333 0x23c24d2c13d1459 0x2ff41d249af825e)) (q (w 0x236616788d89363 0x2386470881307b9 0x12742fe881f0b81 0x15844f449d18b96) (w 0x152c1258afc93a7 0xc224efc9e10ac2 0x1702466c81f119a 0x11ba4f0c4b1097a))) (q (q (w 0x50c55049e9886e 0x1c1e38383c89423 0x1d72509c09f03ad 0x1bfc3354a31876e) (w 0x1d663ac87828dff 0x1382416c6151059 0xd5251fc01b002e 0x137c27085bd0d32)) (q (w 0x16f456d8354948b 0x288462684df0016 0x185430b87b4949b 0x21c4416845a952f) (w 0x20b605987710ef6 0x15044e880eb13c1 0x12c426f84db0bf2 0x27460598bfa90e3)))))) (q (q (q (q (q (w 0x1432550c93d0ee1 0x1b54286c0b3031a 0x18743d74ab78f96 0x1a7230ec0b30f12) (w 0x18741e582b50d2e 0x2b5c3c983b10e96 0x1a5e0a28a448c3b 0x17743ca461d8c3a)) (q (w 0x1b6c35289f10f06 0x2cc217893d0a16 0x138451f840a95bf 0x2b7c586c1451012) (w 0x147422785a9056a 0x15ac4b084950962 0x144c356861d133e 0x7bc3cd8ad70346))) (q (q (w 0x68e0ec851f03e6 0x68c30ec4911891 0x29ca0d1c51f03e2 0x4cc0ea81d1147e) (w 0x1a945d385a8961f 0x142c31d86db0afe 0x118231dc0b30762 0x2cc44188351282)) (q (w 0x1c7c4d586a69283 0x25024d5c3b10d36 0x18ec4d584950f76 0x2c3c3c9842f0e96) (w 0x144c34b863b8f36 0x2b5c35681a30a3e 0x7545318a8a8f77 0x84c17988cb068e)))) (q (q (q (w 0x65456d800a85e7 0xd1e0a28b0d06aa 0xd1c1ca81330e2d 0x17f422785a905e6) (w 0x12c42de85b10a3a 0x15b42b584190946 0x68c28f87bb133e 0x23842e042f38d5a)) (q (w 0x150409e88cd13c2 0x1a5c26d84df0832 0x31d42ec873a868f 0x1b6c33a880500e2) (w 0x2cc217893d0a16 0x1a5c1a384950f36 0x17f21a3c513110e 0x267c20c85b1169a))) (q (q (w 0xbb4170877f068e 0x10844a185a9056a 0x1ab40d1851f05e6 0x26ac2ec87d885e7) (w 0x18ee443863a868f 0x1c5e21082f1123d 0x2a31dc6970c75 0x18ec4cf84190946)) (q (w 0x1ab4179892b0e2e 0x68c508851f0a26 0x24ac57c84de85e7 0x112428e84910962) (w 0x147c0d18a1105e6 0x31741c28a448347 0x1f644d542f38272 0x1ebc43283468c77))))) (q (q (q (q (w 0xd1e05987930f12 0x113c2d482b515bd 0x106424a84b10a3a 0x1a5e3cd8347133e) (w 0x76428986ad05e6 0x1c5e0d1820515ae 0x1d4c5a98a510ee9 0x1c8c2fe47bb8f12)) (q (w 0x106425885b10a3a 0x1eea391c6ad133e 0x7f43918887016e 0x147c28981d90e2e) (w 0x1c5e059861d0346 0x187435685130d2d 0x1dd234bc80715ae 0x201c522810f0d5e))) (q (q (w 0x43c55b87748e47 0x1064205849509c2 0x1e6c391899f0ad6 0x201c34b8a4d000a) (w 0x187435681a30a26 0x1c8e1338b5a8d2f 0x1eee57a8bb50f75 0x23863a98b590ee9)) (q (w 0x247e4708bb515e9 0x247c57a84230f75 0x1a5c21089430b52 0x68c28f85130e2e) (w 0x2b5c1a344238c3a 0x1a5e3bb8aa08c3b 0x201433688850a19 0xb8c3bf869700fe)))) (q (q (q (w 0x147422785a9056a 0x267c20c84950962 0x108c28986ad0c3a 0x18760d1879b15ae) (w 0x20b434bc18d0dfd 0x136c4b083f110e2 0x122c28e84b1097a 0x1e6c30e84710892)) (q (w 0x187621181a30a26 0x106410a84b1132d 0x10664cf856d13ea 0x1064522810f0d5d) (w 0x1dd435685130f36 0x10660d184230c3a 0x10643c981e30ea5 0x68c35682f30eea))) (q (q (w 0x1a5c3cd42f38c3a 0x12c426d83f10eea 0xbcc23884490a3a 0x8520d1c1a30a26) (w 0x2484179c8bd04b2 0xbc454a856303fe 0x147c21181a30833 0x1d0459887e68347)) (q (w 0x2a211c7930f5a 0x108c0f8892b1422 0xec459888d88963 0x158e3c987ad0e82) (w 0x12c40ec8a110dba 0x68c28f8513134a 0x25d441e89008963 0x1eb45a987750762))))))) (q (q (q (q (q (q (w 0x144c258861d8f26 0x19421e44b18346 0x198424187410efe 0x1eb400581951256) (w 0x7cc508879b087b 0xee408f4697934a 0x19449b877e823f 0x1d044008be30af6)) (q (w 0x1b5c49d87f10e12 0x16044ba818d0db6 0x1e6c3d68b530eea 0x147c28986970dff) (w 0x166c4d389008d2f 0x1c5e2c087010e3e 0x7644d28a110879 0x2cc40d0877e8eef))) (q (q (w 0x1c7c38b88f31202 0x25d436b88350e12 0x2d4c3ba86170b02 0x1e6c3bb81a18f5a) (w 0x147c289869703b2 0x1d020d1c1a30962 0x250423b84b183e2 0x1b0c00183f308b6)) (q (w 0x63c255849b0d82 0x19ac28586090322 0x1a74441883510be 0x238c15a89f10d36) (w 0x1e4c21d84490762 0x1314217851f0a3a 0x68c3cd84b70a26 0x27c2001cad70166)))) (q (q (q (w 0x1b6c15a818f8d4a 0x1dd4224897511c6 0xc28e879316a6 0xe0d184b70a26) (w 0x27bc1ab8ae90d01 0xec448087250d4a 0x108c3c987ad03e2 0x68c289851f15ae)) (q (w 0x144c001861d0006 0xb5c105877e8007 0x2ba429a821506ae 0xd1c48c8bc30656) (w 0x1e4c1d88ad70a0a 0x177431d4191856a 0x1eac57487890d02 0x9540c8899f0bee))) (q (q (w 0x112422786ad11c6 0x147456b879307d2 0xc0ec84b70a26 0x1dfa0c8c0b30346) (w 0x23cc0bc83479732 0x1c7c41a87290cd6 0x158c1d885811202 0x144c0c887930f5a)) (q (w 0x646001879b03b2 0x20dc17182670efd 0x11241d8818d11c6 0x1e4c5a98775100e) (w 0x2cc25b85130a3a 0x144c00181910c3a 0xedc41b40038346 0x10bc0c8c0b30306))))) (q (q (q (q (w 0x2ed42fb850487e7 0x238c17682151656 0x10841f484490d5a 0x12dc28f851d03e6) (w 0x2402211c0030346 0x1c7c2bd866b0736 0x1cc43ec87090db2 0x2cc2c0861716c2)) (q (w 0xea416f8b688737 0x23cc4808b310efe 0x20d4384871f0e2e 0x160430b879b0dae) (w 0x4f40a1843c8957 0x12ac335817903a2 0x147c3cd87ad03e6 0x108e00185130846))) (q (q (w 0x6343a08bc50db5 0x2d4c3ba841912ea 0xc289851f0f36 0xc28986ff0846) (w 0x247c471443d8846 0x147c28e84190892 0x6843cd4419896e 0x108c21e81d90832)) (q (w 0xe0d185130006 0x2fe20d0c26707e5 0x68e13383b10c32 0x2cc5b781150f81) (w 0x108e2e6896e8833 0x7b63a981ed0e81 0xa7a21ec2ed1585 0x2cc11085dd0ce2)))) (q (q (q (w 0x1a6c3278be28957 0x158e224871c8a3f 0x8522fbc9210429 0x187621e8421023e) (w 0x26a21cdc42f0735 0x17543ca463b8166 0x3ac38846718f32 0x1a5e1c28b388d03)) (q (w 0x1b06480883d0cd5 0x1b0e1c786e71585 0x1ec2373c5810f59 0x2dc43e46ff8baa) (w 0x7cc30e47118166 0x1c762c088f28e2f 0x2eec61a8a950429 0x7861c681e08eef))) (q (q (w 0x1dd23cac42f0da5 0x17543b547bb97c6 0x1ff23b5c897075e 0x77c3ba47c187fe) (w 0x7020efc7930eca 0x1ed23ecc0b310a2 0x4b40b746ff8dfe 0xb0c1e4482d81fa)) (q (w 0x21460f68792907b 0x1cea438c5dd0f11 0x23239dc7430442 0x21c43d5408d846e) (w 0x8b611685688e87 0x15a620382370aa1 0x1ec63d882210f19 0xd423eec0b30fb9)))))) (q (q (q (q (q (w 0xbe446348979326 0x8d4430835506ae 0x70605981c086ab 0x13220e2c0b30389) (w 0x2cc0e344c98166 0x143e059850e838f 0x133a285c0b30a15 0x2cc26844cf8166)) (q (w 0x133605984cc89a3 0x132a288c0b30a21 0x2cc22e44cb8166 0x117e059845e88bb) (w 0x1962230c0b308c1 0x2cc44f46598166 0x2366059894a913f 0x17b2471c0b312bd))) (q (q (w 0x2cc39645ed8166 0x23ce05989548e5b 0x184a398c0b30e61 0x2cc4ad46138166) (w 0x24de05989a2923f 0x276249dc0b31315 0x2cc35b493d8166 0x25060598a5e8d6f)) (q (w 0x25623f6c0b30fd9 0x2cc41b494b8166 0x255605989fc906f 0x15d24acc0b316c1) (w 0x2cc1da45758166 0x1cce0598732876b 0x1c9a4adc0b317c1 0x2cc0df47278166)))) (q (q (q (w 0x257e0598bb6837f 0x215a2abc0b30aad 0x2cc52a48578166 0xa5e059829692eb) (w 0x2fd24c5c0b314a5 0x2cc40e49a38166 0x269e0598c54903b 0x14f2302c0b30c09)) (q (w 0x2cc3fc453d8166 0x204605988108ff3 0x2da462c0b31189 0x2cc39740b78166) (w 0x2ce0598a688e5f 0x15ea4d4c6d90e61 0xabc3bf49ab885e 0x27862b68a5693b3))) (q (q (w 0x1db24fec6cd099d 0x8523a8c7511206 0x225c2e0476d8606 0x64628c8190912f) (w 0x1bd2481c0211685 0x99c0c846f5885e 0x2846158877e8323 0x1d9a41bc183106d)) (q (w 0x6411f4767876e 0x29361c78b4c948b 0x29461558bbf055d 0x1912498ca3f1261) (w 0xcd446346458c1a 0x199c3bf48c78672 0x295602a81ac94a7 0x27ba190c3210729))))) (q (q (q (q (w 0x1dfa52bc8010f7e 0xf2c1ab82b517ae 0x19f252fc3cd16da 0x2242364497892e) (w 0x29960a38a6494c7 0x18042fe856b1411 0x1b45e581c49413 0xde45778ba294d3)) (q (w 0x14004814a9543 0x2b0e1fc8502956f 0x97256dc56b0b55 0x97611885650702) (w 0xe064c08289128d 0x156600385590df1 0x2b7e352867517fd 0x2bbe0d6877d02ed))) (q (q (w 0x2f32063c0c70369 0x2c3e0e38b0d8fe2 0x2a0a571cae3016d 0x2246074b17812e) (w 0x2ce642f88f2966b 0x35a425c0091095 0x2cee02f81ad02ce 0x74248fc267123d)) (q (w 0xb143de4b3d83ee 0x2cfe44285108f7b 0x124a5a1ca9108dd 0x50c57c44938196) (w 0x1b5636a8510968f 0x2d6635e87f11555 0x2d6e3a08b5d0ee9 0x9bc002809b163d)))) (q (q (q (w 0x28bc3004b1f84da 0x9e413a83a4945f 0x9e63a5875884eb 0x1d6622e88891305) (w 0x25b2444cb5908b9 0x10ac2304b598ac2 0x63436a880096bb 0x27565d689d496c3)) (q (w 0x1d925b5c06d1555 0x2dbe56b87930e36 0x2d0a5c2c0070c45 0x144f44b87800a) (w 0x2e7e50780211723 0x152220cc1e30831 0x184a4b6c96d082a 0x30543c84ba19152))) (q (q (w 0x2ece167859a974f 0x11825dbc6cd09a1 0x131e35d81c7098e 0x13425dfc42f08b9) (w 0x116628881c708b2 0x184a268c4870b51 0x4d441546eb8dd6 0x15942d5482b8052)) (q (w 0x2f1618e8a588acb 0x306a2a0c5410bf1 0xc843004bc98712 0x1c2430943218bf2) (w 0x185c5d6872a9797 0x2914155472b8b02 0x1a641584a45855e 0x1cc234cc0a314f6)))))))))) (q (q (q (q (q (w 0x10bc3754bd18d76 0x2f865148bce8dd7 0x14425f1c38710fd 0x2ce43054be5885e) (w 0x3413188ce9673 0x24dc55583a5006e 0x23cc41c87310c6e 0x1d66037875897eb)) (q (w 0x9f2370cbd10dc1 0xf7c1ee827d84a2 0xfd44fe873097f3 0x1e0e43f878293fb) (w 0x286a59cc3b11671 0x105e235846d082e 0xe92497c92f15ad 0x20e4442885f0aea))) (q (q (w 0x2fee1db88010ca2 0x15f25fecad711e5 0x5144344bcb9796 0x16841a54bff90fa) (w 0x51447a8a051216 0x20ec32e434b812e 0x5ec41d81c69813 0x12c575483b8cba)) (q (w 0xd92575c0a3121a 0x145758809163e 0x844051837913ae 0x34443b49d78426) (w 0x12b42e44aeb8096 0x1c7c1d88b390c0e 0x11044e645c9975a 0x303e08a89d0939b)))) (q (q (q (w 0x2072565c1fb1595 0x1094488481d80da 0x31a488c16d02e2 0x1b444f40c78196) (w 0x306e16b8214982b 0x1d4c3ba81e30f25 0x30b6161890683c7 0x253a617cad70e61)) (q (w 0x2b5c3c987ad0dce 0x30de59887ac929f 0x30e60ec80cd100d 0x222261dc4d70819) (w 0x2c344004889885e 0x1edc4708c14961b 0x5aa60ac1b70e82 0x1d9261ec74100e2))) (q (q (w 0x686455879b0342 0x31160c682291555 0x26345d184fd0729 0x83c10989970b96) (w 0xde42e68ba28427 0x173444b89f4872b 0xf8227ec3790606 0x125c30449f585be)) (q (w 0x146407c865d136e 0x13143068c690ece 0x192c2eb85db0bbe 0x194442f88851072) (w 0x1eaa07cc18d1272 0x228c28144978bb6 0x18265d18c010972 0x752325c119099d))))) (q (q (q (q (w 0x1976051882901d2 0x214a3b3c00510a5 0x2432429c04b1126 0x2c8249cc84b0196) (w 0x2dc1bf83510b66 0x8541158a8c936f 0x2f6e5ed82029643 0x19243b4851917f5)) (q (w 0x26c5ed46498ef2 0x9fc47b886f012a 0x14cc27e8b210412 0xf6c1f08ac517ae) (w 0x21b23b4c0b706fe 0x1db456c8b150b9a 0x1e6c3b482d905a6 0x1da605b837f136e))) (q (q (w 0x1106237844108d9 0x261c2fd8545114d 0x2b0a4dbc0b706fe 0x57c25c88a718b2) (w 0x159c2a288a49587 0x28644db8ac315c6 0x92c10a828505ca 0xd3405b837f01be)) (q (w 0x2b1655187b6914b 0x151422085cb07dd 0x2dc57189870ace 0x5ec62f88108acf) (w 0xeec3ba87530eca 0x8542b3815f07b6 0xdfc45283e1021e 0x20463bf8231016e)))) (q (q (q (w 0x20445518ac3136d 0x2dc1bf856707c2 0x20541df4567914a 0x7642b38967041e) (w 0xdfc45283e107b6 0x159e1a6877f016e 0x17ec408c543112d 0x2dc2e6837f130e)) (q (w 0x742b38211047a 0x176c3d14567869a 0x1dd413381450aae 0x1eac3d687b7182a) (w 0xefc0fe810f0efe 0x254c4b383e1041e 0x7410b837f18ae 0x227c3ba4815869a))) (w 0x7640e687ad0f6e 0x43c1bf823105ea 0x452c065042e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,30829600882748225709473831),(1,14832820430),(18,136188819749017994584525971462),(24,435805674616520401644369838214),(49,7121258451406152687760),(65,23575750664013640577925126),(70,1040428282691068039),(85,927837191354318991),(86,292760366876983322),(89,10551893420373096783894),(91,136352395354240),(95,114910240563337),(99,66498631664601462463430801),(104,963870386017198219),(111,8486331036855090684078),(112,3062416251104782549032),(114,616559429491433382307091914888),(121,972895729025728659),(122,130873009199294453656182826),(124,69518990547968361486344217),(125,172635338432543),(127,1121523863517569184),(130,96218408771726),(134,1441187618040840209),(137,15089576277628300705802),(139,126454307012635),(141,1751930493697449994),(143,1121502422235349149),(144,215426957192791448247777550354),(147,118477903405421912725274630),(166,828762947891486858),(170,131953073455153),(181,270243468587352078),(190,1288047087694618638),(192,927828394320977935),(194,213857092198406),(199,238048629882912),(200,4966440989),(203,10604478619),(204,3383607),(208,13825703983),(209,355820107844550673),(223,38689979906994999495311391),(224,1288047087694594070),(225,8523332624588108914823),(226,1288047087694561294),(227,1288046537603203086),(229,126456051392551),(239,105563720744993),(240,869290946692645017),(241,105563720712225),(246,83572547919905),(260,869295894897729693),(261,316943480063804499767964598319),(262,222104838832168),(265,75264524642091273383420049),(269,1040449725315334286),(273,118207567044679),(275,14462706747891402465286),(276,10588890495161242738702),(278,1121523314097250473),(285,316932297315451575566866890784),(288,132505044328590),(289,1040449725315604627),(294,12416573609),(302,72846303851798961763590289),(314,172630640795674),(315,16644882551),(316,1116998272919207993),(317,124523344187269095199424524),(318,101716906614955),(328,63173938086708093874684044),(331,531460493312000031),(336,6789226075725338370219),(342,792729752825872427),(348,127008760782983),(355,1842034374364004401),(356,3763491605097279127583),(360,33851841631294956146851856),(377,1085469227102896300),(378,72542670448848202592682128),(379,8855301946026721869968),(384,157239759601695),(386,1099002567986684051),(392,106113677860894),(393,127243722429311588778786836),(396,66497856869826268782346380),(400,75264192533143952200892568),(403,172627016982570),(409,4390617853758443741226),(419,720663361889640494),(421,4888632711090444258377875238084747),(426,4685689757393953524971057843535898),(429,118761685950662),(434,576949579437753854169768378502),(441,869295894897623197),(445,1085468127255666827),(446,1040437629077020841),(448,1121528813870252205),(458,1121528813870047413),(461,64878770094159),(467,172626681348127),(474,576525627516403759),(499,36271648864107700828045351),(505,50582836822045),(523,995414828620832910),(524,38688024574643932124889113),(527,136903225057464),(528,1085473624679514269),(529,1121528813870317749),(531,1049431081818857606),(534,132506654998729),(536,127007620407462),(542,1121528811319795872),(544,113813212414094),(553,132506722107533),(556,57496048109919429367393601547713855510),(557,183623811194950),(558,1504246261309063182),(559,1504246261309030414),(560,1504245711217672206),(574,3099417838839076028432),(577,720663362090942603),(578,116562259992721),(583,131955422773392),(584,117112015798416),(585,8855378519866314465441),(587,15436013655),(591,118211795427475),(597,4722830383870988599310),(600,88521357631504),(607,8154420235271450837128),(609,73752592532275843088703636),(611,8701861847966236941350088009269262),(612,12618104419557713788998),(613,12617969311018801217558),(614,12618104419557713788950),(615,12618104419557713690646),(616,1085497266461343889),(622,7933045819780329840787),(630,131951999811631),(631,118209849516179),(638,136904365760693),(639,136903761952921),(645,190221686292554),(646,190221686292511),(647,190221686226970),(648,190221015138330),(655,1445698914249605151),(656,932353984919879819),(657,12322888959833724805134),(658,316946806011846553593517957137),(659,299615645461891771488432029721),(660,100949106358957323512569887),(661,26296202859679909463449614),(662,38689980015079740278038550),(667,8855432564711244300430),(668,130304208887976),(670,2596428235152164009798322129870862),(672,9187577554025263595719),(683,4722897934017108459558),(684,69521167655635012883234963),(689,132505983885488),(690,1085494517749383337),(691,4868290870390088137636138439524480),(692,1040455773166362759),(698,114860718586800112471990298),(706,96718234826095207838384153),(708,4169455099202062680104),(709,75262753538480817680253084),(711,1080994213435416718),(721,1017930627868450997),(723,8892375592454766067885),(735,1932070080812933137),(740,112434824131140216611676212),(743,72845492303137862524829848),(755,7708226811946639649682388093968432),(756,869290946961080477),(758,4722911483303528431672),(763,869291496649851040),(770,576525631275016284),(772,75264524642103368145567896),(775,118211393167510),(776,69519950035413761118060678),(777,28455207030),(782,1121528811319722141),(784,213856219643910),(785,8486466158039661658246),(786,216055242899462),(787,118211594018951),(788,213308745809960),(789,222652312666118),(790,224851335921670),(791,224853617901608),(792,62125561323546),(793,12359850011322946732070),(794,31435871654542306642878486),(795,3514655),(796,3547451),(797,4722875440210576531516),(798,3318029),(800,9187564045974489211056),(801,3547409),(802,86744818175206150977617946),(803,3449113),(804,72541379050636960831111182),(805,103367511405016790554042393),(806,747778050492341194612722188326),(807,3383583),(811,1121530462063755417),(812,4722897925219941531662),(813,6752224489640446550161),(814,932341340871843987),(815,3187043),(816,788217906391629963),(817,69519986919886462005698694),(818,199018853187631),(819,788217356233130129),(820,3318099),(821,190221686267930),(824,1117019164310954048),(826,3547439),(827,932356186828841099),(828,2103172046823602085906),(830,4427745545029807398930),(831,7637776293219164954769),(832,12416606359),(834,1400645325454360590),(836,1657386792527921232),(837,3547447),(838,9187577558973267247304),(839,1823983689688825871),(843,1121514516997619865),(844,74961997931187249117126794),(849,1059731987519132603201716748314),(850,3547457),(851,175926222979120),(852,3210107309380807507974),(853,10551929453568162258970),(854,132506722214096),(855,414374598575120406),(856,224306009833544),(857,3023183),(859,64875548524586),(860,3481935),(861,3514703),(863,8523206506205483950226),(864,508957340729835546),(865,1121515067424448672),(866,64685206127272410331078795),(868,3383639),(869,3449175),(870,3514711),(873,199019188731978),(874,157785422118938),(876,3514715),(878,716158662213771398),(879,316948316578838789365411921951),(880,4722897964256362889295),(882,27381252195),(883,1966189),(884,3449191),(885,576525630737866794),(886,55616380669045303061651592),(888,896308694488260742),(889,2974017),(890,486432193686921230),(892,8486470663288824971398),(893,2974031),(895,1117024664419229808),(898,9150670554525783654568),(899,13614273622888107409456),(900,3481963),(902,36272091599476269074972724),(904,136352394903671),(906,1117012018828288152),(907,1121528811319713949),(908,85764121813017),(909,11806492703664302719005),(910,199019188576303),(912,55616491349509745386070151),(913,216198622784774158),(915,4722897943363829760032),(916,3383659),(917,64878971592764),(918,28186771574),(919,38689979952034294303817745),(920,28723642486),(921,64878769995824),(924,864786795631353905),(925,8486322008206566809616),(927,8855364976073895190575),(929,15436529783),(932,1049435481946030249),(933,1116992773347090489),(936,963870386419859479),(938,8855220868586829897760),(939,455612715245090992391564951686),(940,24181431311140196295327761),(941,10604478491),(942,1116992773615968284),(945,21073461295),(947,1035945575932190859),(948,8855306450725726322766),(949,9150620974244126269501),(950,100617327837352),(953,74962293196215705662775468),(955,1121502420758929553),(958,14832836817),(960,1080943079768596527),(961,72844717436315521306329142),(963,126458199982199),(965,7674566190327541407759),(970,199019188731983),(975,10552406893410900369425),(978,132506721951920),(979,62871558931738411075223692),(980,136353804632183),(984,8855473083357954695207),(985,136354878374007),(987,95667176218673),(988,869291496448450713),(989,1288116360148541472),(990,11142342353119804121105),(991,2629919),(992,968386083560824967),(993,720663362091008139),(994,136354877808745),(995,7084382987553988771984),(996,10589007594799740878880),(997,157232310509590),(998,136904768422067),(999,6973661989615036383370),(1000,824246153520562329),(1001,119311441690777),(1002,3383599),(1003,13872496542763753201752),(1004,292170776262137352172796592150),(1005,38690090808156164995727385),(1006,576525629664149530),(1007,3383611),(1008,3481959),(1009,932345739924816007),(1010,114363102224523),(1011,508950742720315409),(1012,977397681265098894),(1013,486429445713158170),(1014,64878770192464),(1015,954876934080757899),(1016,3547423),(1017,11142297321521979711530),(1018,1085484072322023622),(1019,11806425149669892284448),(1020,14206428078128464511811598),(1021,101167351095319),(1022,968386083359498375),(1023,136354878636151),(1024,157232310509582),(1025,9150670554525783679148),(1026,166029477404686),(1027,105563720646689),(1028,968374535870169230),(1029,316946806196318507277968867360),(1030,936862535705477259),(1031,788217906391597191),(1032,604185167623631270640503636135),(1033,136355885252793),(1034,338961118958560366095754436461803106074752),(1035,13577348635934796931113),(1036,118211527385238),(1037,788217906391621767),(1038,14508844018487257410519057),(1039,101717040849042),(1040,2629947),(1041,88521223381056),(1042,1121528814205984944),(1043,968361891486441614),(1044,932341340871843994),(1045,6752269527285920596103),(1046,65289927079803932852248712),(1047,1085473625417785504),(1048,3449143),(1049,486439341653426224),(1050,3383643),(1051,414371851675189277),(1052,3416379),(1053,225197025745092622),(1054,96718788444595699669467183),(1055,869295895233167516),(1056,1121530461929537689),(1057,316946806048744554688024018976),(1058,1040449725382910154),(1059,3481903),(1060,716152614698401870),(1061,96768768565387),(1062,113810124955694),(1063,87420771614766),(1064,105563317993505),(1065,529900905477604360850783690886),(1066,1117005969500332110),(1067,4722830383871055749134),(1068,7121253956603356496011),(1069,614086571801212160269169868947),(1070,1040432131183337622),(1071,3416445),(1072,1040432681274695830),(1073,136343804387383),(1074,136352328237113),(1075,16643973207),(1076,16644751479),(1077,932333094467510411),(1078,106114953126063),(1079,932341891634380959),(1080,12214788199),(1081,720663362091032723),(1082,788217356300238987),(1083,932341340804694166),(1084,1116998272918937664),(1085,16643973175),(1086,16644489335),(1087,1085473625686343855),(1088,2580791),(1089,3383631),(1090,3416411),(1091,2031745),(1092,2951834853758357159950),(1093,24181431293125797785845777),(1094,62871780463815627174445190),(1095,86871888756769),(1096,1044962120432017583),(1097,1040432130981970062),(1098,1992482575180009390086),(1099,9003029040795408064690),(1100,108203325499062034197168166),(1101,8892118868581690892434),(1102,10469236763),(1103,14508844000472858901004302),(1104,9150602993386829324466),(1105,132505715417264),(1106,338961118978842775699184714422871888355375),(1107,8855414550312466382990),(1108,3481969),(1109,1278045),(1110,131955691233424),(1111,1040445877024571527),(1112,968391031765778567),(1113,172626479915034),(1114,1116994424628682904),(1115,96718788228417968880746513),(1116,132506721845357),(1117,15906513068),(1118,132506721845420),(1119,1085469226834428073),(1120,65289669010057027776749704),(1121,1085481321395208337),(1122,4722911483302723125304),(1123,316948617998537861390724710423),(1124,292170776262191403615400542222),(1125,96217938935951),(1126,869294795654430866),(1127,1918659564040838266886),(1128,166029410222094),(1129,936862535571259531),(1130,316932297315451575566866841614),(1131,8523413693231168536710),(1132,1288047087694618646),(1133,936862532081139847),(1134,1711502557166010428),(1135,936862533691949198),(1136,86871620321313),(1137,4722897938415691907094),(1138,38688024574640084572438554),(1139,614088082958464154510321664167),(1140,824250002012627091),(1141,13577348635934797389872),(1142,87421509361679),(1143,4462655056206179551408873255616652),(1144,932333094467453063),(1145,27918336118),(1146,7933036814229268979851),(1147,103915594293390),(1148,10470252679),(1149,3416427),(1150,87421443252359),(1151,11437733491712637460502),(1152,208914793332796),(1153,109413756493959),(1154,972895730905194646),(1155,202317723467824),(1156,8486326530506415587462),(1157,1040449725315760270),(1158,114363102093451),(1159,105563585773629),(1160,66800678634040638034854036),(1161,932353985255563403),(1162,936862535503896711),(1163,1085485721589465289),(1164,9150670557827942711496),(1165,968389382498336903),(1166,121510196502728),(1167,576525626845290522),(1168,106115020226720),(1169,2029371555880986820614),(1170,136355885252797),(1171,58337054090517623562469515),(1172,74960522106096258303393944),(1173,87421711687819),(1174,66498041301227763498385548),(1175,101166680899713),(1176,8523368657784717566090),(1177,132505178595344),(1178,119310837670039),(1179,4722897925219941564438),(1180,7637740264971633303691),(1181,70375992541213),(1182,64875548508192),(1183,157783945461786),(1184,190221686292509),(1185,15906611372),(1186,270242369075625998),(1187,1121528813870252208),(1188,869298094524833945),(1189,576525627516403738),(1190,1040449725517127830),(1191,1657456617153429551),(1192,869295894494970001),(1193,1035925232752582790),(1194,1288059732078338073),(1195,87421510402081),(1196,28455125105),(1197,531486882799149088),(1198,121510397894802),(1199,2213798457073670995982),(1200,8486475169637500305608),(1201,114363102478471),(1202,8486466158589753508040),(1203,8486331036855090659496),(1204,1040449725382910156),(1205,62127708954641),(1206,8560329705974331482318),(1207,1121530463808970968),(1208,936862535235461255),(1209,1080992019110232231),(1210,576525627516338202),(1211,74961333870937287085834423),(1212,11437373169657520209951),(1213,114363102494918),(1214,1040450275608510671),(1215,7969948318975294357650),(1216,1121528814205984976),(1217,10551893412126692425745),(1218,788217356300238983),(1219,1121530462130938039),(1220,132506722107596),(1221,292170776262191395368325029902),(1222,1121528813870317781),(1223,100615985488010),(1224,869291496716894365),(1225,14564352151),(1226,199026839265354),(1227,1121528812594897041),(1228,968361891486376071),(1229,3099395317540793442344),(1230,101167351980179),(1231,1121528813870358736),(1232,968370137823649937),(1233,4353940543891501867040),(1234,118761685508243),(1235,38690090871220856651710520),(1236,23287824502),(1237,199018853031978),(1238,69521130771167260804972683),(1239,932333094467477639),(1240,11585483105579978686506),(1241,932345738918355079),(1242,87971601694743),(1244,544757697290793403921059741836),(1245,74960522106096258035064984),(1246,972895731106177177),(1247,1085494518957662409),(1248,1085473625686147217),(1249,1121523315976626377),(1250,968361891486474387),(1251,3763581694684496027666),(1252,972895730301067417),(1253,869298643475431581),(1254,7564079388915934544008),(1255,8486470661086043594886),(1256,576525625637199894),(1257,75264524642109967430238414),(1258,4722897943363561324576),(1259,616564567979546548695912013983),(1260,96768432914478),(1261,1040450275608092807),(1262,1121502422705299632),(1263,9187564043226314096814),(1264,1121528812863496361),(1265,136905574121529),(1266,1121528814004502732),(1267,136903762043084),(1268,932357286340444298),(1269,1121502421899804825),(1270,1121523865061171353),(1271,1441222253865271328),(1272,175926222913568),(1273,127006881423459),(1274,869295894897623185),(1275,65288746528717261354746001),(1276,87971601760283),(1277,132506655072457),(1278,38689980123188675014680598),(1279,1121530462130856089),(1280,53199119357155448965939336),(1281,195166803951656),(1282,1044962122311327951),(1283,932333094467485841),(1284,9187564034978970435768),(1285,932325396946477190),(1286,113809252556943),(1287,9187564044322335940742),(1288,96768164479022),(1289,932332544376094855),(1290,94902890705772103887831080),(1291,7464543302034975121872213387386988),(1292,1121502422705299616),(1293,121510599155912),(1294,127006881923177),(1295,114363102478351),(1296,118761685704851),(1297,132506722107595),(1298,9187564043225576104141),(1299,977398781045178520),(1300,132505379938511),(1301,1121528812595175628),(1302,118761685434515),(1303,9187564043775399035049),(1304,1116992773615968317),(1305,941366125936386095),(1306,968374537145409671),(1307,103916064104594),(1308,869298093987979421),(1309,828762948696793241),(1310,16174932169),(1311,118761685377159),(1312,7379494858986439647366),(1313,1044962121035997319),(1314,8486322025807343861928),(1315,1040449725315375251),(1316,74962256293718162583183510),(1317,100067437764751),(1318,136902151184556),(1319,87420973490319),(1320,8597218666330316988586),(1321,716156463458951214),(1322,66496823744058005491163275),(1323,4722659247633897611278),(1324,1121523863249158325),(1325,824246703410585742),(1326,932333094467453073),(1327,792351447360810974627047637024),(1328,116008611299462),(1329,936862535235281035),(1330,972895730905047175),(1331,716158662817693830),(1332,14508844018487257410486289),(1333,94018647244934),(1334,7711671376794841366666),(1335,1711438234393477149),(1336,968387729405624455),(1337,87421711769734),(1338,38689611138754958726660128),(1339,1040445877024710791),(1340,1747432393037717551),(1341,932353986262196362),(1342,510083890325488161882828259462),(1343,1085463728873414798),(1344,72846377854976078946623630),(1345,1085463729074946190),(1346,932356186829086859),(1347,119311374639250),(1348,8486322025257252274310),(1349,96218408665226),(1350,96768768704678),(1351,1085463728604979342),(1352,932356736584630410),(1353,869291496448458905),(1354,106114483200145),(1355,16644964481),(1356,932341891634348177),(1357,106115557032093),(1358,8117414157133615882380),(1359,1049465169229701254),(1360,9187564043223428407462),(1361,869295894964723857),(1362,1085497266528559277),(1363,21072568349),(1364,106115288629401),(1365,1288047087694594062),(1366,127008760971369),(1367,1040455773166624934),(1368,7933036814230610911367),(1369,968388282986668167),(1370,972895730300936330),(1371,963857191877664907),(1372,69823804979453883109982342),(1373,98416425255046),(1374,55617118610871343442477204),(1375,752189109372567687),(1376,128106460790951),(1378,58337459990954185394626609),(1379,1080992019110371495),(1380,9187577558973266985127),(1381,65289410557456870878118033),(1382,869295344739156113),(1383,132505379938449),(1384,1121523315976298665),(1385,111611034689682),(1386,106115221553185),(1387,1572993),(1388,1121502422369714342),(1389,1121528812326690992),(1390,1117024664621293736),(1391,8782736489774992637541603795533838),(1392,851277098341736614),(1394,117657945710681),(1395,136349643120727),(1396,968375087236645023),(1397,529900905440710881500598567051),(1398,136353804386393),(1399,4239479217460481894408915371786376),(1400,96768768655499),(1401,1085473625149415592),(1402,132504104632497),(1403,128104850071694),(1404,968361341193633926),(1405,113812943519882),(1406,136905372336297),(1407,1044952773643403353),(1408,106114953126033),(1409,65288783476248604570755208),(1410,7600878300365559554063),(1411,119311374590104),(1412,130303940485286),(1413,15906463915),(1414,576525625637199886),(1415,4722897924669850173454),(1416,101167351849095),(1417,824246703410618515),(1419,8892118868581959327883),(1420,100616455315603),(1421,69521130766659259036942470),(1422,569517103240364572985693126790),(1423,1035945575932330155),(1424,824257699667894444),(1425,117654657032263),(1426,828762947488833683),(1427,936862535235526801),(1428,824246703410593945),(1429,869295895300268189),(1430,6789226074074862731402),(1431,6789226065828525613194),(1432,113259362263121),(1433,113811198722191),(1434,62871780292669494613074056),(1435,74961997935707891241967775),(1436,576525630737973313),(1437,36558171682014199202284711022618157201),(1438,869282149592932502),(1439,229253677924378),(1440,1121502422705234089),(1441,113812742193290),(1442,8855148803289835233310),(1443,118208171532426),(1444,1040432681274720431),(1445,1121530463204679852),(1446,1121502422503882920),(1447,136901614297260),(1448,8486430115490425069607),(1449,1687627),(1450,69519950035413760782459014),(1451,75264524470952838343073969),(1452,75264524642109967228846280),(1453,711647909183348768),(1454,1504313881274138638),(1455,1085495067438088337),(1456,369335853522345998),(1457,11437373169657520111647),(1458,75264524651099022461124785),(1459,869298093987987513),(1460,869298093987979409),(1461,10551749296938616569873),(1462,96718788444595699669393440),(1463,1441257444344266784),(1464,83022188568679),(1465,1121523315305357481),(1466,9187311814154826997899),(1467,113252852031503),(1468,1080969473349263407),(1469,199019188731951),(1470,869298093920878737),(1471,1085463728873529489),(1472,4464648029931053645871),(1473,8744693534779314937998),(1474,8486466158039661699214),(1475,113812742193287),(1476,36272091635505065020039217),(1477,828762947891437703),(1478,1040432681274515591),(1479,27112816739),(1480,932357286340444295),(1481,74962256293718159898493070),(1482,869295894763380881),(1483,1040445877024596103),(1484,788217906391629969),(1485,9187564043225643098295),(1486,932341891634380939),(1487,616566985941866253940921000078),(1488,24764219510),(1489,1121530463808970936),(1490,9187564043776405405867),(1491,9150512907648506642489),(1492,1121528813870293081),(1493,13577312602188029632529),(1494,27717009526),(1495,4722897943363829825568),(1496,531460494184611872),(1497,111225898279994890608189457),(1498,106115020071065),(1499,15827837887833084313622),(1500,136903694753973),(1501,1121502422235340957),(1502,1085473625216540847),(1503,183623811194894),(1504,66498926925102680015872140),(1505,118209782390937),(1506,136904768463029),(1507,1085495067438227601),(1508,136904768495797),(1509,576525630066737194),(1510,28992077942),(1511,9187564032779745624237),(1512,22482518134),(1513,172627352502319),(1514,72845455256526777952116878),(1515,1040432681274704047),(1516,455617247535926560281615138847),(1518,936862535235256395),(1519,103916131229862),(1520,9187564032779678515373),(1521,8892199941622327533721),(1522,190221015179290),(1523,932341891634348167),(1524,316932297315447069217789190158),(1525,66497856824778177679360139),(1526,1121528813870096557),(1527,1966209),(1528,1121528812259319953),(1529,824254950418817166),(1530,2596440601252491099774807133339666),(1531,132503232192657),(1532,869298094256513184),(1534,27918860406),(1535,136350113390711),(1536,1121528813870317752),(1537,10604470407),(1538,72845418363038630533013646),(1539,66498483964537087903039633),(1540,157783274283037),(1541,4787193422950786419168146399404172),(1542,55617266144289887205113992),(1543,4722897937864392433689),(1544,113260167258140),(1545,136903694655641),(1546,430849078165628917400851439638),(1547,11437661434118599532582),(1548,11437733509858740076599),(1549,1085466478122492072),(1550,172626681389087),(1551,1085495066498539680),(1552,869298094524850329),(1553,869298093987930257),(1554,1414266632906145839),(1555,71334740848004539675189385),(1556,927820695659216943),(1557,1085473625417654417),(1558,1657386790648553519),(1559,28724166774),(1560,869298093786652817),(1561,596758433196655324194147631256),(1562,1121502421430018193),(1563,131955220938833),(1564,58034933307062961994530849),(1565,8486479664990051819654),(1566,5313018110587617796134),(1567,1085495066498629805),(1568,136905372475561),(1569,1085481873164558512),(1570,3763379011257297526798),(1571,869295894427836561),(1573,1117012018358452376),(1575,118209782145162),(1576,1040450275608486038),(1577,9150553451042148909206),(1579,69520355917831526730317998),(1580,8523373161384681005198),(1581,132506654875817),(1584,1035937327380496551),(1586,869295894494912657),(1590,8523224525001234464906),(1591,824246703410520199),(1592,7932924198398517723281),(1593,8523364149783822516363),(1595,932332544376094859),(1596,208917679185980),(1597,100949475365900790123339790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2399673,get4 s2399673 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2399673 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x315c56483251029 0xd343bf837f114a 0x27740608a18902b 0x2f1440889868183) (w 0xdfc108823d064a 0x2054060834d003a 0x852408c0b70ace 0x229656683e1050a)) (q (w 0x1d940bd826712bd 0x204445281ff0eea 0x205404980c10752 0x2dc1bf856700ca) (w 0x1db2060c10f0efe 0x2a8c2b3c2eb05ca 0x1db2408cad906fe 0x2b3450c83e1050a))) (q (q (w 0x26de56c881586fe 0x2772561c3a917a5 0x194441c8ac30ace 0x7fc3ba876511b2) (w 0x43c40889b703b2 0x159e05b8ad905f2 0x1c2c39288dd142d 0x1d9437383b701ea)) (q (w 0x99c534877503e6 0x7641bf87410f5a 0x236207ac9dd056a 0x43c07a48dd9812) (w 0x1dfc0608567016e 0x1dd40f98c7881eb 0x99c3ef8a690e3e 0x1d043d687b71586)))) (q (q (q (w 0x43c0ec80f50752 0x159c05b8ad905f2 0x1f3207ac77f0182 0x3d41f082f504aa) (w 0xdfc0608ad90ace 0xbd2060c77f016e 0xe8207ac3e10496 0xa643368839076e)) (q (w 0x1edc0f9876504ce 0xbe41a9821701ea 0x2dc1bf80c106a2 0x29722b3c77f0f5a) (w 0x3042b387cd83f2 0x159c276877e8acf 0x3041a8881503fe 0x19ca276c0b706fe))) (q (q (w 0x764036829d0b7e 0x13b407a87410f6e 0x85c3d685670eea 0x2dc1bf80c106a6) (w 0x3063b4879b0efe 0x2ee45e48ac715b1 0x2fbc06040f58606 0x13b61818ad88183)) (q (w 0x188c21581910ec9 0x30cc0e68141028a 0xf6c0af83bb051a 0x13b410a82e7125e) (w 0xd4c2d98ba3130e 0x646060837f15b2 0xdd61ba8bdf07b9 0xf820c8c191110d))))) (q (q (q (q (w 0x1e8a276c37515e6 0x30cc2ed8567828a 0xa341dd87ab076a 0x85417389dd0752) (w 0x57c1bf8ba305f2 0xc0c05b85b3130e 0xdfc56c835309da 0x6460608191016e)) (q (w 0x13b60a584d71119 0x7340a282410a05 0x906514815f09da 0x4ec0528a2308d5) (w 0x174451482410012 0x2d9400e8b9b1746 0xbc4181835101be 0x2e8c4b3424186fe))) (q (q (w 0x9044ee8317064a 0x2fb410a424186fe 0x2e7a281c96709db 0x283c2d48b1108fe) (w 0x277410a8c3f051a 0xf822dfcaf306fe 0x16fc1208a1916ae 0x221c05b424186fe)) (q (w 0x1dfc0c88241016f 0x31844b841918182 0x22142874241847a 0x16fe0c688010ca2) (w 0x6441768afd016d 0x5ec40e41918182 0x6460c8879a8ba3 0x1da649b87fb1295)))) (q (q (q (w 0x80a3fdc37f016d 0x57c61d85cf164e 0xd442b589d7130e 0x2f1419283b90466) (w 0xf8443f8bdf177a 0x2dc17087fb17ae 0x261c2e58a2882bf 0x16a4619847f09fe)) (q (w 0x82413f828d10de 0x21fc05b815f042a 0x57e17087fb07c2 0x57c108820f1641) (w 0x3040c8879b05c2 0x57e2b685aa8183 0x9020c8ca631119 0xe341ec45cf845e))) (q (q (w 0x196a100c20105d6 0x1834388465b8326 0x1fee30c89ee8e23 0x97240ac61f16d9) (w 0x9ac58b425d85de 0x22360f78872903b 0x1f021f9c51907e5 0x26b44b247c187d2)) (q (w 0x269e2ea89a692e3 0x392331c0070cc5 0x185c31d40e589f6 0x26b630c8a568c77) (w 0x214a4ebc5db13f9 0x140c84853808a 0x27be0518b1c8323 0x210a302c6170c09)))))) (q (q (q (q (q (w 0x187c52f46178c3e 0x210e0fd8b3a8c3f 0x2b1244bc303112d 0x11e429e49fd856a) (w 0xf0456b83cc8a7b 0x22662ea8898879b 0x3ca30dc61b134d 0x186459c40f381d6)) (q (w 0x214e0028852934f 0x1b822acc13f0ab1 0x173444b46e18bb6 0x14f6038853c912f) (w 0x1b416087c91555 0x295e2b088bc8f93 0x20944a382131175 0x22ee09789848427))) (q (q (w 0x1dfa4c2c445086d 0xf3c3fb82b510de 0x1462c8ab494bb 0x2ae455782b90802) (w 0x297e2da84da8573 0x20da531c1830ec9 0x18543a3483796a6 0xb4c47b83de8c2b)) (q (w 0x83c2d989668e8f 0x29a605b837f1592 0x2dc1bf876d12cd 0x1edc292874092cf) (w 0x1dd40ec83bf03fe 0x27741f0800b133a 0x259c108824b045e 0x2dc1bf80c114d2)))) (q (q (q (w 0x14965f787ab0f5a 0x14b40ec89b711c1 0x2aec3ba813516e2 0x2b641a9814d021e) (w 0xdfc06087ab0a4a 0x14965f7877f016e 0x25ac3a081ff136d 0x1dd403f883b0eca)) (q (w 0xd4c0a682f9021e 0x2dc1bf80c115b2 0x2292296c77f0f5a 0x76c50c87650772) (w 0x76e05b837f03b2 0x30540ed82670ff1 0x4ec3a9877500fe 0xc1c1a8810f0256))) (q (q (w 0x14b410b82390016 0x3043bf87ad0a4a 0x2a2a0edc0b706fe 0x2d244308abb1622) (w 0x149605b837f046a 0x2c4443687cf13b9 0x76c29280f506fe 0xd4c075800b016e)) (q (w 0x3ae05b837f15b2 0x1d4c3d180f90e55 0x19243ba812b027e 0x16cc1a881cd0016) (w 0xc940ec8b210412 0xa944ee83e10752 0x170c1198bef00ca 0x14941bf80eb1592))))) (q (q (q (q (w 0x277207cc0b703b6 0x3d410a82d311ee 0x1494075822b016e 0x2b22075c0f903b6) (w 0xd441a986f90b6e 0xdfc0608457028a 0x3d60758005016e 0x3d407cc4970f45)) (q (w 0x1e8c57f89d683b7 0xbd408782550f56 0xf843308b2903a2 0xdfc06081f3032a) (w 0x3d40758bef016e 0x22ac1cd87ac81eb 0x3040ed80f50737 0x176c5e88c7a83b7))) (q (q (w 0x2d4c0c687588a4b 0x2cc43ba852d88ae 0x30422b87ad0e82 0xc9442c41db83b6) (w 0x21c564822b0b67 0xdfc16f89dd01d6 0xefa115c1db016e 0x8ac5ef82a904d6)) (q (w 0x21c4ee83e103fe 0x3ac05b837f05be 0x23743b2422b83b6 0xbe408781ff0eea) (w 0x2b641a989b71022 0x162a324c0b706fe 0x254c108820f186a 0x76c1158649047a)))) (q (q (q (w 0x76e0758005016e 0x254c152824b0b65 0x1e8a115c0051592 0x3d429288e109f6) (w 0x1eb43a087ab00e2 0x21b410a877f0d86 0x8ac4db8375077e 0x76450c83e1050a)) (q (w 0x2dc1bf80c103b6 0x1922075c0eb17de 0x3d605b89b703b2 0x3d40edc7b71851) (w 0x30422b877f0f5a 0xdf4169876c8457 0xdfc56c822b17ae 0x76a115c0eb016e))) (q (q (w 0x1dfc3d680c108ae 0x76e075822b046a 0x181c0bf851b0cf9 0x217c4598bd31202) (w 0x1dd20bfc3b71072 0xa6414f89fd00fe 0x1b9c133817f0cda 0xcac0ed8c470eca)) (q (w 0x85c05b837f0bc2 0x1dfc3d680c10462 0x2fbc075822b046a 0x5fe5f68a5681d7) (w 0x283c5e28afd0a05 0x27740758351003a 0x5aa0edc0b706fe 0x30f40fc877500fe))))))) (q (q (q (q (q (q (w 0xa4c06081db05f2 0x27741d4837f07c2 0x37a0edc217016e 0x85405b837f072a) (w 0x1db407582e705da 0x3ac17382ed0526 0xbb43b640df83b6 0x2d720edc0eb05ce)) (q (w 0xa2c3d5805107ea 0xefc3d1860904fe 0x7cc0e48145039a 0x1e7c0598775029a) (w 0x1a4c34a86b90c6e 0xf841d481d917a6 0xbe418181db13ba 0xdfc1a9810f15b2))) (q (q (w 0x3ac07a874100e2 0x37e06080df016e 0x21fc1928897130d 0x3ac1708bd70a66) (w 0x2dc1bf80df0efe 0xd44183800a81eb 0xf8458881cd103a 0x2bf407a821511ee)) (q (w 0xb8405b837f10fe 0x53607580df0efe 0x5ec44580e51645 0x1d040a687750406) (w 0x11c406180bf0922 0x23dc14687650b52 0x2bf407a82150412 0x21fc06084570f56)))) (q (q (q (w 0xb841f081d917ae 0xdfc07580df0efe 0x18cc29140b7816e 0x1d0205fc3f50bb6) (w 0x14b43a040c18582 0x39638c875281bf 0x6740cb803f0369 0x3d60fe85e881d7)) (q (w 0x2f920a6c18d0ee1 0x17746074197831a 0x1dd43d587890ea6 0x76e022819c8393) (w 0x37e3ba80df0f35 0x1baa115c1150fb1 0x8c65f7879b0dce 0x8f60ec81b103bd))) (q (q (w 0x1e343cb83630f69 0xa663ad89748497 0x1e6a152c7f10601 0x2aaa1bac7751112) (w 0x2cc43ac437d8c6e 0x1dd43cd87ad0e82 0x174a1bfc79b085e 0xd8c3fd45038972)) (q (w 0x14963ca879a8a37 0x11722c5cb3108b9 0x10622d9c5770df6 0x1e443a784198762) (w 0x53656b8785029a 0x20b2319c12d0dd9 0x1bc58646498fa6 0x1dbc56b87910e7a))))) (q (q (q (q (w 0x2ddc3ba46718ce2 0x2b5c20c87928cfb 0x3ae07581ae8833 0x132234ac2dd1835) (w 0x7c463744c987ea 0x1bee1d88a748ddb 0x1d0238cc4ff13d9 0x7ae3b2879303d6)) (q (w 0x764097801103a9 0x7640f088068023 0x57e16e815e8e9f 0xfdc51488d3122d) (w 0x1d3e3a788e08eb3 0x17023b8c5f10b81 0x288418384ef0bea 0x201c1338be889df))) (q (q (w 0x2ccc506877f0e6e 0x216a39bc76f00ca 0x128c121853309de 0x1cda277ca21060e) (w 0x1dbc1d883c115ae 0x15d239bc0b709de 0x23cc14c871f110a 0x167214cc75b175a)) (q (w 0x148e2aa85230d66 0x1a22359c9a90cd5 0xc7c0b746898b02 0x18dc263478d82ea) (w 0x1e561338974898f 0x11523cfc07b0d51 0x1c1c2cd47cf8092 0x30bc2638b3e8b37)))) (q (q (q (w 0x1c1e03f842f17fa 0x2e3223cc4791765 0x1c4e74811870a 0x24ec2b086149077) (w 0x16a42d5857f14a2 0xabc0328bbf08e2 0x1d1436b82e10d72 0x99c360866b0efe)) (q (w 0xfcc1db818304be 0x185628c842f016e 0x1b5e05b83b10e79 0x1cf6412844b128d) (w 0x1d161f78a2915b5 0x3a618380e910b9 0x216e24e84f509bd 0x1a9a444cc5b15e5))) (q (q (w 0xed42ab869b065a 0xec41338333175a 0x225e14682149117 0x845c348a5863a) (w 0x22ce05182b31512 0x31da469c2670fe5 0x4a453548dd921a 0x199c5cc8b7f1036)) (q (w 0x118635d8460922f 0x109a4a9ca6703a1 0xe145c5425b84b6 0x259e00b8b42884f) (w 0x2dc0ec89b303c5 0x26a605b8792930f 0x1e5e3cb8b79120d 0x201a4dbcba10b39)))))) (q (q (q (q (q (w 0x273e05b81d91366 0x10da4eec2b513a9 0x144b185a90b1a 0x149e29387528b1b) (w 0x2b5c16187c5136d 0x143f149fd8f5a 0x283e22189628fc7 0x201c3d184971279)) (q (w 0x125e2d482b517ee 0xfba507c449141d 0x5cc20f85fd0982 0x4d4120844109fe) (w 0x8e400c87e3070a 0x109c0098021045e 0x5ce4ad87ac8027 0x8e63f1877f1352))) (q (q (w 0x22ba120c5611485 0x63c385442788e2 0x154c56b82c30b3a 0x1f8c3bf89a91486) (w 0x1eb400980b703c6 0x904003800518da 0x63c1ab8616831f 0x4c4c38a430aa6)) (q (w 0x1f8c3bf89a90586 0x2012213c427031f 0x1a6c3ea842700ca 0x11c40e183570fee) (w 0x1dfc4d482c3031e 0x1eb400989870fc6 0x1efc3e5418f8482 0x5c46d41c38ff6)))) (q (q (q (w 0x176c1d8820a8483 0x8542c682b513ba 0x240c1ab83790706 0x2b5c195809f08da) (w 0x1dfc3d189a9016e 0xe0e00989870fc6 0x2dc1bc8985092d 0xe0c00289a9031e)) (q (w 0x173c1a9438392c6 0x1f8c0c782410706 0x22ac2df87368483 0x13f46018109035a) (w 0x10ac22389870a66 0x2474032809f040a 0x258c4f384fb09ee 0x246c4588a711566))) (q (q (w 0x1c1208a65028e 0x2992120c18f016e 0xe0e120847f13ce 0x1eac3a085db0e5d) (w 0x28cc2ed893c884f 0x4c3bf89870f56 0xe0c4d487a30fc6 0x229a120c18f0482)) (q (w 0x29942018241013e 0x111e0a38a708707 0xe0c5ad4497811e 0x1dfc12087ad0586) (w 0x8e21c1c4970fc6 0x1eac1c187a30bb6 0x63e4d4818f0482 0x4e0c78013130d))))) (q (q (q (q (w 0x1ff424289cd1561 0x764013808f0806 0x30320c7c1351162 0x12dc063423986ee) (w 0x33c242810302de 0x31e500805d050a 0x8c08183fb0a01 0x854117882b13ee)) (q (w 0x26cc0ef8239018e 0x273c0478027031e 0x4d400980b703b2 0x2a7c57840c7930e) (w 0x9fc13788bd000a 0x21fc1708afd148a 0x112422785ac831f 0x15c3f28050845f))) (q (q (w 0x15e044890d086a 0xbda120c2c313a9 0x1a3c5c742f78422 0xdde13388050fe6) (w 0x197c34784ab0a61 0xaec15f8629041a 0x8361338b7b06ee 0xb2c18580db17e9)) (q (w 0x24f45d7894b126e 0x231c0e042bb8762 0x186415d87890c8a 0xd2c56e42bb8762) (w 0x281455c88f515ee 0x4cc59e42bf8286 0xc2e0bc89568597 0x14c0e881d90175)))) (q (q (q (w 0x14640bc803b0e82 0x104c24d850b0a22 0x1bbc2af83e307ca 0x1b8c32f863d0cd2) (w 0x15ec298824904e6 0x16043698689120e 0x1c042ef85dd0bb2 0x220c321888511f6)) (q (w 0x30dc2c586bd0d6a 0x232c2ca845701b2 0x241a029c4570152 0x1cd205dc701058a) (w 0x30b43cb861503e6 0x2ee38085950176 0x15a4157809700a5 0x15ec29782b504be))) (q (q (w 0x1eac37386d3120e 0x1c0435a88fb0bba 0x117444180bb0efe 0x1e8c22b8595186e) (w 0x27e428740538bbe 0x30dc22e86b5110a 0x2ee02984570b2a 0x2f24124c5e90429)) (q (w 0x154c3db879315a2 0x1a2448384790a5e 0x1eac37388ab0a4a 0x30dc2ee860d0e82) (w 0x14c05d84570b2a 0x220c38086b511f6 0x115c2ca8c3708ba 0x1edc483405390f6)))))))) (q (q (q (q (q (q (q (w 0x2ee22b8595186e 0xabc3c98bb90d7d 0x241c15a82cf0562 0x1d043d5800b012e) (w 0x2ec09e81430bba 0x30dc22e88830e02 0x177c3d184570b2a 0x1b4c4f986888177)) (q (w 0x177405d89350f56 0x220c38086b511f6 0x115c2ca8c3708ba 0x6d2029c87b00a6) (w 0x17340f88ba3063e 0x114c1f9875f178a 0x2b3c133888b042a 0xbc417482e30efe))) (q (q (w 0x13cc2b0860d05de 0x1e8c22b8003056a 0x1a9c3c940bb8bbe 0x54a1a5c6fd0d4a) (w 0x85c087833d004a 0x1ac1f882b309c6 0x1d4c22e845b00ca 0x66444186470e82)) (q (w 0x1a9c0f6869b0d3e 0x9a44c084710f26 0x15f42bf858704be 0x2e8c1ab834b0aee) (w 0x139417085af0b72 0xad42ef87a309f6 0x1e4a012c52f085e 0x1dfc44581a10e2e)))) (q (q (q (w 0xad422b860d004a 0x29cc10340258176 0x24d417081d703aa 0x15244ef8a4b0042) (w 0x158405d80250a96 0x177c3d184fb08ae 0x279a010c87b0656 0x1cf44f34025944a)) (q (w 0x1e8c012879b0042 0x26fa010c87b0bbe 0x1ae39e83ef0b5e 0xfbc20a8a5f137d) (w 0x26f419040bb9312 0x108c4b788890b6a 0x54e60082510ac2 0x9440a98c1b13bd))) (q (q (w 0x25bc03584231802 0x1e8c43d8021131a 0x25ba010c32b0bbe 0x1cf44f3898d0176) (w 0x16bc4ef406b8ac2 0x108c128821505ae 0x1c8a05dcc0112de 0x78c3ba814d00fe)) (q (w 0x22220a6c77f0656 0x13ec15a814d1792 0x1ac05d8561004a 0xcac2ef87a30042) (w 0x1e4c0c682ba804b 0xb8447087750e82 0x2ec27d802505c6 0xcac2ef87a300d6))))) (q (q (q (q (w 0x9643d80218042 0xfba05dc3b10c89 0x1a042e0414d8882 0x943d541538bfa) (w 0x54c26f40258bba 0x28ac0ccc49d0b96 0xc12134c9e70a66 0x15b451743058946)) (q (w 0xd2e2ee87aa867b 0xfac279849d12c1 0xe0e08a87ca86ef 0x16e4005813d1299) (w 0xf8e3b88548827b 0x66c25180ef0b81 0xf960e881d5008a 0xfee0f980611259))) (q (q (w 0x316404f80990279 0xc2451b8318827b 0xc660518c588613 0x1a942c287770f25) (w 0x25ac38e87410dfa 0x1dfc15c879b0342 0x1d4c01287ad09e6 0x1e8c43d834b09f6)) (q (w 0x75215cc32b0bbe 0x2440f8892b15f2 0x2eec0f982488827 0x30dc3a087e70f26) (w 0x1b9c49d87650826 0x15a4568831916a6 0x13cc1a5860d0572 0x1e8c43d80250f5a)))) (q (q (q (w 0x23dc51c42498bbe 0x16bc2a98b4b056a 0x1f9c3c989070b2e 0x30dc3a0805300ca) (w 0x1b4c39487010f36 0x160449d87650a5e 0x2d4c30680250f5a 0xd2c12484f3027a)) (q (w 0x14e2ef87a310f6 0x14c0f889990825 0x18342c0893b0eca 0x4f45a980250f5a) (w 0x21ec1a5824909e6 0x1d02029c5df0f46 0x1e6c4b581a10eee 0x1bf435285850f26))) (q (q (w 0x14c3bf82670afa 0x924297813d16a6 0x943d684f30696 0x177c3d184fb0ea6) (w 0x1f9c3a0405390f6 0x22ac2098249986e 0xec43d6879b0c76 0xae420084408573)) (q (w 0x53215cc79307de 0x7cc241414d8802 0x9ac2a282b28827 0x173442c82150642) (w 0x137c26d8153137a 0x21620a9c09715a2 0x276c04b82b91772 0x270c0cc8ad1004a)))))) (q (q (q (q (q (w 0xd2c2ef87a3092a 0x2694005805310f6 0x1e8c1a5805313b6 0x54c00541998bbe) (w 0x14c4ed89a50332 0x177c3d1834b10f6 0x150426d41538656 0x21ec0a985b90b5e)) (q (w 0x177c3d180530696 0x75c0f988f882a7 0x29420ccc14303aa 0x63a15cc27f17da) (w 0x93c57843218ac2 0x294413f826f0e0a 0x2e7440e80de849f 0x1d4c3ed87ae882b))) (q (q (w 0x1c5427087a30f12 0x7dc34c81cd0922 0x30c20a82170aa6 0x11c41558ac103b2) (w 0x23dc13f828d0b52 0x21fc3d28887016e 0x2c343ba441587c2 0x23dc0328711082a)) (q (w 0x21fc44383e103b2 0xea443e8298882b 0x8541dc88ab110e 0x1e941278c5b082a) (w 0x31da227c87f016e 0x2a044258aeb057e 0xafe051886f0d32 0x2cda23cc6b30f35)))) (q (q (q (w 0x60c23c42bf857e 0x7dc15f887d0eca 0x8541dc88ab089e 0x221c1278c5b082a) (w 0x21fc3d283e1016e 0x9bc0028b54849f 0x2bf42b082b9148a 0x2dc43f87a5049e)) (q (w 0x1d941db8836849f 0x7cc53d82bf9156 0x8ae0c6822a882b 0x1dd43c487530c1a) (w 0x2b0420a85610392 0x9ac1c88357042e 0xe245fc81d904be 0x2dc2b08a510572))) (q (q (w 0x6ca0e4c24f149a 0x124424681090ac6 0x2745f38c030406 0x1e22101c0c3000e) (w 0x17043ba82f90a56 0x28a413484a10f46 0x2dc053847f0c22 0x14cc1278a4d06ae)) (q (w 0x29e061806503b2 0x29c0f980a3057d 0x16a40e48a8b0406 0x97c141828117f2) (w 0xe2452882b904d6 0x15ac1c88a4d0be6 0x29e12780b70ac2 0x30e163870f0b91))))) (q (q (q (q (w 0x2f3431c8581064e 0x252c0dc83408393 0x1a941ac82fb0ff6 0x6e61d88bcd0d16) (w 0xc9c0e4870d0b31 0x2f3431c89591152 0x10fc1d8872b095a 0x266a0e4c581134e)) (q (w 0xd7c21f81c90822 0x22a435387330b32 0x12b45e686a512b2 0x16044d383b10e56) (w 0x165454b80c30393 0x43c18542038b02 0x1fec1a0894b0ef6 0x80c1ac82fb0372))) (q (q (w 0x2a5c5e6868b0d4a 0xf820dcc3b10b2a 0x27c0cc420384a6 0x2e8c25c8c00849f) (w 0x654330426986ae 0xae61b383428503 0x192a15fc3710ff5 0x83c3a4430b89d6)) (q (w 0x10561c2835086cf 0x47624c811d08b1 0x113e1c0856112d9 0x218222cc31510b9) (w 0x13c5a144918262 0x13c57d449788de 0x2e92206c40d0c46 0x30640ea44998ac2)))) (q (q (q (w 0x8d454c84088973 0x1a52046c08d1122 0x10265a48bd70606 0x8a4260c18d038d) (w 0x13de5f683bc8453 0x22f2280cb791009 0x2dc17087a51376 0x14ae1f587588a4b)) (q (w 0x116a2a0c2f91691 0xf1c2ce454597a2 0xf142ab455f8bd6 0x99c0df456392ea) (w 0xbec17e820c837f 0x184c0df86750e12 0xe2419441bf979a 0xca64768344841b))) (q (q (w 0x2b5c2b4c0b70f11 0x1dd461087528afb 0x15f456b81230232 0x1e8c2de84e28b0b) (w 0x154c29f83f10b0a 0x1ba41a2810f1792 0x1fcc110866f1062 0xc6c5d187ab0afa)) (q (w 0x183444382150712 0xb9c17682b505f2 0xc6e5f7826715ae 0x2f720eec1dd0ba1) (w 0x1eac31a857b07e2 0x1c244a385530afe 0x1a1c2438bc709a2 0x1b41a0879b0e82))))))) (q (q (q (q (q (q (w 0x262c08a806500fe 0x221c5f78ad70c1a 0x2440f43418afa 0xfc4220846f086e) (w 0x2b5c05b85530a7e 0x88419f86870fc2 0x14fe1ab82f90c1a 0x17e44f38b85103d)) (q (w 0x15fc2bd842b0b96 0x14fc2d385a50e8a 0x88419f86870e12 0x15f405b860d0f56) (w 0x2fbc18a838f042a 0x7e43a080710f36 0xe443a983410eea 0xf6c1ab81d9110e))) (q (q (w 0xbe456b831b07be 0x277a1a0c06504ce 0x2dc1a0853f8b76 0x2b5c4438bef0526) (w 0x161630688c88683 0x1614110853f0f55 0x2fbc443857d0682 0x2b5c05b83db06ae)) (q (w 0xc6c17c82670526 0xd062db84de8637 0xbc45f8889709a1 0x1fc036879b0e82) (w 0x14fe56b88870eea 0x1eaa2c2c31b062e 0x5ac1df822117da 0xefe2be88870752)))) (q (q (q (w 0xeec3d58c5b0429 0x15f40b583bf0442 0xea417c8ad70b0a 0x5aa1dfc31b062e) (w 0x13b20b5c60d0652 0xca64438ad718b6 0x3bc1d0888102d5 0xbe456b80b7146e)) (q (w 0x1eac110857d0752 0x2fbc1df857d0652 0x5ae133831b062e 0xc5e56b8c41110d) (w 0xc6e2d88a270bf9 0x221c0388be10f35 0x2fc514879a877f 0xa341df85a908e2))) (q (q (w 0x17042e685cb042a 0x8840b587a30636 0x154c29a85330afa 0x2fe44387a50ad6) (w 0x17c410a8be112c1 0x15ac2e685cb0b62 0x28a40d044ed910e 0x2a2c2c887179e)) (q (w 0x6841278a2911ba 0x170426a84af0946 0x1e9405f84ed0bfa 0x14d4299888702d6) (w 0x7cc1e983d5062e 0x2fe56b81f90e82 0xa7c1a180651369 0x1a4c34888471062))))) (q (q (q (q (w 0x1a141a143d58c1a 0x7440e9810f00ca 0xd5c1ea83a502f2 0x2fc110860d07c2) (w 0x99c2be8ad70752 0xc6c4c983e487ab 0x2f145dc85c10ad6 0xa1410a83250772)) (q (w 0x5ac05f83d507a2 0x14d42998ad7110e 0x3c40e840bf862e 0x170432b8a871326) (w 0x24bc10a83251772 0xc5c05f839103ee 0x221c0b585350a66 0x2f1419440bf95ae))) (q (q (w 0x221c05f87ab0ac2 0xc6e2b08bc8817f 0x170425780e7020d 0x14cc2e68bb9041a) (w 0x2cac1ee81f70636 0x2b5c443816b0712 0x20e43b140e7817e 0x1e8c08c83430d06)) (q (w 0x18342e08585093a 0x2b5c173857d02d6 0xd5c2f98753020f 0x28e41ef83db03ee) (w 0x1eac10a822105ce 0x221c2b0856d0a66 0x39c05f8ad70afa 0xf4645c85788653)))) (q (q (q (w 0x4643d185b109bd 0xa7a1eac57d021e 0xd0c3438847077e 0x41c2e585f507aa) (w 0x1d040fb83570ea6 0x30c451c83df07b6 0xc5c299821505ce 0x99c30685350442)) (q (w 0x2fc56b857d110e 0x2ea4267410781ce 0x153c21883f107de 0x1b2c1a18317842e) (w 0x1bf437b81190d16 0x7dc1e883570ea6 0x14bc39e83db0f46 0x1ac10a8c1f0b56))) (q (q (w 0x1eac62d89df1112 0xa4c05b860d020e 0x2b5c2be888704ce 0x2fe19480e7017e) (w 0x1d04073c1ff0ec9 0x1fe43ec806d02f6 0xd5c1c88753022a 0x18341ef83db03b2)) (q (w 0x99c2be888715ae 0x15f411080bf0eea 0x238408a889e820f 0x173410643298ea6) (w 0x7743b283290202 0xb9c3a0821500da 0x41c15a82ed05e2 0x5ac1338ad70442)))))) (q (q (q (q (q (w 0x2fc3ba857d110e 0x1b2c18b8b62820f 0x1bf437b83570d16 0x15e43d187510c12) (w 0x1cf42bf806b0e32 0x22242d285ab0a5e 0x18342b089df0636 0x3920b5cad7016e)) (q (w 0x14fc3fc81d90c3a 0x1eac083822115ae 0xa4c133888702d6 0x1dd42be8753022a) (w 0x24fc4aa420d817e 0x2b5c1dc876502f6 0x1d4c10683a90afa 0x1dd40b587ab020e))) (q (q (w 0x99c443857d017e 0x7743b2420d8526 0xbc410a87410772 0x2b5c15a828505da) (w 0x1b4615874083bb 0x1e8c0bd812312be 0xc941dc86570eca 0x2b5c10683910752)) (q (w 0x15f40b587ab020e 0x2fc3ba8293110e 0x22745b5431784ce 0x30ac0ec81fd0e82) (w 0xa7c339863707c2 0xe440ee83170a7e 0x1eac1108107041a 0x15f405f877502d6)))) (q (q (q (w 0x99c1498ad7110e 0x41e49183a0817f 0x2b5a05fc0bf17dd 0x1fc260416b949a) (w 0x221c18889ea83bb 0xb845f7420d95ae 0x2fc3bf820d053f 0xa7c3bf420d95ae)) (q (w 0x291214fcad7017e 0x10f4526831197da 0x2b5c05b83e107be 0x1dfc5f7829f110e) (w 0x16bc2274317817e 0x107c40c85f902d6 0x1cf44a3848d1146 0x291218dc8870ac2))) (q (q (w 0x734437831b15fa 0xabc18b877503f2 0x1dfc05b829f17de 0x7364438ad7017e) (w 0x2944522820f1179 0x2fc3bf82e1016e 0x5fc1ed431795ae 0x194c418834306ae)) (q (w 0x1c643a98115038a 0x76418b85610e7a 0x85c0e688870c1a 0xb8415780650556) (w 0x15f456b80bf0efe 0x10f4188816a82ff 0x2dc0bf83e107be 0x1dfc56b82e1110e))))) (q (q (q (q (w 0x248a0bfcbef017e 0x29320e6c21d044a 0x221c1f083df04fe 0x1dfc56b82e102fe) (w 0xc9410a421d817e 0x5ac1ed85fd13c2 0x1dfc5f782e1110e 0x5fc13f8ad7017e)) (q (w 0x14e405385a4844b 0x89443f8b410712 0x1dfc56b8bef05c2 0x29e0bf8887017e) (w 0x9fc141864110fd 0x221c05f877f15ae 0x63a053c0a702fe 0x2dc053816b0c12))) (q (q (w 0x221c56b80bf0efe 0x6dc1068bef044b 0x5ec49f88d8841b 0x48c1ed87650752) (w 0x15f43ba816b03fa 0x874053822503b2 0x97c443820d17de 0xa7c56b87a302fe)) (q (w 0x1ac0b5818e82ff 0x5fc5f782e1014e 0x2b5c05f877f016e 0x11cc3cf40a7910e) (w 0xdf439840bf88ea 0x5fe211821482d7 0xf1c462418f8702 0x1c042ad84750b3a)))) (q (q (q (w 0x179a106c0a7175a 0xf241b5836f0b12 0x87635882c7014e 0x5ae053807f02d5) (w 0x26da112c0a71079 0xec41d1429f814e 0x61c08e4311831a 0x61e05383ce823b)) (q (w 0x17ba18bc0a70791 0x29c2f5431b814e 0xdae053860a8653 0x181a1b7c0a70b31) (w 0x29c1e5437d814e 0xf26053859c877f 0x238a1e5c0a70cb1 0x29c36f43cf814e))) (q (q (w 0xf560538bac87a3 0x2f321edc0a70bd9 0x29c39643e5814e 0x108e05388f2883f) (w 0x184a218c0a70e61 0x29c49b4473814e 0x1306053893a88eb 0x82a276c0a711a9)) (q (w 0x29c4a5420b814e 0x156e05385748a7f 0x2f621dac0a70769 0x29c393456b814e) (w 0x155e05385568adb 0x215a2bac0a7116d 0x29c4ba457d814e 0x14f6053853c8b0b))))))))) (q (q (q (q (q (q (q (q (w 0x29ba2c4c0a71189 0x29c351458d814e 0x8ee053823a8b2f 0xd522ccc0a713a1) (w 0x29c2554355814e 0x167605387dc8957 0x2b7a2d3c0a713a9 0x29c38d45ad814e)) (q (w 0x16f605389d68b6b 0x1baa2dfc0a71795 0x29c50b45c9814e 0x174605386e08b9f) (w 0x1da22f5c0a7161d 0x29c52e45ed814e 0x17c605387c88bdf 0x202a291c0a70a45))) (q (q (w 0x29c37d45f3814e 0xa6605382988beb 0x2c32303c0a7123d 0x29c2cd4609814e) (w 0x182e05387948b37 0x11e2213c0a7084d 0x29c1204479814e 0x72605381c88483)) (q (w 0x30a306c0a71115 0x29c47240c3814e 0x151605385448c23 0x179a2afc0a70abd) (w 0x29c2b145e7814e 0x29e05381be8ac7 0xeb41cf82730799 0xd7c1ac832f0c52)))) (q (q (q (w 0x1e4a0dfc6390d4a 0x13ec1a0417382e6 0xe1432b86970272 0xd063e28baa84e7) (w 0x166a1afc2351631 0xe7e3d686e70762 0x744049819303d5 0x1eaa309c1d903aa)) (q (w 0x1d92010c5dd0042 0x14c26081d9138a 0x18564d280210dce 0xa0230bc09d0331) (w 0x1094011461983e6 0x8e629850509a6 0x2ec2212c20f117d 0x156c1d2450586c2))) (q (q (w 0x60e0c18519076e 0x156e16d82d50429 0x1d7a30ec19510e9 0x7a43b246358306) (w 0x18f60258bea8c77 0xb845788a9f1179 0x1e12320c005016e 0x22ac41946438b92)) (q (w 0x8d44d48b09056a 0x2b433846458afe 0x129440481df0eb6 0x1c142e082b505c6) (w 0x242c886450a66 0xc542c983ed1026 0xc744a1831f0c7a 0x11c136824d0a72))))) (q (q (q (q (w 0x97c141826f0096 0x1e441f9875e8c8b 0x1d843ae85c887e7 0x74c0ef45198a32) (w 0x1c9435283bf03b2 0xfcc1d8851906d6 0x250c18f863d0c8a 0x9b41268539063a)) (q (w 0xa0c137804b008e 0x142a023c57f04be 0x1d821f9c9411822 0xdac2c68a310b92) (w 0x12541f988350e3e 0x146457885430b82 0x19041708be30a4a 0x97c2bf8047016e))) (q (q (w 0x164c1f688130b22 0x250c18f863d062a 0x93429c831d04de 0xa82023c28304da) (w 0x102429c87050606 0x1644136826f06f6 0xad440142a18506 0x43c4bf85c0862b)) (q (w 0x190c19f834305f2 0xc6c34585c309ca 0x2443e83e50652 0x2bc410b8ac10a86) (w 0x97c2bf85530b3e 0xfb4137859104da 0x11c15082830b26 0x1a9c3c843298e26)))) (q (q (q (w 0x1a9c43c43f38b92 0x22f415a82e107e6 0x97c2bf869b0652 0xa84141859104da) (w 0x26ac42a4329808e 0xca439483d50a33 0x11c150825f0afe 0x1a9418a83f28653)) (q (w 0xca432087b307ca 0x97c2bf80470542 0xa0c2c8826d04de 0xca62e48ba6862b) (w 0x14e41dc85c91361 0x97c2bf88bd06ce 0xea4141859104da 0x21fc17083e50c72))) (q (q (w 0x9b412f857f0652 0xd5c15082830b22 0xec43c14329862a 0x1ca438f837d0752) (w 0xca42ec85e50a32 0x1644136825f0afe 0xc541ab82a10506 0xa841ab8046862b)) (q (w 0x1e842e480250f1e 0x164412f857f062a 0x14cc27e40478506 0x1e2218ac3950543) (w 0x57c29c8315004a 0x11c2c9844b04da 0x1a6a194c2830b22 0xad41ab83f307aa)))))) (q (q (q (q (q (w 0x158424c8ba31696 0x57c29c83290b9a 0x11c2c9844b04da 0x15fc12f82830b22) (w 0x167c4f183f286cf 0xf9458486a5056a 0xca41b38641047e 0x9bc002825f0afe)) (q (w 0x57c29c83150b9a 0x11c2c9844b04da 0xdaa023c2830b22 0x1f94137432990be) (w 0x11c141859308fe 0x6c2023c2830b22 0x1b72141ca9d033a 0x1ec0e343679332))) (q (q (w 0xdae1f48c4a838f 0xef21f9c167019d 0xc741cb444b850a 0x14661728c22872f) (w 0x2b042c9844508d1 0xac42438b5f09a2 0x234c3d544d1812a 0x14e61358b9c8a4b)) (q (w 0x150e174805d01ad 0xd9a2cfc1370015 0x6640054367938a 0x1d4c31d87928333) (w 0x1ce447e800a8b93 0x22a41b745e58526 0x18ee40a82c30d42 0x8c21cdc39b0f35)))) (q (q (q (w 0x5b231ec7890bbe 0xb5c0bf40298052 0x1a9418b417f85ba 0xec448742dd87ca) (w 0x240442f84228c83 0x191650588068c87 0x14ae29587ef0fe9 0x11a6044848508d1)) (q (w 0x191e0768a0d08dd 0x193c34d878113e1 0x313a325c065038a 0x192c3c946598136) (w 0x4e405b810f03c6 0x191c32c877f0fea 0x191e237849d0eea 0x192e3e5818d0da9))) (q (q (w 0x2dc40384950856 0x191e323810f0eea 0x1966236849d0909 0x19a626a8a6514c1) (w 0x19a432380890cb1 0x12941f689e88c8f 0x191c076800b002e 0x15429081ac8cb3)) (q (w 0x7640028645100e 0x6b2290c0b703be 0x1482334c043009a 0x12d64ae84a5096a) (w 0x12d424a810f0c95 0x10ac07686470eea 0x176c11445218cb2 0x2a143bf806d0862))))) (q (q (q (q (w 0x1b5c1d242298c6e 0x20e41148267031a 0x1e8c19587cb0ca2 0x148433b8a850efe) (w 0x19640768647096a 0x10c2114c10f0eea 0x7ec52a44b5976e 0x12cc4ff886883f7)) (q (w 0x12541f88a87096a 0x52c08784a50f46 0x8a426c80ed003e 0x5c00f8b908297) (w 0x12941f6814b029e 0x7f40d6422981da 0x3b44b3800a8a43 0x125c159464789b2))) (q (q (w 0x76433481de8cb3 0xe442d885fc8cdf 0x2a143aa877e8b63 0x11a2338c64b0856) (w 0x125432586710856 0x13643ba849d0a56 0x1eb2338c10f0452 0x4044364677814e)) (q (w 0x2a1424b8669173a 0x19dc3bf46698136 0x1214403888f0cd2 0x136424e852b0eea) (w 0x3b400281490452 0x52c338878903b2 0x223c33481908cef 0xfba0c8c1d9100e)))) (q (q (q (w 0x11a421a80430f4e 0x19dc0c884698112 0x52411484d9093a 0x19c40ec80ed000a) (w 0x1b6428641918296 0x12540c885130862 0x121423441918eea 0x17642d887ae88d3)) (q (w 0x1e2423488070322 0x140a4867103b2 0x136426a814b01da 0x8a43238229093a) (w 0x2c7a0c8c5670297 0x21bc1588539046a 0x124c36242298146 0x8a425283eb07da))) (q (q (w 0x28c005885303a6 0x52c0a2814101da 0x1a84454894e88d3 0x135651983cc8927) (w 0x154c2eb85f91849 0x1a6c24987df07aa 0x124c26a87928927 0x12bc3bf81910c82)) (q (w 0x24ac2e484850966 0x11a40a58131016e 0x124c45684a48927 0x124e0a5814501da) (w 0x124e249898f0295 0x1b9c2bd86f313e1 0x11ac0e9842b03b2 0x1e4c1618099121a))))))) (q (q (q (q (q (q (w 0x1dfc13387ad016e 0x2c0a5849308d2 0x11a60a5814101da 0x61c3bf82b50451) (w 0xdc436786a50aea 0x25bc57387af0996 0x28a43a084af0966 0x43c2358623090e)) (q (w 0x21242348191092a 0x1d4c05b879308ae 0x5140a0800b0262 0x12d2114c0ed0296) (w 0x12cc4b8896f17fe 0x118c4c984a507d6 0x6440a28495021e 0x504076800b08d2))) (q (q (w 0x21421f5c3f10296 0xfac2358229090e 0x11a409880b707e2 0x52c07681411092) (w 0x109c3bf422988ae 0x25bc2fc835706ca 0x1a943fd43659412 0x1ebc26683710d9e)) (q (w 0x12cc1b28ae717fe 0x28a402781d9095e 0x11bc4898441090e 0x1d4c005822908da) (w 0x64423488490f26 0x2dc0988141028a 0x3b424a810f08ae 0xfb421b41918296)))) (q (q (q (w 0x1314114c0d1094a 0x270a1b2c19101da 0x12743d583ef132a 0x1ca41ea887b0bba) (w 0x14aa1f5c5ef0d36 0x13c1f587ad093a 0x1e8c26c8b47086a 0x1e4c3a9836106ca)) (q (w 0x10ac0c8814b0f12 0xd96544877e86c3 0x8a21f5c3ed0949 0x1d92114c19101da) (w 0x244c37381f30982 0x52c26c8b470a56 0x12741b082290856 0x67c28842298452))) (q (q (w 0xb0436c856d0a16 0x1e4c3a08765185e 0x1e1c544877f033f 0x10dc02780990856) (w 0x109e2fe87a886c3 0x22b42d085b90a91 0xfc43bf897b10de 0x109c24a84b5033e)) (q (w 0x7d40f7815d06c2 0x125408781d303ee 0x6443d1812f0856 0x26425284b31326) (w 0xfac21b804f009a 0x3b40a582290266 0x5760f78280825f 0xfc424a810f0969))))) (q (q (q (q (w 0x1e220cfc4d90f46 0x1e8c0cf81f78bbe 0x2a0cfc19109b2 0x3b423780170132) (w 0x5e0a5812f033e 0x2d0a076c06511a1 0x52c530809f003e 0x34426c8912825f)) (q (w 0x4bc00b81d90322 0x76448940d18296 0xfc42ef84b4833f 0x4bc24a810f033e) (w 0x52c06881330f46 0x5e0c880170f12 0x1fa2068c0990825 0x136a097c4d709ea))) (q (q (w 0x11429b414b802e 0xb940d581b505ce 0xf7c0ac8aa9050e 0x17020c8c1fd1292) (w 0x2dc466819f8a66 0x5dc08185d30453 0x8541f086c304a6 0x2ed40c883bb1552)) (q (w 0x5c4be814903fa 0x64605b8005029e 0xfbc25e81030a41 0x7f426d83f70452) (w 0x10c21a804d12fa 0x53c00b81910292 0x20320c8c0b7000a 0x8a602d81fd15de)))) (q (q (q (w 0x1f4c1148045025d 0x135c0ad816502c6 0x140a4814f0322 0x272c0754191816e) (w 0x33c066844905d6 0x8a6022805b172a 0x3ac22a83bb0b21 0x8a42478949034e)) (q (w 0x1f4c02d81fd009a 0x16c0018520809b 0x5940b1804d0fa6 0x140a4814f02b6) (w 0x80a026c191016e 0x140a4816103fa 0x2a6c4a44165816e 0x5240b08165034f))) (q (q (w 0x2aa20b2c0b7000a 0x7f40b28177124e 0x13405b80050292 0x8a633a83e482cb) (w 0x7f402c80030361 0x117c5a8829c80b3 0x10c41f286bb0cea 0x10a41f883fd0f66)) (q (w 0x16c2478c3707de 0x60400181b113da 0x80412a82d90efe 0xf6415a8059042a) (w 0x1340c881fd029e 0x40c080815702b2 0x2dc002814902ca 0x1ec414a87bc80b3)))))) (q (q (q (q (q (w 0x1aec22e879a80b7 0x144215887d0862 0x1dfc0c080ab04da 0x14605b8b73186e) (w 0x2d1439f863703b9 0x1eac1a5857d0862 0x1dfc0c0878900a2 0x2a6c1dd810f016e)) (q (w 0x1340c881fd03c2 0x2a6c05b80050292 0x25440b280590352 0x5940ac80591536) (w 0x2dc002814903fa 0x2aa4101817680a3 0x7f41dd8a9b034a 0x56400180ea80b3))) (q (q (w 0x14402c81fd1292 0x53c0a48191009a 0x20ba026c0b7000a 0x2aa2028c1fd071a) (w 0x13402881a70842 0x2dc002814903fa 0x14607a8214809b 0x6aa02cc04d0b3d)) (q (w 0x18e40c140ab8202 0xf541f286d90e3e 0x16842a7414f8862 0x7540058a77003e) (w 0xbc40f9848300c6 0x18e0c18764803f 0x194038879b003e 0x18e410b81cb0536)))) (q (q (q (w 0x155c36c871f0cea 0x99c21883d507ca 0xb9c3bf8741042a 0xad417082ed05e2) (w 0x7e05b8789004a 0x182a0acc1190571 0x1dfa0b2c3a902f2 0x941f28639154e)) (q (w 0xf820bbc0b70f12 0x7cc210892105e6 0x8520bbc1770eca 0x108449083e1049a) (w 0x940a7419183e6 0x6443b280b70f12 0xd0a00fc01f02ee 0x2d4c2c54177839a))) (q (q (w 0x10c435d80650122 0x1d1c13741918f36 0x12e408241a7855e 0x2dc3c4841f1062) (w 0x1eb405181908353 0x1eb20d4c01f0352 0x6a4414801f0322 0x1d920c8c1a903a6)) (q (w 0x1854260800b0c32 0x177c3d1887d0c2e 0x242a0d4c0b70f12 0x10ac2178b53109e) (w 0x1e8c01086e70352 0xa4c43e87430bbe 0x1d92010c0b70f12 0x840c881f3029e))))) (q (q (q (q (w 0xedc32187ac829f 0x1d9401088ab003e 0xea42f3419183e6 0xd5c1f083dd056a) (w 0xf54380871f0353 0x64401087ad0dce 0x73600f814f0f5e 0xdbc10a855314b1)) (q (w 0xf7415a82d905a6 0x1c040e6825587c2 0x7c3d686e707aa 0x840a783570322) (w 0xdcc1268b4c8043 0x217c0c187650bd2 0x1c043818639106a 0x217c0c1414f8e16))) (q (q (w 0x60e3288839110a 0x8542f4876512aa 0xe241c8838f0ea6 0x53c12a80b70f12) (w 0x1eb401087750dce 0x19447083ca829f 0x64615582b305be 0xa8c4758b930f55)) (q (w 0x24843d787ad056a 0x64412f85790a5e 0x23ec1a182170dce 0xf5421188310e02) (w 0xe1c3a98115083e 0x21f401087750f12 0x6461ab814f016e 0xb4c155827f17f1)))) (q (q (q (w 0x9561538746839b 0x21f452485e90735 0x2a14005426d816e 0x138c2158b530946) (w 0x9b429785470da6 0x43c12a8a45046e 0x85c5b183430f46 0xb4c1ab8775039a)) (q (w 0x108c47d841f1062 0x53c43e8191042a 0x1eb405b87890042 0x22ac14c4191849a) (w 0xf741b983a9039b 0x840a7887d0322 0x1440e6414f816e 0x8405b887d0732))) (q (q (w 0x24841f0824d0752 0x1460a782e107be 0x9fc028882514a1 0x93445282150b4a) (w 0xb841ef892107c2 0x5da028c0b7029e 0xf3c23a88310312 0x1e243d58743083e)) (q (w 0x1ac3d1414f84e2 0x714329883116c6 0x2a0c1558065042e 0x1d4c08a814f0932) (w 0x1e241ab8a4d0722 0x7640108775016e 0x1e92035c2e100a2 0x2dc035887f0642)))))))) (q (q (q (q (q (q (w 0x1dcc3d2406b85c2 0x29420a7c06b05c2 0xb843d2814f04fe 0x5f20a7c87f016e) (w 0x1d940bbc0650306 0x843ba820911ee 0x5f643f805103b2 0x16120bbc177055d)) (q (w 0x5ec0bb818384be 0x316c10a83b90eca 0x1440ec80210eea 0x2dc035887d05c2) (w 0x5f40a7887f0752 0x85c1158752829f 0x1e2410a8a8d17c6 0x21f40ec80210eea))) (q (q (w 0xf4c1ab806b016e 0x53c170842500a2 0x1d941db81cc82ef 0x840bb88b501ea) (w 0x53c05b806b10fa 0x53e091859880d7 0x2dc3c487a30bbe 0x1440ec877502ef)) (q (w 0x7642cc417d8042 0x1d4c41180628313 0x18e438f8189022a 0x10c41f283d50db2) (w 0x18e05b87890782 0x10ac39282a51215 0x1d9445584c10b1a 0x211403082908313)))) (q (q (q (w 0x97c21583d7149a 0x16bc2bc86d30b9e 0x138c55d83e30a5e 0x2c4f38a9b0946) (w 0x8b404d80a11262 0x5c4be40a18802 0x22a4050821b114e 0xe0c328865511f6)) (q (w 0x6240fe81ff0ea6 0x21f43a184010dce 0x1dd405b878900c6 0x14403587ad03b2) (w 0xdfa031c17d0042 0x2d4c0c684c101ce 0x18c0ec87750dce 0x8603580510042))) (q (q (w 0x2ec42b684ad1711 0x3142028c72b0c86 0x279c031c97d002e 0x18c3be884480d7) (w 0x1d40c58aaa8143 0x446088811281cf 0x1b72089c1f106cd 0x62632d817d8dda)) (q (w 0x1d4c3ba811508e9 0x7043df83be822b 0xb3c0f285a68317 0x2aac3df81868323) (w 0x138c1fb883a839b 0x271463841fd8946 0x24fc0e041f183e2 0xf3a0ffc18d0383))))) (q (q (q (q (w 0x29f208cc7530232 0x64c00480070cb6 0x7a42da42098276 0x1f403b862083d3) (w 0x1f616b8bce80ef 0x2852115ca911215 0x18e41e683bf048e 0x8a4402422d8d4a)) (q (w 0x8de18384148453 0x8da123c1d91389 0x2402642378256 0x3960728774809b) (w 0x257212ac5db0991 0x175c185426d8006 0x5662eb815884df 0x462138c0b71251))) (q (q (w 0x17c43ba41198bbe 0x1d9213fc7930e82 0x1cea143c6e70b1a 0x2240768b4500b6) (w 0xbac549405b8132 0x186c111889881db 0xa4624a8b608447 0x2a8214aca8b0efd)) (q (w 0x7640ea4299846a 0xa960ca86408547 0xa9e11a8095151d 0xabe09d84ef1075) (w 0x11d215cc2510429 0x2a16cc53f065e 0x197400542e1957e 0x254a173c86b135e)))) (q (q (q (w 0x118421842ed9036 0x2182179c5db07ea 0xbbc2b2430b88b2 0xcbe448877e8643) (w 0x1f2c03d8625024d 0x201a093c0e71002 0x167a16ac2d505a6 0x9c3c64361825a)) (q (w 0x27d43bf4373826e 0x2d1c478800a86ff 0x1eb21c1c9c501a2 0x1dfc1c4c01f12d6) (w 0x6540058199013a 0x1e6c1b38741138a 0x1d020ccc1d90706 0xa043bf83670712))) (q (q (w 0x1e6c0cc81d1168e 0x1d920ccc1d90706 0x1eb453183838c62 0x95c551439985e2) (w 0x1dfc1cc8031019a 0x2140e9803f0042 0x1d940f387411332 0xc60ec87530332)) (q (w 0x24412bc1a10efd 0xc45a381d50f9a 0x6643b281e70e82 0x248a018c75303b2) (w 0xe8c2c2826104ca 0x17da0ccc3e50c72 0x1eb20f3c1d9152a 0x1c4413880a70f4a)))))) (q (q (q (q (w 0x1dd43bf8259071e 0x1e240ec83e10422 0x79c0108031016e 0x29e38880a683cf) (w 0x1dd410a811f0f5a 0x79c17882eb05ca 0xc405b878903b2 0xc407280210efe)) (q (w 0x2a018c03111c2 0x46c2f540e5809a 0x7640768030823f 0x2a6c611803081db) (w 0x4dc39041e781da 0x2a7420b800284b3 0x5c405e80c50192 0x316080812d0c66))) (q (q (w 0x6d43be890d0005 0x13402a81710356 0x40412c80c50016 0x7640188b01070e) (w 0x1360768a9b03ce 0x3161108c170445 0xc410085190429 0xb944f580a681db)) (q (w 0x1dfc3ba80b70f12 0x29e0ec80310042 0x79e10a838d18c9 0x1eb2053c031014e) (w 0x29c3d642018706 0x1940c685ea814f 0x216c0878161019a 0x30ac5528025159e)))) (q (q (w 0x1dd405b878903b2 0xa2c01880a705e2 0xc40f380ed051a 0x29c1c38c2a814f) (w 0xe1c56a40ed8062 0x802053c031014e 0x134076876502f6 0x1dd405382df0efe)) (w 0x29e0e58556809b 0x87c3148185023d 0xa7413282610432 0x3b61f286750536))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,30829600882748225709473831),(1,14832820430),(8,716156462586454049),(9,136903090692231),(11,14161666199),(15,16174817439),(16,1581231),(17,5030574912670249091632906623893639),(18,16174211127),(20,55616823422429918951276679),(24,118210453241889),(35,1941675),(38,968380033361125409),(40,4427750064573091643424),(41,977368538300211232),(43,936862535705043083),(44,64986883959153833083592850),(45,6125881981042533850185471359328303),(49,127008090284239),(53,1121523315238363340),(59,1751943688910684175),(62,9187564032779745616045),(65,23575750664013640577925126),(70,574474001590606476478321647761),(80,1040453024387555530),(83,8486321993912982822954),(85,56826191963904516446953612),(86,292760366876983322),(89,10551893420373096783894),(91,1581239),(93,10588967062402758869018),(95,279800746077596911550144307210),(96,79169199677487),(97,36272128529006406578634801),(98,59489240890702908582974215116556787759),(99,113811735502881),(104,932351236409368715),(111,927828394321248288),(112,3062416251104782549032),(114,7121154867514808877190),(115,1288072926284996619),(116,1040432130981847187),(117,66497856775239131735425170),(118,35665341054693240761212942),(121,118761685672083),(122,869290946961055897),(124,15436791927),(125,172635338432543),(127,1121523863517569184),(130,96218408771726),(131,777444480587853061658354204678),(134,1441187618040840209),(136,1841989291702673418),(137,118208171581585),(138,5829855739310455914522),(139,126454307012635),(140,684594975874670642),(141,1751930493697449994),(142,856757880895129283776582246419),(144,215426957192791448247777550354),(147,708127697291188007389809016850),(151,8006855315719552426126),(158,69823841881953629843873951),(165,972895730905170071),(166,8523364152535823220878),(167,531472588476776479),(169,788217353950650400),(170,131953073455153),(172,11437526309087280939033),(174,788217356501590155),(175,1121528812326477993),(178,103914251665455),(181,4353787411606687440922),(185,1080969471604416544),(187,117660696444959),(190,824246153520496785),(191,9187564043225642967215),(192,927828394320977935),(193,94016163512346),(195,1441187618644951072),(196,100615985537169),(197,19647258430245742634549270),(199,9187564043225643221160),(200,4353940543891233300497),(203,190221015179295),(204,35665525535644226513223686),(207,134155855347890),(208,13825703983),(209,355820107844550673),(211,7121235942204310143114),(212,940945658153457409727711248441),(220,9150125557393991934007),(223,1072173342223975402092307365911),(224,2213798457623762386966),(225,292764764252397590),(226,1288047087694561294),(227,10551893411576601034759),(228,36272128528982766407548976),(230,19647110820264355939172366),(237,86871821664399),(238,1288072927291629590),(239,105563720744993),(240,869290946692645017),(241,105563720712225),(244,1441187618644795417),(245,105563586428961),(246,83572547919905),(248,968374535870193809),(251,12214788183),(253,66496713050082214595928203),(254,1035946125285310611),(255,270239069534150678),(257,869295894494969993),(260,7600882812768327278739),(261,30830006747149393788796975),(262,299617156988101178947417940001),(265,75264524642091273383444625),(269,1040449725315334286),(270,517290348698303259407778375541522428297268),(274,11806425149670160793647),(275,14462706747891402465286),(276,64874407649294),(277,8523364149786439696522),(278,130868618320258857812967456),(279,1085495068377850032),(280,131955220725802),(283,136901479833747),(284,55315034689386229911437448),(285,19647258394225192691089440),(286,66498004475292510776819745),(288,4353940543891233431584),(289,1040449725315604627),(291,968361341596360737),(292,8855364976076244131872),(293,9150666030035837517881),(294,12416573609),(295,968387732291444871),(298,12618036865563303231567),(299,13825851548),(300,64986551926765506207555719),(301,128102769434758),(302,8892371075658583056529),(308,1121528813870293049),(310,121510196527250),(311,12618117929805699014681),(313,136903627563161),(314,172630640795674),(315,16644882551),(316,1116998272919207993),(317,124523344187269095199424524),(318,101716906614955),(319,58034269161180827448770586),(320,788217906391654539),(321,66497856775239131735359626),(323,208923316682844),(328,950300205453139982),(330,91268995694638),(331,531460493312000031),(332,9187564043223428407471),(335,531486885416665136),(336,136904634196149),(337,87421241901089),(338,864778550032556093),(339,8892371088853662294161),(342,792729752825872427),(343,1035946124077424787),(348,101716906614956),(349,6714907594400322502673),(351,1441218405574377497),(355,1842034374364004401),(356,3763491605097279127583),(357,968380033428308121),(360,33851841631294956146851856),(362,797233352923136033),(364,35665525544655823277645850),(366,531460494184611888),(368,6161933183980342984842),(371,7637740264422146023577),(374,52896408282402276133486730),(377,463918595677175822),(378,72542670448848202592682128),(379,1080969475833340048),(384,157239759601695),(386,1099002568322228371),(388,66497635499878090183688332),(389,1040432131384664214),(392,172627688046623),(393,127243722429311588778786836),(394,136905372393653),(395,1441187618913452080),(396,69823472938063306794852511),(397,13872496543862660726840),(400,1085494517749325969),(403,172627016982570),(404,229255422902332),(407,1044962120432017454),(409,4390617853758443741226),(414,1121528812863619241),(416,111230326025496486014885905),(419,720663361889640494),(421,15436013623),(426,571983612963129057768741535770),(429,118761685950662),(431,1040432130981879955),(432,118207768879242),(434,8486322022506594091054),(435,968361891486474385),(437,136354006147224),(439,1657386792527921200),(441,65289927174381174294454407),(442,7600770171092072611854),(443,1121522765482598606),(445,1085468127255666827),(446,208914994790460),(447,869295893890867246),(448,1121528813870252205),(452,869282144558899217),(458,1121528813870047413),(459,9150449855604658192552),(463,1080907895396565040),(467,172626681348127),(474,64875212980271),(484,1657386792259289136),(485,531442350296317966),(486,1441187618913386528),(487,531455546046693398),(488,35666521781438991236120607),(490,3383414),(493,545000433883217976),(498,3539062),(499,36271648864107700828045351),(505,537328847096122236276697055372),(509,66498484113164672034906260),(516,1085494516138827951),(518,69521130766659260983132294),(523,995414828620832910),(524,864721367105486873),(527,3440758),(528,1085473624679514269),(529,3407990),(534,132506654998729),(536,3506294),(542,1121528811319795872),(544,113813212414094),(547,968387731620216967),(549,105565801316529),(551,75264524642109967228846253),(553,132506722107533),(557,183623811194950),(569,3473526),(570,531442350296350742),(572,113257617260570),(574,3099417838839076028432),(578,116562259992721),(584,8523224525002308313241),(587,113812742430862),(591,118211795427475),(597,463901001343385614),(600,88521357631504),(602,531472590289027094),(607,8154420235271450837128),(608,7248363549),(609,73752592532275843088703636),(611,1062178850905948235338357096462),(615,12618104419557713690646),(616,72845418403579824480551057),(622,7933045819780329840787),(630,19647258394225192691040270),(631,118211393020051),(635,9187564043224032452788),(638,136904365760693),(639,136903761952921),(640,11142914389993918423054),(641,136355885293748),(642,4353724368360273346585),(647,190221686226970),(648,190221015138330),(653,1441218405574565920),(655,1445698914249605151),(657,299615645461887276137289482254),(658,1360213534994464815),(659,376370346118227025904720535584),(660,100949106358957323512569887),(662,360331403046674449),(667,8855432564711244300430),(668,932341891634405515),(670,4169432591649756012561),(671,64875212980250),(672,1040432681274695731),(673,72845455256526777952116872),(674,64876555395142),(683,531451147463245862),(684,8486470661088258408595),(685,98967926202513),(687,62481180028242346940089191546374070305),(689,35665709967053417676546074),(692,1581110),(693,55617339503370884081778719),(694,531460494184546336),(702,463901001410535438),(706,64875212914714),(708,545000433077911608),(711,1080994213435416718),(715,129361814882671981649723418),(716,64873333776406),(717,34156139261156903793131568),(718,64877360726042),(721,1017930627868450997),(723,531460493916110880),(726,1072111387911702669827462397966),(729,3984938116670512775182),(734,463919145969901590),(735,64877763313706),(740,105563586494497),(744,56630687957071),(754,475417035532276995045563179055),(757,531441800204959758),(758,55617339742061663258664986),(761,34156139261156903793066016),(762,486439341653360672),(770,64878971592796),(771,64874541867034),(772,64873333776398),(773,64875212955674),(774,35737819283503),(775,118211393167510),(776,2398346971950981840922),(777,7637816825065451446305),(781,544997684231733304),(782,788217356501565579),(783,96722588789153246367678496),(784,213856219643910),(785,8486466158039661658246),(786,216055242899462),(787,118211594018951),(788,213308745809960),(789,222652312666118),(790,224851335921670),(791,224853617901608),(794,14021083914126541160512),(795,3514655),(796,3547451),(797,34156139369243294849949728),(798,1080977172481105962),(800,12886179901),(801,64878770094140),(802,62568995426430379329896481),(804,64987289796530653948436616),(805,369335853522346006),(806,747778050492341194612722188326),(807,3383583),(811,1121530462063755417),(812,932353986262253710),(813,824246153520504977),(814,932341340871843987),(815,3187043),(816,788217906391629963),(817,8486326528306452881555),(818,199018853187631),(819,788217356233130129),(821,190221686267930),(823,66498410321676530493775905),(826,3547439),(828,2103172046823602085906),(830,113260301246479),(831,7637776293219164954769),(836,202317723664464),(837,3547447),(838,9187577558973267247304),(839,1823983689688825871),(843,1121514516997619865),(850,3547457),(851,175926222979120),(852,3210107309380807507974),(853,10551929453568162258970),(854,132506722214096),(855,414374598575120406),(856,224306009833544),(859,64875548524586),(860,3481935),(861,3514703),(864,508957340729835546),(868,3383639),(870,3514711),(876,3514715),(878,716158662213771398),(882,27381252195),(883,1966189),(884,3449191),(888,896308694488260742),(889,2974017),(890,486432193686921230),(892,8486470663288824971398),(895,1117024664419229808),(899,58032793164960197284978714),(904,16644579447),(906,1117012018828288152),(910,199019188576303),(917,64878971592764),(921,64878769995824),(926,1121528813870227632),(929,15436529783),(933,1116992773347090489),(935,788222854126764065),(939,455612715245090992391564951686),(947,1035945575932190859),(949,9150620974244126269501),(950,100617327837352),(958,14832836817),(963,126458199982199),(965,7674566190327541407759),(978,132506721951920),(980,136353804632183),(985,136354878374007),(987,95667176218673),(988,869291496448450713),(989,1288116360148541472),(992,118210990121095),(993,720663362091008139),(994,136354877808745),(995,7084382987553988771984),(997,157232310509590),(998,932351236409311377),(999,71334740861516985543000203),(1000,824246153520562329),(1001,119311441690777),(1002,3383599),(1003,13872496542763753201752),(1007,3383611),(1009,113811735830663),(1010,114363102224523),(1013,486429445713158170),(1014,64878770192464),(1016,3547423),(1020,14206428078128464511811598),(1021,175926222979104),(1022,968386083359498375),(1023,136354878636151),(1024,157232310509582),(1026,166029477404686),(1027,105563720646689),(1028,968374535870169230),(1031,788217906391597191),(1032,1121523313090437255),(1033,136355885252793),(1035,13577348635934796931113),(1037,788217906391621767),(1038,1085463729074856075),(1040,2629947),(1042,1121528814205984944),(1043,968361891486441614),(1044,932341340871843994),(1046,65289927079803932852248712),(1048,3449143),(1052,3416379),(1053,1035946125620854931),(1055,869295895233167516),(1056,1121530461929537689),(1057,4462667441652123926058495919726737),(1058,1040449725382910154),(1059,3481903),(1062,113810124955694),(1064,105563317993505),(1068,7121253956603356496011),(1069,118211795427478),(1070,1040432131183337622),(1071,3416445),(1072,1040432681274695830),(1073,136343804387383),(1074,136352328237113),(1075,16643973207),(1076,16644751479),(1077,932333094467510411),(1080,12214788199),(1081,720663362091032723),(1083,932341340804694166),(1085,16643973175),(1086,16644489335),(1089,3383631),(1090,3416411),(1094,87421711753363),(1095,86871888756769),(1097,1040432130981970062),(1098,1992482575180009390086),(1100,13208413754460270542886),(1101,8892118868581690892434),(1104,9150602993386829324466),(1108,3481969),(1109,1278045),(1110,131955691233424),(1112,968391031765778567),(1113,8486434619096563007647),(1117,788217356300263559),(1118,132506721845420),(1120,65289669010057027776749704),(1121,1085481321395208337),(1125,96217938935951),(1127,1918659564040838266886),(1128,166029410222094),(1129,1360143716006101039),(1131,8523413693231168536710),(1134,936862532618076299),(1135,936862533691949198),(1139,614088082958464154510321664167),(1140,824250002012627091),(1141,13577348635934797389872),(1143,4462655056206179551408873255616652),(1144,932333094467453063),(1148,10470252679),(1149,3416427),(1151,11437733491712637460502),(1152,208914793332796),(1153,109413756493959),(1154,972895730905194646),(1156,8486326530506415587462),(1157,1040449725315760270),(1158,114363102093451),(1160,66800678634040638034854036),(1161,932353985255563403),(1162,936862535503896711),(1163,8892118861434395500689),(1164,9150670557827942711496),(1168,106115020226720),(1169,2029371555880986820614),(1170,136355885252797),(1173,87421711687819),(1177,132505178595344),(1180,7637740264971633303691),(1182,64875548508192),(1183,157783945461786),(1186,270242369075625998),(1187,1121528813870252208),(1188,869298094524833945),(1190,1040449725517127830),(1200,8486475169637500305608),(1202,8486466158589753508040),(1204,1040449725382910156),(1206,8560329705974331482318),(1207,1121530463808970968),(1209,1080992019110232231),(1211,74961333870937287085834423),(1212,11437373169657520209951),(1216,1121528814205984976),(1217,10551893412126692425745),(1220,132506722107596),(1222,1121528813870317781),(1224,869291496716894365),(1227,1121528812594897041),(1228,968361891486376071),(1230,101167351980179),(1231,1121528813870358736),(1232,968370137823649937),(1233,4353940543891501867040),(1234,118761685508243),(1236,1499200),(1238,292764764252397582),(1239,932333094467477639),(1241,932345738918355079),(1244,544757697290793403921059741836),(1246,972895731106177177),(1248,1085473625686147217),(1251,3763581694684496027666),(1252,972895730301067417),(1257,75264524642109967430238414),(1260,96768432914478),(1263,9187564043226314096814),(1266,1121528814004502732),(1267,136903762043084),(1270,1121523865061171353),(1271,69521130766646066038259846),(1272,175926222913568),(1277,132506655072457),(1278,614090803521092524011852144687),(1281,195166803951656),(1283,932333094467485841),(1287,121509928083591),(1288,96768164479022),(1289,932332544376094855),(1293,121510599155912),(1294,127006881923177),(1295,114363102478351),(1297,132506722107595),(1300,132505379938511),(1301,1121528812595175628),(1302,118761685434515),(1305,941366125936386095),(1306,968374537145409671),(1309,828762948696793241),(1310,16174932169),(1311,118761685377159),(1312,7379494858986439647366),(1314,8486322025807343861928),(1315,1040449725315375251),(1319,87420973490319),(1321,716156463458951214),(1325,824246703410585742),(1329,1277979),(1330,972895730905047175),(1334,7711671376794841366666),(1337,87421711769734),(1340,1747432393037717551),(1343,1085463728873414798),(1349,96218408665226),(1351,1085463728604979342),(1353,869291496448458905),(1354,106114483200145),(1357,106115557032093),(1364,106115288629401),(1365,1288047087694594062),(1366,127008760971369),(1371,963857191877664907),(1372,69823804979453883109982342),(1374,55617118610871343442477204),(1380,9187577558973266985127),(1381,65289410557456870878118033),(1383,132505379938449),(1384,1121523315976298665),(1385,111611034689682),(1392,851277098341736614),(1394,117657945710681),(1395,136349643120727),(1396,968375087236645023),(1398,136353804386393),(1400,96768768655499),(1402,132504104632497),(1404,968361341193633926),(1406,136905372336297),(1409,65288783476248604570755208),(1410,7600878300365559554063),(1411,119311374590104),(1413,15906463915),(1417,824246703410618515),(1421,69521130766659259036942470),(1424,824257699667894444),(1426,828762947488833683),(1428,824246703410593945),(1430,6789226074074862731402),(1431,6789226065828525613194),(1433,113811198722191),(1434,62871780292669494613074056),(1441,113812742193290),(1444,1040432681274720431),(1447,136901614297260),(1449,1687627),(1452,75264524642109967228846280),(1453,711647909183348768),(1456,369335853522345998),(1457,11437373169657520111647),(1459,869298093987987513),(1460,869298093987979409),(1461,10551749296938616569873),(1463,1441257444344266784),(1466,9187311814154826997899),(1468,1080969473349263407),(1470,869298093920878737),(1472,4464648029931053645871),(1473,8744693534779314937998),(1483,1040445877024596103),(1489,1121530463808970936),(1496,531460494184611872),(1498,106115020071065),(1503,183623811194894),(1504,66498926925102680015872140),(1505,118209782390937),(1506,136904768463029),(1511,9187564032779745624237),(1513,172627352502319),(1514,72845455256526777952116878),(1515,1040432681274704047),(1519,103916131229862),(1522,190221015179290),(1526,1121528813870096557),(1528,1121528812259319953),(1529,824254950418817166),(1534,27918860406),(1535,136350113390711),(1536,1121528813870317752),(1537,10604470407),(1538,72845418363038630533013646),(1539,66498483964537087903039633),(1541,4787193422950786419168146399404172),(1545,136903694655641),(1550,172626681389087),(1551,1085495066498539680),(1553,869298093987930257),(1555,71334740848004539675189385),(1556,927820695659216943),(1563,131955220938833),(1564,58034933307062961994530849),(1569,1085481873164558512),(1570,3763379011257297526798),(1591,824246703410520199),(1593,8523364149783822516363),(1595,932332544376094859)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2399673 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47e10d812f00c5 0x1344478bb50061 0x2aa40148214825f 0x1d3c3ab4029826e) (w 0x4b4072416183b2 0x396026888f0062 0x5ee447838d1535 0x39402681610061)) (q (w 0x5b412983d882c3 0x1bc426e4185871a 0x61410a80610c92 0x300c072800b01e2) (w 0x7640d781b5007e 0x4bc026888f0062 0x2a6c1c68202807f 0xc4026888f007e))) (q (q (w 0x5ec0b6406183b2 0xeec01480e500c2 0x223c01881d9007e 0x138201fc12f009a) (w 0x2012030c4f90836 0x28403280a500b6 0xf9433a80030a6e 0x1dfc11787af0bb2)) (q (w 0x58448884fb1436 0xbc1c6825302e2 0x1e240ec825b00c2 0xfc0268031016e) (w 0x3bc0cf402f81ca 0x2434233800b09a6 0x204c50d877d0142 0x6ac25f839109f2)))) (q (q (q (w 0xfc0b787d308a2 0xbc0b6817b111e 0x764018804d01ca 0x1382017c03f0006) (w 0x4dc2018a0f0fa6 0xc401f802f0006 0x2bd45498214805f 0x2644097803103b2)) (q (w 0x223c0978af503b2 0x5412d403f809a 0x27b402c817509c2 0x3f40ec84fb0722) (w 0x1344478031005e 0xc409b80e4802b 0x171c1d9831280b3 0x3b420f835d05f6))) (q (q (w 0x252202dc5d90eea 0x223c09782150776 0x16a030c031009a 0xad43ba874100da) (w 0x2dc3c483e10f5e 0x13401780f7002a 0xc403081e10efe 0x28fc005405b83b2)) (q (w 0x1cca030caf10562 0x1ebc2ec80f50f6e 0x1eb405b8789002a 0xfc097838d042a) (w 0xc402d804d111e 0x1dfc16a8060802b 0x100c3d5823f0afa 0x30dc05a80b900c6))))) (q (q (q (q (w 0x13843a080b70f12 0x4bc07e838d042a 0x5a4026888f007e 0x164018802f00b6) (w 0xe3455e4015802a 0x2c07182150f72 0x2664165802f808a 0x68201fc133104e)) (q (w 0x209c049803f152a 0xfe09986670efe 0x5a41fd88ab0b39 0x66a026c20f05ea) (w 0x1c0bc804d0842 0xfc001801b0ffa 0x4cc47882cb008a 0x21ec3138495013a))) (q (q (w 0x1364138a3f09f6 0x2aa408581a51291 0xb2c003804d0052 0x209a014c13310b6) (w 0xa409982cb005e 0x2dc3c48031002a 0x2b841ef402f83b2 0x151c09e80a905a6)) (q (w 0x13ec28188a1033e 0x3bc4d2883f09c6 0xbc005888d0946 0x2dc3c4803f0052) (w 0xb2c0ec8827008a 0xc400a813310b6 0x13e40088a408053 0xf74191817102da)))) (q (q (q (w 0x4cc0ec88271242 0xc41c38211002a 0xb044a240118052 0x1943a087930762) (w 0x206c3bf81d102f2 0x44045814303b2 0x35422680cc802b 0x76400a81d48053)) (q (w 0x266442840158286 0x5600a801103b2 0xfbc10a83ff1181 0x33a017c05f00ba) (w 0x201c0ec8027147e 0x440f180150022 0x440f14031802a 0xba026c015007f))) (q (q (w 0xdcc0ba816f0206 0x13409b8807004e 0x5400881d90062 0xbe00a801103be) (w 0x8e412c83970369 0x150c17782150202 0x9c06b84fb026e 0x77c3e9805f03b2)) (q (w 0x4400a802f100e 0x115414485908063 0x1400180310872 0x9c067808f01ae) (w 0x77c3e9805f03b2 0x540178011100e 0xbe00a801103c6 0x54018c011100d)))))) (q (q (q (q (q (w 0x13401381e2809b 0xaca013c0150022 0xa0a026c2b104fa 0x854142844d000a) (w 0xa41b9817504a2 0x40c51f87c107de 0x78c013813702de 0x44403802f03be)) (q (w 0x1214001801503b2 0x76409b816f0206 0x201c0ef81e3004e 0x1660178011002a) (w 0x5b40d28309033d 0x78c00381d91206 0xc7415c405b83be 0x134c014828500b6))) (q (q (w 0x9c0ec801b080e 0x1f4c226877d026e 0xbc40381e300b2 0x1e4a00dc011002a) (w 0x175430d829f078e 0x1394238805b8aaa 0x2b3c3d684fb0f5e 0x201c0f1805909ea)) (q (w 0x1860088015005e 0x15342978b530b65 0x83c03280190ae6 0x160422583bd0052) (w 0x7640ce81ad0202 0x10740ef802708e2 0x12143cd844d09f6 0x201c27a8acf0f5a)))) (q (q (q (w 0x1df403087ab000a 0x1f4c00d8007005e 0x4400a81e300b2 0x16427a84fb124a) (w 0xa0c008801503c6 0x1643be87d3089a 0x5401781e303be 0x5600881d9000a)) (q (w 0x7ec0d881010895 0x239c592401980aa 0x4cc151401b91d2 0x6c43e860a804f) (w 0x3bc0bc883b09c6 0x24c4de84fb01e2 0x1e4c3b283af004e 0x1dfc0ec819b01e2))) (q (q (w 0x172409981eb0cce 0x4cc0ec81d10022 0x75200dc0110b92 0x7ac099801b010a) (w 0x6e00881d90b92 0xd9a013c34b014d 0x2a014c01b03b2 0x7643e18015048e)) (q (w 0xa400888510266 0xb0c306401b8036 0xbe0cb87748053 0x16622d86b5110a) (w 0x6c1f8879b08e2 0x178c1be4061892a 0xec43d685810d12 0x220c42f87010f5e))))) (q (q (q (q (w 0x11c422d85450d6a 0x13d456783f10f36 0x18426f84fb100e 0x6c00881e30272) (w 0x1ebc2ec854480c3 0x1e6c0f1847109f6 0x248a045c01107e2 0x98c0e3859b059a)) (q (w 0x1dd437387ad0662 0x941d883a3074a 0x14244808778811f 0x2c019808f031a) (w 0x217c26f810f025a 0x9424a87f10c72 0x151402c86bd0d6a 0x11c41d8808b08b6))) (q (q (w 0x6c008879b03c6 0x1843c4801507e2 0x1c0438f821c80b3 0x8342e385c50d36) (w 0xd8c2ec83db07aa 0x78c27d87af09ca 0x2bc2030c3b10022 0x1dfc18582350ab6)) (q (w 0x16043ba818d0fd6 0x54251800b085e 0x1843c48011100e 0xec43d6805b0f56) (w 0x78c27d87af09ca 0x2b3c23884e30022 0x1f4c21d84f5100e 0x30e202dc01103c6)))) (q (q (q (w 0xea40ed82dd056a 0x3ac0d683630bb2 0x4e4096815b0f12 0x77c0ec805b02c6) (w 0x13ec3d780590f36 0x78c3e9844d0efa 0x2b3a02dc0110036 0x186008880706b6)) (q (w 0x89415a82a90efd 0xea40ed804b05ba 0xf5434d80eb035a 0xeb410f89228117) (w 0xa7c18b877f048a 0x23e01982b50ab6 0x23c0668065177d 0x1eb4045810102ae))) (q (q (w 0x77c02a81e303b2 0x1aec1ea869b100e 0xd0c10b83cf0862 0x1e2408787af06c6) (w 0x1e6c23883e50d16 0x3245ba8b028117 0x5e45f2408f8ab6 0x23c0668157035a)) (q (w 0x1e6c0f181d9010e 0x23e40381df00aa 0x23c3bf81dd0ee9 0x10c431b86d90116) (w 0x1840f189c90f36 0x138408780150016 0x16c26d826d092a 0x22e02c80110036))))))) (q (q (q (q (q (q (w 0x1a6c35383310621 0x194432782c31072 0xb3431440a583ba 0xe7c3108263014f) (w 0xe9419882fb05fa 0x1fc431c81c70622 0x2943bf808f0db6 0xec43ba818d0f5a)) (q (w 0x9b404585d90f5e 0x27243c4879b08e2 0x2c030803303c6 0x1254270810f002a) (w 0x4400d805b09b6 0x4b4270406180b2 0x78c02c805b00c2 0x443c980110036))) (q (q (w 0x16e008879280b3 0x17743c4813910b5 0x22e2e5819e80c3 0xc4417c808f893a) (w 0x1eac0308bfd1072 0x29600881e300c6 0x85c278840f1131 0x97c16382a90da2)) (q (w 0x14fc2c28589061e 0x25415a83c5078e 0x1f143bf83c90abe 0x1ba405287af13fa) (w 0xf5420f87010e26 0x1843ba87ad031a 0x129c03187ab00b6 0x120424384850fa6)))) (q (q (q (w 0x13140f1880702a2 0x164238801b0022 0x16e04a877e80b3 0x25448c8b0b14fd) (w 0xc404a88de80c3 0x226410b80590036 0x11b41f880610f5a 0x107c374809508d6)) (q (w 0x1ebc2ea80590062 0x2422030c01b0f56 0x3143c440a581e6 0x15c42d587ad014a) (w 0x5c401580bd06ae 0x191409680fd105a 0x1a2c0ef801503b2 0xc420f86e907ca))) (q (q (w 0x443d587af0baa 0x4b451640a58efe 0x242407d87748153 0xad446987890272) (w 0x2a4005805501a6 0x19d4030877f014a 0x7645fe83e51072 0x77c02c8031002a)) (q (w 0x6c3d587af0baa 0x192400540618022 0x1841f4802d166a 0x5400881d903be) (w 0x18600d80590062 0x15c052c4ef0015 0x13d41f780590062 0x6c030801509f2))))) (q (q (q (q (w 0x234c3c588d0816b 0x19d405a87890442 0x17540ec877f07ca 0x13d41f7805f0f56) (w 0x77c02c803109f2 0x6c03080110f5e 0x8541928304816b 0x14cc01582d50506)) (q (w 0x25406780d3082e 0x76402b800b016a 0x13d41f7805f002a 0x77c02c803109f2) (w 0x78c00d801100c2 0xfa018c01b0022 0x4b441d403f8036 0x10c436c802e80c3))) (q (q (w 0xbe3d787ab0baa 0x35c06781db0031 0x1384205841b016b 0x1be424a802e8173) (w 0x6c00a80310f36 0x1942be877e805f 0x35c06782b50ab6 0x2f602a810102ae)) (q (w 0x10c436c849517c9 0x3163d787ab0baa 0xb4062816312c1 0x6b40bc81db019e) (w 0xbc09c8789017a 0x1e6c3d5800b00aa 0x16400a81d9100e 0xc00d801103be)))) (q (q (q (w 0xbe018803f00c2 0x1804302838510e1 0x1a343d6856f0b86 0xac0168215180a) (w 0x78c0ec8089166a 0x144c3d5880703be 0xc4054800a8063 0x13ec00a80031826)) (q (w 0x301a018c01103c6 0x127c26f83ef01e2 0xfba01fc12d01fa 0x2b4c1448103184e) (w 0x112c00c8215036a 0x2cd4069802b005a 0x764005864500aa 0x6640381df03c6))) (q (q (w 0x18609681fd007d 0x7ec22581db01a5 0x1e22054c05501d6 0x2e40ec8139017a) (w 0x2c00c80550152 0x540188c1300c2 0x13ec3d5880703be 0x6c0ec805903c6)) (q (w 0x2d200cc02f0022 0x284001402f80aa 0x127c1f784430063 0x13e456540618032) (w 0x15dc25489c68143 0x1b6447d850f0a22 0x1e242ec843117fa 0x15fc3f5877f01d2)))))) (q (q (q (q (q (w 0x14d421c842f08aa 0x1e6c0bc80d90012 0x13ec52383a90f5e 0x17c01f81ad036a) (w 0x131405083ef00c2 0x4b402c801103b2 0x201c07e8019093e 0x440ef801b0022)) (q (w 0x18c001403f8036 0x130c1ad40618032 0x2a6171877e8143 0x15fc2c780b58fd6) (w 0x5c405083ef08aa 0x8542178325063a 0x34c015802d050a 0x5e40ed83a9019e))) (q (q (w 0x7640d6866f01d6 0x64031879b00b2 0x5401f800b00aa 0x4400d880703be) (w 0x55c01740a180c2 0xfc005805903b2 0x2840308807002a 0xbe00d801103be)) (q (w 0xac06b825102e9 0xa343e780d28173 0xfbc05c82150896 0x76401784e107fa) (w 0x2c02a801900b2 0x1844038015007e 0x77c05081030202 0x302a017c01b0022)))) (q (q (q (w 0xb410a83ef0512 0x76c06780d30056 0x404081802f047a 0x2c02a80610142) (w 0x440ec81df100e 0xfc02c801b002a 0x6d40ed83f28057 0x201c0ef81d9047a)) (q (w 0xb450d8030805b 0x15427c801900b2 0x77c00a803f0016 0x4400d802b100e) (w 0x15fc15a86f4805b 0x1dfc00184551086 0x12404381db0f36 0xfbc02c80650c8a))) (q (q (w 0x2c02a84f509f2 0x201c0ef8015007e 0xbe008801b0056 0x10bc2bf80b50b21) (w 0x7ec337817908aa 0x201c0ef80550006 0x59c14280110f36 0xbc0a680cf01a6)) (q (w 0xfbc02a802d0752 0x13e40ef88070016 0x76401f802b09ea 0x16400d80150022) (w 0x4400d81e30032 0x4633e83748007 0x145cb840514d9 0x85c50e8588802b))))) (q (q (q (q (w 0xec01e85be8033 0xae16b877e8037 0x2f02016c3b10a09 0x265c5f6898d096e) (w 0x57c3bf402f80ba 0xee0c680ac8063 0xa1a01ec1f70f45 0x134430403f9156)) (q (w 0xec42ef80508093 0x1663c987890f5a 0x1242028c3b100a1 0xe145eb405d870a) (w 0x28606181c880c3 0x99c1f282b70459 0x182a05ac3b1127a 0xc2c02440b98762))) (q (q (w 0x43c1aa4049846a 0x30e1b881e8817b 0x2aac08780650091 0x316218863708ea) (w 0x1d02064c3571359 0x324032806f151e 0x21f411a89a90812 0x324164877e8193)) (q (w 0x1fea064c535004a 0x634062879310ca 0x33606483e50d4a 0x3343bf818d02d5) (w 0x89c1a140c98192 0x219431283b105ba 0x17ac0e380750f26 0x1a2c0c687890246)))) (q (q (q (w 0x2ff4442811d07ca 0x175c21886cd0c6e 0x33600187a30f5e 0x26a415583b10305) (w 0xa4c17180cd046a 0x175c0c688070a6a 0xc3d181b70f5e 0x33c383877e819f)) (q (w 0x1e8c3d7818d0bae 0x1502064c0c90006 0x20e40e1831106ae 0xec405e87cb0ca2) (w 0xa5c3bf80bd831a 0xbfc347867a819f 0x35e064879a81ab 0x2c04d84971125))) (q (q (w 0xa444bb409b8fc6 0xfa41f6842b00ca 0x10044b4884508da 0x121c5198b5a81c7) (w 0x1dfc3c981b701c6 0x35c20082430136 0x1e4c43480ce81cb 0xd844a640e581ca)) (q (w 0x10ac0328b61092a 0x2114236836b086a 0x3a6200806312d2 0x9e44a6810f0385) (w 0x11fc51487d3093a 0x35c3c9806301d2 0x48c0e140d781ca 0x1e4c3d7878906c6)))))))) (q (q (q (q (q (q (q (w 0x35e06b80e50f46 0x26e20082430135 0x1dfc00188690171 0x201c153818d01cb) (w 0x32406b879b036e 0x2f5426840e98f26 0x394075c09505c6 0x3a40ef848703b2)) (q (w 0x201c064879b031a 0x3aa064c0d7036e 0x3243c940d7890e 0x5ac062877e8193) (w 0x3a603187a2818b 0x3ae3048065023d 0x1dfa076c0c90f59 0xec430f40ef8092))) (q (q (w 0x36c44a40f18d36 0xb0c0398c1d1702 0x3408780490efe 0x1f7c40087cb00ca) (w 0xcac3d780f10c9e 0x63406240f190fa 0x29a062c79b01e2 0x169c08d83ad0756)) (q (w 0x1d443287891762 0x31407886090b32 0x1d92053c79b01da 0xebc56980430366) (w 0x1844485822b0752 0x311413384bb00ca 0xb0c3be8b5b090a 0x90c04d80e30efe)))) (q (q (q (w 0x175c3d180630802 0x6dc3d6818d0f5e 0x29c19580c90a6a 0x240a440c5819e) (w 0x5410d811f0456 0x31443e4015812a 0x38e075874a819f 0x1dfc00a81910e81)) (q (w 0x6dc20080e30482 0x1e8c0a78788802b 0x31405380ed002a 0x21a200ac793019e) (w 0x4040fd40a78006 0x2a2c449855b0096 0x131c11a80650562 0x1c1c0cb85130efe))) (q (q (w 0x78c4038479085e 0xc3d181b70f36 0x31621886d9031a 0x15455b8bdf0155) (w 0x224c024855b0096 0x12611a82b11516 0x6dc0ef80a70189 0x7740664055802a)) (q (w 0x1e8c3c481230f36 0xc3d483e50fe2 0x15600a80550a6a 0x11f2024c0950091) (w 0xa7c2c184e909ce 0x42ae88170b12 0x158c1e183ad0756 0xb0c13386070c16))))) (q (q (q (q (w 0xf5438080490efe 0x201c3d6818d10d2 0x76406485350f5e 0x6dc0ef80030f46) (w 0xcac22b801503ca 0xcc545400180aa 0x29e03282930106 0x1cc10c83ad1245)) (q (w 0x3c053877f044a 0x1a2c17e8b63042e 0x17ac1f283cf0d4a 0x7943d6818d10ca) (w 0x1e8c3c481230f52 0x15422b80010006 0x63c980150192 0x56449804f1515))) (q (q (w 0x6e202ac39d0689 0x1dfa053c24b06c6 0xc0c02640ab855a 0x51c1198a3506a6) (w 0x3261ab85ec818b 0x33624d862d0d8d 0x19e2067c7e30efd 0xe943fd89f101b6)) (q (w 0x193c41c869b0622 0x38e0c683b10ca2 0x1eac2ea80c91761 0x40c687af0762) (w 0x3409380828193 0x182c16c80db006e 0x11d429f85851556 0x9e40a8818d0576)))) (q (q (q (w 0x18dc26283b10ff6 0x1ecc1ea869b0862 0x1e2201bc0c90002 0xdc3d1818d0d56) (w 0x3243d984310c6e 0x24141f740378002 0xdc3c940838fa6 0x16f427486a8806f)) (q (w 0xbcc0de807b00ea 0x32600187a30a22 0x95425a84e90241 0x145c28a80c90a0e) (w 0x1b6431b86cd023a 0xc3d183f50862 0x392064c79b08f2 0xec42c2825f1186))) (q (q (w 0x1eac3d780c9100e 0x39600187ff036e 0x186c30183c711d5 0x11f43f640eb8fae) (w 0x145c28a80eb09d2 0x1eb42aa83b10c86 0x1c4c064845701ca 0x1ffc3d183d50e02)) (q (w 0x43d581e50006 0x1e4c01b818d0f5e 0x30040bf87c68003 0x25b422789d3128e) (w 0xcf40c740378ac2 0x22ac32083288193 0xc7c35381b50d3a 0x17345e285fb06ae)))))) (q (q (q (q (q (w 0x26e40af825681cb 0x81407284f7042a 0xad4229899f0702 0xfb44c0857f128e) (w 0x17ea072c5611312 0x2d62075c5cd0716 0x8541c98ba30b5e 0x32407284fb01d6)) (q (w 0x15840db8381085a 0x11c406f40c98002 0x2c12064c1b70192 0x6cc0bc81cd004a) (w 0x1ab422981a10b4e 0x2f142fd8357063e 0x8543bf83950b9a 0x251c19082b505c6))) (q (q (w 0x42b081b70702 0x2d3c01e40df8192 0xd5c15a82e90b4e 0x6cc0bc8010807b) (w 0x234147877f0342 0x84c41288bd0f4a 0x12dc25d85fb007a 0x122c2e5898d09e6)) (q (w 0x32406f8471159e 0x4600081b70ac2 0x2f430f851f0efd 0x443cd87ad0762) (w 0x1f2c05d8598807b 0x1fec4108310811b 0x23402883350672 0xf40c687ad0f12)))) (q (q (q (w 0x4600085e10022 0x57c01ec9970429 0x57c03e8214811b 0x20ea03ecacf062a) (w 0x11dc29640bb827e 0x15ac31782d10d62 0xdb428b851504c6 0x1abc0e0835706d2)) (q (w 0x1d0205ec3b10386 0x2f4071898300fa 0xcac14982730ea6 0x7fa03ec595031a) (w 0x1dfc3dd826701c6 0x6dc1bb83b100fa 0x16a203ec79b0656 0xb8c53f8047808e))) (q (q (w 0x1bc3bf84710e82 0xbcc38385d100ca 0x403e87a30bb6 0x2d4c0c6879b0f56) (w 0xc4416680e080df 0xd5c13188390ad6 0x70c0e0864b0ca2 0x1f61d8832b0f96)) (q (w 0x1ec0cb80dd0199 0x165c40080e70db2 0x145403e810f01c6 0x131419583b10d82) (w 0x2fa03dcb530f36 0xbcc2e883d100ea 0x1ec3d185db07ea 0x6345a9806f0f5a))))) (q (q (q (q (w 0x1be00887ab0f36 0x1d408d81bf0ff5 0xf942cc86090d36 0x1e6c0c6878907aa) (w 0x46008806f0e86 0x195a037c93f1555 0xb8c10940758b86 0x20e419b83a680f7)) (q (w 0x1fc13386510ff2 0x843bf407d8166 0x1f63cd807d0167 0x234433986370f75) (w 0x1e6c05981b700fe 0x2ca03ec07d0676 0x10c431b81b70f76 0x2dc3c4807d0f36))) (q (q (w 0x1fe373866480fb 0x48c3d183010435 0x1ea42cc40bd821e 0x3262e58840817f) (w 0x1e8c09180b7017d 0x19430440bf8ad2 0x2fc2cc810f0436 0x1b9205fc71100fa)) (q (w 0x33613385bf0c5a 0x10c41e586370179 0x307419b88d0817b 0x20e442380210efe) (w 0x2f440086510caa 0x1004035844100ca 0x1f405f81770ad2 0x1b8c298807e80fb)))) (q (q (q (w 0x14d430382fd0d1e 0x48c2f5842311f6 0x1e8c3c4818d0bbe 0x1f405b877f0006) (w 0x24cc23540bd8042 0x1b417e80cd0856 0x181c032807900e6 0x48c2ef85350bd6)) (q (w 0x1e2400187a3031a 0x1f43bf80bd016e 0x6041d489c080db 0x1b40c685eb0c16) (w 0x48c2ef81d9036e 0xc3d180b70f12 0x843bf80bd00fa 0xad45b3834280db))) (q (q (w 0x12aa039c8d30442 0x48c0dd822100aa 0x2aaa02ac0030f46 0x18dc06d830d01aa) (w 0x10c4303860b08ea 0x1d0415a8c2280f3 0x182c5b588d30752 0x4543bf86370cea)) (q (w 0x6dc010843107ca 0x1eac05b87890e86 0x161203ec18d00da 0x99c02a80730752) (w 0xf943bf88310cea 0x1e1c0ec8021083e 0x1e2400187a30246 0x1b403e87ab016e))))))) (q (q (q (q (q (q (w 0x1f4c0a5808280db 0x18fa03ec3ef07ee 0x34040c0810c4a 0x25416f81a6801b) (w 0x5e450387748107 0xc7442c40bd80da 0x2540418b7d049a 0x1dd2041c77f06fe)) (q (w 0x9d4501409580da 0xe42df857b0a62 0x155c00780810432 0x2da403982b5100a) (w 0x182c17d82fd0752 0x1f3408782670c0e 0x115c0368083012a 0xf9431c868b0cea))) (q (q (w 0x2f4057842311f6 0x19741708104801f 0x149201cc8290146 0xe2039c01f02aa) (w 0x12e41488b30096 0x2dc02580730efd 0x138a025c3e50cea 0x4f4257891315f2)) (q (w 0x18c200824f1572 0x5941ef4073816e 0x155c03282b503a6 0x99c1f2867511a2) (w 0xdbc10b8aac8103 0x1fc0aa80810a5e 0x7c373877f0f5a 0x1c0404a804b0042)))) (q (q (q (w 0x3c21188fb07aa 0x25418c8072801f 0x1e8c035806307da 0x3c1a5887b0bbe) (w 0x852007c0b70f12 0x10f42b08c1f01fe 0x6841b387a28097 0xe2413387410c7a)) (q (w 0x1dd4010879b0efe 0x3e007806d016e 0x1dd2035c2210101 0x3c00fc06d003e) (w 0x1c429d829c801f 0x233a039c53d058a 0x86417d82fd04f6 0xed4058806900ce))) (q (q (w 0xf5411487330aae 0x14c074406784ce 0xedc61480670bbe 0x1d9413380270dce) (w 0x7cc3bf81550e82 0x1dd43d6802103f2 0x7c007806d016e 0x8608b866a801f)) (q (w 0x1dfa013c5530b11 0x2743bf40538466 0x1a6159877e80cf 0x1dfa036c2350efd) (w 0x2443bf4083812e 0x21e043877e8123 0x1dfa04bc2db0efd 0xa4c484409d84d6))))) (q (q (q (q (w 0x2c640d877e8147 0x1dfa05ec89b0efd 0x2ccc3bf40bf95e2 0x35643b877e819b) (w 0x1dfa06dcb2d0efd 0x27bc3bf40dd9126 0x3865f9877e81bf 0x1dfa071c2930cc5)) (q (w 0xdec3bf40e58cc2 0x3a614989de81cf 0x1562075cad10efd 0x20743bf40ed8526) (w 0x3ce414877e81e3 0x1dfa07ac85d0efd 0x26843bf40f7948a 0x3f649c877e81f7))) (q (q (w 0x1dfa07fcb210efd 0x22ec3bf41019692 0x42e0a9877e8207 0x1dfa08ac9170efd) (w 0x10243bf411b8502 0x47e0ae877e823b 0x1dfa090c55b0efd 0x18743bf41238a72)) (q (w 0x4b6465877e824f 0x822082c1050efd 0xd7c3bf412f8526 0x4de14c877e8267) (w 0x1dfa02ec05d0efd 0x1343bf413d85da 0x4fe16a877e809b 0x1dfa0a1c80f0efd)))) (q (q (q (w 0x1843bf414785ce 0x236046877e80c3 0x1dfa0a4c6590efd 0xe43bf4015802a) (w 0x1ee03d877e8073 0x1dfa04dc09b0efd 0x1243bf40d781ae 0x316062877e8093)) (q (w 0x1aa0a5c0030f45 0x3c0a585df03b2 0x1ae3d580b3012a 0x34444689af0015) (w 0x2bb4013854a829b 0x1eb40a681a90a5e 0x1ebc11886e700fe 0x1c7c380806b0006))) (q (q (w 0x99c21188fb07aa 0x52c2ef8081042e 0x3c0ec80b3012a 0x1c7c1434027803e) (w 0x52c2ef83d5029b 0x7c01388ab001e 0x18ac06c800a803f 0x10cc2a886e3080a)) (q (w 0x1fc2bd852f0a62 0x99c10b821f0dce 0x12c29a80d10102 0x23ec0ec806b012a) (w 0x177c059801f0846 0x8c2013c00f0296 0x1ac025802704ce 0x177c059801f03b2)))))) (q (q (q (q (q (w 0xfa013c00f0296 0x1c7c0ec806b0096 0x52c2ef801f07aa 0x2dc3c48027001e) (w 0x661f88018801f 0x1e4a00fc1ef028d 0x216c03e4027801e 0x73c03284aa8097)) (q (w 0x1ae0cc8179073a 0x2c03ec87303d5 0x1fe0ec80b1022a 0x43c09282bd00d5) (w 0x1a2c1a182dd067e 0x4a4005406b87ca 0x1802040c0b1027a 0x25627f80c913ca))) (q (q (w 0x202059c1f50229 0x1722040c11f03de 0x1d02059c1eb0166 0x1f442840b794a6) (w 0x1f604881d9025a 0x24608788ff0209 0x1fea031c4fb00c5 0xcac1ea869b014e)) (q (w 0x3c3c9800f10f6 0x75404881d281a3 0x1dd4053809180fa 0x1a2c0ec832b004e) (w 0x443d80d107ca 0x3c04840a7801e 0xa43d6409183b2 0x3c05387930053)))) (q (q (q (w 0x1d4c0c68418814f 0x44053800f00c6 0x1e8c085834b0eea 0x3c3d6805900a2) (w 0x9c05385e10656 0xb0c133833280b3 0x3c02c87ad02e6 0x2dc3ba4059804e)) (q (w 0x4644bc82cf021e 0xd6417d86a7079e 0x1a2c3d686e70142 0x177c1ea83e50d36) (w 0x87c1a140638296 0x16401480628143 0xa605385e1004e 0x1663b780810c69))) (q (q (w 0x564275801904dd 0x6602c874d04f2 0x35202cc1250141 0xfba031c84d020a) (w 0x1dc468408187f2 0xed453c82fd065a 0xd641f286750ada 0x29e0158bce8143)) (q (w 0x11e018804701ed 0x11141be807512c9 0xfa423f85a90afe 0x63416c4075812a) (w 0xf5434d83b10ff6 0x2de3ba80270696 0xf5434d851b0f5d 0x366013834b01a3))))) (q (q (q (q (w 0x28440328bbf0f35 0x1aec03a8103047e 0x1fec1ab871f0862 0x11c23883d50d36) (w 0x3dc12f858502f2 0x2dc01480d915fa 0xec4195893d056a 0xb43a9834b004e)) (q (w 0x1d4a023c34b004e 0xb438f83b100ea 0x1fec1ab893d056a 0x1e6a016c3d50d36) (w 0xec43fd802d0142 0xf5434d802901b2 0xb601380470696 0x1aa023c8630121))) (q (q (w 0x1ae0a581d90442 0x2e0c069805f0b25 0x11c417985a900ca 0x2a43cd85d1085e) (w 0x77c40387ab01ae 0xd9202fc14b03b2 0x41400e83a504be 0x74c0ea83c302f2)) (q (w 0x3c02f807d0122 0x18e434580290656 0xb40ec834b07ca 0x1dc006401d804e) (w 0x29e402a80350686 0x12ac30583c705fa 0x183435b83270442 0x201c3d580af0762)))) (q (q (q (w 0x99c1f286390d16 0xf1c03587aa801b 0x7400683b10c1a 0xb41a5800f004e) (w 0xa401280d0801b 0x643cc401d804e 0x3c000800d0656 0x18e434583d50e3e)) (q (w 0x10c436c86cd07ca 0x740a58029004a 0x3c00087748033 0xa40128046805b) (w 0xf943458019005a 0x6600e8029004a 0x14c400d8059020d 0xadc15e860b0cbe))) (q (q (w 0xec41938a79078e 0x3429a82670c1a 0x941f286390d16 0x6400e814b0052) (w 0x1fec0134019804e 0x24f200dc3d50d36 0x172c1f7873d056a 0xd5c6008ba313f6)) (q (w 0x3401480190036 0x6e0148025004e 0x7ac403811f00fd 0x3c00d807b03da) (w 0x64014800d0656 0x1a6c3fd401d804e 0x209415a860c804b 0x108c47d86650afe))))))))) (q (q (q (q (q (q (q (w 0x14bc00d814b0bbe 0xa4195801d01d2 0x360138019001a 0x14c14a40198f12) (w 0x35442681930016 0x2b942c4401b824e 0x6c3a9814506e2 0xfc0078793003e)) (q (w 0x1f142ea83d50e3e 0x643d687ab0f5e 0x1f7c1d0401d805a 0xbe41d483cd0d36) (w 0x13408481010366 0x81c29b82f7115a 0x1f9407982b50196 0x2844098825f0082))) (q (q (w 0x37414a8105002a 0x1b44d4813301de 0x74016884d0032 0x48c07f401f801e) (w 0x25cc2db85fe8053 0x4e427d835309be 0x1d4a01ac697070a 0x1454358818b0222)) (q (w 0x11ec1ab8385087e 0xec42b585f30bea 0x1eb4373818d0e82 0xad409087750f26) (w 0x13bc00580330052 0x14cc00984fd001e 0x1eb2019c019003e 0xcc07c802700a2)))) (q (q (q (w 0x81a019c01f0bc2 0x6c30780fd006a 0x514404800b03aa 0x4c426800f09de) (w 0x172c28e88ee8037 0x4c41a6819f040e 0x112c0908069002e 0x13c021843501aa)) (q (w 0x243b380e50052 0x13f400d862301be 0x213400c80130a66 0x2600f800f0066) (w 0xc0c10a85bb01d5 0x27455b83850202 0x26c07780dd052a 0x7c004801900da))) (q (q (w 0x71432780248037 0x40407a8357021e 0x1943ba80cd060e 0x2400c89a90036) (w 0x42422581b28037 0x22b417b8537040e 0x3cc3f280410196 0x1a45088295002a)) (q (w 0x213402e8133020a 0x2400c806d0036 0x392004c00f003e 0xc0ec80390ece) (w 0x27642068b42802b 0x13f410a813f0246 0x14cc403805b01c2 0xc007801d002a))))) (q (q (q (q (w 0x340048789018e 0x201c02481de8037 0x343c4800303b2 0x414079401d801e) (w 0x1b400e807d003f 0x240ec87890036 0x2d0a004c00d001e 0x213400f401b9636)) (q (w 0x8540158028803f 0x6a012c00901ce 0x1284045401b814a 0x29c01882148053) (w 0xc5418380291452 0x94014c01b019a 0x240168013062a 0x3f4103402b8032))) (q (q (w 0x20245e181d5024e 0xfba018c84d028a 0x10d451e80170b46 0xc43b3862301aa) (w 0x33c299801b004a 0xac4268009001e 0x21a426740178032 0x2bb40c3869b0d92)) (q (w 0x43c09882b507e2 0x21340318a110292 0x26a404d87a3005a 0x5c08e835700da) (w 0xe0200dc0190012 0x2d3c197804d08ca 0x47400d8561026e 0x2400c801700da)))) (q (q (q (w 0x5c00a802c802f 0x7c00b801d002b 0x1e240ec801500da 0xa200ac00d002e) (w 0xc540128039003a 0x7643c480150026 0x260068009002e 0x5609d83070145)) (q (w 0x28c0bc82f90c0d 0x6e0a28809002f 0x140200bc01703ad 0x149a00ec0650126) (w 0x6c3d687ab15da 0x2401380170262 0x1ed200bc019005a 0x74013801700a2))) (q (q (w 0xb400783e50cea 0x1dac30840178012 0x2c63b8179032a 0xb0c13384ef028a) (w 0xb400b86ff0ffe 0x5e0048019004e 0x245200fc00d0169 0xdac38a8023086e)) (q (w 0x2994458819b03de 0x284c478801f0ffe 0x140038141013e 0x240168027002e) (w 0x24ac3b240058032 0x182c1d788510016 0x296c0e9813b02f2 0xc3ff81d903aa)))))) (q (q (q (q (q (w 0x240008775004e 0x7400c8005001e 0xc3ff83e50cea 0x2400080050eea) (w 0x7643ba89b3001e 0x3c0008019000a 0xec42c3822c8003 0x6c311842b0af6)) (q (w 0x108c47d83e504ce 0x64013800d000b 0x8a2003c009005a 0x19404980178182) (w 0x9c01680070037 0x12c10340078012 0x6540ea848708fe 0x2c63b809911ba))) (q (q (w 0x1c3ff84ef028a 0xb400c8001001e 0x284c0bc80b88003 0xb44d480090282) (w 0x111c3ff80010032 0xb400c8001013e 0x2c09d86128003 0x74a003c1d91366)) (q (w 0xb400380990ece 0x40ec80030f12 0x165a000c00d001e 0x2d43c940078db2) (w 0x76004800d001e 0x31cc10d809f0015 0x74434814509de 0x601680010032)))) (q (q (q (w 0x172200eca5b0b91 0x8e0ec81eb0cfe 0x8c589886b0015 0x8e3c481d91366) (w 0x34007802d0002 0x340c680788003 0x99c01d40258012 0x1eb401380090586)) (q (w 0x15c04040298eea 0x1e4a015c48508da 0x176c0c6860b0762 0x2a018c14b0f56) (w 0x4c01481e3046e 0xce00780190002 0xcc04480c90055 0xa40f18385100e))) (q (q (w 0xc400780190002 0x1dd40148009001e 0x12741a484de8053 0x279c2e585fd011e) (w 0x310c235402b9456 0x1bc0568065056a 0x6341d8847f04ce 0x9407c802b004e)) (q (w 0xa400480010032 0x288c50f84ec804b 0x158439e847f056a 0x121c0c6827e8063) (w 0x1e4c1d880311312 0x3c012856104ce 0x1dd400080290012 0x32418a803c804b))))) (q (q (q (q (w 0x201c5f881e3070a 0x40148019001e 0x3c0b94025804a 0x532019c0090053) (w 0xbe445583a30fbe 0x28c0bc8195054a 0x9404c81451012 0x400c80130016)) (q (w 0xcc07c800f0012 0x2400c8013002a 0xf9a00ac0250002 0x18ec28b85150822) (w 0xec411d85f50be6 0x1eb437382c304ce 0x5429a85e1004e 0x237200ac0010012))) (q (q (w 0x13bc005802b08fe 0x12015c013028a 0x4c012800d0036 0x3c3c980010032) (w 0xac3d140058012 0x543d580050bb6 0x1601280190002 0x4e15a8a33128d)) (q (w 0xc410582691455 0x1429a80130762 0x3c00a879304ce 0x8c0008009001a) (w 0x6006800f004a 0x400780110f25 0x4c452940058eea 0x1d4c1b8831a8013)))) (q (q (q (w 0x1f143a0800915ce 0x1d92008c7af0682 0xebc0388ae90962 0x9044d185ad06ae) (w 0x4e0a282c307ca 0x13200ac0670189 0x36c029806706f2 0x4b4077401b8016)) (q (w 0x1d9406187528047 0x1d043d181f101f6 0x1a9438983410022 0x11cc1f283d51152) (w 0x343c487af0baa 0x43cd800f0f26 0x176c02840118f56 0x1eac00787930f46))) (q (q (w 0x143d680110bc2 0x1d940f88248804b 0x1eb43738b530982 0x40078793004a) (w 0x960068789000a 0xe8c17c88f90145 0x7c4527880902f2 0x1f543ef80730e82)) (q (w 0x4c1d889f10d36 0x14000879b01da 0xb0c3d5800d0f12 0x3c3c987ad004a) (w 0x9601480248027 0x176c3d181450025 0x1e2400287ab004a 0x1bcc2bc4013801a))))))) (q (q (q (q (q (q (w 0xad412f86e713e2 0x20c05f852f01ba 0x5040a2800b11ae 0x1e4c099806d0046) (w 0x1e240028001001e 0x1c72009c013001a 0x1e6c16189f10de6 0x1e4c3d680130002)) (q (w 0x5040a14013801e 0x214495801c804b 0x31bc00880e30016 0x1e2401681d9001e) (w 0x148a008c00d0026 0x654032807d0bca 0x30dc58987d114b6 0x7ac42887af0f56))) (q (q (w 0x764000800f0f36 0x3400987890296 0x1722008c02d0022 0x31bc004834714e6) (w 0x196c36e400983b2 0x211c4338472803b 0x2c474821711a2 0x2ca452d8065008a)) (q (w 0x52c00780090b92 0xb40ec8c6f003a 0x2600680130f12 0x8c0328b790451) (w 0x2c4c0988a5b0bae 0x3c0f588510f5e 0x4c3c4814b03b2 0x24008802d001a)))) (q (q (q (w 0x14c1a940098f5a 0x4840554011826a 0xd3c17c83030d6e 0x1cac2e18ac9010e) (w 0xe14008800b0762 0x1eac0a585db03c6 0x3c009800d0f12 0x4ac18383508023)) (q (w 0x78c1c280270022 0x340098789001e 0xec45e940118012 0x78c1c2834f05f2) (w 0x52c2ed84231072 0x4133864c803b 0x85c00e4029801e 0x211c00880270052))) (q (q (w 0x3c3d585db08e6 0x3400987890296 0x3c40340118012 0x1db2014c013003b) (w 0x184080813f012e 0xe1401487ad0022 0x4c3c4800f03c6 0x235a015c009001a)) (q (w 0x4001834f0b76 0x1eb40088811070a 0x343c481e30052 0xe009800f0012) (w 0x193433688fb0e39 0x1e6c1338003042e 0x3c3d6802b0002 0x2c94022800a8007))))) (q (q (q (q (w 0x461c28b2914b6 0x31bc00881890b91 0xe14597401183b2 0x7ac42887d1032a) (w 0x1e240ec800f0022 0x240018011801a 0xa8404640038026 0x2421785288013)) (q (w 0x1eac2ed84730d72 0x324000879b0296 0x78c1c280950912 0xc0068789001e) (w 0x260168005003a 0xe54017825d0429 0x4c00487748027 0x1e2400e81df03c6))) (q (q (w 0x3c016800503b2 0x29ca002c003001a 0x260f787d10162 0x1e4c3d782bf0ea5) (w 0x2a009c00f0d36 0x1e240128b130236 0x760ec8005001a 0x14001800f0165)) (q (w 0x624002401d803a 0x140048012804b 0x943a0810d0032 0x9c00c83d50d36) (w 0x1d4c17c8a3a8013 0xebc06183570a7e 0x243b28b6f14c6 0xf5434d80270f5e)))) (q (q (q (w 0x260028019001e 0x49c005c0150015 0x22009c005028a 0x4c434401584ee) (w 0x2400280150266 0x68c3a040138032 0x4c01380298f36 0x4e00c8001004a)) (q (w 0x140998bff0045 0x6400480130342 0x1e4a004c0150002 0x175c52d8065002e) (w 0x3c01287af10a2 0x1e24002814b03b2 0x684004801d001a 0x260048001003a))) (q (q (w 0x2e00c800b0009 0x49c00581330175 0x1400c8001028a 0x267407880da801b) (w 0x1fec15a835701fe 0xc540138011127a 0x1a6c0018019000a 0x2d3a009c00907aa)) (q (w 0x474099806d017a 0x9c008801e802b 0x4e00280130012 0x5e002817d0031) (w 0x1400c80150011 0x176c3d580158006 0x36009800d0f46 0x2400881130051)))))) (q (q (q (w 0x14000800d004e 0x7e00980f9003b 0x2d3c583848d0701 0x25bc5d189fb070a) (w 0x5c00e80370b5e 0x3c006812f003e 0x6400480050002 0x39c10a400d8006)) (q (w 0xabc005401781e2 0x1a005c019000a 0x45c00d80210276 0x2c3d185db0f3a) (w 0x4c01380110002 0x3c00686411156 0x640048315002e 0x68400a8003000a))) (w 0x1001a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h48 h55 h57 h112 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u121 := (R (R (R Z4138 u48 48) u57 57) u112 112)
  have u126 := (R u127 (R u125 (R u121 Z3151 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3161 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3162 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3163 121) 125) 127)
  have u29 := (R (R (R Z4056 u48 48) u93 93) u112 112)
  have u45 := (R (R (R Z4124 u48 48) u109 109) u112 112)
  have u53 := (R (R (R Z4136 u48 48) u112 112) u117 117)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have good : Claims4 f s2399673 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z820,Z1789,(R (R Z3122 u123 123) u128 128)⟩,⟨Z322,(R u82 Z1108 82),Z2041,Z3572⟩,⟨Z497,Z1264,(R Z2270 u112 112),Z3826⟩,⟨(R u45 Z625 45),Z1428,(R u62 (R u53 Z2755 53) 62),Z4030⟩⟩,⟨⟨(R u65 Z130 65),Z935,(R u98 Z1838 98),Z3317⟩,⟨Z345,Z1156,(R u121 Z2100 121),Z3617⟩,⟨Z530,(R u82 Z1329 82),(R (R (R Z2379 u109 109) u112 112) u126 126),Z3874⟩,⟨Z694,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2904,Z4112⟩⟩,⟨⟨(R u65 Z226 65),(R Z969 u81 81),(R u98 Z1932 98),Z3385⟩,⟨Z387,Z1190,(R u98 Z2163 98),Z3697⟩,⟨Z555,(R Z1364 u31 31),Z2623,(R (R Z3909 u48 48) u112 112)⟩,⟨(R Z747 u31 31),Z1606,(R (R u121 Z2962 121) u123 123),(R Z747 u31 31)⟩⟩,⟨⟨Z293,(R u29 Z1025 29),(R Z1984 u55 55),Z3496⟩,⟨(R u1 Z426 1),Z1217,(R (R Z2221 u111 111) u123 123),Z3765⟩,⟨Z599,Z1400,Z2678,Z3949⟩,⟨Z782,(R (R Z1657 u95 95) u128 128),Z3071,Z782⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z890 18),(R Z1794 u97 97),(R u62 (R Z3200 u61 61) 62)⟩,⟨Z330,(R u82 Z1115 82),Z2053,Z3578⟩,⟨(R Z509 u66 66),(R (R Z1282 u81 81) u93 93),(R u45 Z2283 45),Z3830⟩,⟨(R u29 Z632 29),Z1433,(R u62 Z2767 62),(R (R Z4041 u48 48) u112 112)⟩⟩,⟨⟨Z175,(R Z941 u17 17),Z1850,Z3323⟩,⟨Z349,(R Z1176 u95 95),(R u34 Z2122 34),Z3632⟩,⟨Z539,Z1337,(R u63 Z2399 63),Z3881⟩,⟨Z714,Z1500,(R (R Z2909 u119 119) u128 128),Z4122⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z983 18),(R u98 Z1942 98),Z3437⟩,⟨Z398,Z1198,Z2191,Z3716⟩,⟨Z559,Z1370,(R (R Z2641 u119 119) u123 123),Z3919⟩,⟨Z751,(R Z1628 u31 31),(R (R Z2989 u50 50) u57 57),Z751⟩⟩,⟨⟨Z306,(R u53 (R u29 Z1043 29) 53),(R Z2006 u111 111),Z3527⟩,⟨(R u65 Z443 65),Z1224,Z2231,Z3787⟩,⟨Z607,Z1406,Z2682,Z3957⟩,⟨Z789,(R u98 Z1735 98),Z3092,Z789⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z907 82),(R u34 Z1811 34),(R u63 Z3242 63)⟩,⟨Z334,Z1126,(R Z2062 u112 112),Z3593⟩,⟨Z513,(R u18 Z1303 18),(R (R u45 Z2302 45) u61 61),Z3854⟩,⟨(R u45 (R u29 Z638 29) 45),Z1439,(R (R (R Z2801 u114 114) u117 117) u126 126),Z4067⟩⟩,⟨⟨(R Z191 u66 66),Z952,(R u45 Z1867 45),Z3331⟩,⟨Z357,(R (R Z1180 u95 95) u119 119),(R u98 Z2148 98),Z3641⟩,⟨Z544,Z1345,(R (R (R (R Z2512 u17 17) u33 33) u50 50) u57 57),Z3885⟩,⟨Z721,(R u62 (R u29 Z1504 29) 62),(R u125 (R u121 Z2944 121) 125),Z4154⟩⟩,⟨⟨Z244,(R u82 Z1007 82),(R u98 Z1949 98),Z3462⟩,⟨Z402,Z1205,Z2196,Z3732⟩,⟨Z565,(R (R Z1390 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z3929⟩,⟨(R (R Z773 u95 95) u111 111),Z1643,Z3007,(R (R Z773 u95 95) u111 111)⟩⟩,⟨⟨Z310,Z1076,Z2011,Z3540⟩,⟨(R u65 Z450 65),Z1228,(R Z2245 u48 48),Z3794⟩,⟨Z614,Z1413,(R Z2697 u114 114),Z3969⟩,⟨Z805,Z1746,Z3111,Z805⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z922,(R u98 Z1828 98),(R u63 (R u62 Z3268 62) 63)⟩,⟨Z341,(R (R Z1151 u31 31) u55 55),(R u45 Z2077 45),Z3613⟩,⟨Z522,(R u82 Z1322 82),(R u62 (R u45 Z2339 45) 62),Z3864⟩,⟨(R (R Z668 u93 93) u109 109),Z1444,(R Z2881 u55 55),Z4077⟩⟩,⟨⟨(R u1 Z207 1),Z963,(R (R (R Z1904 u97 97) u109 109) u117 117),Z3339⟩,⟨Z373,Z1185,(R u98 Z2157 98),Z3684⟩,⟨Z548,Z1357,Z2602,Z3900⟩,⟨Z725,Z1538,(R u125 (R u121 Z2955 121) 125),Z725⟩⟩,⟨⟨Z281,(R u82 Z1011 82),Z1971,Z3467⟩,⟨Z406,Z1213,Z2211,Z3739⟩,⟨Z594,Z1395,Z2656,Z3938⟩,⟨Z777,(R Z1653 u95 95),(R u63 Z3025 63),Z777⟩⟩,⟨⟨Z317,(R u18 Z1094 18),Z2021,Z3553⟩,⟨Z460,Z1235,Z2258,Z3806⟩,⟨Z618,Z1424,(R (R (R u53 Z2722 53) u55 55) u61 61),Z3977⟩,⟨Z811,Z1778,(R (R Z3118 u123 123) u128 128),Z811⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z825 u112 112),Z1790,(R u62 Z3194 62)⟩,⟨Z323,(R u82 Z1109 82),Z2043,Z3574⟩,⟨Z498,(R u121 Z1265 121),(R Z2271 u112 112),Z3827⟩,⟨(R u45 (R u29 Z628 29) 45),Z1429,(R u53 Z2756 53),Z4035⟩⟩,⟨⟨Z139,Z936,(R u98 Z1839 98),Z3318⟩,⟨Z346,Z1158,(R u121 Z2106 121),Z3618⟩,⟨Z531,(R u82 Z1331 82),(R u63 (R u45 Z2394 45) 63),Z3875⟩,⟨Z701,(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R Z2906 u119 119) u128 128),(R (R Z4115 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z971 18),(R u98 Z1936 98),Z3399⟩,⟨Z388,Z1191,Z2166,Z3703⟩,⟨Z556,(R Z1366 u31 31),Z2624,Z3912⟩,⟨(R Z748 u31 31),Z1618,Z2965,(R Z748 u31 31)⟩⟩,⟨⟨(R Z296 u66 66),(R u53 (R u29 Z1032 29) 53),Z1985,Z3500⟩,⟨(R u65 Z437 65),Z1218,(R (R Z2222 u111 111) u123 123),Z3773⟩,⟨Z600,Z1401,Z2679,Z3950⟩,⟨Z783,(R u34 Z1719 34),Z3073,Z783⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z891 18),(R Z1795 u97 97),(R u62 (R Z3201 u61 61) 62)⟩,⟨Z331,(R u82 Z1119 82),Z2056,Z3579⟩,⟨(R Z510 u66 66),(R u18 Z1290 18),(R (R u45 Z2297 45) u61 61),Z3832⟩,⟨(R u45 Z633 45),Z1436,(R u62 Z2768 62),Z4044⟩⟩,⟨⟨Z184,Z948,Z1852,Z3325⟩,⟨Z350,(R (R Z1177 u95 95) u119 119),(R u34 Z2125 34),Z3633⟩,⟨Z541,Z1341,(R u63 Z2401 63),Z3882⟩,⟨Z718,(R u29 Z1501 29),(R (R Z2910 u119 119) u128 128),(R (R Z4135 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z997 82),(R u98 Z1943 98),Z3452⟩,⟨Z399,Z1199,Z2192,Z3719⟩,⟨Z560,Z1375,(R (R Z2642 u119 119) u123 123),Z3923⟩,⟨Z752,(R Z1629 u31 31),(R u121 Z2994 121),Z752⟩⟩,⟨⟨Z307,Z1052,(R (R Z2008 u111 111) u119 119),Z3536⟩,⟨(R u65 Z446 65),Z1225,Z2233,Z3789⟩,⟨Z610,Z1407,Z2690,Z3959⟩,⟨Z791,(R u98 Z1736 98),Z3093,Z791⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z910 82),(R u34 Z1815 34),(R u63 (R (R (R Z3247 u31 31) u55 55) u61 61) 63)⟩,⟨Z335,Z1129,(R Z2063 u112 112),Z3594⟩,⟨Z517,Z1311,Z2329,Z3858⟩,⟨Z645,Z1440,(R (R (R Z2804 u114 114) u117 117) u126 126),(R (R Z4070 u48 48) u112 112)⟩⟩,⟨⟨Z194,Z960,(R u53 (R u45 Z1872 45) 53),Z3333⟩,⟨Z359,(R (R Z1181 u95 95) u119 119),(R u98 Z2151 98),Z3680⟩,⟨Z545,Z1350,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3886⟩,⟨Z722,(R u62 (R u29 Z1507 29) 62),(R u125 (R u121 Z2945 121) 125),Z4156⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1008 82),(R u98 Z1950 98),Z3463⟩,⟨Z403,Z1210,Z2198,Z3733⟩,⟨Z590,(R (R Z1392 u95 95) u123 123),Z2647,(R (R Z3931 u48 48) u112 112)⟩,⟨(R (R Z774 u95 95) u111 111),Z1644,(R (R Z3017 u114 114) u126 126),(R (R Z774 u95 95) u111 111)⟩⟩,⟨⟨Z314,(R u18 Z1077 18),Z2014,Z3542⟩,⟨(R u65 Z452 65),Z1229,Z2252,Z3801⟩,⟨Z615,Z1414,(R Z2699 u114 114),Z3970⟩,⟨Z806,Z1753,Z3112,Z806⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z924,(R u98 Z1829 98),(R u63 Z3269 63)⟩,⟨Z342,(R (R Z1153 u31 31) u55 55),(R (R Z2088 u33 33) u57 57),Z3614⟩,⟨Z524,(R u82 Z1323 82),(R u62 Z2348 62),Z3866⟩,⟨(R (R Z669 u93 93) u109 109),(R u29 Z1455 29),(R Z2883 u55 55),(R (R Z4105 u48 48) u112 112)⟩⟩,⟨⟨(R u1 Z211 1),(R Z964 u81 81),Z1905,Z3341⟩,⟨Z375,Z1186,(R u98 Z2158 98),Z3686⟩,⟨Z550,Z1361,Z2603,Z3901⟩,⟨Z726,Z1540,(R u125 (R u121 Z2956 121) 125),Z726⟩⟩,⟨⟨Z282,(R u82 Z1012 82),(R Z1979 u55 55),Z3488⟩,⟨(R u1 Z420 1),Z1214,(R (R Z2217 u111 111) u123 123),Z3741⟩,⟨Z595,Z1397,Z2664,Z3940⟩,⟨Z778,(R (R Z1654 u95 95) u128 128),(R u63 Z3035 63),Z778⟩⟩,⟨⟨Z318,Z1100,Z2030,Z3560⟩,⟨Z471,(R u29 Z1236 29),Z2259,Z3808⟩,⟨(R u29 Z621 29),Z1425,(R (R (R u53 Z2724 53) u55 55) u61 61),Z3979⟩,⟨Z814,Z1779,(R (R Z3119 u123 123) u128 128),Z814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z828 u112 112),Z1791,(R u62 (R Z3198 u61 61) 62)⟩,⟨Z328,(R u82 Z1113 82),Z2044,Z3575⟩,⟨Z501,(R u121 Z1271 121),(R Z2275 u112 112),Z3828⟩,⟨(R u29 Z630 29),Z1430,(R u62 (R u53 Z2761 53) 62),Z4038⟩⟩,⟨⟨Z158,Z937,(R u98 Z1840 98),Z3319⟩,⟨Z347,Z1161,(R (R Z2112 u97 97) u109 109),Z3619⟩,⟨Z532,(R u82 Z1332 82),(R u63 (R u45 Z2396 45) 63),Z3879⟩,⟨Z703,(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z2907 u119 119) u128 128),Z4118⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z974 18),(R u98 Z1937 98),Z3424⟩,⟨Z391,Z1192,Z2170,Z3704⟩,⟨Z557,(R Z1367 u31 31),Z2630,Z3914⟩,⟨(R Z749 u31 31),Z1620,(R u62 Z2977 62),(R Z749 u31 31)⟩⟩,⟨⟨Z300,(R u29 Z1037 29),Z1991,Z3505⟩,⟨(R u65 Z440 65),Z1222,Z2223,Z3774⟩,⟨Z601,Z1402,Z2680,(R (R Z3952 u48 48) u112 112)⟩,⟨Z785,(R u34 Z1720 34),Z3075,Z785⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1796 u97 97),(R u63 Z3233 63)⟩,⟨Z332,(R u82 Z1120 82),(R Z2059 u112 112),Z3589⟩,⟨(R Z511 u66 66),(R u18 Z1293 18),(R (R u45 Z2299 45) u61 61),Z3848⟩,⟨(R u45 (R u29 Z634 29) 45),Z1437,Z2795,Z4046⟩⟩,⟨⟨Z185,Z950,(R u45 Z1854 45),Z3327⟩,⟨Z351,(R Z1178 u119 119),(R u34 Z2134 34),Z3635⟩,⟨Z542,Z1343,(R u63 Z2402 63),Z3883⟩,⟨Z719,(R u29 Z1502 29),(R Z2911 u128 128),(R (R Z4137 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z998 82),(R u98 Z1944 98),Z3456⟩,⟨Z400,Z1200,Z2193,Z3722⟩,⟨Z562,Z1381,(R Z2644 u123 123),Z3925⟩,⟨Z755,(R Z1630 u31 31),(R u121 Z2995 121),Z755⟩⟩,⟨⟨Z308,(R (R (R Z1071 u81 81) u93 93) u117 117),(R (R Z2009 u111 111) u119 119),Z3538⟩,⟨(R u65 Z447 65),Z1226,Z2239,Z3792⟩,⟨Z612,Z1411,Z2691,Z3964⟩,⟨Z794,(R u98 Z1739 98),Z3094,Z794⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1826 98),(R u63 (R u62 Z3265 62) 63)⟩,⟨Z336,Z1130,Z2064,Z3595⟩,⟨Z518,(R u82 Z1316 82),(R u62 (R u45 Z2335 45) 62),Z3860⟩,⟨Z646,Z1441,Z2859,Z4073⟩⟩,⟨⟨(R u1 Z205 1),Z961,Z1882,Z3335⟩,⟨Z362,Z1182,(R u98 Z2152 98),Z3682⟩,⟨Z546,Z1351,Z2594,Z3896⟩,⟨Z723,(R u62 (R u29 Z1509 29) 62),(R u121 Z2946 121),Z4163⟩⟩,⟨⟨Z275,(R u82 Z1009 82),Z1955,Z3464⟩,⟨Z404,Z1211,Z2200,Z3735⟩,⟨Z592,(R (R Z1393 u95 95) u123 123),Z2652,Z3934⟩,⟨(R (R Z775 u95 95) u111 111),Z1646,(R u63 Z3023 63),(R (R Z775 u95 95) u111 111)⟩⟩,⟨⟨Z315,(R u18 Z1083 18),Z2017,Z3543⟩,⟨Z455,Z1231,Z2253,Z3803⟩,⟨Z616,Z1421,(R u53 Z2710 53),(R (R Z3972 u48 48) u112 112)⟩,⟨Z808,Z1763,Z3113,Z808⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z926,(R u98 Z1836 98),(R u63 Z3271 63)⟩,⟨Z343,(R (R Z1154 u31 31) u55 55),(R u121 Z2093 121),Z3615⟩,⟨Z525,(R u82 Z1325 82),(R (R (R Z2376 u109 109) u112 112) u126 126),Z3868⟩,⟨(R (R Z670 u93 93) u109 109),(R u29 Z1464 29),(R Z2884 u55 55),Z4108⟩⟩,⟨⟨(R u1 Z212 1),(R Z966 u81 81),(R u34 Z1906 34),Z3378⟩,⟨Z385,Z1187,(R u98 Z2160 98),Z3688⟩,⟨Z551,(R Z1362 u31 31),Z2614,Z3903⟩,⟨Z729,(R (R Z1548 u93 93) u126 126),(R u125 (R u121 Z2957 121) 125),Z729⟩⟩,⟨⟨Z287,Z1021,(R Z1982 u55 55),Z3489⟩,⟨(R u1 Z421 1),Z1215,(R Z2218 u111 111),Z3756⟩,⟨Z597,Z1398,Z2665,Z3944⟩,⟨Z779,(R (R Z1655 u95 95) u128 128),(R u63 Z3036 63),Z779⟩⟩,⟨⟨Z319,(R u82 Z1103 82),(R Z2033 u48 48),Z3561⟩,⟨Z486,(R u29 Z1247 29),Z2265,Z3809⟩,⟨(R u45 Z622 45),Z1426,(R (R (R u53 Z2726 53) u55 55) u61 61),Z4019⟩,⟨Z815,Z1780,(R (R Z3120 u123 123) u128 128),Z815⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z829 u112 112),Z1792,(R u62 (R Z3199 u61 61) 62)⟩,⟨Z329,(R u82 Z1114 82),Z2047,Z3577⟩,⟨(R Z507 u66 66),(R u121 Z1277 121),(R u45 Z2281 45),Z3829⟩,⟨(R u45 Z631 45),Z1432,(R u62 (R u53 Z2762 53) 62),Z4039⟩⟩,⟨⟨Z172,(R Z940 u17 17),(R u98 Z1841 98),Z3321⟩,⟨Z348,Z1167,Z2117,Z3620⟩,⟨Z536,(R u82 Z1334 82),(R u63 (R u45 Z2398 45) 63),Z3880⟩,⟨Z707,(R (R (R u29 Z1473 29) u31 31) u61 61),(R Z2908 u119 119),Z4120⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z981 18),(R u98 Z1938 98),Z3434⟩,⟨Z395,Z1197,Z2185,Z3706⟩,⟨Z558,Z1369,Z2636,Z3916⟩,⟨(R Z750 u31 31),Z1623,(R u62 Z2978 62),(R Z750 u31 31)⟩⟩,⟨⟨Z303,(R u53 (R u29 Z1038 29) 53),(R (R Z2005 u111 111) u119 119),Z3506⟩,⟨(R u65 Z441 65),Z1223,Z2226,Z3784⟩,⟨Z606,Z1404,Z2681,Z3955⟩,⟨Z788,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3086,Z788⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z906 82),(R u34 Z1801 34),(R u63 Z3235 63)⟩,⟨Z333,(R u82 Z1121 82),(R Z2061 u112 112),Z3591⟩,⟨Z512,(R u18 Z1297 18),(R (R u45 Z2300 45) u61 61),Z3849⟩,⟨(R u45 (R u29 Z637 29) 45),Z1438,(R (R (R Z2800 u114 114) u117 117) u126 126),Z4048⟩⟩,⟨⟨(R Z190 u66 66),Z951,(R u53 (R u45 Z1866 45) 53),Z3328⟩,⟨Z353,(R (R Z1179 u95 95) u119 119),(R u98 Z2145 98),Z3639⟩,⟨Z543,Z1344,Z2488,Z3884⟩,⟨Z720,(R u29 Z1503 29),(R u125 (R u121 Z2943 121) 125),(R (R Z4139 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1000 82),(R u98 Z1948 98),Z3460⟩,⟨Z401,Z1202,Z2195,Z3724⟩,⟨Z564,(R (R Z1389 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z3928⟩,⟨(R Z772 u111 111),(R Z1631 u31 31),(R u121 Z3001 121),(R Z772 u111 111)⟩⟩,⟨⟨Z309,(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R Z2010 u111 111) u119 119),Z3539⟩,⟨(R u65 Z449 65),Z1227,Z2243,Z3793⟩,⟨Z613,Z1412,(R Z2696 u114 114),Z3966⟩,⟨Z804,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3096,Z804⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z917,(R u98 Z1827 98),(R u63 (R u62 Z3266 62) 63)⟩,⟨Z340,Z1132,(R u45 Z2065 45),Z3596⟩,⟨Z519,(R u82 Z1319 82),(R u62 (R u45 Z2337 45) 62),Z3861⟩,⟨(R (R Z667 u93 93) u109 109),Z1442,(R Z2880 u55 55),Z4075⟩⟩,⟨⟨(R u1 Z206 1),Z962,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3337⟩,⟨Z363,Z1184,(R u98 Z2154 98),Z3683⟩,⟨Z547,Z1356,Z2598,Z3897⟩,⟨Z724,(R u62 (R u29 Z1510 29) 62),(R u121 Z2948 121),Z724⟩⟩,⟨⟨Z277,(R u82 Z1010 82),Z1958,Z3465⟩,⟨Z405,Z1212,Z2205,Z3738⟩,⟨Z593,Z1394,Z2655,Z3936⟩,⟨(R (R Z776 u95 95) u111 111),Z1649,(R u63 Z3024 63),(R (R Z776 u95 95) u111 111)⟩⟩,⟨⟨Z316,(R u18 Z1087 18),Z2018,Z3546⟩,⟨Z459,Z1234,Z2257,Z3805⟩,⟨Z617,Z1423,(R (R (R u53 Z2721 53) u55 55) u61 61),Z3975⟩,⟨Z809,Z1777,Z3117,Z809⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z934,(R u98 Z1837 98),(R u63 Z3273 63)⟩,⟨Z344,(R (R Z1155 u31 31) u55 55),Z2094,Z3616⟩,⟨Z529,(R u82 Z1328 82),(R (R (R Z2378 u109 109) u112 112) u126 126),Z3873⟩,⟨Z681,(R (R u29 Z1468 29) u31 31),Z2898,Z4110⟩⟩,⟨⟨(R u65 Z225 65),(R Z967 u81 81),(R u34 Z1916 34),Z3384⟩,⟨Z386,Z1189,(R u98 Z2161 98),Z3691⟩,⟨Z554,(R Z1363 u31 31),(R Z2619 u55 55),Z3906⟩,⟨Z735,(R (R Z1551 u93 93) u126 126),(R u121 Z2958 121),Z735⟩⟩,⟨⟨Z288,Z1023,(R Z1983 u55 55),Z3495⟩,⟨(R u1 Z423 1),Z1216,(R (R Z2219 u111 111) u123 123),Z3763⟩,⟨Z598,Z1399,(R Z2671 u50 50),Z3946⟩,⟨Z780,(R (R Z1656 u95 95) u128 128),(R u63 Z3037 63),Z780⟩⟩,⟨⟨Z320,(R u82 Z1107 82),Z2040,Z3566⟩,⟨Z491,(R (R Z1259 u17 17) u57 57),Z2269,Z3823⟩,⟨(R u29 Z624 29),Z1427,Z2753,(R (R Z4025 u48 48) u112 112)⟩,⟨Z817,Z1781,(R Z3121 u123 123),Z817⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
