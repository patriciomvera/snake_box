import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2570532 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 102266795671606) (lf 141838208024582) (lf 141838208024582)) (lf 15637749897) (lf 15638143177) (lf 134706483716275)) (node (lf 1140973575) (lf 4362477613) (lf 6241820755) (lf 974959)) (node (lf 5838921751) (lf 11437512781245968695318) (lf 12765696388745191309338) (lf 3277113)) (node (lf 88521223397525) (lf 68723839311917) (lf 130857454583974) (lf 3408241))) (node (node (node (lf 11208302727) (lf 117660629778496) (lf 11208302727) (lf 11208302727)) (lf 1053937981860438154) (lf 7315497035) (lf 139104664576181)) (node (lf 10035389090457605750792) (lf 1466419) (lf 14832803989) (lf 3383707)) (node (lf 10330573028832560988168) (lf 35737953542169) (lf 1810525) (lf 3227973)) (node (lf 19193348110) (lf 139101174472861) (lf 130307900137643) (lf 3187075))) (node (node (node (lf 1138699) (lf 133056611369066) (lf 1138699) (lf 1138699)) (lf 11879686285) (lf 14832738445) (lf 134155989614776)) (node (lf 3422740499) (lf 133603213598867) (lf 119311441649815) (lf 3359007)) (node (lf 7969822190145161576584) (lf 106115288604825) (lf 139103053717661) (lf 3539287)) (node (lf 1368103) (lf 106115557105825) (lf 130307900154029) (lf 95667175669776))) (node (node (lf 13624500363) (lf 11142328842320922066958) (lf 63227757748243) (lf 14020088513050675347548)) (node (lf 99516071190675) (lf 16443154611) (lf 12691760790363645214744) (lf 3244331)) (node (lf 102814874558603) (lf 103916399583387) (lf 23757471843) (lf 3162467)) (node (lf 3825541159) (lf 118210990497927) (lf 1657385143260479568) (lf 119856968712216)))) (node (node (node (node (lf 9799024774) (lf 119858981978166) (lf 9799024774) (lf 9799024774)) (lf 10994520702001000833034) (lf 1486237360156401674) (lf 134156727894194)) (node (lf 9961448974183116652550) (lf 106114751783085) (lf 5973385237) (lf 3162371)) (node (lf 118207768879239) (lf 101717107957911) (lf 122610379350171) (lf 3522875)) (node (lf 121508719730843) (lf 106115557187757) (lf 1908937) (lf 3506545))) (node (node (node (lf 13355835527) (lf 138551351017536) (lf 13355835527) (lf 13355835527)) (lf 4094009387) (lf 5436448781) (lf 1135041812513849524)) (node (lf 97316510998665) (lf 63225878437907) (lf 65426915254355) (lf 3457297)) (node (lf 119307817394327) (lf 106115288719541) (lf 6241869853) (lf 3211591)) (node (lf 106113677893785) (lf 9298023808194401697964) (lf 1071986469458690250) (lf 3416479))) (node (node (lf 2885804043) (lf 15906218125) (lf 663629) (lf 8389615707)) (node (lf 5570453523) (lf 1482805) (lf 122609976533143) (lf 3490079)) (node (lf 1946378251) (lf 7084382990303170461848) (lf 1135028616763703452) (lf 3391835)) (node (lf 100617059377319) (lf 106115489988768) (lf 138554371571884) (lf 1179664))) (node (node (lf 95117487743115) (lf 792729753094504590) (lf 120410953392339) (lf 14020088509751603462204)) (node (lf 954862087250813074) (lf 16443220149) (lf 119311441666201) (lf 3506479)) (node (lf 120409073868939) (lf 103366643761306) (lf 15638225095) (lf 3211625)) (node (lf 3825541129) (lf 5973352521) (lf 1657384043480219696) (lf 102265050841116)))) (node (node (node (node (lf 1543626759) (lf 105565599039546) (lf 1543626759) (lf 1543626759)) (lf 129204361732267) (lf 129206375243915) (lf 68727329415253)) (node (lf 79174434898054) (lf 106114751783057) (lf 14564368595) (lf 3285391)) (node (lf 819738705199775878) (lf 101167352135830) (lf 122610245066955) (lf 3408193)) (node (lf 8117288054694580748428) (lf 139100906021045) (lf 109412288176133265261609034) (lf 3424627))) (node (node (node (lf 7305658333200028598407) (lf 1982578) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009357) (lf 14027432139) (lf 1684411689229533238)) (node (lf 7674638247921714299016) (lf 100617462112403) (lf 12618104419557713788998) (lf 3490073)) (node (lf 119307817394325) (lf 106115288719513) (lf 8389369933) (lf 3244363)) (node (lf 105563922071704) (lf 9298023808193998979228) (lf 1071985919098699946) (lf 3383707))) (node (node (lf 10403029131) (lf 61026184060971) (lf 663569) (lf 8255332411)) (node (lf 12013723795) (lf 4094107701) (lf 999917878962077846) (lf 3227941)) (node (lf 3959644179) (lf 67624059232283) (lf 14967062742) (lf 3318163)) (node (lf 12282306727) (lf 178126521466952) (lf 7449960495) (lf 133050571571216))) (node (node (lf 95118293082253) (lf 1071952929991475342) (lf 133605361377491) (lf 139104127525053)) (node (lf 1677910023) (lf 65424767508531) (lf 977398781112287384) (lf 3309875)) (node (lf 981886983818403978) (lf 35738222026805) (lf 15637995687) (lf 3391851)) (node (lf 12416524455) (lf 5973286921) (lf 64329148424243) (lf 119857237147676)))) (node (node (node (node (lf 4764917767) (lf 128655343566906) (lf 4764917767) (lf 4764917767)) (lf 129205167055019) (lf 128656552321162) (lf 16980549875)) (node (lf 1187857) (lf 797232803100295312) (lf 14832836821) (lf 3449251)) (node (lf 963870385950048390) (lf 35737953558581) (lf 999920078253867162) (lf 3522881)) (node (lf 8117414157133615890572) (lf 106115557138589) (lf 131407546245323) (lf 3342709))) (node (node (node (lf 92919001391241) (lf 138552827412566) (lf 92919001391241) (lf 92919001391241)) (lf 12684992683) (lf 14832771277) (lf 15638143161)) (node (lf 1204243) (lf 133602810945683) (lf 122610110882003) (lf 3375389)) (node (lf 6789122479188201341064) (lf 12416639129) (lf 121510733455517) (lf 3342675)) (node (lf 1417385) (lf 175926223011896) (lf 8389500973) (lf 3506559))) (node (node (lf 11476787339) (lf 25841409253391) (lf 1728595) (lf 2072701)) (node (lf 14161436819) (lf 7852171285) (lf 5973401673) (lf 3162407)) (node (lf 6107389979) (lf 11585104750433446215706) (lf 23623041104) (lf 3473761)) (node (lf 11745419399) (lf 14228750536) (lf 7449976913) (lf 102264782405656))) (node (node (lf 918828891648401546) (lf 35737416622097) (lf 981902380739747986) (lf 139104060407996)) (node (lf 3691175955) (lf 65424633258007) (lf 67626206978075) (lf 3506487)) (node (lf 51129237069845) (lf 68723570860061) (lf 16040648871) (lf 3244397)) (node (lf 11879653513) (lf 13490512009) (lf 111830139851395719213367346) (lf 100067235512366))))) (node (node (node (node (node (lf 1138823) (lf 105565330604086) (lf 1138823) (lf 1138823)) (lf 1400875) (lf 15638012041) (lf 134706483585203)) (node (lf 3154255887) (lf 35737416572945) (lf 7852433491) (lf 210014909153390)) (node (lf 100615582834835) (lf 11437512781245968597014) (lf 12765696388194831515674) (lf 3359035)) (node (lf 103914654638235) (lf 68723839311901) (lf 130857051930790) (lf 3441009))) (node (node (node (lf 13355786375) (lf 119859653066816) (lf 13355786375) (lf 13355786375)) (lf 1053944578930204810) (lf 5167996941) (lf 16980549845)) (node (lf 10035389090457605734408) (lf 32439284441139) (lf 16443416725) (lf 3211529)) (node (lf 101715094462613) (lf 35737953443865) (lf 6241869909) (lf 3293509)) (node (lf 19193315342) (lf 139100905971869) (lf 131407411962027) (lf 3219847))) (node (node (node (lf 1006739467) (lf 138554169589866) (lf 1006739467) (lf 1006739467)) (lf 15906250925) (lf 15906480269) (lf 15571026104)) (node (lf 5570224147) (lf 837769598330101906) (lf 122609976631495) (lf 3408159)) (node (lf 7969822190145161560200) (lf 12953526441) (lf 139103053652125) (lf 3211609)) (node (lf 30239724216359) (lf 106115288670369) (lf 139104127393965) (lf 100065222246416))) (node (node (lf 7453250302387237781643) (lf 97318524510375) (lf 63228026183699) (lf 14020088513050675347516)) (node (lf 99516339658901) (lf 12685090997) (lf 14564384981) (lf 3359023)) (node (lf 120407060603019) (lf 102816351084699) (lf 16309379299) (lf 3309923)) (node (lf 7046766631) (lf 14430036103) (lf 1657385143260479536) (lf 128653061865496)))) (node (node (node (node (lf 1105927) (lf 128655075131446) (lf 1105927) (lf 1105927)) (lf 10994736874783114616842) (lf 1486246156249423882) (lf 134156727763122)) (node (lf 96216999387275) (lf 97318524526737) (lf 7852499029) (lf 3187075)) (node (lf 118209782161559) (lf 101717107859607) (lf 121510733439179) (lf 3277117)) (node (lf 121508719763613) (lf 106115557187741) (lf 1908905) (lf 3539313))) (node (node (node (lf 11208417415) (lf 1753174) (lf 11208417415) (lf 11208417415)) (lf 7315234859) (lf 7315628109) (lf 7986896983)) (node (lf 114910844559497) (lf 11289920813158069854226) (lf 48934106587159) (lf 3490065)) (node (lf 101715094462601) (lf 101717107974297) (lf 68725718605853) (lf 3293511)) (node (lf 106113677893777) (lf 9298023808194401697948) (lf 1071986469458690218) (lf 3506557))) (node (node (lf 5033287691) (lf 8707709976289488486540) (lf 5436448785) (lf 8389615675)) (node (lf 10403094675) (lf 3825639475) (lf 999917878962176198) (lf 3522847)) (node (lf 3959660571) (lf 1531963) (lf 1135028616763637916) (lf 3473755)) (node (lf 96218610196615) (lf 106115221553312) (lf 1957999) (lf 117657408552976))) (node (node (lf 112709673787531) (lf 1071953480082866342) (lf 133605092925651) (lf 139104664527069)) (node (lf 954862087519248530) (lf 9002857885867424759956) (lf 14564384921) (lf 3522863)) (node (lf 837755303000948874) (lf 846779546229620890) (lf 15638225063) (lf 3309929)) (node (lf 7046897705) (lf 7047094345) (lf 1990771) (lf 105563585773596)))) (node (node (node (node (lf 2617368583) (lf 1523770) (lf 2617368583) (lf 2617368583)) (lf 102815948431499) (lf 129207314768011) (lf 68727329415221)) (node (lf 95667176464522) (lf 106114751766673) (lf 14832804051) (lf 3293443)) (node (lf 963853893275631750) (lf 101167352037526) (lf 122610245066907) (lf 3440961)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 109412288176133265261609002) (lf 3506547))) (node (node (node (lf 9740205152083657170950) (lf 2064508) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7315365933) (lf 14832738507) (lf 16443580633)) (node (lf 7674638256168252850316) (lf 133602945179827) (lf 12618104419557713788950) (lf 3522841)) (node (lf 119307280490633) (lf 12953526455) (lf 6241755165) (lf 3293515)) (node (lf 105563922071696) (lf 1581121) (lf 1941613) (lf 3408255))) (node (node (lf 11476770955) (lf 26941189316623) (lf 14027423944) (lf 8255266907)) (node (lf 14161207443) (lf 7852204085) (lf 999917328870719638) (lf 3260709)) (node (lf 6107127827) (lf 11584825526706189451290) (lf 6241853521) (lf 3375457)) (node (lf 11342766215) (lf 1679561) (lf 1958123) (lf 138548129792016))) (node (node (lf 112710479126669) (lf 1450033) (lf 120410953375891) (lf 139104597410012)) (node (lf 3691192343) (lf 31339772698647) (lf 1794139) (lf 3326259)) (node (lf 981886983751221386) (lf 35738222026797) (lf 16040878279) (lf 3457387)) (node (lf 11342766217) (lf 14027399367) (lf 65428660183091) (lf 128653330300956)))) (node (node (node (node (lf 4765048839) (lf 133053390143546) (lf 4765048839) (lf 4765048839)) (lf 129204361715851) (lf 128657491845258) (lf 16443662549)) (node (lf 44533509398543) (lf 864788446912544912) (lf 16443449557) (lf 3482023)) (node (lf 1253401) (lf 35737953558569) (lf 999920078253801626) (lf 3547567)) (node (lf 1812127759) (lf 139101174472885) (lf 131407546245291) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 128657491050586) (lf 110511187435657) (lf 110511187435657)) (lf 11611234445) (lf 15906513101) (lf 16376463576)) (node (lf 1543675923) (lf 102816619585683) (lf 119311441748119) (lf 3391773)) (node (lf 7969714099905612644488) (lf 106115288703129) (lf 139103053766861) (lf 3359063)) (node (lf 1482921) (lf 175926223011888) (lf 13429788191944845393964) (lf 3539327))) (node (node (lf 13624270987) (lf 11142328842871013457958) (lf 63227757764691) (lf 68727732019293)) (node (lf 7748434236364146507923) (lf 12416622771) (lf 5973401625) (lf 3211559)) (node (lf 85232590957988797898440714) (lf 11585104749883086422042) (lf 193520221225040) (lf 3490145)) (node (lf 12282290311) (lf 1630279) (lf 7449976881) (lf 105563317338136))) (node (node (lf 918828892453707914) (lf 4362477615) (lf 1089988771796639890) (lf 1139544861982818492)) (node (lf 5838659603) (lf 65424633159703) (lf 67626072694811) (lf 3522871)) (node (lf 33537051025421) (lf 35738221977629) (lf 130857454813382) (lf 3342701)) (node (lf 15637815465) (lf 14564335817) (lf 111830139851395719213236274) (lf 105564793733166))))) (node (node (node (node (node (lf 1204359) (lf 1490998) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 1663051) (lf 133605898215603)) (node (lf 3154239499) (lf 4362477609) (lf 6241853525) (lf 1958111)) (node (lf 118207768879251) (lf 11437512780695877238806) (lf 122610379350227) (lf 3391803)) (node (lf 121506840682651) (lf 95509714816837451367415836) (lf 1908841) (lf 3457393))) (node (node (node (lf 10134610055) (lf 128655746220096) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 6241787981) (lf 16980549813)) (node (lf 88520417992845) (lf 32439284424723) (lf 9003002018649834406036) (lf 3244301)) (node (lf 119307280507029) (lf 11511025036863824265240) (lf 6241869901) (lf 3342661)) (node (lf 157231907782670) (lf 139100905906333) (lf 131407411765419) (lf 3375485))) (node (node (node (lf 2885787659) (lf 138554706460786) (lf 2885787659) (lf 2885787659)) (lf 12684992653) (lf 8707854109071898132620) (lf 8389615731)) (node (lf 3422773267) (lf 1089971177462849682) (lf 122609976631447) (lf 3440927)) (node (lf 1269787) (lf 12953526425) (lf 1135028616763703500) (lf 3342681)) (node (lf 1324083581899038726) (lf 106115490054320) (lf 138554371817644) (lf 102264245534736))) (node (node (lf 9887797121270329483274) (lf 131403519221931) (lf 12470512451469814947858) (lf 14020088513050675216444)) (node (lf 117108525703317) (lf 16443187381) (lf 119311441764505) (lf 3408175)) (node (lf 120409073885339) (lf 103366643826858) (lf 16242262243) (lf 3342691)) (node (lf 3825606697) (lf 117661167575174) (lf 1657385143260282928) (lf 138548666662936)))) (node (node (node (node (lf 1006706695) (lf 133053121708086) (lf 1006706695) (lf 1006706695)) (lf 102816082665643) (lf 129207314784459) (lf 133605831098546)) (node (lf 96216999387271) (lf 106114751783081) (lf 6241820693) (lf 3195139)) (node (lf 118209782145171) (lf 100617327796375) (lf 121510733439131) (lf 3350935)) (node (lf 121508719730837) (lf 139101174472891) (lf 15638012073) (lf 3359091))) (node (node (node (lf 13355901063) (lf 1785946) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 6241755149) (lf 7986896951)) (node (lf 6493974569610265067656) (lf 11289920815357093109778) (lf 65426915254295) (lf 3522833)) (node (lf 119307280507017) (lf 12416639157) (lf 8389369941) (lf 3342663)) (node (lf 106113677861009) (lf 9298023808194401632412) (lf 1071986469458493610) (lf 3539325))) (node (node (lf 2885902347) (lf 1433647) (lf 663625) (lf 8255332459)) (node (lf 12013707411) (lf 4094074931) (lf 999917878962176150) (lf 3178789)) (node (lf 6107144219) (lf 33539064487963) (lf 1135028616360984732) (lf 3490139)) (node (lf 11745435815) (lf 869298094524989600) (lf 909419) (lf 119856431841296))) (node (node (lf 112710479093899) (lf 1071953480082866318) (lf 118211795902611) (lf 139104664527037)) (node (lf 1237015) (lf 1499191) (lf 14564368537) (lf 3162419)) (node (lf 981870491076804746) (lf 102816283967642) (lf 16040927431) (lf 3342697)) (node (lf 7046766601) (lf 5436416009) (lf 65428794531939) (lf 1277980)))) (node (node (node (node (lf 4764852231) (lf 117660227125306) (lf 4764852231) (lf 4764852231)) (lf 129205167038635) (lf 128657491853515) (lf 1675403390463148084)) (node (lf 95667176464518) (lf 106114751733905) (lf 16443416787) (lf 3326211)) (node (lf 963870386017198226) (lf 100617260679318) (lf 122610245001371) (lf 3473729)) (node (lf 8117414157133615939724) (lf 139100906021037) (lf 109412288176133265261412394) (lf 3539315))) (node (node (node (lf 84122371432583) (lf 119861129461846) (lf 84122371432583) (lf 84122371432583)) (lf 7315234829) (lf 15906480331) (lf 16443580601)) (node (lf 7674638256168252850312) (lf 102816485367955) (lf 12618104419557713690646) (lf 3244315)) (node (lf 119307817394313) (lf 101717107875993) (lf 8389369885) (lf 3342667)) (node (lf 368681) (lf 35738222010417) (lf 8389501035) (lf 3441023))) (node (node (lf 13624254603) (lf 61026184060967) (lf 14027423888) (lf 8255266875)) (node (lf 12013756563) (lf 4094074901) (lf 1777753) (lf 3309861)) (node (lf 3959644171) (lf 11585104750433446281258) (lf 23623073880) (lf 3408225)) (node (lf 100617059360903) (lf 1745097) (lf 16040943791) (lf 85772107743256))) (node (node (lf 112711552868493) (lf 35737416622125) (lf 133605092909203) (lf 139104597409980)) (node (lf 5838675991) (lf 65424767508519) (lf 67626206978131) (lf 3359031)) (node (lf 1286173) (lf 35738222026781) (lf 16040878247) (lf 3506539)) (node (lf 15637749927) (lf 14564270279) (lf 65428660052019) (lf 133051376877596)))) (node (node (node (node (lf 9597689991) (lf 138550948364346) (lf 9597689991) (lf 9597689991)) (lf 129205167022219) (lf 1679437) (lf 16443662517)) (node (lf 10035244958226898321416) (lf 864788446912512144) (lf 14564368533) (lf 3514795)) (node (lf 48932092846103) (lf 35737953558553) (lf 990912328639266970) (lf 3178821)) (node (lf 157231907782670) (lf 106115557073053) (lf 130307900334283) (lf 3342711))) (node (node (node (lf 900812294115631238) (lf 133055537627226) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906218155) (lf 14027432077) (lf 16376463544)) (node (lf 1812111379) (lf 133603213631667) (lf 122610110881991) (lf 3490077)) (node (lf 7969822190145161576596) (lf 12953526453) (lf 121510733389981) (lf 3424599)) (node (lf 1482925) (lf 175926222979120) (lf 139104127639757) (lf 83572547584016))) (node (node (lf 11476885643) (lf 11142328842871013457934) (lf 63228026200147) (lf 68727732019261)) (node (lf 1220629) (lf 12685058227) (lf 5973385241) (lf 3309863)) (node (lf 102814874558611) (lf 103916399648939) (lf 1859683) (lf 3514795)) (node (lf 819750800968704134) (lf 179225227747334) (lf 7449747505) (lf 1245208))) (node (node (lf 1171471) (lf 3288719377) (lf 1089990970819895442) (lf 1007735)) (node (lf 3691175943) (lf 11437233557518980268054) (lf 12765696388745191374922) (lf 3178809)) (node (lf 10478164998020038606868) (lf 68723839311925) (lf 130857454813350) (lf 3285391)) (node (lf 12416524425) (lf 15638077641) (lf 111830139851395168316571698) (lf 1425454))))) (node (node (node (node (node (lf 1204363) (lf 117659958689846) (lf 1204363) (lf 1204363)) (lf 58827831894059) (lf 58829979607051) (lf 134156727894226)) (node (lf 3154239495) (lf 4362477585) (lf 7852466261) (lf 1949918)) (node (lf 100615582834823) (lf 101717107957927) (lf 122610379350219) (lf 3506491)) (node (lf 103914386186389) (lf 106115557187765) (lf 197919140020264) (lf 3482023))) (node (node (node (lf 11208351879) (lf 133053792796736) (lf 11208351879) (lf 11208351879)) (lf 3288703019) (lf 7315529805) (lf 16443416757)) (node (lf 114909770817679) (lf 63225878470707) (lf 1761367) (lf 3244303)) (node (lf 101715631349911) (lf 11511056563710483300376) (lf 8389369947) (lf 3162439)) (node (lf 88521223381137) (lf 7084401006900703232156) (lf 129207851638955) (lf 3391869))) (node (node (lf 1812062219) (lf 15906349229) (lf 1712209) (lf 8389615723)) (node (lf 5570256915) (lf 1089973376486105234) (lf 118211661586583) (lf 3473695)) (node (lf 1946378259) (lf 12416524441) (lf 995415378645057692) (lf 3359067)) (node (lf 1324087979945549830) (lf 106115490054304) (lf 130307833036972) (lf 105562780467216))) (node (node (lf 86321394720907) (lf 96218744414351) (lf 12470512453668838203410) (lf 14020088513050138345532)) (node (lf 954848893111279762) (lf 12685058197) (lf 14564384969) (lf 3457327)) (node (lf 120409073868947) (lf 103366643826842) (lf 16040927459) (lf 3178857)) (node (lf 3288670217) (lf 5436416071) (lf 1657385142991847472) (lf 100066027552796)))) (node (node (node (node (lf 4764803079) (lf 138550679928886) (lf 4764803079) (lf 4764803079)) (lf 96218878664843) (lf 120410282221707) (lf 2007157)) (node (lf 783705509597364358) (lf 97318524493969) (lf 7852433429) (lf 3227907)) (node (lf 118209782145159) (lf 101167352135846) (lf 121510733373595) (lf 3375425)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 1925227) (lf 3391859))) (node (node (node (lf 13356032135) (lf 1917034) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 7315496973) (lf 7986667575)) (node (lf 7674566190327676371080) (lf 102816619602099) (lf 65426781003799) (lf 3424537)) (node (lf 101715631349909) (lf 106115288719529) (lf 6241820701) (lf 3162443)) (node (lf 88521156264080) (lf 9298010295745849426076) (lf 1062978719843958954) (lf 3359103))) (node (node (lf 5033385995) (lf 26941189349391) (lf 5436416017) (lf 8255332443)) (node (lf 10403111059) (lf 7852171315) (lf 972895731106496662) (lf 3195173)) (node (lf 50031738724379) (lf 67624059232299) (lf 14967070935) (lf 3539291)) (node (lf 100616656707719) (lf 630857) (lf 909359) (lf 128652524994576))) (node (node (lf 112711552835723) (lf 1071953480082833550) (lf 133605361361107) (lf 139104664395965)) (node (lf 1677910035) (lf 31339772796951) (lf 14564270233) (lf 3277107)) (node (lf 981886983818403986) (lf 1548349) (lf 16040927399) (lf 3359083)) (node (lf 11879653543) (lf 7047159881) (lf 65428794531923) (lf 117658213859356)))) (node (node (node (node (lf 2617434119) (lf 119859250413626) (lf 2617434119) (lf 2617434119)) (lf 102816082649227) (lf 119860459298954) (lf 1675407238955171892)) (node (lf 95667109314694) (lf 864788446912544936) (lf 14295916693) (lf 3350935)) (node (lf 963870386017198214) (lf 1515577) (lf 999920078253867210) (lf 3506497)) (node (lf 8117414155484147122316) (lf 139100906021021) (lf 109412288176132714901618730) (lf 3309941))) (node (node (node (lf 110510650499207) (lf 128657222615126) (lf 110510650499207) (lf 110510650499207)) (lf 11879686315) (lf 13758980237) (lf 16443449529)) (node (lf 7674638256168252833928) (lf 133603213615283) (lf 12618104419007622332438) (lf 3326235)) (node (lf 119309428072601) (lf 12416639145) (lf 139103053766869) (lf 3162451)) (node (lf 160532187676712) (lf 1441187618913452080) (lf 8389501005) (lf 3473791))) (node (node (lf 10403045515) (lf 61026184060943) (lf 14027391120) (lf 8255135803)) (node (lf 14161240211) (lf 7852236853) (lf 5973401685) (lf 3326245)) (node (lf 6107127819) (lf 11585104750433446281242) (lf 23623073872) (lf 3440993)) (node (lf 12282355879) (lf 1745101) (lf 1958063) (lf 100065759117336))) (node (node (lf 112711552966797) (lf 35737416622121) (lf 133605361344659) (lf 139104597278908)) (node (lf 47832447000599) (lf 65424767508503) (lf 51133398278171) (lf 3424567)) (node (lf 33537051025429) (lf 68723839311931) (lf 15235342503) (lf 3539307)) (node (lf 12416589993) (lf 15638012103) (lf 67627683307571) (lf 138548935098396)))) (node (node (node (node (lf 10134560903) (lf 1572928) (lf 10134560903) (lf 10134560903)) (lf 837765199746654346) (lf 5436448843) (lf 139104664576213)) (node (lf 10035389090457605750796) (lf 864788446778294416) (lf 16443482325) (lf 3547567)) (node (lf 10330573028832560988180) (lf 31339772715033) (lf 999919527894007962) (lf 3195205)) (node (lf 19193348118) (lf 139101174472877) (lf 130307900334251) (lf 3449251))) (node (node (node (lf 900812294652502150) (lf 138553095848026) (lf 900812294652502150) (lf 900812294652502150)) (lf 12685025453) (lf 15906611405) (lf 16376332472)) (node (lf 1812127763) (lf 133602945163411) (lf 122610110881943) (lf 3522845)) (node (lf 7969822186296669536392) (lf 12416622745) (lf 139103053766813) (lf 3490135)) (node (lf 12081004712) (lf 106115557171377) (lf 139104127639725) (lf 85771570872336))) (node (node (lf 13624369291) (lf 11142328842871013425166) (lf 63228026216531) (lf 68727731888189)) (node (lf 86321931657363) (lf 12148170901) (lf 5973286937) (lf 3162411)) (node (lf 120407060603027) (lf 103916399648923) (lf 23757406307) (lf 3539297)) (node (lf 1384489) (lf 14430052551) (lf 7315529777) (lf 117657945423896))) (node (node (lf 1140973579) (lf 35737416605713) (lf 5973385299) (lf 1007727)) (node (lf 5838659591) (lf 11437512781245968695334) (lf 12765696388745191374874) (lf 3211577)) (node (lf 10478164998020038606860) (lf 35738221912093) (lf 127558517047462) (lf 3375473)) (node (lf 15637881001) (lf 14027399305) (lf 134706483716307) (lf 128654538260526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fee13e82870ff5 0x1fec3e0827b0f8d 0x1f1e041825c8f83 0x1c3c3fdc7b10d81) (w 0x1c3a424c19f108f 0x1a7c38c484b8f62 0xef434e87168e33 0x158c2bd484d8d92)) (q (w 0x13a627483d8909f 0x1d5a428c7b10dc5 0x1fec3a948538f3e 0x1a0a42bc1a310ab) (w 0x1eba42cc6a10f5e 0x216e34187530f62 0x1ec4381485d8ab2 0xc540f883108e07))) (q (q (w 0x218642586e290bf 0x1dfa431c3170621 0xf62432c7af0f62 0x1a7c3654867888a) (w 0x1de2435c1a110d3 0xf442dd87210f36 0x1aae3ae86aa8ef3 0xda2436c21904e1)) (q (w 0x21c60a2886f8406 0x1b0437181a104ba 0x75418946c18d42 0x21443bf46e3820e) (w 0x21d613d83bc90e7 0x1eea43bc7b90d05 0x1b2e36586830d3e 0x21e637387870d8d)))) (q (q (q (w 0x156243dc0ed0621 0x195440b487d88a2 0x5640d0487f8ca6 0x220e103825c9103) (w 0x1bb2442c2c10011 0x6dc15586cd0f42 0x221e010803e8ddb 0x2226343857909a1)) (q (w 0x68a445c8790341 0xb6c161488d81e6 0x8e411e8674911f 0x224e381870e9123) (w 0x190a44ac1d70af9 0x1864305489789d6 0xeec42381a29133 0x227619d81be9137))) (q (q (w 0x227e3d387a90ea9 0x1d6a350c6a10f49 0x228e38b88a18eba 0x1a6437b48a58aae) (w 0x1bde42a85568d33 0x229e3d387a90e21 0x22a60af81630011 0x1d4c3a3c7b10e8d)) (q (w 0x205c324881c9157 0x22be34e8706915b 0x1b0c458c7a90e09 0x22be457874c9167) (w 0x2245ac8a9102d 0x22e60ae88b782c2 0x1d1c3d248b5916a 0xf4434b87249177))))) (q (q (q (q (w 0x1ed434148bd8dae 0x22761a0889c8f6b 0x9aa274c4e509d1 0x11c426548bf83ae) (w 0x1b9e34d86e69183 0x5ba461c71504be 0x1bd20b7c171000e 0x1bd638781718f62)) (q (w 0x1be2462c2a106ad 0x1e7c39e48c78d3a 0x1cea465c6c51193 0x1a64362473b8f62) (w 0x1b244638304919b 0x4660678118919f 0x2346410862f1005 0x9b2375c69f0dd5))) (q (q (w 0xa241e448d3841e 0x235e317880e91ab 0xf6246cc1d70629 0x1cec3a948db8a76) (w 0x237e3d487a691bb 0x18fa34ec69d0d91 0x7d40df46c989d6 0x1bfc3d186ce91c3)) (q (w 0xa240df46ff836e 0xab434886ee91c7 0x1c741e846918da6 0x23961a081be8ddf) (w 0x1a5e0db86970dad 0x2436bc05704e1 0xda41b280d5060e 0x186431f48e7841a)))) (q (q (q (w 0x238e14688e291d3 0xe241e2823706c9 0x190c30e88e091d7 0xe341b348ed8c7e) (w 0xd9c02e836491df 0x23ce428875291e3 0x23de2ab88f584be 0x9aa47cc8a30775)) (q (w 0x8642d648fb8432 0x2084315882691fb 0x23fe30c8608904f 0xeea480c5630b55) (w 0x75c13749039186 0x241e3d48748920b 0xc3a484c6190c75 0x195c41d490b85ba))) (q (q (w 0x238a43fc87f1032 0x1602485c1d71216 0x9c2486c1d70bae 0xdd43fb490f83ae) (w 0x212c3d7491186ee 0x68a425c6830776 0x1bfc1924913909a 0x85c36b83688dff)) (q (w 0xb7c07546d78d0a 0x245e29e8190922b 0x246612f88790345 0x246e2a183a5032d) (w 0x11b6272846d0999 0x68a272c75d0f71 0xabc1b247b98d96 0xaec188491d870e)))))) (q (q (q (q (q (w 0x1a6c3c2491f8206 0x173c2e687fe9243 0x17c2d685648fff 0x8e412385ac9247) (w 0x1dbe3d8876e924b 0x249e1bc820706b1 0xef2494c2790779 0x1e7c3c8492b9186)) (q (w 0x24b63d8878c8f23 0xd92497c8a70771 0xdbc10189318542 0x1a86350878c9267) (w 0x1e3616d82e306cd 0x24d61dc889306ad 0x1a2249bc1f7037d 0x436689398f42))) (q (q (w 0xdbc1b3493b836e 0x1e3e3d4878e927b 0x24fe12e88610775 0x1a2634586890001) (w 0x88a345c8df0f01 0x1ea43724781846e 0xdbc1dc47058e0a 0x224e44983589283)) (q (w 0x21ba4a1c3af0789 0x1a7c384486f86de 0x1c261bb881e8d3f 0x16c24a2c7030f49) (w 0x16c24a3c05d00be 0x1c524a4c05900b6 0x80c138469b8d36 0x253624f85469297)))) (q (q (q (w 0x236a34dc69b0f09 0x236e28b87858a6e 0xee44a7c6f50601 0x254e286836892a3) (w 0x9b23b9c7870ee5 0x9b24aac239047e 0xa9c1ab495783de 0x1dc63d4877092b3)) (q (w 0x19e24adc49508f5 0x1a7c1aa495d8b66 0x21ce439825c92bf 0x1cde38e87a10e6d) (w 0x102438e87a10e5d 0x25041b3472f87a2 0x258e1c6867692c3 0x147a4b2c5b50ccd))) (q (q (w 0x16d42f2496788e2 0x25ae307863a92d3 0xe9a4b6c1bd053d 0xb94314496f847e) (w 0xa6a4b8c63b0c86 0xdb214dc29d0372 0x16144b5429d8542 0x25ce2c2864292d7)) (q (w 0x1c724bac2db0691 0x1c761e880011272 0xa8e15182a51275 0xdb2152c2bd0629) (w 0xe241b44939857a 0x22f645e81b692ef 0x25e61e5823f078d 0x25ee33782e90761))))) (q (q (q (q (w 0x15524bec3f507c9 0xf5c2a548f991f2 0x1d743c445498a92 0x25fe23884cc8a97) (w 0x25424c0c49f0c0d 0x136c2aa49518cfa 0x18ec0ff863e9307 0x1fe404187c2930b)) (q (w 0x1a4634881b68ff3 0x261e21c84410161 0x12ca480c5d31201 0x19f40cf88cb9196) (w 0x262e42a85549313 0x514290898d833e 0x10cc28c498f8a2e 0x3d40cf49918a3e))) (q (q (w 0x265615e860c9327 0x1b0a4cbc2b10621 0x216c2aa49998f52 0x266e48387b290b7) (w 0x2676293868309fa 0x19ca4cfc8b306b1 0x17c20c49a1848e 0x68a4d1c5190a2e)) (q (w 0xee24d2c301119a 0x16d42c849a78706 0xfa4d4c6470b9a 0x7f41fcc02307f2) (w 0x26ae46e855883fb 0x5640cf49ad896a 0x26c62568554935f 0x1d224d9c1a9078d)))) (q (q (q (w 0x14044d787499332 0xba41b2499982b2 0x21542ac49b585c2 0x26e60a5819e936f) (w 0x2dc059801d007d 0x192429385009377 0x255e4ab8270937b 0x22ae27f88ab0aa9)) (q (w 0x102c34a870d0e69 0x16f42d449bf8002 0x152e2a5875a9383 0x190a3adc2bd0c11) (w 0x231c39f49c3860e 0x27164668300918f 0x214c2aa49c7833e 0x26dc0cf473d8e7a))) (q (q (w 0x1a0c272873e90a7 0x15524e4c4b509cb 0x1ecc34149cb8eaa 0x273e29a885a939b) (w 0xc4a4e8c61b0c0d 0x216a4e9c1cf066a 0xe2c4d949d58a4e 0x1e9c3d487b293af)) (q (w 0x19844ecc6830f67 0x1c9639283d093b7 0x27524eec3a11365 0x229c33349d58c92) (w 0x27861bb83b913bf 0x1cfa4f1c7530aad 0x4044e4473f8eba 0x279e10e888493cb))))))) (q (q (q (q (q (q (w 0xd6c4f4c69f0f75 0x21540cf49eb8d06 0x1d7c38c89a693db 0x1bee38d86fa93df) (w 0x27c634183010f76 0x27ce265802d0999 0x1ece34187b30cc5 0x12d24fac2db0c7d)) (q (w 0x1bec18249f78e7a 0x27ee26a864293f3 0x155c42ac8550341 0x27fe080819e93fb) (w 0x12ca432c8650d05 0xc3a3abc7571192 0x174c3434a01865e 0x15f40f886429407))) (q (q (w 0x7442be4a058b16 0xacc3044a078b16 0x1ea44e54a098c3a 0x1c841e847a78f4e) (w 0x272e3a985548e43 0xf92505c1010601 0x15ec506c57d005e 0x284630c8672941f)) (q (w 0x278a509c15906b5 0x1ebe34187af0f62 0x2ba3d8c5270c92 0x183c33249e3806a) (w 0x1874159860a942b 0x28660ac8500942f 0x182a391c72307a1 0x1cdc1e849f593ea)))) (q (q (q (w 0x1d363ae874c8e6f 0x1a0a50dc1690a3d 0x27bc2aa49e993d2 0x16a4030841693df) (w 0x27a41ab4a1d8b56 0x287e1b783c493d3 0x266e341899b09fd 0xdb2510c38b06cd)) (q (w 0xc741de4a23828a 0xc44015830e944b 0x28a6199863e944f 0x24520f9c1f3110d) (w 0x153c4b34887819a 0x259e1d987c0922b 0x246a236c10508d9 0x41c4e9491b80ee))) (q (q (w 0xefe1df890a93a7 0x2672485c64b124d 0x195c4cc49278c92 0x267631789e49333) (w 0x2349c6930001 0x1a3400046958d2a 0x634780008d1b 0x6da347c6cd036d)) (q (w 0x1b440db46cd8d9e 0x1b4636981b68d9f 0xf420dbc6d5036d 0x1e7431843d18e3e) (w 0x1b4e3dd86828c63 0x1aea341c7b70d05 0x1e7c35746bb8f52 0x1aa63c386a88d5f))))) (q (q (q (q (w 0x1af2358c75d0d61 0x1c6c35646bd8eba 0x1ace38d86b28d5b 0x1d8235fc71b0d7d) (w 0x1e8439346d58f42 0x1b663d086d88e37 0x1a3236fc7a10dbd 0x1e8c366468d8f46)) (q (w 0xf463d183d08d9b 0x1b3a000c79b0001 0x1e6c39046cf8f36 0x1b463be86d08e3f) (w 0x1cca390c7510e55 0x1d4434947278ea2 0x1c8e3a887228d27 0x1bca35bc70d0d6d))) (q (q (w 0x1c3434a46f38e1a 0x1c3602e89228d2b 0x223a395c64b13c1 0xdd41dc47338612) (w 0x1d7602e82208ea3 0xdb41b382390441 0x1df600380d70ec3 0x17923c3c8590e1d)) (q (w 0x1a6c2f2479b90ca 0x1bc634986f08f3b 0x18323cfc4931301 0x171a3d0c609092a) (w 0x1a523d1c677048e 0x68c3d4c0ff01f6 0x1eee1c086968f6f 0xeea491c39d0791)))) (q (q (q (w 0x11e24c0c3770d36 0x36423c49e181a6 0x1e763ce83ba93cb 0xef2515c68b0cc5) (w 0x11643054a2d8f0e 0xc3a518c2a1145f 0x28d631e8a338ad6 0x19e2431c2a110c5)) (q (w 0xc5c50f4a37871a 0x28e62da879a943f 0x12cc0a284590a31 0x264c4c486ca9477) (w 0xf8c2694a3d81ea 0x21dc34e819e947f 0x290e38c83b89483 0xee2522c7a50cc9))) (q (q (w 0x1d2427f47878f0e 0x29262f88664948f 0x16c4525c23d0b91 0x293e07b84b2949b) (w 0x21ea528c0270011 0x16d43d94a538542 0x16e42db88bc8f67 0xf1c11f82988b6f)) (q (w 0x21942f045b98796 0x1a5439683dc90cb 0x1e8e3d1867294ab 0x51428d4a578c46) (w 0x188c3394a59880a 0x297622c84cc94b7 0x297e1de869b0bcd 0x29860a6852b09fd)))))) (q (q (q (q (q (w 0x1192531c3311365 0x150c1ec44658e6e 0x16d433045418a82 0x132c069847c8e6f) (w 0xb841b34a6589a2 0x29a61ef857a94cf 0x16a2427c5d3109d 0x29b62e98a6b8ac6)) (q (w 0x29be30f846b0c0d 0xc4a538c6210c11 0x10d420c4a7383a2 0x29de1cc81be94eb) (w 0xe04331822f0775 0x28fe0878a3e94f3 0x199253dc6970ed9 0x228c2aa4a7d8f4e))) (q (q (w 0x2a0636e81c494ff 0xfde2c183f70af9 0x2a0e1b683950441 0x2a02542c38d06d1) (w 0x1d5c2aa4a878d26 0x2a261ba88f88eaf 0x2872545c5350aa9 0x28762b18a6b0866)) (q (w 0xb12546c3e309a1 0xdb41b48a8f85ba 0x2a4e37b819e9523 0x87454ac16106d1) (w 0x146c06b847a952f 0x2a6e1bb884a9533 0xda23bec0d90ef9 0x2a7e1c48a9d842a)))) (q (q (q (w 0x2a861ea83df14c9 0x17ea52ec0ed14b9 0x106428d4aa388b2 0x11ec00380d7154b) (w 0xaf41874aa79346 0x2aae523819e9553 0x155a556c6970f31 0x14e41ec4aaf8a6a)) (q (w 0x10fc5254ab18a7a 0x82a525c5a90b62 0x1342105c6cf0dc2 0xccc1e243e187c2) (w 0x15ec01781dc8d9f 0xb6c16346e18afa 0x1342559c3150626 0x18fa55ac3df09ce))) (q (q (w 0x216c18b8ab789aa 0x10341ec4ab98772 0x118407d84b69577 0x139c27183d8957b) (w 0x29a62c48a68957f 0x283a560c10f1519 0xf62507c57b07ea 0x18a2561c4ef09da)) (q (w 0x22842ac4ac585c2 0x2b261a283ca958f 0x190a54cca990a2d 0xddc1dc4acb868a) (w 0x2b3e1bb83ba959b 0xac0f8830b03b9 0x18f2568c4d10afe 0x190a569c625065a))))) (q (q (q (q (w 0x2702568c3df15a2 0xe5433c49c1881a 0xe4433b4ad58b7e 0x1b6c0e24ad78c4a) (w 0xda406a82c495b3 0x199a56ec36515b7 0x1b7c1044adf8bbe 0xaec18a42098d1e)) (q (w 0x2b862b884ce8dbf 0x190c31f8313092a 0x1782571c3390216 0x1d64490866112d6) (w 0x18fa4b5c75511be 0x11642674ae5865a 0xe3c157836695cf 0x2bae174862895d3))) (q (q (w 0x2bb62df83a50cf1 0x162c577c3370c85 0x26064c085e695e3 0x67a579c5c30cf1) (w 0x56427f4af581da 0x2b1e563878895ef 0x15ea57cc02d12f9 0x18745724afb897a)) (q (w 0x24be497866495cb 0x284223bc4770c19 0x10044274afd8f0a 0x162431d4aff87ea) (w 0x290e1b78a429603 0x145a581c0f3033d 0x2842582c43f086a 0x76c1894b078a76)))) (q (q (q (w 0x2c1455f4b09820e 0x160a582c4710a9e 0xd9a585c02d0c02 0xadc3054b0d857a) (w 0x2c145834b0f8c3a 0x27943044b05957e 0xe241e249e58c0e 0x2c460018110960f)) (q (w 0x26fc39683cf07b9 0x6402780bf0d2a 0x12cc25884fd09fe 0x293e26d8a4e89fb) (w 0xf6252bca5707b1 0x190252dc78514b6 0xd9a589c60f062e 0x2c5e1708b1585d2))) (q (q (w 0xf7258cc54b0bc9 0x6625984b10032 0x13f6327845f09f9 0x1a5a58dc3d50a8d) (w 0x68258ec281050a 0x4040d14b1f828a 0x2c8e0d583c69643 0x1852592c333078d)) (q (w 0x67a3cbc7230f2e 0x185227dc4b309f6 0x121c3cb4aad955a 0x198422482d785ae) (w 0x11ac4e844878cce 0x199c16b8660964f 0xae615c860a85af 0x13f2594c3db0969)))))))) (q (q (q (q (q (q (q (w 0x15543a9873b0e8e 0x10242c844fd8c56 0x2cae0ed85808b23 0x1e4a596c49108f9) (w 0xd1c3214b2f8e7e 0xcdc31e4b318b16 0x152c2f34b338b16 0x12ca59ac45110fa)) (q (w 0x117c2584b3788be 0x2cee44283669673 0xc3a457c8af06b1 0x189431f4b3d8542) (w 0x2d063128676967f 0xd625a1c0f31349 0xac0884b458d3e 0x2d261a18642968f))) (q (q (w 0x27fa5a5c2430ce9 0x18a25a6c45f148e 0x2d4631e8b4f8936 0x2c662288b1910f9) (w 0x1e25a9c2e90c79 0x53c27f4b55886e 0x2d662c285e696af 0xda25adc1d904dd)) (q (w 0x194c4054b5d843a 0x27be29a89ee96bf 0x2d861c1853511f1 0x25a25b1c5630b61) (w 0x277c56749698b9a 0x2596323896493bf 0x1a525b2c69b12d1 0x19925b3c15102aa)))) (q (q (q (w 0x2da61be83b905a6 0x2dae13a82770d1d 0x1a4a50cc6571431 0x2a225b6c15302ae) (w 0xc841dc4a898a52 0x9dc0db4b6f86e2 0xb741b64b7184ea 0x5941b44b7386d2)) (q (w 0x126c248860696eb 0x2dde046826e8937 0x126a5bcc21906d1 0x124423c4b7b8ac6) (w 0x2dfe16e867696fb 0x9c25c0c04b137d 0x15f23c0c26f0f02 0x12444f04b83839a))) (q (q (w 0x2e1615b836493c3 0x16c42d58435082d 0x2a6e3258a9a970f 0x2e2614a83410795) (w 0x248a5c5c33b078d 0xb041b349238526 0x2cc0fc83f8971b 0x32c0cc43f9815e)) (q (w 0x100c4dd4b8f832a 0x19e25c8c0b70402 0x29325c9c23f0486 0x1822526ca6b0ac6) (w 0x9aa535c2b70c3a 0xe1c0df4b95839a 0x3541b24b978712 0x18ac59b4b9986d2))))) (q (q (q (q (w 0x2e6e0a681a0966f 0xde4485894512c9 0x25163c285189217 0x1bac5cec1c104bd) (w 0x2e8617082c4973f 0x21ca5d1c6eb04b9 0x1462439c969040e 0xeea5d2c3d90932)) (q (w 0xb741d848939126 0x225d4c23f174f 0xb841614bab81a2 0x18325d6c60d0c0e) (w 0xb843064baf88e2 0x24ea5d8c4710c0e 0xb0c30642298452 0x2a425d8c4711762))) (q (q (w 0x26445d24bb3842e 0xa1c5b28ace974b 0x2ed60eb831296cb 0x15ec2c181f503b9) (w 0xdb41c382c4976f 0x1c141aa4bb986d2 0xa9c1b688129777 0xf7c1ec4bbd8542)) (q (w 0x25a42a5855a977f 0x2f0621f85468ab7 0x242a5e1c6770cea 0x9f43e24bc58a6a) (w 0xc14101829c978f 0xa76428817104b6 0x16143078a2b0bc5 0x17ea515c6430c7e)))) (q (q (q (w 0x1bac12d4bc98f1e 0x2f3615382fe9797 0x96a512c27b1449 0x1a94032486190c2) (w 0x19bc57540658002 0x2f3e12385c88d4b 0x160a5ddcbbb04c1 0x2e925e8c0270052)) (q (w 0x2e9626984cd07be 0xd9a5e9c5850bc5 0x124c28d4a839506 0x2cf25eaca1b08f6) (w 0xc6449d4b3d8382 0x2f661c088bc97af 0xb742d7835d0585 0x16f433986750866))) (q (q (w 0x142c1ae85ae97b7 0x254a2d7c6730cea 0x1a1428d49538ce2 0x14443434bdd8b62) (w 0xd7c5ee4bdf8b32 0x19da4a9c9530cee 0x166c1ae86870a0a 0x223c2d78bdf12a6)) (q (w 0x2afc20089e50c7a 0x181c06c8bdb07b2 0x16be24d86190c12 0x6fc2df83950ce9) (w 0x18fc4c2888f05b6 0x182430380d90b5e 0x10d42d845af8c32 0x20c3e449538b56)))))) (q (q (q (q (q (w 0x40431784b297b7 0xc4be8bb697bb 0x12c44154bdf843e 0x1cec49085e30d02) (w 0x1fb2258c7530eb2 0x2a2a5f0c8130296 0x161441987ed0962 0x9bc2c1827307b6)) (q (w 0x86c0048bd103b2 0xadc16f819717be 0x17042c581bf05ba 0x16c450785b30886) (w 0x144c2828a6d149a 0x174c25c89e50a22 0x36422c85af1406 0x126c26a86090c0e))) (q (q (w 0x202431788348963 0xda402f8416949b 0x11bc2d582470b62 0x6fc10a895307b2) (w 0x18fc447898505b6 0x181c258860901b2 0x269608089a497bf 0x12c431d858917bd)) (q (w 0x2f7e13d881e8963 0x174c2584be38bc6 0x16ac5e783688963 0x257c3694bcf92a6) (w 0x16cc2908a3692bf 0x2f9e2eb826c97cb 0x9b4135805714a1 0x2fa61b48b9914a3)))) (q (q (q (w 0xc525f5c20d037d 0xd9a5f6c1d5020e 0xf925f7c36d0472 0x158c2c14bf187ee) (w 0x2fd62b1857c97e7 0x9aa5fbc2e306c9 0x160a5fcc1f703e2 0xe5456e4bfb87b6)) (q (w 0x2ffe21f85c697fb 0x171a600c6770cea 0x8443c04c03847a 0x16fc2d54c0584e2) (w 0xda2603c5d50422 0x2fda604c20d12aa 0x14a43fb4bf785b6 0x115c4334c0b8a4e))) (q (q (w 0x147c4c8841890cf 0x303e0ea8314981b 0x304619e8343037d 0x1602609c5d5170d) (w 0xb141b34c158ba6 0x14d441f4c178f1a 0x28da60ccc0b0fe2 0x186433a4c1b847a)) (q (w 0x1cf639e8b36983b 0x2ffa60fc387078d 0x2ffe33b86750432 0x304a610c2e517ee) (w 0x17544364c138432 0x28be3078a2e90db 0xf2a611c21917f1 0x30841e34c258686))))) (q (q (q (q (w 0x27cc0884c21870e 0x2f445ad4c27899a 0x30ae0e58b769853 0xa3c0e5808d04d1) (w 0x10ec1fe845284d3 0x94015826e985b 0x2eac618c685185f 0x151a619c313061e)) (q (w 0x127c2a084390f0a 0x30de2e785e6986b 0x115622a83d308ad 0xba44da805d06cd) (w 0x90c135445785c2 0x88a61cc685047a 0x2fe4111c26f00b2 0x30ee0fb81f10372))) (q (q (w 0xf125bac39716e9 0x30d433c4c3d871a 0x195c5ab4c358cea 0x18941c8867496af) (w 0x31061a18c3c987f 0x2192621c64d10b1 0xe8c33b48658b6a 0x9740238358988b)) (q (w 0x174432a88510e06 0x162c2be4c47840e 0x312e29086789893 0x5ca626c58907b1) (w 0x6f41d64c4f80be 0xccc58343ab8756 0x15041d2867a875b 0x314618e8a2c8cf7)))) (q (q (q (w 0xb1a629c3330c85 0x3156170860301b2 0x315e3ee84db1055 0x198a62cc2e1061d) (w 0x16413546a18d42 0xc3c06882c698b7 0x17543434c5d8626 0x316e62d826e98bf)) (q (w 0x31860fd81f504dd 0x6fa3cdc2870f35 0x85c5d54c63839a 0x1a1a632c36706d2) (w 0xf443b44c678bae 0xf1a0f1c1e30b0e 0x17923b4c3450716 0x31124aec52112ba))) (q (q (w 0xfd42c04c698c42 0x1f9a636c40118d7 0x189c1ec4c6f8296 0x31c614a81be8c4f) (w 0x38c0a14c738526 0xa8430782ea98eb 0x5f41ab866501ba 0xde435d88b111be)) (q (w 0x174444140dd8c96 0x2b0c19f8c749107 0xf4c1eb84f098eb 0x278625d89e098ef) (w 0x2d52352c49f0d49 0x153c460405580aa 0x23f62ea88fc9183 0x2e523b4c1a90ed1))))))) (q (q (q (q (q (q (w 0x43c6074b558bae 0x293e3178a4e972b 0x308259cc62b1671 0x138c5714c0f837a) (w 0x2d6e2eb8b5a95c7 0x21ca432c5cd10c9 0xc04a48738ba2 0x1408b40938126)) (q (w 0x19245304095822a 0x45e3158abc822b 0x2872530c0071765 0x173c5f14a1d8ba6) (w 0x21963238864957b 0x2225d9c62b1885 0x2aca044c0010d4e 0x175c48746a783aa))) (q (q (w 0x30861c1892e97c7 0x2832621c5210a31 0x6fa427c84f0ac6 0xca41e24a0d98c2) (w 0x31ee16e831098f3 0x87a63ec05d14a1 0x31fe2d585a900c2 0x29b40308237043d)) (q (w 0x29ec2c3421f9202 0x32062ba860894f7 0xc42641c1ef18b9 0xc3a642c63d05c2) (w 0x254c2e44c8783ae 0x2fc42c14c898b56 0x322e067816c97e3 0x9bc62d80250121)))) (q (q (q (w 0x45445d8664991b 0x3246201803e991f 0xd9a03dc44300f5 0x1d741b34c93819e) (w 0xe1c0de891d0ebb 0x325e0858310992b 0xd9264cc54f0d0d 0x8345f44c9b847a)) (q (w 0x327e15781be993b 0x18a2650c289160d 0x1b443854ca3892a 0x329614683c48e17) (w 0x17c0b64ca78686 0x2fa2654cb9906d2 0x181a655c2190baa 0x11c44f94cad88e2))) (q (q (w 0x5240a38694995f 0x32ce07886949963 0x30da65ac1650a35 0x25a265bc7591242) (w 0x327a345c9650d16 0x32e61b683690726 0x16b265dc08d04e1 0xa5464f4cbd8ba6)) (q (w 0xaf41b24cbf8526 0x330e64f8a269983 0xaf4554802b0621 0x73c64f8310998b) (w 0x2c743924cc78056 0x332e26081129993 0x1602666c36f06c9 0x18fa667c5d707c6))))) (q (q (q (q (w 0x4fa668c6230932 0x941894cd3820e 0xfec3214cd5804e 0x2cbc2fd43fb87fa) (w 0xaf41578628965f 0xdb402b895499af 0x336e0ea827099b3 0x316a66cccd906c9)) (q (w 0x90c2d54cdd847e 0x4341884cdf9912 0x310e22c8c4299c3 0xc4418981d1193d) (w 0x33963bf896899c7 0x44a673c1d117e1 0x314c1898129097e 0xf1c64f81fb03de))) (q (q (w 0x1992674c3670d9e 0x314a517c4ff145e 0xa345aa4b5196a2 0x33b60b38a5099d7) (w 0x291632488591489 0x33be31e8b4f0c85 0x33ce1a18cf18b16 0x18f2675c21919d5)) (q (w 0xa9c1804cf58686 0x191435085f899ef 0x2fdc5fc81be8d43 0x33ee19e81be99f3) (w 0x6fa67ac63d19ea 0x33fe1968cfd866e 0x2452680c39106cd 0x18fa681c05d00c2)))) (q (q (q (w 0x1df43054d058692 0x26864d086769a0f 0x22f2614c6851851 0x7a41f888bd89ae) (w 0x15642ab842d0462 0x27c05083bb077a 0x1fec354870f0ea6 0x153c41640a18d8e)) (q (w 0xac6158830e8463 0xfc61898107035d 0x2204216c14b0fe1 0x186431e46a98342) (w 0x342e32a83589a13 0x19d2216c1590859 0x193440c4d0d871a 0x3cc3ef4d0f8ca2))) (q (q (w 0x5343f447df8202 0x1f6407a88149a23 0x1f5c07a88069a27 0x21e444047df8fbe) (w 0x23cc12e4d1584ba 0x2f2e5e586d291e7 0x2e962a784711749 0x8a268bc1010605)) (q (w 0x346612f825b0092 0x330268dc14b1605 0x9ec1dd4d1d842a 0x348618e83b89a3f) (w 0xc3a691c4430b91 0x162c5a44d258666 0xcfc19681109693 0x22693c0070006)))))) (q (q (q (q (q (w 0xac17484571926 0xb84172830f0622 0x34ae3a481149a53 0x244a696c0850d25) (w 0x1e62697c2790106 0xb3c15586150de6 0x1bce3078ab68557 0x20ba698c6650aaa)) (q (w 0x7e414b4d338ba2 0xf220fcc0b3015e 0xc1c1354d358522 0x14ac6474d3786ca) (w 0x6fa647c3830c92 0x182a69cc33f068e 0x253c5124d3b857a 0x168c110494f863a))) (q (q (w 0xa4c1e445a38bae 0x195c45785009a7b 0x34fe0eb8c38915f 0x350612482430165) (w 0x1c8a0e5c1cb04dd 0xdf43dd4d438a5a 0x330e4e98cc28f77 0x1eba6a2cb1d0f31)) (q (w 0xb4c3cb4adf95be 0x198c1dc85310a5a 0x351e2da864712ca 0x3526298852d0e49) (w 0xb4e1698d450c29 0x350a6a2c4130b61 0x17ac62e4d438a62 0x7ae0f58a7a9a97)))) (q (q (q (w 0x96c12e8013038d 0x17841f78558838f 0x18c253dc681089a 0x14b439746318d2a) (w 0x3362397c5270a62 0x29ec3974cd9842e 0x237c49088a112ca 0xeec38887150e2e)) (q (w 0x574004472f8b6a 0x353e2028a189a9b 0x178c2f283eb0b0d 0x354e1fb83d89aa3) (w 0x1b6634786d9038d 0x24842f2865b0aad 0x355638b88a10e2a 0xf923bcc42b0ef1))) (q (q (w 0x355e1fb858317a2 0x35662ab814510a9 0x28e26adc5270aad 0x165a51cc6470b9a) (w 0x1c0c3b7835914b2 0x29660aa86888b2f 0x31226aec5dd0ab1 0x17542b18c49839a)) (q (w 0x198a6b0c1bf1abf 0x1ee26b1c60f0bb6 0x29ec6a34d6581da 0x1c64450877f0f4a) (w 0x164c3bb87750ede 0x14726a3c6810b6a 0x1e8423c4d67828a 0x7041824d698c1a))))) (q (q (q (q (w 0x35b61f484649ad7 0x28be46f8907145d 0x23926b7c39d037d 0x23961e483cb073a) (w 0x26ca6b8c07d04dd 0x23946b9c3990676 0x88c5aa48e58352 0xfa424787969aeb)) (q (w 0x155c0be8665084e 0x35de29a85550cce 0x23964728d7311c5 0x6961ac88b30349) (w 0x35e630e833d0c7d 0x1eba6adc4511ab5 0x3f43444d7b8a6a 0x35fe1f4871c9afb))) (q (q (w 0x10c24780bb0022 0x15542ab86650852 0x5fc0be81a1033e 0x1af434e88a10f4a) (w 0x14d41ab87070e06 0x10e32583790296 0x36060ac85271525 0xef26c1c6190ced)) (q (w 0x90c60e48a5914a 0x312e2d98c4a9b0b 0x28426c3c5e50aae 0x11246644d898b66) (w 0x362e282860a9993 0x363638787fb1605 0xd5a6c7c58b1a11 0x3646381885905f2)))) (q (q (q (w 0x360a6c9c4591131 0x14a45ab4d9586de 0x120e24186169b2f 0x2a8a30bcb31037d) (w 0x37c0c94aa38c1e 0x256632889589b33 0x366e1dc82f106ad 0x3676387870312b1)) (q (w 0x2a4a6cfc39f037d 0x16fc60e4da188a2 0x1b4c38c8ab89b47 0x36962c486429573) (w 0xc126d3c2f30345 0x29626d4c2610336 0x16d42f14a5982a2 0x35f607c8d7c9b57))) (q (q (w 0x1a2a6d6c33d078d 0x149c332468b84fa 0x1744103895e9b5f 0x17e424185fc92bf) (w 0x16ba241c7990abe 0xe6c6cf45af8ac6 0x33d62c58cf49b3f 0x1e1433b4db19b3e)) (q (w 0x34b60438d2c9b67 0x36d64f5819b04c1 0x3542241c7650905 0x354a6a8c22d0466) (w 0x187e2e985630c3e 0x354e60a85650afd 0x28ba6dbc87904b9 0x36e6325852702b2))))))))) (q (q (q (q (q (q (q (q (w 0x36e26ddc56317e1 0x23163258159118a 0xf461e8874309c1 0x1d0e11b82430b59) (w 0x16d4623872f0b29 0x1c3c3b7864b040e 0x16561bb827b0776 0x3b44288b9d0625)) (q (w 0x1cbe1dd889b0e1e 0x2eaa5cec20706a9 0x2ed41878c5b185e 0x316c6194c2f83ae) (w 0x360c20085409867 0x29c2623c8e91a12 0x187a538c5630566 0x69c0ca461f8b7a))) (q (q (w 0x178c2908d889b73 0x342426a858511f2 0x281c0df4d8991d2 0x31ae63584f0940f) (w 0xce42c484ef0c85 0x25ce4b98c369b7b 0x36fe16e82e3061d 0x37062e7827b1535)) (q (w 0x31726e1c1c918b9 0x3b41894dc58c4a 0x2a626e3c1a30382 0x342a6e4c6230b32) (w 0x1c1610388830e0a 0x1926e5c0e30751 0x3c42178045046a 0x5fc1ac866701de)))) (q (q (q (w 0x1afc34f88df1372 0x192c3af875510d2 0x20ea022c14b06f2 0x23e2032c6470c92) (w 0x191441e442f84f2 0xab637882ac8d7f 0xe3c378c393037d 0xc6c13f81b69b9b)) (q (w 0x373e1dc83bb0632 0xdf434b82830141 0x35246a18dcf0702 0x1fec3a9870f0aae) (w 0x21bc12e4dd19642 0xc6c5ec486f8776 0x244c44d844b0632 0x15625ecc1011ba2))) (q (q (w 0x2db40db485790ae 0x27fc5b4831b0702 0x21a446f83bd0776 0x19243af87550e32) (w 0x7560ea8c329ba7 0x154254ac2171529 0x8ec0cb4dd5894e 0xec26ebc3931972)) (q (w 0x37661b3836d0472 0x600086b502b5 0x2c844ff81471a59 0xc643af8b7110d2) (w 0x14d45b089ef0aaa 0x68c43c82609bb7 0x1744323885a90f3 0xec45ae80089bbb))))) (q (q (q (q (w 0xda25aec1b913a6 0x2eca6efc247047a 0x104c2a84de18ba2 0x8741b483b1124a) (w 0x28be3248a2e9bc7 0x1ff26f2c1d1061d 0x95c03e8de7941a 0x201447c8b2104af)) (q (w 0x37a631f863d09aa 0x22841dd85dd0aad 0x1eb43d587191bd7 0x37a66f4860f0cca) (w 0x119c0ad86b70e71 0x1c6c1ee4467818e 0x12dc26c80150dde 0x27fc023846717ba))) (q (q (w 0x149c40281011642 0x21646f485310a5a 0x183c55c46b78e76 0x1f0a39ccde90cca) (w 0x26c3e44ded88a2 0x15646f68b211bdf 0x37ce14387c29be3 0x37cc18c8d43036d)) (q (w 0x183c331822f845e 0x37c426a84d90c7e 0x1e941dd81e50e72 0x1ade35b870f0ea6) (w 0x1d4c36188df1a61 0x358c31f4d318ff6 0x21dc1dd8d5d09aa 0x1a7446f870f0ea6)))) (q (q (q (w 0x1adc6aec6c30ff6 0x37a44ec87388d6f 0x358e23080008e73 0x2f7425a8047002a) (w 0x20140808b2113fe 0x37c41dd4de98e76 0x37a66f4870f0ea6 0x56c23080c50bf5)) (q (w 0x27fc023871f0d6a 0x56e49688051642 0xeec33181e5045d 0x183c0ad870f0f4a) (w 0x37a426a84d90c7e 0x1ce4298852d0a4e 0x20adcd5d0d6e 0x11c009822f818a))) (q (q (w 0x2c844ff8d170602 0x1ce429388050202 0xee438787fb02e2 0x8643fe415b82b6) (w 0x1f0c405842f08c3 0x31c00a8000885f 0x27fc5ee84b5008e 0x1cec21781011642)) (q (w 0x10be1a585550ea6 0x37b46f98d550775 0x9bc3fe46b58cfe 0x9cc03e81c104a6) (w 0xab606282ac8d6f 0x1c4446f85b70cd1 0xab418286b70776 0x11c1a5831b0632)))))) (q (q (q (q (q (w 0x8bc1804d5d802a 0x1cec25b80151aba 0x11c233810102e2 0x177c334422f8696) (w 0x35761dd86698aae 0x8bc38787530f4a 0x183c35a8b2113fe 0x135426c84d70c7e)) (q (w 0x19143248647085e 0x1fe413c893e845f 0x1f0c40582190ffa 0x37bc2ac442f8406) (w 0x1cec38c87530776 0x379a49fcbdd0e82 0x24fc26a864317b6 0x27fc03e804708ce))) (q (q (w 0xd2c117852d1642 0x191c21786450c92 0x9e43fe422f8cfe 0x118623087ce927f) (w 0xf9c6a18dcf16e2 0x4042aa84b50ab2 0x373e1dd83b90632 0x1a5c13a827f08c1)) (q (w 0x18fc30786691a92 0xc646e784d509b2 0x1d4c1dd83b903ca 0x1fec46f88c90e1e) (w 0x10bc11786c30d8a 0xe4c0ad867f0c8e 0xdb41b3836f071e 0x259a13fc1750696)))) (q (q (q (w 0x9cc3238dcf04d6 0x11446e8442f8776 0x259c13582190f9e 0x1adc139842f09b2) (w 0x1d4c18283bb0382 0x1fec34c88c90e1e 0x10be08086470d8a 0x1f45ed89570ff9)) (q (w 0x6fc217822f1642 0x9e444d422f8542 0x8543fe87cf17b6 0x8bc1c98369041a) (w 0x1ad432381750202 0x11ec28e442f84fe 0x20f431f805509da 0xadc17082b5032e))) (q (q (w 0x11860de838f01c6 0xed426a8bd30c85 0x24843a983010aaa 0x1b1436387fb0d32) (w 0x1ff410c882e8d6b 0x1ad4590495797b6 0x1c644944bd38202 0x1c043af87fd064a)) (q (w 0x202c36885570432 0x77c5e987c31bda 0x9e46db8b20864b 0x8543fe87cf1016) (w 0x255c19281bf041a 0x197c32e83690406 0x10bc1b7838106fa 0x191c324864508c2))))) (q (q (q (q (w 0xa8408d84a70cfe 0x1adc6d4446184fe 0x1bac0808a410f72 0x1f0c368c6d30df6) (w 0x1ff43ff884b04f2 0xda4101820d042a 0x5d41a5815b0726 0x69c230827f0542)) (q (w 0x11ec28e85508e03 0x65c31f805509da 0x38c15b82e1056a 0x1c040de838f056b) (w 0x1c060d3827f094e 0x17ac27b852d08cd 0x2d3c02384b30aaa 0x18f432189ff09aa))) (q (q (w 0x95c34e873f1142 0x27c418089a50df2 0x1ca212bc101076a 0xf9c00d83dd0d9a) (w 0x2cc426a84b50ab2 0x1a644648753060a 0x40459086c50ff6 0x16d43cd401b83be)) (q (w 0x14743e684510b9a 0x4c4301819700aa 0x318431e8643169e 0x1f45ed89570ffa) (w 0xda415081a70036 0x13544e5401b837e 0x1565908b310ff6 0x129c00d84f30aa1)))) (q (q (q (w 0x149c5ec87cc8037 0x15542ac83e70a5a 0x1fec4648753096a 0x1b360808b210d8a) (w 0x69c25382b50035 0x6e1b7837d0702 0x1ff43ff8bdb0f71 0x40400d820d042a)) (q (w 0xda40d3846104fe 0xef200dc70106de 0x9fe42c870f050e 0x201215acba30da5) (w 0x158c6b4401b8036 0x197435a44619076 0x19fc080822f0cbe 0x29443fe422f8542))) (q (q (w 0x1c9235ac27304f2 0x155c26c84d70896 0x1ad41dd865f0aaa 0x78418c82250d2e) (w 0xd8c1828301045e 0x1f3441e84610542 0x129c32386490c8a 0x1a640b2815d02ea)) (q (w 0x1b143fd87530e1e 0x8be080814513fe 0x149c106893f0f99 0xd2c69883bb02b6) (w 0x35220adc7fb0e1e 0x1c062aa8559089e 0x77c598869709aa 0x1ca60b287cd037e))))))) (q (q (q (q (q (q (w 0x155430bc4d50c2d 0x1ffa394c7290a4e 0xdf4394820d042a 0x5d41b2815b0702) (w 0x27fc3fd875302ca 0x56e08081451482 0x9cc12a826b0ff9 0x109c33047298382)) (q (w 0x135c6a487250aae 0x135c30a879b89b2 0x1f3434b87990e02 0x107c26c88bc927f) (w 0x149c4de85550aae 0x1ca41dd8381127e 0xc042f581e10632 0xa841b182c5060a))) (q (q (w 0x5741178a4102b6 0x1b0c46f890702ca 0x1fec3a9870f0d32 0x4040a289ff0d8a) (w 0x1f401888b482b7 0x12d4366852707b6 0x135409481350aaa 0xc1431f81c10e52)) (q (w 0xd2c150836305c2 0x1a640808165034e 0x1fec3a986c51192 0xef2117c14513fe) (w 0x1c02141c31b0506 0x1f3414186970f36 0x155c2ec86608d9b 0x183c53c86cd0a4e)))) (q (q (q (w 0x69c520822f05d6 0x237c0c1818102ca 0x1fec3a9870f0d86 0xb24080814513fe) (w 0x20f415b8460845f 0x8bc32386490c8a 0x5740d384a702b6 0x6c402818302ca)) (q (w 0x56e3dd879a8037 0x27fa117c5d10ff9 0x1552230c101138a 0x22840cf84ff0956) (w 0x1c3c38b87fb0e8e 0x202429386b5077a 0xa841b184610f86 0x24a43fe46b5828a))) (q (q (w 0x6fc3fd820d0e1e 0x202a366c80913fe 0x83410a87fd0ba2 0x2fac3fe4701837e) (w 0x1c3c68b83bd04aa 0x27fc36287fb0d32 0x26c3d842558e02 0xef40d087c31012)) (q (w 0x290438788690202 0xd9412a88590da6 0x24c204dc1450d6a 0x20243e684610d9a) (w 0x5940c1809b0c92 0x6fa04dc14502ba 0x1bc41b481970476 0xcfc1a3812f0136))))) (q (q (q (q (w 0x6e0d3801b062e 0x22ac2aa84af13d9 0x12b4555409b8cfa 0x2012097c09b0952) (w 0x6e00d81838c5e 0x262212ac70b0709 0x1ca41dd438589ea 0x1fec34c870f060a)) (q (w 0x6c41944a98d8a 0x13d658480088037 0x58435ac339123e 0x7d46eb8c9e8d9b) (w 0x18f409481310626 0x6fa378c3390c7e 0x65a385c9d31bae 0x1992394c36900a6))) (q (q (w 0x22f629388b58c92 0x1ff44b38bdb1135 0x7ec18980ed04d6 0xe4c1ae8c9f03ea) (w 0x1c2c004872906de 0x335c5a780e50c86 0x69c15e82af0de2 0x190a378c339123e)) (q (w 0xe3c1c9812911c2 0x1bc41b38311061e 0x6e00d83390d9a 0x221a366c0831135) (w 0x1bc631f813f0c36 0x34cc385c56312a5 0x238608087e68e53 0x24c642d8a410a6a)))) (q (q (q (w 0x202a49fc5c10b59 0x191c49f87f31bb6 0x135456187291262 0x18fc58586f0927f) (w 0xd465d87fd127e 0x1ff41458cec937b 0x26f401586f1127e 0x14541b18145037e)) (q (w 0x1bc601a80d5058a 0xeec4dec31916e1 0x197c3f3872312a2 0x15541f385350a5a) (w 0x23243878753096a 0x67c42986c50ff6 0x1f9c13d8b60938b 0x1ca449889c50202))) (q (q (w 0x2cc426a8ac3083a 0x51437882690ffa 0x35416283630542 0x3541628183110a) (w 0x1bc61c187ec84d3 0x201408089ff0952 0x1ca632288308953 0x12a626a84a91261)) (q (w 0x24c6317862b1019 0x18fc49887290951 0x5b413482b705c2 0x3541b182a1028a) (w 0x201443489fe84d3 0x12a626a85550ebe 0xe0c2568d31033d 0x18bc52687e70136)))))) (q (q (q (q (q (w 0x154204dc4a70cfa 0x129c13484ad82d2 0x2162134c01b0366 0x1e943d587191bd6) (w 0x22aa4e2c6650f5a 0x202422f8c8f0de6 0x34c44ff87e7101a 0x1afe32486be8de7)) (q (w 0x14d454946f38de6 0x2c432384470fe6 0x4fc07680251482 0x3ac3fe87ff127e) (w 0x2430d8a51006a 0x24fe0a281830c16 0x29044e5c1011009 0x5146768a798ffe))) (q (q (w 0x2aae28a8925047e 0x2c2e32386451081 0x249449f89311556 0x5a428a851302ce) (w 0xec4122823f1baa 0xe0c470493f86ca 0x8543ff89c51482 0x12a409f48e1841a)) (q (w 0x12a647081bf0072 0x376c01c84d5027d 0x86410a87fd037e 0x19243f888091076) (w 0x183c25449c58c8e 0x117c52344a98c16 0x1fd45a687f0948f 0x12a437983830fce)))) (q (q (q (w 0x35c06780cb138a 0x51460c816d0136 0x1bc4698409b80ba 0x34c439c44a993fe) (w 0x12a43f383830e73 0x1fca470c8e1138b 0x14d43f64aab8ac6 0x20ba470c8e1169b)) (q (w 0x197455e4ba3842a 0x7ec61887fd1aba 0x1354321813f0b0a 0x248438787530aaa) (w 0x1b0c36387fb11be 0x2e8c0df880513fe 0x2aaa5e9c647006a 0x23843238bd30a6a))) (q (q (w 0x158c6a3880a91c3 0x19f431787e70706 0x183c30d80eb11c2 0x1834305855d0012) (w 0x29e2470c2030bd6 0x29e6498820d042a 0x24c453c8b4d1389 0x144c0b388e10e52)) (q (w 0x51449f805d0136 0x2c3c06b8b7c8137 0x26d41b7863f0de6 0x23860a284a706ca) (w 0x1fc44ff8645148d 0x1bcc1c187e70fea 0x1740b680d7161e 0x1bce0a28c1911c2))))) (q (q (q (q (w 0x20144ff8b4d1a61 0x2d3425487e70706 0x1bcc2898b0f0e52 0x6cc0a282690136) (w 0x9ec3fe409b8036 0x26c4194269841a 0x67c25581148137 0x269c38787fb0e8e)) (q (w 0x1bce3f3880913de 0x192431785dd10ed 0x1c3c4d383bd0fe2 0x27fc54987fb0d3a) (w 0x1bce60c86f30202 0x6fc1b7826906c9 0xa8438783bd0772 0x18bc4ff84610ff6))) (q (q (w 0xcfc1a38145100a 0xec204dc09b062e 0x9a61b285ad048e 0x34c41c086970f35) (w 0x18fc30786c311be 0x1fec3a9855509aa 0x1fc41c18d5c91c3 0x18fc30788e10c92)) (q (w 0x1c3c3a9855509aa 0x1fec18d831911be 0x30644ff86f30d86 0x174448087f28de7) (w 0x1e1c4de884a91c3 0x25543fe8d2d11c2 0x91c6988b2100fa 0x18bc1b4836f0762)))) (q (q (q (w 0x1ff410b800891c3 0x6dc3448d2d0016 0x8bc3f9493f8d1e 0x24fa117c215041a) (w 0x77c02a838106fa 0x271631781bf0e72 0x1ee418d8319127d 0x2714112822f13e2)) (q (w 0xa8415b82c111c2 0x1d5a470c1010c5e 0x2c3c31f845909aa 0x54c470493f8c3a) (w 0x24fc6ec87f102ae 0x1a3a470c62f0202 0x24bc18d89c58632 0x1354344863f0c1e))) (q (q (w 0x30243fe8ddb010e 0x291e590822500fa 0x5240a38d310e72 0x24fc4708a798706) (w 0xf62470c62f0202 0x186c2c68aab883a 0x135c31f86430dde 0x1ff46ed84d509b2)) (q (w 0xec40df83690432 0x1a2434981b7044a 0x2544005831b0632 0xe0c0a481470012) (w 0x192441d87f11bc6 0xa8416088e10c8e 0x18bc253893f1bb2 0x23863798c190202)))))))) (q (q (q (q (q (q (q (w 0x19943cd831b0f75 0x1bec45087a50602 0x17ec3ca8793125a 0x2c546ec47938c5e) (w 0x18fc30787930542 0x1fc422f873d09aa 0x34c4523473d8fea 0x1adc4fc47938706)) (q (w 0x13542aa88f90ebe 0xa84170863f0f2b 0xc145248bdc8f37 0x1adc37d873b11be) (w 0x23e43af87530eaa 0xba431f84d50aaa 0x1e4c39c879b06ce 0x534698883d1642))) (q (q (w 0x1cf41c18149028e 0x238435f81010c5e 0x1fb235fcc190de6 0x1bce31784a914f2) (w 0x136426b87970cd1 0x5fc1dd85550852 0x1aec46f870f0ea6 0x27fc54986c30ff6)) (q (w 0x19a239ec3830202 0x155426a863f0c1e 0x237c38787530776 0x20ba334c6c30ff6) (w 0x2e8c1b482470b56 0x18455d822091c3 0x6fc1b48c610b1a 0x180c28e88e10762)))) (q (q (q (w 0x18fc321861b0c02 0x2c843ca807d1bb2 0x191c3f683830cd2 0x24fc6ec82a10de6) (w 0x20c23cac1010c5e 0xc1425986650be2 0x1adc37d873b11be 0x23e43af87530eaa)) (q (w 0xba431f84d50aaa 0x1e4c39c879b06ce 0x5240a38d311642 0x18bc25487ed0706) (w 0x1e5439484a98202 0x26c35f8b4d0e73 0x19a40d146bf8036 0x1afe35f88048f27))) (q (q (w 0x1ff436886470fe5 0x3024101822f042a 0xef41b781bf06d2 0x5c438789a70772) (w 0x4044d2830100fa 0x2014117c2a10c5e 0xc5c19f83471bb2 0x26e04d801b0d7e)) (q (w 0x216455c87a51429 0x1804561863e8d7f 0x91c49285ab081a 0xec66ec83690762) (w 0x2c82368cc190f5d 0x103456147959316 0x26e04d88328f37 0x1ad2470c5cf0ff9))))) (q (q (q (q (w 0x1ad6253855102d2 0x3764188812915c9 0x334a496c339057a 0x335c2518009006a) (w 0x285619c891f0c7e 0xc4417481290c7d 0x291e19c8dd906ce 0x243e0458217121d)) (q (w 0x243c50a81291769 0x243e19c85cf0ffa 0x1afc524c62b1061 0x6cc5a6890f14f3) (w 0x1ad4523892d0de2 0x9a4076893e8d6b 0x17402f82bd0622 0x30640b6883b107a))) (q (q (w 0x1fd4662800884d3 0x6fc2e083d8921f 0x32f427784ed13a6 0xd8c50a88410012) (w 0xce448f82bd055e 0x67c29a86688b83 0xe0c2e0831101da 0x9a40b48515121e)) (q (w 0xce448f81450366 0x191432486470cfa 0x1e6c49242698d6a 0x378c10a8a1506d2) (w 0xabc5ae8c9f0366 0x24b45238841107a 0x191c324864504d2 0xce448f84a70d6a)))) (q (q (q (w 0x6c04d883304d3 0x376419f893e8037 0x6e00d881e8137 0x35aa2e0c1690011) (w 0x9e436646b58d32 0x1f9c6f68aae8d9b 0x21643dc87530202 0x2f6c3cdc8330b9e)) (q (w 0x1b12487c7fd0306 0x13545a446b58d6a 0x285622887c8925b 0x2abe08081451526) (w 0x160c26a83db13ed 0xadc17085650c7e 0x329c1318219037e 0x27de65083c506d2))) (q (q (w 0x9b455cc07d1641 0xdbc1e0835d1a62 0x20140808aaf13ee 0xd143f681ad0a6a) (w 0x12ca4fbc8330352 0x1bf426a8689018e 0xb2417083270c7e 0x784009826f11c6)) (q (w 0xc0403e80470382 0x40459089ff060a 0x27da193c2a10766 0x6b40d4890f0306) (w 0x173422887ce8dfb 0xdbc2ab83650432 0x1a74698875310ee 0x135442d49f78ff6)))))) (q (q (q (q (q (w 0x2e5c6308acb0b9a 0x5141b6836712ae 0x6b459089ff00fa 0x27de4fb8832955f) (w 0x6b44fb8aaf1009 0x14d441949f7868a 0x60c4fb8aaf8fda 0x1bf40d681a9121e)) (q (w 0x243e201803c8dfb 0x2d344fbca150aad 0x2c843fd87531577 0x2d762c581be962b) (w 0x2c565ed8b151009 0x1bec39d83271009 0x2aec3af875310d2 0x19f408d8b150ffa))) (q (q (w 0x288a193c833068a 0x201459089ff12ae 0x191c4fb875f10d2 0xc9e1938aaf1066) (w 0x1bf637e81ad0352 0x288e583823712ed 0xc4a22bc457037d 0x18f40948abb83ea)) (q (w 0xdbc332860f1452 0x288c64f89d319d2 0x1ff258ac331123e 0x6843678bdb11c6) (w 0x237c58a814506be 0x27dc3af875510d2 0x6a45a682af035a 0x115c00449f79066)))) (q (q (q (w 0x41c5658a2903ea 0xc4418788eb0252 0xcc448f89f7162b 0x3b467149f78dfa) (w 0x20cc15e8728969b 0x6c4fbc9f70dfa 0x1bf4198891f162a 0x5344c6401b8036)) (q (w 0x2c563198a0e931b 0x1d6434189b10345 0x2df612e86e70d8e 0x191c34e8b211015) (w 0x1ffc12e8b7d0dd2 0x8543fe808304f2 0x20125e9c203041a 0x2f66041805580aa))) (q (q (w 0x95c0638dd30001 0x21a440289ff17ba 0x15543a9873b0ebe 0x237c332818309aa) (w 0x135430785550eaa 0x1fc63086430c7a 0x160212bc07d0102 0x95c02a4c318b16)) (q (w 0xadc0df8bd90ffa 0x1565e982a10696 0x18fc26a87951009 0x20c5ec81bf05c2) (w 0x1fc0638a8684af 0x27fc1828bdd0102 0x1bec39d82831642 0x1d7c3a9871910d2))))) (q (q (q (q (w 0x135440285550202 0x18fc24f8ac480ff 0x154498825700fe 0x1562908bd30542) (w 0xe041be865d0649 0xa8408d81bf085e 0x191c4ab867d0cfe 0x20615b883080ff)) (q (w 0x2f4c02a864500fe 0x2db202ac1750a42 0x1543e4407f810e 0x6141b4881f1066) (w 0x15600d81b30316 0x1bca12bc6b71641 0x69c40f84a9056e 0x72c0044283900a))) (q (q (w 0x6fc1b4828f042e 0x1e4c03e8c09174e 0xadc16087ed0706 0x91c5d341cb8202) (w 0x210410c88fd06d2 0x72e32286470396 0x1c942c6849f1555 0x8540df86430c7e)) (q (w 0xec426a84d909ae 0x21c4178cb11bb6 0xe0c334879313fe 0x142429082b70fda) (w 0x1ff441881010c8e 0x142428385210396 0x72e2a4881f0c8a 0x14242908283100a)))) (q (q (q (w 0x6c02a81a70a92 0x6141b340559066 0x23e440f42838316 0x1f44c38273064b) (w 0x15543af88691642 0x4d42a688050a42 0x6cc31f84d50932 0x6f41b3897b06de)) (q (w 0xa0c2a485091bb2 0x259a02ac01b00aa 0x1c3c1de81bf041a 0x18bc080830102e2) (w 0x191c40741358542 0x202c13c8b7d0763 0x83410a87fd0ff2 0x4d43e181bf0e02))) (q (q (w 0x62c0c283690406 0x6c29081b3103e 0x1541a3833f062e 0x2014117881e826b) (w 0x69c2a485091066 0xcfc18b801b026a 0x152209ac055068e 0x4d41418dd90a12)) (q (w 0x15602a801b067e 0x13d209ac49f19ad 0xc4c0fa8c9f0426 0xce431f863d0252) (w 0xda402a81350576 0x4d600d81850316 0x20cc02a8269103d 0x14245234135826a))))))) (q (q (q (q (q (q (w 0x6c09a82830a92 0x4d64fb805580aa 0x4a447686a50c7d 0x4d4188830f06ce) (w 0x152419885091446 0x6c02a81a90dfa 0x126420084f08037 0xf6202ac63f0c7a)) (q (w 0x149c52241358b1a 0x834145826c845f 0x10be3008a0e84d3 0x13f2254c0c70001) (w 0x20b441885271bba 0x197613d884a89fb 0x19a6312833f0c7d 0x8840cb85bd00f1))) (q (q (w 0xb1411e800701be 0x4fa379cd830cf2 0x188c162888701a2 0xe41a3898511d2) (w 0x18644f246fd8cd2 0x19a437e81be8e03 0x360c5e08c1c8dfb 0x1e5665887248f27)) (q (w 0x1fe601c8347027d 0x23b63a684ab09fd 0x255e32786531081 0xda42b28213140d) (w 0x1a1427a8161152e 0xabc15e8339123e 0x261e17a825e92f7 0x1c6437589f79252)))) (q (q (q (w 0x356c228875f0f62 0x281e04182790b9e 0x107c0428d7d0ddd 0x13fc2808b9b08fe) (w 0x216c48383e910d2 0x29044e687af0da6 0x178a522c14d0a52 0x95c1de4a478d36)) (q (w 0x95e342871910d2 0x2a5e19a832b037d 0x2902555c3951935 0x23b642d887711da) (w 0x4be476867d025d 0x2632476ca970621 0x13dc259498d8a52 0x21dc42d8a410e7e))) (q (q (w 0x2b5c379836689ef 0x2dd429f839702ca 0x36541dd46f38366 0x178c3c587190f0a) (w 0x18f4474858509de 0xda254bc6190b66 0xe5411e89a10a12 0x2a5e13d8a96958b)) (q (w 0x4dc5bec58b0c79 0xadc56286fd037e 0x2b6a5d3c1a70c32 0x2e6256dc1bd047a) (w 0x189416280070442 0x14725e9cadb1802 0x171c162843501b2 0xe541c8835f0ce2))))) (q (q (q (q (w 0x1a1400d8ba717a6 0x2e9e56186fc8b8f 0x69c2e385bf0b7a 0x1a1400d84a70aa2) (w 0xe5429d8ba68b8f 0x345a5d3cc1d1422 0x1d7c40686fb04ae 0xc5c3d785570c9a)) (q (w 0xec058813f088e 0x8dc11d8ba31586 0xda4290853b0f0a 0x203649883950cf2) (w 0x2e8e417864d1061 0x143428565176d 0x2b0c3c2851d081a 0x203437e84ef12fa))) (q (q (w 0x33406880d9012e 0xb14002800702ce 0x69c2e38c3f174e 0x129c2a886f30b9e) (w 0x171e342801b0ffa 0x18f237ec75d06c9 0x248455e85851a72 0x19b413d83bb0e2a)) (q (w 0x1ff437e866d86de 0x2c23aecaab0b66 0x4640128c2d03f6 0xd1c01c87f90c86) (w 0x6fc31180eb1586 0x59c03d8ad70cee 0x15441b388f10a12 0x1ee2de8aab094e)))) (q (q (q (w 0x16cc555875d0cda 0x129c2a886f3034e 0x171c342801b0ffa 0x19e428483668233) (w 0x18646c58a108cdb 0x160426a8b288de7 0x96c0e08b310b16 0x27fc0a2836d0406)) (q (w 0x1a1440281bf0202 0x1c3c3fd88510e76 0x1bcc498827b0776 0x30fc336836f072a) (w 0x15442e785c70232 0x1a1400d87fd094e 0x171e1ca8a9c8233 0x20ba08cc119103d))) (q (q (w 0x155a3aec82d0ca6 0x13bc3c247f991e6 0x2a7656b8669101b 0x168603085a114e9) (w 0x360c33c895b0a3a 0x14fc1cb81650cee 0x16340df4a7596ea 0x16f42df8b2987b2)) (q (w 0x178c3bf88591746 0x190c31f85850c46 0x14725bac5b30cd2 0x6fc0e7800902d2) (w 0x11ec2e18435055e 0x2b0c18883130f0a 0x2dd409484ef09da 0x9ec54b88310c56)))))) (q (q (q (q (q (w 0x173c19c891f094e 0x256c28e4b758ffa 0x41c1098baa97a7 0xec2c6813f193e) (w 0xce456183d90c86 0x14ec24f836901d6 0x19e433a866d0a12 0x129c19c891f14ea)) (q (w 0x104c2d640eb987e 0x3784417821d0b1b 0x1c544908d891062 0x9ec00483bb0e1e) (w 0x247c34281bf13a6 0x1632336cc3f0672 0xe543364bd98d0a 0x173c5ba80eb06de))) (q (q (w 0xce466140eb8ffa 0x6cc075881e8cdb 0x46419c891f14ea 0x1a1400d84a70aa2) (w 0x18a42ff858281d7 0x8401184cf092a 0x1a1409f8403007a 0x18fc44b81b9037a)) (q (w 0x2208cc55109d6 0x6042a881190212 0x6cc0b2816102ba 0xe0c13d8a2a8233) (w 0x20cc40f87ed0eba 0x18b452241819a66 0x8c440287ed1062 0x20bc2da81808807)))) (q (q (q (w 0x69c27587fd1066 0x34c417b819e8303 0xe0c49785cf045e 0x201440f87ed0c92) (w 0x16c25bac2311066 0x2e6465482c50c02 0x133a64dc68506ca 0x35c0828cbb8ad2)) (q (w 0x91c02f85ab02da 0x1a1410a8c9b124a 0x18fc0c081bd034e 0x4642a884eb112e) (w 0x6062a7882a8233 0x1f2208cc0eb0232 0x20cc402881f140e 0x1dfc61b4a078462))) (q (q (w 0x28543e0825d10a2 0x34cc1018bdb0ffa 0x154444b85850ffa 0xe4c1b482150302) (w 0x4660d9811901d6 0x8c43f6814d16e9 0x326e251888696eb 0x18fc3078b750ff9)) (q (w 0x154460c81a709d6 0x3ac08c8181034e 0x2f6c50a89fc8233 0x1fe2661c1450ffa) (w 0x80c3fe8a150f82 0x15423fcccc306d2 0x3ac0c087fd140e 0x5f416c8d769987))))) (q (q (q (q (w 0x1aec46f88a10bd6 0x173c38887170806 0x5341c189a7125e 0x20cc40f87ed0c92) (w 0x15c0b642d98462 0x153c60c82d8925f 0x330c0d387fd1056 0x4660758119062e)) (q (w 0x229216cc38f14cd 0x97a452ca150f82 0x1bac43489291b4e 0x2dd2494c2790e32) (w 0x13ac69c863f0c1e 0x69c0c085511832 0x1ff407581191986 0x28544ae87f88233))) (q (q (w 0x9e42e789290f16 0x2f6c402881f0f92 0x4640d983970ffa 0x1b06360870e8303) (w 0x186469c8adb1555 0x178c2c2863b0c86 0x193c20147f98b66 0x32ea4aec2311062)) (q (w 0x1e4c6c1879f08d6 0xe5430c863b0a9e 0x257447481271a72 0x20ac27581a70b9e) (w 0x1b0636083bc94cf 0x14be299852f0e49 0x1ff408c8a670301 0x14842ab411981d6)))) (q (q (q (w 0x14ce0e088f68303 0xc4c571847d15c1 0x13ac0858897057a 0x20aa47bc54f192e) (w 0xce448f88f701d6 0x2e7c18940eb8232 0x23b664f88ec8233 0x23de1bb81010d99)) (q (w 0x299e0ac8657025d 0x2b6e0ac86571481 0x1c3c1ac82510775 0x19fc36187fb1162) (w 0x1f2447b883284a3 0x23de41588051026 0x9e4366834f04b9 0x1f3c2d787d0869f))) (q (q (w 0x195432886e7069e 0x40459087b90d8e 0x173c0c1880517b6 0x23dc4158813069f) (w 0x1afa3e8c0eb0ffa 0x20cc3f6864b0a6a 0x173c31788f79222 0x20c2571c813100a)) (q (w 0x19444178b758b5e 0x4045f08a410caa 0x204c4028b9f8c5e 0x69c3fe8ae30b9e) (w 0x207c075882b0fa2 0x1b4c07681188fa3 0x3ac40941198f72 0xdfc0f086fe9977)))))))))) (q (q (w 0xeec1de825f06f6 0x46237fc6e90e2e 0x26e208cc62b0ca2 0x21ee69882a110f6) (w 0xce439783771065 0x26e2661c96717b6 0x1fec45085351362 0x1c5c41988f70fda)) (q (w 0x9ec48883bb0e1e 0x173c66181a711ef 0x360c41849b18ffa 0x1cbc08c836f1987) (w 0x14fc4b3811997b6 0x15442e783390366 0x1f4465d89b10ffa 0xcd39056))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27202970889757340920266758),(12,103375185385659993445515336),(13,76171108290306255799656535),(33,68723436568605),(34,106692315681373055313190928),(42,1098999819476074648),(50,128657491206267),(61,2821366894348560696113128498458272291655655511),(63,1824007880018452495),(64,102816485367922),(68,1697181528371671154694),(73,11678122127),(74,117659959230615),(77,2810224681380770818207658489379403535965937686),(80,710603879638156710336478191630),(110,8458230325794783856397525666996250),(117,8228112650818930614425),(138,1558314196654506013),(139,1540294300318351379),(140,344402312826290306863113946273786515292207),(151,4501501000527783845914),(154,128107333386409),(173,63145469517485875689808873010948972584),(183,119859250954395),(184,3383607),(192,23624130640),(193,12214788183),(210,36874451373270504478785550),(219,222104838832168),(227,747804643834638278270824824872),(229,1544933618308478127743043719996293293448325348984797978679),(234,71939314343690258917744775),(241,472924145463132199),(245,472917547118133292),(249,109962371203209),(252,515041091202301341315915432076),(254,109413823348873),(260,17531343052985563827470346),(261,32038452888361113923944458),(271,8966180598540001484974),(273,589330187723269991831885406374),(276,18438037404183536125165574),(279,4612217506962474754108),(280,14967038042),(296,86744523027300971893350426),(298,37478951172067865624117276),(299,130874447612989388089647143),(308,8781492448434943303822),(319,4501537039218662375441),(321,995398333932773533),(333,105564995960976),(334,68625188474313364271135494439587594262),(337,17833685210871661313736710),(338,1094477526070509718),(341,4317051569788667977746),(342,34456525915544701768908806),(344,828762948898177171),(346,36876591425269935727001614),(348,1099011913835520147),(361,4317051569789406224433),(363,7707625171273899948503019140251720),(364,1103484725190959258),(402,864741711896084528),(403,41875509558611898255572080364067184727),(423,76471273354034305036673071),(450,37177900457423507539836950),(469,1135012671898730652),(470,869297544702066861),(472,1135007169910759478),(479,869298644213702831),(488,3283907800872843280408),(496,8191327264457543041159),(504,55617339958289979032076423),(507,130857051955366),(508,62871485144761566481203340),(509,14027399352),(513,599230384561487261225049767983),(534,119857236893723),(535,74055672641000129020215475),(554,1712272),(555,1103484724587069579),(560,4353823445353052389402),(562,34457559077345613054541842),(563,282277532887434866873424109578),(566,999917329071677587),(571,1094498968963268755),(577,8276139231400154659469378485387314),(579,7707625171273899948503019140292680),(589,133605831155925),(596,27203893362069565578756102),(598,1004420377198420107),(600,1099011915513610422),(626,188574432411758),(628,119311441690777),(634,828762947018965130),(635,36876591425293577978830870),(637,846837429605733070939257233430),(638,73148055430116032947871791),(663,224306613780509),(665,50476711666982133550145550),(672,139103053611165),(676,138553297944732),(677,3023201),(685,4612167954170957660208),(710,8781713157805120503947),(712,60154260306527267330788020411802681354),(714,37783322683501491828252719),(715,562183360692945740473838685833451119534122),(720,15906463915),(721,1076485117055426698),(727,139104530292918),(731,4612176956971091918888),(732,7121271970452110311568),(736,986391133134405766),(739,1139539910891774106),(779,98967590477913),(783,9335156016812308390054),(787,134703866249397),(792,35969749378523279701131270),(814,4501537039218662408239),(820,139102717911193),(822,842273747176202375),(829,9335151509361906786461),(833,233104653336686),(836,213856219643910),(837,37782879880564085763727377),(838,216055242899462),(839,213308745809960),(840,34456525915544702910005266),(841,222652312666118),(842,224851335921670),(843,224853617901608),(844,3449143),(845,3023169),(846,3514655),(847,3547451),(848,309520677413186298723403530290),(850,134706416558269),(851,73146875099735434166681735),(852,1288149350664855566),(853,3514641),(854,3547409),(855,3449113),(856,3514649),(857,3547417),(858,10589183264321930936342),(859,130845172359183),(861,3416349),(862,3514653),(863,37783433399996382183956540),(864,465521976111946428257415847950),(868,134154848501913),(869,157788106834030),(870,292766964282212369),(871,106115490046128),(872,76170370118766395369832528),(873,237502699847790),(874,3187043),(875,8228094636420488282251),(876,6125560063433864494072330937778216),(879,842273746773524627),(880,8781695138456325701800),(881,828762948495417479),(883,3481903),(885,3547439),(886,34456378341592113233592338),(887,213310893555784),(888,85770296107069),(889,9335147005763823296690),(890,2629943),(891,19260997712),(893,3547447),(894,8633923006042299809964),(895,8681143676818594758406208661684238),(896,9335147000265929572564),(897,3383611),(898,32340979549718945017839630),(900,105561505374267),(901,1094505567106998442),(902,8929296118144344219787),(908,3547457),(909,3187015),(910,3099395317538511470598),(911,218258695880776),(912,3318087),(913,222656742391880),(914,224306009833544),(915,3318091),(916,16241369211),(917,4612172457769041354808),(919,455617246871843773628071403534),(921,837771247530205330),(923,14020088513050675339356),(924,1544933618034424269998300892217388491868265314097713127479),(925,3383639),(926,2535583478593919747065595730042906),(927,3514711),(929,1071985917487882413),(931,3383643),(932,2842911),(934,3514715),(936,1441187618846343197),(939,4353845980945523032086),(941,1099011914909311159),(942,15705260155),(944,8633918497494601515146),(948,106115422724249),(951,3383659),(952,3416427),(953,3481963),(956,37480722275694266527842348),(958,1053958323832209555),(960,71939720181062681064751242),(962,139103053766856),(963,4501537039218662408248),(966,102816753819802),(967,3416435),(968,3449203),(969,9335146995867480195228),(970,3099395317539249807366),(971,4317051569790144544820),(973,5111617877447941002022568333795342),(974,4058770128960685047856),(975,133605831188693),(976,133605831123122),(977,1139544861848600780),(979,25569230936),(980,224855966539786),(983,549504033107968080),(984,563014831990071376),(985,37783433399999681927143484),(986,230905630081134),(987,1842129483595890698),(988,549504033107394574),(989,1842040971433844776),(992,105564794388529),(995,11142328842871013457937),(1000,67405510514770319869485209),(1007,117659959230487),(1020,61149619842584721578539868616026603568),(1021,3383583),(1023,15704899695),(1030,1139532216458223769),(1043,1089988770453708864),(1059,2629919),(1060,21542158358),(1061,4501537039218662408240),(1062,157784281120816),(1063,8966189605742343536840),(1064,3383599),(1065,48383880544278),(1066,23689641998),(1067,48383880511502),(1068,227057339383918),(1069,549504033107968088),(1070,549504033107935312),(1071,100617260703894),(1072,11843305117671976419366),(1073,100615380738099),(1074,563014831788851280),(1075,71334740879529738610278540),(1076,3547423),(1077,29058351118),(1078,1058448728514674830),(1079,6491118845475227064939472302235662),(1080,103366642720795),(1081,37782879826509344557883406),(1082,175926222979119),(1083,235303676592238),(1084,4058495388490882269198),(1085,3732416490909719090062209183014941),(1086,23623041041),(1087,128657491705979),(1088,157236270161934),(1089,11142315338119512449038),(1090,1094477525801844870),(1091,116560246309013),(1092,999917878961823894),(1093,20334198798),(1094,157233853964302),(1095,837771247731761298),(1096,139104596893867),(1097,36874635845224188527067162),(1098,1071984269831102639),(1099,127557778735257),(1100,139104530088114),(1101,292766964349321230),(1102,106115288629401),(1103,3121505),(1104,3514721),(1105,2892097),(1106,7084333429810642034744),(1107,3121473),(1108,120407060603014),(1109,4501419935184533995546),(1110,1135026965348048954),(1111,27808651491857247890653210),(1112,3416379),(1113,2580767),(1114,14020088509750529712188),(1115,842259452384133254),(1116,102814874558598),(1117,3121499),(1118,1711436585662898236),(1119,1071957328440713386),(1120,1094495120471548102),(1121,11843305117671976386574),(1122,126042102344546816096698427),(1123,2810167),(1124,3449175),(1125,10588962571449663111190),(1126,2547999),(1127,10588962553305237864470),(1128,963875885588340800),(1129,8781442908839042203787),(1130,869298093920985248),(1131,1135007169977966679),(1132,100617260753046),(1133,9335052420824927125704),(1134,2892119),(1135,3416445),(1136,1425519),(1137,106114953126063),(1138,106114617417881),(1139,589316285113278448538689577094),(1140,139104530137272),(1141,869297544769192109),(1142,6899906536868456636566),(1143,1139516821147631770),(1144,103366643826827),(1145,13023896738389387722766),(1146,13023896738389387689998),(1147,76168082515316427515715631),(1148,414379548592275504),(1149,8781708627814328426662),(1150,1062978718233223343),(1151,139104530219186),(1152,133606502391978),(1153,33247858386374253621854222),(1154,1071957328440713358),(1155,3416411),(1156,139104530268376),(1157,37782879880552540019073050),(1158,127556637876399),(1159,1049431081818857606),(1160,1134992872366907451),(1161,292764765326065678),(1162,1094495120404332698),(1163,66196252509633430609363084),(1164,4058499894839288709134),(1165,9334975834338937225364),(1166,869297544702107818),(1167,842274297670213779),(1168,3481969),(1169,869289846577012881),(1170,1071985917487980717),(1171,4612217503662664728650),(1172,130870278549744039766401038),(1173,33247858368359855112372238),(1174,12953395289),(1175,981870491076804751),(1176,133053121749079),(1177,102808431255595),(1178,36874635845224189064003610),(1179,101716906614956),(1180,1094477526070542490),(1181,1918659564040838266886),(1182,102816283836477),(1183,601695383163978833049921708054),(1184,175934544551992),(1185,623980117333645621126086623388),(1186,9335052420824927109274),(1187,1071985919098314891),(1188,1071985919098216587),(1189,1071952929722843179),(1190,1103503419372044444),(1191,35665710003086613345935382),(1192,37176867300126197023129622),(1193,1071985919098724522),(1194,1071960626908471438),(1195,133056611442779),(1196,11585073225236054728730),(1197,1103514963975757970),(1198,73148240302915925442412591),(1199,36876591411765734720028719),(1200,11806758478171301486648),(1201,1139544860908855483),(1202,1711436585058926652),(1203,95667175825457),(1204,1657393389530382384),(1205,874050954341973182116530978896),(1206,864790646137094288),(1207,7084401006900703273116),(1208,1135040162575352020),(1209,13577776516930180874287),(1210,7084382990303103352984),(1211,869297544030929050),(1212,106115221528736),(1213,67404551261561038927274137),(1214,119311374540934),(1215,8966117539351138853014),(1216,37782990615071723885125680),(1217,193520221216793),(1218,16376332457),(1219,747751753330043652891671388174),(1220,4538295406734017249302),(1221,19260997720),(1222,50033684881430),(1223,67103463608383186804604950),(1224,999919527894032538),(1225,157236001456153),(1226,1094498968359362743),(1227,828762948898046099),(1228,414381198463688726),(1229,36876591425294127935930394),(1230,4501500998328492015671),(1231,10588980570453130428442),(1232,139104597278893),(1233,8634076146574324023500),(1234,4353823445353052389390),(1235,1441220604597829661),(1236,1630371791766306890),(1237,23019061328),(1238,4353827965996787875862),(1239,157236270161942),(1240,623977094576271129143310557243),(1241,869298094524833945),(1242,134702725243050),(1243,19260964944),(1244,157234122432534),(1245,515043509127709532471063355532),(1246,14905261976872869568559),(1247,3911052058430999183366),(1248,9335124487216131956941),(1249,1044953873088143527),(1250,14314966166514163875880),(1251,4353683833214512349206),(1252,36876591425291928644141078),(1253,12214525975),(1254,228706606825582),(1255,4612235522460495839261),(1256,133605831123154),(1257,100616656593031),(1258,563014831990071384),(1259,869297544769020057),(1260,209465153339502),(1261,37783433399999681927151708),(1262,1139516820946133145),(1263,309521886043754401739745746992),(1264,119861331779735),(1265,62870046267194771252543623),(1266,9003105606939157643476),(1267,8966176068551625236614),(1268,36876591425276533602140186),(1269,36876591425275983242280986),(1270,23689642006),(1271,562998336295469085),(1272,36876591425274334310449174),(1273,999917878962176135),(1274,1099011914238410933),(1275,53175245413759914928904676162578554894),(1276,15975411822828426936342),(1277,15570763865),(1278,50582903799822),(1279,157236001693722),(1280,869295345343209638),(1281,1925342),(1282,130857052078249),(1283,76170554851957997682425903),(1284,133605830877365),(1285,11437512798288466075698),(1286,8781699616766715854990),(1287,1071984269831381206),(1288,139104530301148),(1289,11585104767475876511786),(1290,1179729),(1291,133604757135541),(1292,1558296054712582203),(1293,8191340772507713495179),(1294,1094504467595501786),(1295,106114683740217),(1296,869297544366366874),(1297,869297544769151130),(1298,1441187618577834009),(1299,101167352135815),(1300,134154915684535),(1301,534845712171222069760773029936),(1302,4501537039218662375472),(1303,1032515441575152628765896966170),(1304,134156726722611),(1305,1049463520096608434),(1306,1099003115997683890),(1307,1139540462862344379),(1308,563014831788654640),(1309,6937133796325314278014044923453462),(1310,35667370358692378222739481),(1311,999917328870596743),(1312,549504033107427350),(1313,238056951521336),(1314,36876591425293575763910685),(1315,1445715960774066224),(1316,16241320023),(1317,9298230999068712870090),(1318,981902378725728346),(1319,1540278906819895321),(1320,8781442908838840983698),(1321,101167351095319),(1322,324298207041503238),(1323,1139539363350806728),(1324,213858971246598),(1325,1139540462795325640),(1326,999917878961135639),(1327,4058752114562175533104),(1328,8929066404873044705419),(1329,869298094457725081),(1330,73148203422957272563351750),(1331,495446542653251643),(1332,130857052070089),(1333,133605830910133),(1334,133606502392010),(1335,1139544311555875029),(1336,1139544312159592629),(1337,101167352062102),(1338,9335038907275722072210),(1339,869298643475431581),(1340,599200762447488010740400922684),(1341,1657518184905670729),(1342,4612235521359776251964),(1343,21542699096),(1344,1819479540909793286),(1345,76473192009122789901680778),(1346,1139516821147566234),(1347,1697280620208058351622),(1348,3357703773920434716701),(1349,193522435817501),(1350,999917878961684615),(1351,1089975025887764626),(1352,8929066404872709161106),(1353,50582903799830),(1354,846779546028187787),(1355,5132051340219900626889770392887343),(1356,73148203431966121018425546),(1357,4612217503660919709744),(1358,1139531114798817433),(1359,1058452027854921882),(1360,8929224050653963935945),(1361,111834678169275915844870194),(1362,70730351792736861997449354),(1363,599233709365916789913845137612),(1364,1094477526137757862),(1365,1139541010403442861),(1366,4317051569788533702696),(1367,16912711773),(1368,121510733349021),(1369,8929061901822569136274),(1370,122060220735638),(1371,16376070233),(1372,157239760052279),(1373,1049439880529387670),(1374,1657430223237218351),(1375,14564384972),(1376,999917878961954951),(1377,14564294809),(1378,76473561169208987493032109),(1379,24763891792),(1380,106114684551321),(1381,127557845917849),(1382,1441220604597854264),(1383,1441220604597854256),(1384,70126036465887687812391086),(1385,139103791669429),(1386,1139539913106481325),(1387,139102986395829),(1388,1765436345381347334),(1389,531485235276636182),(1390,8929070911221921120426),(1391,940872213290289005305518325809),(1392,8597155634079757295766),(1393,76169189644257957887090735),(1394,133605159788725),(1395,972895730300797011),(1396,842273747780214938),(1397,1135041812513849533),(1398,1139539913106366621),(1399,127557845835945),(1400,14497013929),(1401,1139531665762648237),(1402,19194372122),(1403,12765696388745191374907),(1404,119311374540951),(1405,8781695138459077517527),(1406,1139544312226996424),(1407,133606435135689),(1408,16376332489),(1409,157233853972505),(1410,1139544311086129367),(1411,869297544769175725),(1412,101167351931015),(1413,133056611459195),(1414,1094478076094898330),(1415,133604757168309),(1416,819738705199775883),(1417,127557845295161),(1418,1103512765757858006),(1419,134702725243034),(1420,495455338544627729),(1421,995415378108162204),(1422,224854490382385),(1423,19194404878),(1424,157236001693710),(1425,869298094524833937),(1426,106115490046112),(1427,133605831139541),(1428,1049455275101552812),(1429,1071984267952054407),(1430,1089990971155439762),(1431,103669890568996972283969586),(1432,14496899225),(1433,16376062121),(1434,495453139521372177),(1435,12618090910408166268950),(1436,12618090910408166268998),(1437,8965964399367460831366),(1438,101167351095335),(1439,139102717935797),(1440,139102986404021),(1441,4353683833214512341006),(1442,15975429839976319500314),(1443,819746951604134034),(1444,14497095849),(1445,1139544858761240749),(1446,842274297670369303),(1447,1135041812513890484),(1448,76171255904794542201036980),(1449,127556033904821),(1450,96768768688297),(1451,12765561280206010277917),(1452,1657452763359608880),(1453,96768768458887),(1454,15637840044),(1455,1053942376617959478),(1456,562998336295403549),(1457,1094505567106973866),(1458,4612167947572344217617),(1459,224854087524358),(1460,114859759342613975515275317),(1461,1747432393037717551),(1462,222657211752454),(1463,1441187618846318617),(1464,1819489987075645487),(1465,102816485294234),(1466,139103992987762),(1467,8781442908838572466311),(1468,1058449279075868826),(1469,133606435135701),(1470,16376070313),(1471,1139544860908757171),(1472,3911052058430999224326),(1473,1071984269831037097),(1474,1094478076094881962),(1475,8781708649257623699594),(1476,869287647553724561),(1477,869298094323531929),(1478,1094478076094660755),(1479,8117414157133615882380),(1480,70427603630808318149271692),(1481,139102986313901),(1482,968374537145409671),(1483,106115557187752),(1484,103366643761299),(1485,157236269916174),(1486,94905178327220524782338095),(1487,626453881644331964206705762359),(1488,1103514961828012178),(1489,16242262139),(1490,1094495120403939478),(1491,42041764576605545967721345279444852881),(1492,9298023808193931911324),(1493,98416425255046),(1494,8966135548799832473746),(1495,1094498968963571890),(1496,73450582456316567458594962),(1497,1860049875405463639),(1498,101167352111254),(1499,8781668101465398689926),(1500,73147133372170714242826386),(1501,2474726336590210810608000522567694),(1502,765696606766293043),(1503,118211728736455),(1504,1067474622353146012),(1505,9335151499467107565724),(1506,4612167936026263920666),(1507,837748699420827695),(1508,126035018231867612016033842),(1509,36876591425269935727001638),(1510,93696104969681552993083430),(1511,76171108344370893549813914),(1512,130857051480199),(1513,606663767379476818177538867346),(1514,4908892835657731691631724427624587),(1515,160949434329368972685721288710),(1516,8707921671313585160331),(1517,9664061455),(1518,1540279456911474743),(1519,12885303343),(1520,12483526683),(1521,100617059385486),(1522,1139516821147066461),(1523,96768768688270),(1524,8781496958631842013354),(1525,842272098110234792),(1526,824256600088977543),(1527,102816283992218),(1528,1071980970490773638),(1529,1094505567106941094),(1530,1094505567107219622),(1531,102816753819818),(1532,1071958427885191337),(1533,130857051668551),(1534,76473487157030168680571050),(1535,76473560948512811589664939),(1536,1139544861848338604),(1537,130307833036971),(1538,71937949244090909535092874),(1539,1139539913509036205),(1540,8781492448434943377550),(1541,138548934844507),(1542,8634076146023963771018),(1543,9334921798841600958624),(1544,12953526444),(1545,8670987648018593210506),(1546,129208187142310),(1547,73146948904731627220058258),(1548,138553096110173),(1549,9335043399330477482155),(1550,139104530301116),(1551,869297544769216672),(1552,37783433390979285512552477),(1553,8781708627814932406441),(1554,106114684625056),(1555,67103352950441142543122578),(1556,1017936123144822919),(1557,8781442908838773792903),(1558,15906709713),(1559,1071957878666297519),(1560,130855172645030),(1561,71939314343690258917744806),(1562,1139540462124204220),(1563,1657381842846089263),(1564,1067475718978773158),(1565,8781704123665549222057),(1566,1139516821147680944),(1567,139104060137653),(1568,1139516821147615401),(1569,999919524135018579),(1570,1139544860908757149),(1571,1139544309005484189),(1572,130857051742377),(1573,139100838273117),(1574,15638102220),(1575,981896331680506002),(1576,36876591425279282112757785),(1577,127557845917879),(1578,134704335896755),(1579,14362542169),(1580,1103483076057931942),(1581,1071953480082833547),(1582,8929061902373466046630),(1583,15772401839),(1584,1071984816164249742),(1585,98967791960231),(1586,6936818041062713122950),(1587,1818799),(1588,1139544311152943261),(1589,71939646533719418238976152),(1590,130856447975590),(1591,819740898048262171),(1592,869293696008683665),(1593,106114953126033),(1594,7527086821577518686344),(1595,119311374590104),(1596,869298094457921712),(1597,851281496925184150),(1598,8781442908837834277003),(1599,71939794188743396533059756),(1600,1099011915781652647),(1601,73146875104243433854083241),(1602,1044936280902115478),(1603,101167352135855),(1604,9298230999068712468650),(1605,981870491076845706),(1606,8781442908838572515472),(1607,4612208486017445404701),(1608,1049431082355728518),(1609,846779546229465235),(1610,70729281732942006387622062),(1611,968375087236792473),(1612,15973703895),(1613,134702188167317),(1614,8781496958631842013357),(1615,842273747646120104),(1616,869297544769167533),(1617,1135041812513841332),(1618,869298094524981417),(1619,106115489980585),(1620,8043694750228364476572),(1621,1058449279075877039),(1622,1099011914909573335),(1623,8966117539351138852999),(1624,224852074258438),(1625,1841985993033531402),(1626,8191345281055143190685),(1627,1589827848435531823),(1628,6899906535768945041562),(1629,8228112643671232553018),(1630,129758144315562),(1631,7121285486199533084817),(1632,1094478076094898346),(1633,139102986403954),(1634,1094477526137757831),(1635,6899911046515666509959),(1636,3099417835539802783793),(1637,8006783227888810475654),(1638,102816283967549),(1639,1044953322795352199),(1640,139103053717688),(1641,552185942136962424426441343041),(1642,101167351849095),(1643,9298262511619103187123),(1644,8781492450084345192587),(1645,8781474434036232470663),(1646,8781501455634198216843),(1647,9298230999068712509610),(1648,968375087236792467),(1649,842274297670369430),(1650,1855551773134684208),(1651,8781668110261558780038),(1652,37056145353080013572181483326060773510),(1653,1058452027854938281),(1654,71939166783244619765596315),(1655,1135040162575089844),(1656,1135040159353831593),(1657,1135040159957811369),(1658,134153372008617),(1659,93696104969681552993083414),(1660,8781492453932635881642),(1661,106115288629416),(1662,101717107966124),(1663,12416639148),(1664,1139513522210095258),(1665,1094495120404078731),(1666,73752444854723418277609624),(1667,73753441168057331587858579),(1668,139104530268344),(1669,11585037196439035658266),(1670,1139544861982597307),(1671,128655343706227),(1672,837755298705260571),(1673,963872585039691799),(1674,33248817612562486891200526),(1675,11437512798288466075686),(1676,50180588056981378485435856691575013382),(1677,1288061932712206361),(1678,8966176069101918019757),(1679,175926223011887),(1680,1441187618913443865),(1681,138554371309709),(1682,106115154460838),(1683,101716973510795),(1684,134702725259445),(1685,1292601818639646749),(1686,222654258888719),(1687,292764765258956817),(1688,10589259829368383569980),(1689,15704383535),(1690,869298093920878737),(1691,589316285113278448538756702378),(1692,12416549017),(1693,1099011913835569335),(1694,869298093786661009),(1695,1067475719515660461),(1696,8744693534779314937998),(1697,222659493994568),(1698,8781708649257690808459),(1700,224308761436232),(1701,6863017558368784269427),(1702,842259452384067718),(1703,1558357077675171899),(1704,13578424994593316905000),(1705,133056477839526),(1706,11843372712902301188144),(1707,1071980970490773647),(1708,85218325823502),(1709,193522435842065),(1711,133606434791593),(1712,1094503914148323500),(1713,2332699959924212464562009437978630),(1714,680110621861986318),(1715,990912328639266843),(1716,8966135553199758000274),(1718,282277230729771456858048528402),(1719,869298644012302493),(1720,1071953480082833423),(1721,106115020071065),(1722,589330187723269991831885389990),(1724,133605159870645),(1725,4612235522460495773725),(1726,213858702778378),(1727,26901698904263234808791046),(1728,562999986569568278),(1729,139104530170044),(1730,1139544309005426861),(1731,111234163051887842797682736),(1732,911200342438076850252835946544),(1734,176475307458585),(1735,139104529875113),(1736,1022575348745776297889532952599),(1737,139104529825875),(1739,1558295504352665629),(1740,66497856775238581778325651),(1741,6491148536389833870578454851149850),(1742,11843327642267988451354),(1743,139101174472872),(1744,50579279888401),(1745,1139544312159633581),(1746,14497161400),(1748,51513710416552889640246756765010804763),(1749,13577366648683972329520),(1750,106115490029728),(1751,14020088513050675208252),(1752,1139544859096883372),(1753,1139544860841803964),(1754,50180831587039316614240591789175390231),(1755,10588926520659726909454),(1756,66497856761726133561598092),(1757,8966189605741135184006),(1758,13490380953),(1759,103916131229862),(1760,563014828969910319),(1761,73146875104243433854066857),(1762,76473598085194789735030950),(1763,1288130660778958862),(1764,42041805156286080216497951413611749590),(1765,623979815212880184710983262357),(1766,103916399558813),(1770,14967062615),(1772,76169411027718040785748122),(1775,130304678666394),(1777,343044175156099015218580063160536908644491),(1778,101167352135849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570532,get4 s2570532 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570532 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5c3288d891061 0x26e407683110542 0x1c543fd87031242 0x2f841ba83bb0e1e) (w 0x23a26a3c3390fda 0x9ec6a3480d901a 0x26c466981a71a8f 0x3ac41587fd0b9e)) (q (w 0x2cd23e8ccbb0fa2 0x23a468484d50b0a 0x32ee31587f49363 0x3172669c64b107d) (w 0x1f4440f4d5d83a2 0x1b9c38789f68fa3 0x9e436986c70ff6 0x1f2449486571102))) (q (q (w 0x24a65ed88050462 0x315457049f78b9e 0x325c44b863f0626 0x27dc0858ae18672) (w 0x3ac40987fd09d6 0x93c1ac49f78fa2 0x35ae38b87070776 0x122405d84291afd)) (q (w 0x5fc4d785570aaa 0x1af434e88a102fa 0x195c1ba85291ad6 0x214118842d0fda) (w 0x35b205dc54f010e 0x11fc06484290bea 0x5fc1ab85570aaa 0xdd42948d9710ee)))) (q (q (q (w 0x8c421687ed0cae 0x1a742e7854f094e 0x1b0c48388b10d76 0x2ec35487fb0ea6) (w 0x94205dc54f0ffa 0x2ec409425186ea 0x27dc0d387d101d6 0x9e439740bb903e)) (q (w 0x23c427a40eb8106 0x10a619c891f12f6 0x34bc1688a150141 0x20140808b210d9a) (w 0x12263e4827917b6 0x2384075836f0851 0x1f2424487fd0672 0x1552214c7fd1056))) (q (q (w 0x113c297872309ae 0x28434b81b70896 0x1d4c1bd837f0636 0x4043fd86cd1a5e) (w 0x1fb44028b2104f2 0x1ff44158bdb0f92 0x7a401940a18852 0x27c04e86a3089e)) (q (w 0x5ec0a480ff0d1a 0x6840d186c1028e 0x3ac355869d06de 0x46c19c85cf0dfe) (w 0x1ff413c882b05da 0x2845ed87c90fda 0x21c2019c7fd0852 0x212c5208bcb06de))))) (q (q (q (q (w 0x21d437a8d16813b 0x2862548bdc813f 0x1d4c434873b13fe 0x36a20a4c5550ebe) (w 0x1bec00080c5049e 0x1b4c520809d0dd6 0x5ee04280870696 0x7a626a855312e5)) (q (w 0x1ed452088c90141 0x93e3c581e88143 0x2b0a1bdc4f90709 0x64c0c7863f0882) (w 0x38c19f838f05b2 0x2401a80ac85b3 0xda45c68213046e 0x21d21c2c39300e2))) (q (q (w 0x1b1c373827b130e 0x345a214c7fb0e1e 0x1bec080809d137a 0xdfc347409d8da6) (w 0x95c0e1884b0632 0x34b4344809d0d6e 0x1a143698a41028e 0x2760808085010e)) (q (w 0xc1412d89330775 0x1fec34c86e70e1e 0x1c3a0e1c6c50d8e 0x6dc1bf83bb053a) (w 0x27fc0a281471a5a 0x27c18c831b0386 0x1e4a04fc27b0202 0x1a4a0e1c8e909da)))) (q (q (q (w 0x6dc1ee8615022e 0x1eec1c0872d0f32 0x21a439d84fa822f 0x155214ec75f0ea6) (w 0x140214ec29d06f6 0x27343d78907083e 0x45c0ad437b8a4a 0x136426b86b70776)) (q (w 0x1c6446488df0ea6 0x273442c80a102f6 0xd2c34286d30f6a 0x21404381010c5e) (w 0x4d2050c31b0632 0x186c05a80ad087a 0x45e321863f03f6 0x116422389ab17b9))) (q (q (w 0x1034039851d015e 0x13542778ac31562 0xe140df8039022e 0x19143238831105e) (w 0x5d427983170142 0x1f4419816505b2 0x1b4c12b817a8143 0x355209ac1010c5e)) (q (w 0x2b41dc844704e6 0x524039865f015e 0xe408b84d51586 0x20c41c28d39037e) (w 0x21405081350c8a 0x13cc1a5807d010e 0x20cc0b282d902ea 0x1c3c13d886e8143)))))) (q (q (q (q (q (w 0x2c8436387fb0dce 0x5942e7882b0142 0x14fc6cc8a748143 0x2860b280a1072e) (w 0x51439c81cb1bb1 0xc5c18c893f0e7a 0x14d4080862f0d0a 0x51404d41178c8a)) (q (w 0x1c3c15087fb13fe 0x20c408b83b912a2 0x14d41c186bf0c8a 0x2014080862f1066) (w 0x1ec5d1409b8fda 0xdbc6c18679058a 0x27fc3fd870f0776 0x20140a2850902ce))) (q (q (w 0x144ad407b953a 0x1e14206897d0a3a 0x13bc561863d0b02 0x7042d78b310b16) (w 0x1a142e381bf013e 0x2a7441588050c5e 0x110c21d81f8813f 0x13bc5618afd0b86)) (q (w 0x9ec03d411791d2 0x26c08b8ba3013e 0x2843f6809d00fa 0x2ec01985510b9e) (w 0x1ff441588050c5e 0xd9c5d38ba2813f 0x9ec03d85c71bbe 0x27404f8d39072a)))) (q (q (q (w 0x28404d87ed0c5e 0x2ec3fe88050b9e 0x27601985511056 0x1c3c13d807b10dd) (w 0x1ee436387fb0dce 0x28404d809d1642 0x173c41581010c5e 0x1ff40198551100a)) (q (w 0x7bc056407b8176 0x534097409b8072 0xda204ec83d0fea 0x2861ca809f8426) (w 0x5b2097c0710329 0x16aa09ac003000a 0x5263428ddf042a 0x50409c849d110d))) (q (q (w 0x56e01a8107144e 0x5ee0df8c9f1a01 0x32e403882370159 0xd44e98cd50cda) (w 0x6fc02c809a8397 0x2aa41b3836d0726 0x26e0338ae9057a 0x2ba465c8213037d)) (q (w 0x95e22380b683f3 0x18f426a81fb10ba 0x128c0a142d98c7e 0xe416c8b4f0c52) (w 0x20c4315864503f2 0x72c00480670136 0x594574882b0b9e 0x26e19c891f1066))))) (q (q (q (q (w 0xe5c1b382bb14e9 0x26e3fe81650136 0x220adc33902b5 0x29e20e5c16902ce) (w 0x376441782bd0c8e 0x14d441586851bc6 0xb663f688330706 0x23b409682970159)) (q (w 0x14c02c81bb0c7e 0x6f41578d2906da 0xaf454b86f280b3 0x18f42078bd2825b) (w 0xfec0fd878508a6 0x68a14bc0af015a 0x1f437f869d169a 0x2b0c57843fb85da))) (q (q (w 0x4b41fd829700d6 0x2840df827b0072 0x46c2e7805905b2 0x247c00481cb0fda) (w 0x1ec2a8809b02b6 0xce405d87fd0066 0xe4c04f403380f6 0x1ae17081be80b3)) (q (w 0x1ee001800502e5 0x2b0c01d86270c7d 0x564400409b98ea 0x2140a88bd6813f) (w 0x1e1c13a8277010e 0x2a6c1bb87b91482 0x20cc31781010c96 0x1ff44708813100a)))) (q (q (q (w 0x19da096c0331056 0x18941d1809b0a86 0x188c594415b867e 0x9d656186430c7e) (w 0x20c214bc0730321 0xb0c44c82d98ca2 0x5140af85131482 0xe9409743fb9026)) (q (w 0x1f408b8830825f 0x45e425889b0ca2 0xdbc0ca807304e9 0x4bc69c827b022e) (w 0x56c317810107f6 0x204c402853f069e 0x2ec09688e10aa2 0x45e019882b0ffa))) (q (q (w 0x4b60ca8dcb0321 0xe40398ac30285 0xe606f81bf0322 0xf64072849f0325) (w 0x2b0c1d4863f1b7a 0x3aa097c3390136 0xddc3fe87c90b9e 0x13d2075c8331026)) (q (w 0x9d619c816302be 0x1f4418821f0165 0x18ac41785b3088e 0x165451589810e5e) (w 0x1ff42e7827b1b82 0x1614409864b06ee 0xce4561834f8c86 0x1cbc03e80ac87f7))))))) (q (q (q (q (q (q (w 0x173c1a7827b0266 0x14f448b8195047e 0x1ff4038827507f6 0x4ce40983770672) (w 0x58c0af89d30011 0xce404d812f037e 0x6fc07181388137 0x2408389d3006a)) (q (w 0x1cc096816302be 0x3ac099809b0a7a 0x20ac05d85511066 0xd608b83390066) (w 0x18fc3118dbd07b1 0x2bca04dc3391586 0x3172075c3a50a86 0x4b632188e903ea))) (q (q (w 0x7d4684412f837e 0x4941888313058e 0x274c004806d0322 0x150c19c812f037e) (w 0x3ac04d40398072 0x1f2413c811880db 0x274c45480388233 0x173c08c815b037e)) (q (w 0x204c29f806d0136 0x1ff405d80350aa2 0x45c19c80331056 0x20ac57187fc806b) (w 0x27fc1288b9e8073 0x204c5f088050fda 0xcc41587fd0072 0x173c47b4039806a)))) (q (q (q (w 0x204a036c7fd1026 0xe403685cf1a8e 0xcc41587fd006a 0xd632b8cd28067) (w 0x13fc2da804f0815 0x1384213847f124e 0x183c39a874513b6 0xc5c18d863f0f76)) (q (w 0x1d3438c83e9077a 0x21dc36989d50f62 0x201427584a70236 0xe611888330a4e) (w 0x58422389e30011 0x2e403983851526 0x34b41ec81bf16da 0x186c30e807d010e))) (q (q (w 0x6dc48c8a070b12 0xbd417b88970c7e 0x20cc29383170636 0x2cc431688310462) (w 0x6fa027c4eb100a 0x158c4808a6b042a 0xb5c2d985b5105e 0x155c1f488310892)) (q (w 0x237c450855500db 0x13c1de87110e2e 0x1fb401c862d1662 0x149c1c1838106fa) (w 0x8c427587fd1066 0x8cc55e4039900a 0xc6444b82550b0a 0x1dfc1de83170636))))) (q (q (q (q (w 0x1b4c42c8a450e32 0x1f4360404f8462 0x90c18b88a50166 0x18ec2908249185a) (w 0x360c60e88e9037e 0x18b44188b310c32 0xe432c8669009e 0xd2c3fe80bb06de)) (q (w 0xcc40284eb11c2 0x149c03688f88073 0x1c5c450871111be 0x1fe460e404f8776) (w 0x20cc33481bf072a 0x20c44908b31009e 0x212c1dd862d0e2a 0x8c427588e10072))) (q (q (w 0x368a01cc033100a 0x20c44748d39072a 0x1d74324864f1066 0x1ff413d8038809f) (w 0x153c2758231009e 0x5840fc40398066 0x8464d804f8012 0x247c44b863f03ea)) (q (w 0xc4c1888141027a 0x2ec01c810b0672 0xef201cc03309d6 0x35f45b5868f0636) (w 0x1b63698a410e32 0x6fc31d8c2d1a81 0x20c45988619183a 0x1f4042806d0c5a)))) (q (q (q (w 0x10a443b406d8cd2 0x20cc03688810d3a 0xdbc1b9837106ee 0x56432b88050ffa) (w 0xeec4de83b880db 0x364407c870f1a5a 0x195c6b5869d135e 0x366c43b409b82b2)) (q (w 0x1fec34e88b10e1e 0x1b404d88810d86 0x201432b815909d6 0x1b63fe88131252) (w 0x1fec458870f1b35 0x1b4118409b8d86 0x2ec019803911c2 0x42c2758ae080db))) (q (q (w 0xce01c803300da 0x2201cc33514e5 0x982036c8f1144e 0x339a05dc355167a) (w 0x16b208bc6850ac6 0x85408cc5bf082e 0x4962a7868501d6 0x1a140ff81f10af9)) (q (w 0x18b415389e8825f 0x56e3428d568267 0x220afc685170d 0x187431f416383b6) (w 0x194c42141f9867e 0x20ba032c065107e 0x1dfc5ac41ff8b6a 0x1fb41c781be84a3)))))) (q (q (q (q (q (w 0x9d646b883884c3 0x1fba13cc34716f9 0x14fc33c42f59976 0xea41228190869f) (w 0x182406c888e870b 0x13ac59843a98c0e 0x109e12385aa87f7 0x1472214c61d0c79)) (q (w 0xcc40f443b88b2 0x10f64f389528067 0x18f2221c1c117f5 0x141c33c444b8c02) (w 0x12261038a12889f 0x194c0ab84070a05 0x12a611b81be8947 0x2b72270c2a70911))) (q (q (w 0x1ebc101852115ae 0x6b45ed8a1504ba 0xe3461e83c704e6 0x210227ac6d30dd6) (w 0x13e6687881b0caa 0x2bac0de82e10df9 0x2b2c31e84ed169e 0x14be326884289f7)) (q (w 0x22c441784e11025 0x13e43fe8d33139a 0x18b440244e1900a 0x220a270c4e10c2b) (w 0xf140d6827317b6 0xa9c4af836f078e 0x197c18b8cf68cbf 0x204c402882b0202)))) (q (q (q (w 0x1b4c34c86eb0462 0x20bc27c8d330f6a 0x197e27080330ffa 0x18b4415854f1011) (w 0x138432f866d9262 0xf2c11f8c7089c3 0x197e0d48d731366 0x1a8e1c68345078d)) (q (w 0x13cc4ab84030aa1 0xd1427a44039a66 0x100c417864d0cda 0x34cc01986a30352) (w 0x2b72201c4e10ffa 0xf1c1a0833b0952 0xe2c0d484f58792 0x34cc4ae85508cdb))) (q (q (w 0xcc270866d0ffa 0x33cc0df466d89e6 0x6c27a83870712 0xcc34282311056) (w 0x20c427084030cda 0x195459088008807 0x195441744e1905e 0xe6c0df44f59026)) (q (w 0x14a437b8b9a8cdb 0x1aee0c1882a8d57 0x23a426a84eb10ba 0x34cc0d68a15068a) (w 0xf1c2c58d9e8d7b 0xcc35e83451a12 0x23a235ec4030ffa 0x138235fc4d5068a))))) (q (q (q (q (w 0x1b065ed8a15136e 0xf2419d8293037d 0x1b365c48d9f078e 0x1bce35f87fd0d82) (w 0x1afc37981ad0d81 0x1af443f854f1056 0x1af620187fd0066 0x1afe0de839b1801)) (q (w 0x30740e18ac51801 0x1a8c0d4838d0c32 0xd1401984030d7a 0x2e6c41641c38066) (w 0x1af66398ac88d47 0x60c50a89cb1359 0x7bc26a858107b6 0x1af42dc8b310b16))) (q (q (w 0xd1456486851056 0x6fa379c0331ae6 0x1bcc37bc89703f6 0xf1c564823f1ae6) (w 0x1112379c033068a 0x2072054c0ab0152 0x20bc055c6550c8e 0x12cc39f88770dff)) (q (w 0x4e407681831a66 0x154428885050152 0x20ac26a84591586 0x16e4364863f0c16) (w 0x6ec30e82dd05ce 0x100c3fe86f3075e 0xf1c564823f0b8a 0x2a60e18033068a)))) (q (q (q (w 0xb9e4098883105d 0x171640086551015 0x285469986c110b9 0x9f432d87d28d83) (w 0x1d4c61b85e10aae 0x138436387fb1242 0x1e6c5ed8a151a66 0x1b0426a8acb0b0a)) (q (w 0x1386415818317b6 0x1fa2360c8811039 0x21a441686ab0d52 0x153c60c85570ebe) (w 0x2f6c50a84e10d57 0xcc05481a9035a 0x2e2a054c1c30ffa 0xc9c42e44e1870e))) (q (q (w 0xc9e3b486851056 0xc9c17d8183100d 0x1bac434825f0346 0x2b2c26a85590ebe) (w 0xa540fd8a1517b6 0x2b2413984e1037e 0xd141e383891a66 0xd141e383890dee)) (q (w 0x1ff40198ac909c2 0x1b42193c1c30152 0x1bce415854f00ca 0x6fc37bc4eb1691) (w 0x14d4345472d8aa2 0x9d43f787cb106e 0xdbc1c3872d0a9e 0x28543798345078a)))))))) (q (q (q (q (q (q (q (w 0x1a2e1a28b071a66 0x225c565842f0c79 0x1a1414c86fd03f6 0x1e2c4b4442f868a) (w 0x1cb613a883710d6 0x1cb42a78c1913f9 0xf042178a23028a 0x1bcc1a2868b04e6)) (q (w 0x6b400d8a1517b6 0x70c05483270352 0x1ff469980330d0a 0xe6c5c540a98806) (w 0xf1c1cf81bf0387 0x342462e43278662 0xc9c0fd81ef0807 0x70e19883cb0386))) (q (q (w 0x6fc09681290071 0xcc40e1839f0736 0xa62096c0a90066 0x320a193c1bb037a) (w 0xc9c60082990c32 0x14842998c5c885f 0x10bc1218679183a 0xf1419382730ffa)) (q (w 0x6b45ed8a15025a 0x2a401983310386 0x19e2096c7fd1a66 0x14d469841818302) (w 0x10be198865e8387 0x1b944588be11a15 0x20bc409820704b6 0x10bc1d78dbf0382)))) (q (q (q (w 0xf2c1b7823f04e6 0x1ff469981ad078e 0x4b401980a90662 0x2b2c26a8856885f) (w 0x7bc18980ed17b6 0x6a41e585b903f6 0x14ce50a83310ffa 0x1b0c45882070175)) (q (w 0x68c40986c70dce 0x81c5dd40bb81da 0xa840e08bc70cbf 0x2f6c05d83110626) (w 0x2144672881c8d17 0xa840e0825f0cbe 0x1a2c05d83110626 0x2ee0558bdb142a))) (q (q (w 0x68c36386e705cd 0xdbc1e2827301da 0x20bc5ed8d330176 0x10bc01980a90662) (w 0x682173c7fd025a 0x97c374869d17c2 0x9cc17383130382 0x20bc05d836f078a)) (q (w 0x4b4217853317b6 0x2a419887fd1a66 0x28467440bb8066 0x1b40838bab02d2) (w 0x1544198891f071a 0x1a7458f40a18216 0x327c096c6e91446 0xc4c0e081ef04be))))) (q (q (q (q (w 0x6b45ed80a10622 0xe3461e83c704e6 0x2a419887fd1a66 0x6fa050c0bb0066) (w 0x2e2427083c70712 0x20aa173c331035a 0x9f43e4442f8216 0x6c2178ce28a67)) (q (w 0xcc434283cb160e 0x7bc55484fa8d17 0xb9c1c4829903f6 0x2ec050868b0662) (w 0xa6227dc0330152 0x7040f7825f025a 0xf1c00d842f0626 0x2f6c345827309f6))) (q (q (w 0x1a1405d80a105ce 0x2a419887fd1a66 0x194409940a18066 0xf1c5c48d9e8153) (w 0x342441840bb8066 0x20145f080a9025b 0x2ec2dc81fb1026 0x173c1e3836f0796)) (q (w 0x2ee01989dd0ffa 0x2c8201ac0351159 0x35cc0df8b8917b6 0x21dc34e89b90fda) (w 0x28aa099c62f0202 0x20c410f84eb0b66 0x20ac11881590152 0x2014419864b0266)))) (q (q (q (w 0x8fc1b780a11026 0x173c1e58273078e 0x2ee05d80330ffa 0x6b450a861710b9) (w 0x20c2099c39b073e 0x1f24328827d1362 0x20ac0c181331026 0xf1405d81ad0ffa)) (q (w 0xfec0df41338066 0x87e019839b073e 0xb9e35486a30fd1 0xcc1e2821f0265) (w 0x24843a98d868267 0xb9c10fc6c70ff6 0x285410f43fb8a9e 0x87e1e08273035a))) (q (q (w 0x2c840d08c6f1001 0x6b45ed81a9043e 0xfec415421f8ffa 0x1ff45ed81a9043e) (w 0xf0413981ad142a 0x4ce05d81330066 0x21dc34e8b211009 0x2f6c415821f8306)) (q (w 0x20ca1e0cbdb0d56 0x10be40983fb8c96 0x6a40998a150782 0xcc3fe80bb035a) (w 0x211205dc7fd0b9e 0x206a099c6510c96 0x4ce099881d0c8a 0xf0633a84331299)))))) (q (q (q (q (q (w 0x2ee01983450175 0x13ee41986490461 0x8543a185151951 0xf140d68299153e) (w 0x1a144eb8b97078e 0xd1405d80330142 0x6b45c446178066 0x15442c588968c93)) (q (w 0x1a2e01986170682 0x18f4277884f169d 0x6ec34281fb1596 0x6c41546a38682) (w 0xd0434286a30796 0x1a2c2a7838d0037 0xcc30b80bb0142 0x1a8e44b85508d17))) (q (q (w 0x135410188f30ab1 0x9cc6848acb15ba 0x173c5ed8a15078a 0x153c0dd801b0ffa) (w 0x1a2c1e281fb0d46 0x2ec30b83410c92 0x26e200dc0330142 0x20cc3f6864b0386)) (q (w 0xcc00d83311026 0x35cc16e831101da 0x6c198866d037e 0x2ee11f836f0066) (w 0xb7418881291451 0x220e1c33105d2 0xd061888a270206 0xfc618983f11755)))) (q (q (q (w 0x9f43e2814b0f7d 0x204c1fd83568c2f 0x2f6c0d086c31162 0xd0415083fb97c2) (w 0x6fc123823917b2 0x6b40d4836f0386 0x367c3fe80bb0796 0x28400d83310aa2)) (q (w 0x6a41fd41c38066 0xb740df839f035a 0xf2c0e18c970542 0x1ff4198836f0176) (w 0x1fb205dc0330036 0x70e40988330086 0x90c3a183c10cf1 0x325c15081c30532))) (q (q (w 0x26cc05086850aa2 0x2ec1e283c7035a 0xf06019801b0662 0x28542ab81e90ab1) (w 0x21443bf88a1035a 0xfc40e0825f0dd2 0x8dc1218bd90682 0x2f6c1e085cf0532)) (q (w 0x26cc1e281ad04e6 0x2843fe80bb078e 0x2ee019801b0662 0x6fc10a8ca90e85) (w 0x1a142a88c97055e 0x289c0e5836683d3 0x2a7c28a87428683 0xf140f48341193e))))) (q (q (q (q (w 0x1a1405d89d7172e 0xcc00d83310142 0x7a608580388177 0xf0600d80bb0aa2) (w 0x2208bc11718b9 0x6ec08b43f18826 0xcc42a781d113a6 0xcc050801b0782)) (q (w 0x348c03141178176 0x240b4821d17b2 0x15441f881b9071a 0x274c198891f03d2) (w 0xc4c0948aca83d3 0xf1c1e281fb03de 0x1924049811703d2 0x28400d83310176))) (q (q (w 0x1884600401b8066 0xe2469e4033837a 0xd9c478816c8143 0x45e07689b88177) (w 0x20fc021837910f5 0x7a601a88170fe2 0x18941e0c0550ced 0x1a1457d8a0487f7)) (q (w 0x13dc26d829c8c93 0x100a14ec4db01ea 0xe6c201c1d10b16 0x6fa27bcd9f071a) (w 0x6bc14a829307f6 0xc421fdc6cf078e 0xd9c478868b9916 0xf141e381af197e)))) (q (q (q (w 0xf1465f83408d47 0x6c27b83fa8683 0x2f021fdc333049a 0x28a433b867509c6) (w 0xa4c14a81bf0c4a 0x153c1e383c5035e 0xfec19984f70666 0x97a1fdc24d0036)) (q (w 0x138e37588691b8e 0xe841218a150301 0x60412682988303 0xf141e381ab0ebe) (w 0x27ec2ac41818742 0x1d7c0c081fb142a 0x6ac1398bdb09c6 0xe8419983c7078a))) (q (q (w 0x2cfa0c0c5cf07f6 0x60440f43fb865a 0x2d8c11e8a6c8303 0x1aae118882a89ef) (w 0x1b963ee8be11325 0x1ba65ed85cf09c5 0x20ca379c75f04e6 0x1cbe2aa872d8a4e)) (q (w 0x173c2ab84e3049d 0x9cc5ed872f142a 0x1f72271c6f3049f 0x1aac43481a301ea) (w 0x1d7c126801b17b6 0x1ce650a85588de7 0x93400d873b98ae 0x138c37986ab094e))))))) (q (q (q (q (q (q (w 0xccc1e283c70356 0x1bce557855489c7 0x93400d873d98ae 0x1b923a2c6ab094e) (w 0x1e4e126801b10d2 0x1aaa0f4cc1903d1 0x1d163a2875f0f26 0x20cc1bc8d31135d)) (q (w 0xd460588130fda 0xb8418880ed09e6 0x155426a8a29037e 0x11441947939816) (w 0x302c3ee88130fda 0xa4c3a28793008b 0xf1427181af0132 0x93400d8333078e))) (q (q (w 0x1d1626a8c5289c7 0x1d1439c86e90ebd 0xf14139829503f6 0x1aaa271c4e3065e) (w 0xa6451181651baa 0x1d16126801b035e 0x6ac1a0c3410d45 0x138c126801b0e8a)) (q (w 0x1a8a3a2c3c5078e 0x1d14279824f0356 0xf1c271824d0036 0x136c41c424f878a) (w 0xccc12746a38fca 0x6ac00d8340849f 0x9cc374824d078e 0x3d43554341878a)))) (q (q (q (w 0xd02374c19f0fba 0x138c127875f0666 0x7ec5548b50849f 0xcbc1e2834183de) (w 0x93e271824f0376 0x172428e8c7f0831 0xf5c2488007019e 0x13c42a8811300aa)) (q (w 0x18f42b58589097e 0x36fc1888a271452 0x1a140de82dd05d2 0x6c2a7873c8833) (w 0x1aaa0f4c1e9049a 0x7a43af88690dca 0x93c1ce824d0036 0x21c060869483d3))) (q (q (w 0x10c4dc8725010a 0x1fb469884dd1102 0x112441987dd1026 0x6c2aa855707d2) (w 0x13cc01a8c0b049a 0x1014492882e89c7 0x5641ac8501040e 0x1d4c34f87471026)) (q (w 0x302c01a84e30ebe 0x6fc1ce81e909e6 0x93400d86850832 0x93c5cb824f06de) (w 0x6ac61241e98666 0x2ac32f4359852a 0x344c1f8882f1a66 0x20ea055c54f0a3a))))) (q (q (q (q (w 0x2afc101820712a6 0xd42a8881706aa 0x180415f818b0156 0x18f45a88c2518aa) (w 0x73c0f782a118a6 0xc4c18881c103ea 0x1ba40d1814501da 0xdbc126801b0d0a)) (q (w 0x2f6c1c5832f0376 0x1d7c434869f06b2 0x7a41ac824f0e72 0xfc62c58c528157) (w 0x2ae0f480ab09aa 0x28a431e84bf1575 0x36bc3604419865e 0x1d7c3aa886911be))) (q (q (w 0x1cba271c4f3006a 0x106430784e3125a 0x2f6c05584f30aa2 0xe2c0f4836f06b2) (w 0x6ec1a040ab849e 0x183c5994341865e 0x74455444e38cca 0x138c32288310cbf)) (q (w 0x1d5446f8aaf1066 0xdbc126801b0e7a 0x6ec05583af065e 0x153c12781e90372) (w 0x24b42aa44e3905a 0x7a427180ab1816 0x237c45a88328d83 0x106430786c10eaa)))) (q (q (q (w 0x138c2798c0b0aa2 0x93c0f480ab06de 0x7a60ff88328157 0x93e41981ff0ccd) (w 0x37418886c315e9 0x2ac40f40dd8296 0x262c4d740ab8302 0x25e453b41818a4e)) (q (w 0x285420cc1ab078e 0x138e2ac84a70e7a 0x138a360c2931429 0x2f6a271c3330236) (w 0x1b9407a81a30832 0xccc3af88690236 0xa4c1e644e389c6 0x232451d46e98356))) (q (q (w 0x1cbe07a87b51482 0x60640981811059 0x1ce65ed8a1510ad 0x1ce414a83591285) (w 0x3d419781b90376 0x1cf626d865909c6 0x19b23a2c3a11645 0x19b630c8d831342)) (q (w 0x20c43c9c61900aa 0x18ac253811b0666 0x20c23ccc4db09c6 0xcbc3cdc62b1b1e) (w 0x1cf639e87991066 0x23ac2ba8a09037d 0x1e6619982bd1552 0xecc05586871062)))))) (q (q (q (q (q (w 0x1a1a3e5c73d0c56 0x1e6c67947998f32 0x1f2c0dd832f0cbe 0x136c271473d8e7a) (w 0x1e6e5f08a4089c7 0x1e6c3e5c6511025 0x1ce43a287931062 0x129c08d84e30b9e)) (q (w 0xccc39e80f509b6 0x216c290872e89c7 0xd3c0d7472f89b6 0xf1c1e282930486) (w 0x1e4e01282a4869f 0x138c1d980ab0f31 0x1ca639488328fa3 0x2ac34385cb0e5e))) (q (q (w 0x1f4439e87f58766 0x136c27e88328ff3 0x1f4439e87f909fb 0x2c2c29788448fa3) (w 0x168c2908c1a8a5f 0x11643a989950aaa 0x1744c98a3d0ff6 0x33041b385cb028a)) (q (w 0xe3426d82bd0d0e 0xecc0558a028ff3 0x173c3978ba3100f 0xecc055873d0ff2) (w 0x20b2271c4e30fa2 0x138c14ec5cf053a 0x192c40944e38e7a 0x2ac41985cf0e5e)))) (q (q (q (w 0x20ca3e8c73d0766 0x1f4407a84db0302 0x1f460dd8d5c8303 0x604271832f1b1d) (w 0x173c3e5872e8303 0xecc055829d1062 0x197a0c0c73d0302 0xa760c084e3065e)) (q (w 0x1cf414e87f509f9 0x30f414a8738853b 0x138c1978181053a 0x18320c0c4db01ea) (w 0x138e692829d8aea 0x2302225c5670895 0x134a27ecc530ada 0x15fa32fc3130af2))) (q (q (w 0x18cc186872f8982 0x138c2258cad09fa 0xa7418744e388e2 0x11c4271865e853b) (w 0xecc05586871056 0x21ca271c3330302 0x13f6041845104fa 0x65a39ec295035d)) (q (w 0x1f2e1ce83c50482 0x34944f0856f18a5 0xc4a3fac3330622 0x28a431e84bb0ade) (w 0xccc34387f518aa 0x314c2b684ca8feb 0x1fe4319872e8ff3 0xa74186844b0c0e))))) (q (q (q (q (w 0x1a1c19987f50cbe 0x2ac0c084e31056 0xe74374429d8766 0x138e62a863c8897) (w 0x32426e84df08c9 0x1d4c24484ff0aaa 0x1fec20f88b1120e 0x26bc4cc8d810d86)) (q (w 0x248a064c1590a4e 0x43c00444658356 0x74450046e9821a 0x2ac14e82bd0f32) (w 0xe6463c429d8766 0x6f42dc8299035e 0x2abc06e87ec8b73 0xba420c88131066))) (q (q (w 0x15bc5a8863d0b72 0x9341d980ab0d0e 0x1fb2397cd250666 0x20cc5578be11216) (w 0x242a3ccc82f1026 0x1cba3fac5350296 0x16e2397c29d0236 0x205402187ef0356)) (q (w 0x2056199824d1072 0x206e4c8840f131d 0x30642aa80451059 0x6ac0048abf1036) (w 0x2ac12685b90132 0x135459283330766 0x205408784bb1452 0xb741708b251452)))) (q (q (q (w 0x1cbc15080d1058e 0x3b414e81810236 0xccc6428b50808b 0x16e62b786868133) (w 0x2ac19983130132 0x11614e80450766 0x112422684dd0e49 0x1cbe21a851a8133)) (q (w 0xa74022832f0fa1 0x20561578c94808b 0xeb664f8cbf0759 0x1a1c40a856f16a1) (w 0x3494420ca030666 0x9340768739075a 0xc4a427c3b30156 0x93442783331082))) (q (q (w 0x2c1a427c3b30156 0x6fa42bcc9f197e 0x215e42b886f91d6 0x213e022829d109d) (w 0x33ca1d6c3ad1a49 0xa7442788718376 0x12543fc8c56909f 0x93434388150c52)) (q (w 0x2ac50183330c7e 0xa7408d84d50766 0x1fb2022c84f008a 0x20b2314c82d131a) (w 0x67c3fcc81302b2 0x21ce5a58c00909f 0x371243dc8890625 0x220e629863f0ade))))))))) (q (q (q (q (q (q (q (q (w 0x2afc4a2881b02d5 0x1a1c44184e70976 0x1d14314810d01da 0x3b439c83b30156) (w 0x1140c0882b0666 0x15bc271416b853a 0x2ac41586870cbe 0xc4c18881810766)) (q (w 0x1a1a0b5c33302d6 0x5ac19984d51106 0xa7402283b30156 0x1ce414a885682d7) (w 0x2ac501881501da 0x11f2271c24d0766 0xc4432f834f0576 0x188c41584e319c6))) (q (q (w 0xe3419986cf10e6 0xecc05586871406 0x32e40c28a36869f 0x327c0d782370486) (w 0x314c2b78d25075a 0xe343678b251692 0x2ac343834f09aa 0x7bc64f434f8766)) (q (w 0x138e61e83110626 0x5ac0c0811b069d 0x372022c29d008a 0x6fc3ea82b30a6a) (w 0x1b3c59282930356 0x1f542258a7681bb 0x13f43de80dd0fea 0x1143ec87e50fc6)))) (q (q (q (w 0x20c42a887c81bb 0x20643f987cf0296 0x1f143fa87be8237 0x21f20b5c5b51632) (w 0x1f4c103808311e6 0x6b408d816b103a 0x26cc3678b2504e6 0x6066b98d6e8237)) (q (w 0x1d7c1888869022d 0x14d402185550542 0x206442181810fe6 0x36fc2dc863c822f) (w 0x2f143df429d8c3a 0x5ac13e86170f8a 0x20c13e870482d7 0x20743fb87d30296))) (q (q (w 0x8fc56481ad02d6 0x45c0c0829d075e 0x280c06e811b06de 0x25f206ec3b30156) (w 0x15fc08bc02d0982 0xc4c692863d0c02 0x46e0e88b490b16 0x280c08d8d3301b9)) (q (w 0x23d206ec3b30156 0x173c041887d04fa 0x5ae12182988237 0x205a04ec62b0139) (w 0x1f5214ec7e9029a 0x13f43fa87bd0832 0xd3e3ec87e50fc6 0x1e640c0c1811365))))) (q (q (q (q (w 0x1f440228807069e 0x40c4cb40dd81ba 0x349415081c28833 0xecc05586870ade) (w 0x2d241a7818118a6 0x11440380dd09aa 0x606085887a81bb 0xccc06e41c389d6)) (q (w 0x3741d08c4681bb 0x21441288c52869f 0x70408d825f09aa 0x114404185cf18ba) (w 0x9cc3de8327069e 0x298c12683c50e8a 0xccc02280dd0742 0x11602287dc8237))) (q (q (w 0x13ac4f287850cd9 0x162c2c4856709da 0xcc468488e90c32 0xecc0558687008a) (w 0x81c6da425181ba 0xc4c41782a10382 0x1b4c07686eb0622 0x9f459a434f8f36)) (q (w 0x18ac294883c8983 0x13e417a882b013a 0x19e40d6816a813b 0x36f43c283c7078a) (w 0xcc43e8809d1b3e 0xecc0558a030ffe 0x2ac19881c3049a 0x26bc3f8409d8766)))) (q (q (q (w 0x46c1a744ed9372 0x280c27c80450662 0x204c12883b30156 0x93450187ff013a) (w 0x11412883b30156 0x21ba04ec0dd0236 0x74415e8a03102a 0x292441540dd9552)) (q (w 0x2ac19881c30237 0x1d4c37942518766 0x2f6c6b2434f90b2 0xcc442083ad0626) (w 0x14bc12687ff04a2 0xecc055809d1406 0x14bc1a784d51692 0xecc0558a030ffe))) (q (q (w 0x94404e8769049a 0x274022833101ba 0x37612683b30156 0x9460e881fb0af9) (w 0x35621d6c88b04b9 0x8dc51b8a850a42 0xa640b58a1517b6 0x27406e8c3d049a)) (q (w 0x338c0948b4882d7 0x5ac0dc838d078e 0x11604e80dd008a 0xa540df8a031029) (w 0x93461e80450526 0x37404e83b30156 0x4a427140458666 0xcc41c683c718a6)))))) (q (q (q (q (q (w 0x2cc1ff803e813b 0x80464840ad815a 0x3762a78cae8167 0x2d8a0b5c24d0f81) (w 0x58402c43318ba6 0xece2e984f680b3 0x2f321ffc5d71129 0x1a140ea44e38c5a)) (q (w 0x13de2c5864883ab 0x345a27cc0d11925 0x18b467b45b98c5e 0x19262eb8cf88c2f) (w 0x30ca32fc5d7185d 0x18bc50546f38d0a 0x49602c81248e0b 0x31ea39cc6551739))) (q (q (w 0xb04683474585c6 0x100e19b84028f33 0x3542244c6530911 0x17442ca41b5836a) (w 0x165e32a85968b2b 0x26923dec5630c0d 0x18bc23047bf8c5e 0x100e0dd840288c3)) (q (w 0x11ec24983d71549 0x8f40df47c1981a 0x1f4e11b82208fa3 0x1f663f186550fb1) (w 0x6fa041c0831735 0xd0611f83870682 0x223f9c2471911 0x34408947f58576)))) (q (q (q (w 0x201e1ce88d48fef 0xf1240dc1bb1b85 0x52c1ab48418512 0x1f1242ac3791087) (w 0x20e40b87e90106 0x3382111c22304d5 0x98c1b247c58576 0x6c2131cc9f061e)) (q (w 0x215e05a80b100ce 0x36e2437cbdf04b5 0x1e9c45e406780ce 0x36455948738a4e) (w 0xe540bd487b862a 0x194c411487d86d2 0x21f4109817a9107 0x21f6327882c82f7))) (q (q (w 0x21841dd48899062 0x222e56d882c90c3 0x146c22c85210ead 0x2b1c61b47578a3e) (w 0xb6616c8812912b 0x4e606f81a70271 0x1b7a452c21b1a89 0x149c56f48ad821a)) (q (w 0x21643d28a9b06ee 0x11de15f8476916b 0x2dfa09dc1b30275 0xb8c1d348d585c2) (w 0x35406b860c91af 0x23ce3cf854491db 0x231247ac49107b1 0xd5a47bc8b106ee))))) (q (q (q (q (w 0x1c5c38383b910c6 0x9c40fb8bea90c7 0x85c1b6490b84de 0x238c46981be923f) (w 0x248e15d8a8291a7 0x249e003816917a9 0x2a6228bc40f0a2d 0x146a21ac3d7086a)) (q (w 0x230a207c40f02d2 0x268a461c87504f6 0x215440945178a2e 0x333433149298fda) (w 0xe0c4b2492d8406 0x24ce5df88c09263 0x18fc4c289750c11 0x20dc4988838927f))) (q (q (w 0x2d9440049318fde 0x5141ab49438f86 0x254e60883c6929b 0x20ea4abc4330829) (w 0x94268495d92ca 0x3604416495f8052 0xbdc06086ec92e7 0xd5c0f282810596)) (q (w 0x1a7c56783b9135e 0x93c3d6871910d2 0x173445a815906ee 0xa06417882d103e) (w 0x53e0a78379115d 0x1bb6411837712b9 0x33ea140c2811065 0x7dc139855b0d82)))) (q (q (q (w 0x93c1b783c70792 0x20cc2aa875511be 0x1b3c402455b905e 0x25cc2f280f304e6) (w 0x1d6450a87dd1242 0x15540c581ab0352 0x152426a85210ab6 0x20bc2e6883303fe)) (q (w 0x22043a48a188317 0x1b066c68d208ab7 0x28742b1843f11e5 0x207c1bb824e8d9f) (w 0x22be2e6882e8e93 0xa0245ac4750585 0xd42f585210d9e 0x34439942818696))) (q (q (w 0x23ce04980628e67 0x5641038b450f59 0x23124aec82f049e 0x25ce36188c59162) (w 0x25d621c84411721 0x1ff401a852112b9 0x181a4aec34b18ce 0x19824bcc63b0ad2)) (q (w 0x25f6307897b83fe 0x2bdc22c84cb12f2 0x2204361890711be 0x319c3fe81ab17b6) (w 0x201407980c89303 0xd14064c82f0fba 0x1f224c3c5eb0c7e 0x32427e83450896))))))) (q (q (q (q (q (q (w 0x261c30e882f037e 0x25741b78981164a 0x14842538c670ffa 0x2d241a580350bd6) (w 0x21a444040c98a92 0x1f450a85570ebe 0x15ac144846504de 0xcf41d487fd037e)) (q (w 0x28a431f863b130e 0x1a145a4834b094e 0x1f244508d5a89fb 0x6fc33084650f56) (w 0x13f4307861d03fe 0x2d242a486cf0192 0xa041a580350a42 0x182419e88b48193))) (q (q (w 0xa06514863f0c0e 0x1f2450a896b1ab5 0x25e426544fd83fe 0x20cc064882c8f57) (w 0x1b3c3d387488193 0x13541a580350a42 0xd40c547498192 0x1b3c3a480c90696)) (q (w 0x29bc2a340c99066 0x62e50e8563087e 0xf823a4c3d31635 0x195c57b43e1821e) (w 0x25d447980088f4f 0x6c41a48ac118ce 0x10b454948b58882 0x4ac09380b7142a)))) (q (q (q (w 0x23fc2b484d101da 0x224445a8339111e 0x110417183a7047e 0x124c2a38bc30872) (w 0x255c4c287ab08ea 0x148430c863b11d2 0x4ae1a580c902de 0x4ac447c5890a81)) (q (w 0x280c06486190c76 0x131439988988257 0x2244135801a916b 0xb8c1d38349047e) (w 0x15a426784931786 0xea634283a90ad6 0x208a479c979099d 0x1c643a383b915ee))) (q (q (w 0x28542ab875f0ea6 0xdbc1d3823f12ea 0x116424985471786 0x2b9419c81b111e6) (w 0x261431d85210752 0x23a445a83170c32 0x18ec447834b10fe 0x4ae09580c90c32)) (q (w 0x18ec095888f0315 0xd5a095c0c90c32 0x34d21d4c65702b2 0x22d4267488f8356) (w 0x15a41ec84930996 0x367c60e843f0b12 0x23a431d89850502 0x3241a5812b0c32))))) (q (q (q (q (w 0xea451884fe8257 0x1d1c3af869f02b2 0x21fc26a85550ea6 0x12645e1836f0696) (w 0x1484064812b0c32 0xea632f87fc8503 0xc5c18e880904f6 0x9cc3af87190772)) (q (w 0x148441188f90aaa 0x12645e1836f09aa 0x13ac3f080c90c32 0x363a140c12b0502) (w 0xe7c0df88b58686 0x12645e182810d7e 0x150406486190256 0xa0609584e70192))) (q (q (w 0x3224abc2951849 0x139c2a082810316 0x20ca064c0c90256 0x34ac041412b8de2) (w 0x20e40b881d0fd2 0x1fb20c5c1150fd9 0x229c68f42819736 0x257615b8bea8de3)) (q (w 0x2a324b5ca951675 0x25741b349758212 0x7645bb495d86d2 0x261e44287609303) (w 0x262e0ed810f0549 0x3304586805d1a99 0x2a546a6896a931f 0xa14203820892d7)))) (q (q (q (w 0xef44d485930702 0x1dbc46f8b690772 0x1d7c3a987550e32 0x20143ee831d0aaa) (w 0x20cc40f882f03fe 0x2fac1384209915e 0x133c2c080250b16 0x265e2eb83e303b2)) (q (w 0x132410b80db0011 0x190c2c0860117f2 0x6fc0e6858b130a 0x25ac0c4818d0726) (w 0x36e2eb8b0f132e 0x20cc41781ff0b25 0x1d2c3b98189915e 0xd940a2820309fe))) (q (q (w 0x26146e6855d06ce 0x36c22c86050bfe 0x73461840db8a42 0x3304104418d8bae) (w 0x6340df8393041a 0x13ac25c84bd161e 0x157463380db09aa 0x36e2908813049a)) (q (w 0x175c1f181d90b05 0x1d2e2eb8c488413 0x8244b58393037e 0x32440980db14d6) (w 0xdaa06dc54900ca 0x309c003815d0442 0x63a3b9c1bf1662 0x49c0918105116e)))))) (q (q (q (q (q (w 0x11043b981b90692 0x190c24f86010a8a 0x132c4c785690f56 0x204c58784cd13e6) (w 0x63e064854901b6 0x20143ee8a7f1449 0x22de3fe8773903e 0x13ac26a8521131e)) (q (w 0x268e4c588b6932f 0x63c26a84eb132e 0x3242a480db1026 0x349c268418f8a42) (w 0x261431f8569037e 0x13ac3b949978c76 0x84c4cb89a589aa 0x22e4004836b0ffa))) (q (q (w 0x237c16b4997931e 0x1dcc51284df0e22 0x207c0ff88050fba 0x2f6c43549ad9066) (w 0x61427f80af0e9e 0xd22435c521028a 0x26c64c2863f037a 0x7c435836b0442)) (q (w 0xc546895f0212 0x262c3fe89a50ffa 0x151421c8441132e 0x11d424986050bfe) (w 0x204c032818f08b2 0x1484064854901b6 0x63e26a87728213 0x444302860111e6)))) (q (q (q (w 0x263c45c8b8d06ce 0x5ac5ed83ac8ee7 0x2bc0a2820312bf 0x1d841b284390882) (w 0x127c30085450506 0x16042c583490c7e 0x133c00f80250056 0xc34288af161e)) (q (w 0x324409898b07c6 0x1bf2141c01b0ffa 0xa0c30285ff1362 0x324409898b0036) (w 0x1ff43b9898b031e 0x36c40981090036 0x42629080c90a92 0x207c3fe86f1049d))) (q (q (w 0x14843b9c0650507 0xaf467f8de4932f 0x4241b78996934b 0x1e944be410981b6) (w 0x34e43b7858b0c82 0x80c1098189037e 0x20cc5c683690012 0x1bc6378896492fb)) (q (w 0x1d940df81df0f75 0x25f400485610426 0x17ac45c8b8d06d2 0x26b437889751066) (w 0x207c4198a6b0bd6 0x263a4bec7fd105e 0xa0a4bec97d1316 0x1074290897d06de))))) (q (q (q (q (w 0x1640df42839026 0x261e45c898692fb 0x1164301886b0ec1 0x24fc0158021099e) (w 0xf8c4c58bd10b06 0x25f44c387fd1026 0xa0c342801b09ee 0x204c53584410872)) (q (w 0x263c26a88b68507 0x135429089a309d6 0xdbc3b9444189d6 0x151440982830882) (w 0x148406d81090f3e 0x20b403285490192 0x614403895281b7 0x4261c58ca712ba))) (q (q (w 0x13f429984d51631 0x22bc41981ff0f92 0x6ac05089528507 0x1ff4290838b0506) (w 0x36c41688130212 0x36e03285490192 0xee4139836f17d1 0x10fc21988fc8213)) (q (w 0x2c3c4c28d048507 0x1ba2220c493093e 0x1b3c06d44fd8436 0x14ce55f8b0081b7) (w 0xef2064c0c91025 0x194c3f041098212 0x2d7c40445458fc6 0x110624c84408d9f)))) (q (q (q (w 0x1ff430c818f1309 0xe541c881be831f 0x11045e1818f0ee7 0x36c30c80c90a42) (w 0xe540df486b98ce 0x1eac2498bc3116f 0x13ac4748985067e 0x36c30c80c910d6)) (q (w 0x12f40c6818e8f57 0xe441ca81bf130a 0x186429084411786 0x30741218be8831f) (w 0x26140df8395041a 0x63c27586690036 0x186406487ab0d0a 0x12e444c418f81b6))) (q (q (w 0x23cc09a81108883 0x2a145cc8bc30926 0x261419e83450fa2 0x343421f8abf11d2) (w 0x1864064818f071a 0x150c299418f81b6 0x36c0c785410c32 0x14ce489881e831f)) (q (w 0x1eae586805d1981 0xe441ca89a5037d 0x11d44c580090f56 0x63c06486191a76) (w 0x43400440c981b6 0xc4206dc315172a 0x63e0df8c9f17ee 0x63c0e48bf90625)))))))) (q (q (q (q (q (q (w 0x9466d418f8d0a 0x1a1466e86d690d7 0x24fe434819e91e7 0xb740df83890585) (w 0x14ac0a74953878a 0x279430e81be829f 0x20ac3df8804930f 0x1f5e3df87d6931f)) (q (w 0x265e0cf89af1a21 0x30f41c6833d15b9 0x268c19e8bea9347 0x19924d1cc3d1882) (w 0x26a4d2c67d0706 0x137c392409b8cfa 0xb941a449ad89ba 0xc5c13983a89363))) (q (q (w 0xea61dd8d1f0772 0x26f61968c590c7d 0x6824e9c1c110c1 0x1a0449549db908e) (w 0x2c403881b09257 0x155c21585e493bb 0x278e22487530efe 0x25924f3c43108a5)) (q (w 0x9240cb49f38a42 0x27ee077869493ef 0x206a4fec1651971 0x8dc49b4a0183ee) (w 0x281e6db81a2926f 0x282e00180070225 0x31e24080c70e39 0x1c72240c1e104b5)))) (q (q (q (w 0x8a2509c48d017a 0x2fc026801703c2 0x68c0d0825f04ba 0x5e16888690dd6) (w 0x16ea05ac9dd0169 0x1b6205fc207159e 0x5c1dd42298902 0x67a00bc719077a)) (q (w 0x2f6077811f017a 0x3a2240c00718f9 0x65424e82df0262 0xda41b38053032e) (w 0x27aa029c161000e 0xe0c68f4131840e 0x16ee2e7865c893b 0x19762e7827d0f8d))) (q (q (w 0x113a36cc3a31681 0x1a142df8743047e 0x1f1e0488954889f 0xc4a4eec4bf0c7d) (w 0x22c1344a1d866e 0xaec067836c84d3 0x288e435811286db 0x28ae0b380d31819)) (q (w 0x27ca518c5d70b05 0x75c2c149f386de 0x28f60b385509477 0x23241828443096d) (w 0x12d2221c6850d32 0x29161ed8301118e 0x19da531c45f0a05 0x189431f8a6b85c6))))) (q (q (q (q (w 0x8fc12280b694df 0x29ce2198416816f 0xc1253acbf715b9 0x265c40b4a77854e) (w 0x136c3ab44ed89da 0x265e5fb863e8eaf 0x29e62e7827b14bd 0x28ba53fc563115d)) (q (w 0x238c1374a2f8a56 0x24040ff48e38d0a 0x1a143854a838b66 0x1eb449681888e17) (w 0x24b641981ff0eee 0x14ca25bc73f096d 0x1f413580f504e6 0xce45f181d70fba))) (q (q (w 0x67a299c3170666 0x270c1fb44af895e 0x27324e1c6850b12 0xb743054a8d9792) (w 0x84421342dd85d2 0xcbc65244278d0a 0x2a5413183c4952b 0x2c0a131c3871942)) (q (w 0xe2c4474a95829a 0xc4c57c8642952f 0x2a7e2b5826a953b 0x202a552c5270aa9) (w 0xda255dc8370c5e 0xb8c5a94ac78716 0x2b862b4863a95bf 0xdbc0cf814512b9)))) (q (q (q (w 0x21a41de83bb05ee 0xa245f44ae38e32 0x10a2574c20d0712 0xa41f24429867a) (w 0x2bae00d84f08053 0x26c631d89b10c85 0x242a579c33d0789 0x1eca014c3f50052)) (q (w 0x2b0c02a47b38c8e 0xb1257cc61911d2 0x11442ab40d981b2 0x90c60e8a7495f7) (w 0x103447e4afd846e 0x15ac3214b018b7a 0x2bec5f285e49617 0x12b462f4b1b88a2))) (q (q (w 0xb8465381be895b 0x24c258fc20d1802 0x24c63f788390a6a 0x2c8e0de86251801) (w 0x28443d1835f0e5d 0x1472397c6191b06 0x35c23c47a382ca 0x199a23cc4930a1a)) (q (w 0x12c38e4b2993b2 0x2d5c50c80c308fe 0x684008874d06f6 0x52c52088770d3a) (w 0x30e3d7885b07d2 0x1c921f4c41f0811 0xf1a204c4d709b2 0x2cda23fc3c9126e)))))) (q (q (q (q (q (w 0x1c7626d855911ba 0x24ea46ec65110b1 0x79c006822d05aa 0x4841de80bd023e) (w 0x192c59441e78346 0x158c0af42d586ee 0x79e0f383b882bf 0x316c138808b053d)) (q (w 0xee2325c217053f 0x45c0c6493b9092 0x1b5c6334b2995e2 0x2cd63fd819e8daf) (w 0x1fc63f88a190fd1 0x27aa4fcc9f90da5 0xf2a4f5c62d054e 0xd061998b250682))) (q (q (w 0x2152592cd2b1529 0x19141538d1b1166 0x98e194826290ab 0xa2410683891a6d) (w 0x185a59dc6851942 0x2b32463c4b5118e 0x1a3a37ac6170dea 0x66c6be835706e2)) (q (w 0x27c452c89c4967b 0x1a7c1518b3d1482 0x1df460642a38da6 0x2b6a4e2c00702ce) (w 0x3cc49f4b3d81e6 0x9b40f7886c927f 0x155a5a2c2190baa 0x3544974b4b9142)))) (q (q (q (w 0xf1c16d847e925f 0x2d4618e8b42969b 0x24a5a9c0f3129d 0x6fc5838ca1197e) (w 0x24e18482af07e2 0x32fc047805712ed 0x6fc5838ca1046e 0x23e1848025055e)) (q (w 0x162c04e8ccb1aa5 0x24c04781b910e2 0x9418682bb057a 0x335c1eb85c8811f) (w 0x159408b8641197a 0x6e43a5818d0b16 0x16c10b8309057a 0x192c11f8c648127))) (q (q (w 0x15c01285d70cbe 0x23c18683090126 0x24e25f8aea811f 0x12a204ecb2f0965) (w 0x754435856504a2 0xc3415782bd10da 0xc2434287f519aa 0x2bc0c281b083ab)) (q (w 0x90c12083690cf2 0x9461ca80b50952 0xabc1288cbf1879 0xaf42008d5284a3) (w 0x36943fa802d061a 0x358c25943f18612 0x1ee452088c9010a 0x136c32289cf0f6a))))) (q (q (w 0x5b2325c7e1106a 0x2b542e387850a82 0xeec45388bc906b 0x2d5e0878550965f) (w 0x183c31f84d5069d 0x1ed43c888310bf2 0x2d8e315882a96bf 0x173c394811b16bd)) (q (w 0x1ff441a8b5713fa 0x15742b281bf042a 0xfc42c18d530b16 0xaf4150868503aa) (w 0xc3418482af0576 0x7563fa802d021e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,27202970889757340920266758),(11,15975375799528831967246),(12,103375185385659993445515336),(13,14966702233),(20,4827750816331021411737596499189926),(25,1139544312092524725),(26,138553096355963),(28,100616656593046),(33,68723436568605),(34,12953509935),(39,6899906534668695126150),(41,8117544776917985763467),(42,1098999819476074648),(44,102815948316811),(50,138554170359931),(51,66497856761726133561598091),(53,134702188298408),(54,6936818046012461826194),(61,119859250946183),(63,1824007880018452495),(64,102816485367922),(65,623987673119892091971343695919),(68,1697181528371671154694),(71,623978303834213213991473373323),(73,8228225254555255160983),(74,117659959230615),(76,224306345418777),(77,86744818175206151246241818),(78,2474746160557867057792241581309974),(79,837769592356388891),(80,869297544030847121),(84,4243246565901516333082),(85,122607827943471),(86,435805674616520401644369838214),(89,128103306305670),(90,515041091276092816812334497928),(91,7674696810111240904840),(93,8043627195683594010770),(94,10552798666439797186579),(95,60486364449180741304786930597185814571),(97,36876591425294127935741981),(99,28110587807869520008265734),(100,133605495619799),(108,1089987120515678387),(109,7932924208295196278922),(110,1094495120471548039),(117,139101979648157),(132,96722847061618768717815864),(138,1558314196654506013),(139,14564253847),(140,626469599635621101058905161866),(141,16242098295),(146,76473229064760865743806621),(149,138548934615101),(150,139103791677554),(151,124259780731049),(152,302093036956077032451218989082),(153,138554706968699),(154,119857237680263),(156,55616380669045303061651592),(157,534848131166699065170480726152),(164,8670987650767372263578),(167,4612095886679368613917),(173,1017936125694886031),(175,8966176088345451774090),(177,100616522317962),(181,105562780344367),(183,119859250954395),(184,3383607),(189,9334894775043940892811),(192,8191327264456402460825),(193,12214788183),(196,13356577745122861269034),(197,1558331241366511698),(198,13288988841),(199,67404514350054094482522262),(210,36874451373270504478785550),(218,1657522582347817005),(219,222104838832168),(225,999917327125766297),(227,747804643834638278270824824872),(229,120409073868934),(234,8228090130622105968778),(241,472924145463132199),(243,6491079259499060065926141603659786),(244,16913350765),(245,472917547118133292),(249,109962371203209),(252,133605159772313),(254,109413823348873),(255,15704498285),(260,124259243778183),(261,32038452888361113923944458),(271,819722209773412366),(273,71939720181063231424790694),(276,6125560064340632663774546123653162),(279,4612217506962474754108),(280,14967038042),(295,14020660531776405078076),(296,2821327413617838866185510517854970372114464904),(298,37478951172067865624117276),(299,6493974569610130817105),(304,851283145454321692),(305,869297544702107823),(308,8781492448434943303819),(314,1135024766056366199),(316,16375947417),(319,4501537039218662375441),(320,157240632500238),(321,1058467422225785007),(331,66498483964537087903039633),(333,105564995960976),(334,981886983817609243),(335,589317493596317651456383828107),(337,166077403401581804119728164995039771049990),(338,1094477526070509718),(341,4317051569788667977746),(342,34456525915544701768908806),(344,828762948898177171),(346,36876591425269935727001614),(348,1099011913835520147),(361,4317051569789406224433),(362,37783285790013895976951867),(363,7707625171273899948503019140251720),(364,16241868923),(366,133604757184693),(371,1288149352678916110),(378,1089988768037789724),(402,864741711896084528),(403,99517682008208),(408,133606435012778),(416,1135013221520302240),(423,9297861641769612853336),(428,106114214764689),(438,842273747041968275),(445,4501537039220407377946),(450,41875144472763757057525538908229812372),(468,175934141898812),(469,1135012671898730652),(470,4058499894839557177358),(472,1135007169910759478),(473,133606435012781),(479,869298644213702831),(480,9335151497266473664664),(488,3283907800872843280408),(496,8191327264457543311495),(500,1486237360491945994),(507,130857051955366),(508,62871485144761566481203340),(509,139102717927605),(511,127558516924591),(513,139100704661673),(516,224306345467980),(519,8191345281055344517259),(524,828762948898070675),(531,8670987650767506497709),(532,133606233612469),(534,119857236893723),(535,16912957563),(538,73148756843296081651089613),(541,990912328102002771),(542,601710798849949524908637053062),(544,9335146998616595030194),(545,8539454059437078507341270388981782),(549,869295894763380881),(551,9335110969819709972653),(554,1712272),(555,1103484724587069579),(560,391843957598208026),(562,106114483200145),(563,282277532887434866873424109578),(566,999917329071677587),(571,1094498968963309715),(572,121510397894811),(575,869298094256513184),(576,1071953480082743435),(577,8276139231400154659469378485387314),(579,7707625171273899948503019140292680),(580,11585037213481465954351),(589,133605831155925),(590,1441220604597755933),(593,1558304301049856011),(596,98967926169768),(598,8670933587779829063819),(599,1288094920208965658),(600,1099011915513610422),(603,15827837887833084313622),(608,495453139521363985),(624,869297544567718041),(625,11437499272096421175334),(626,188574432411758),(628,119311441690777),(630,1288149352678916118),(634,15704998011),(635,124259780976809),(636,103366643605651),(637,138553432137851),(638,8670938089180433309847),(651,8634076146574324023435),(663,138554707361915),(665,8781483445633869496407),(672,139103053611165),(674,1053962169773678616),(676,138553297944732),(677,3023201),(685,414381198463688718),(710,8781713157805120503947),(712,60154260306527267330788020411802681354),(714,4612222005611279638575),(715,68625898522088102642450012936014880810),(720,15906463915),(721,1076485117055426698),(727,139104530292918),(731,4612176956971091918888),(732,1396163716999208998),(733,549504030087807023),(736,986391133134405766),(738,1053944579600900150),(739,1139539910891774106),(778,12214788211),(779,11437499272096421175318),(783,9335156016812308390054),(787,134703866249397),(788,119857237131286),(792,35969749378523279701131270),(804,842274846889312426),(805,2431072533603789759054585931710678086000492550),(814,166029410254865),(815,101167352119471),(820,139102717911193),(822,1139544311153041576),(829,9335151509361906786461),(833,233104653336686),(836,213856219643910),(837,65893246395073013950406794),(838,216055242899462),(839,213308745809960),(840,34456525915544702910005266),(841,222652312666118),(842,224851335921670),(843,224853617901608),(844,3449143),(845,3023169),(846,3514655),(847,3547451),(848,309520677413186298723403530290),(849,1135024764043100249),(850,134706416558269),(851,73146875099735434166681735),(852,1288149350664855566),(853,14966014038),(854,3547409),(855,3449113),(856,3514649),(857,3547417),(858,10589183264321930936342),(859,130845172359183),(861,14362787959),(862,869293694867677329),(863,1139544861848379573),(864,292766964819116057),(868,134154848501913),(869,157788106834030),(870,1139516819335487633),(871,1053962171786944566),(872,76170370118766395369832528),(873,237502699847790),(874,3187043),(875,846779546028261515),(876,139102986346653),(879,842273746773524627),(880,8781695138456325701800),(881,828762948495417479),(882,1288131758479573079),(883,3481903),(884,118209782145162),(885,3547439),(886,940905160060981640721525850171),(887,213310893555784),(888,4612167954169413992495),(889,8228076619823022727334),(890,37783174906860530037088278),(891,118210453381273),(893,3547447),(894,8633923006042299809964),(895,138554170097787),(896,9335147000265929572564),(897,3383611),(898,1396163716999209010),(900,105561505374267),(901,1094503917034250410),(902,8929296118144344219787),(908,3547457),(909,3187015),(910,4243161012353412309014),(911,218258695880776),(912,3318087),(913,222656742391880),(914,224306009833544),(915,3318091),(917,4612172457769041354808),(918,16912195675),(919,626471110756020154395644092595),(921,102266997989527),(923,14020088513050675339356),(924,11585037196439035723823),(925,193528409030800),(926,7121240442505469853848),(927,3514711),(929,1071985917487882413),(930,103916131229846),(931,3383643),(932,121510666248348),(933,15168037033),(934,3514715),(936,1441187618846343197),(939,549711573584510968000824942614),(941,1099011914909311159),(942,15705260155),(944,8633918497494601515146),(948,106115422724249),(951,3383659),(952,3416427),(953,139100906021032),(956,37480722275694266527842348),(958,1053958323832209555),(960,71939720181062681064751242),(962,139103053766856),(963,4501537039218662408248),(966,102816753819802),(967,3416435),(968,3449203),(969,8965959893569615552647),(970,3099395317539249807366),(971,4317051569790144544820),(972,9003105611335123452051),(973,6862891424039952039958),(974,4058770128960685047856),(975,133605831188693),(976,133605831123122),(977,8117553796212875288733),(979,1558296054712647739),(980,224855966539786),(981,1094478076094898315),(983,549504033107968080),(984,563014831990071376),(985,4612217506962474885180),(986,230905630081134),(987,1842129483595890698),(988,549504033107394574),(989,1842040971433844776),(990,134156727967954),(991,391843957598208014),(992,599233709365912283561411625098),(994,968376736571383955),(995,71938059924555350315974790),(997,66498041350774506225090708),(1000,130304208887976),(1001,1053939631262097546),(1003,55011732994507992415272974),(1004,1053944577587634200),(1007,117659959230487),(1016,104580127014836859749089308),(1017,76171108353383043224281258),(1018,842273747645841542),(1019,963868736749756550),(1020,14631256091),(1021,3383583),(1023,15704899695),(1027,869290946961080477),(1030,9335146997517217366169),(1034,8633945524040772264110),(1037,8929061902373466005673),(1043,1089988770453708864),(1056,869298094524981421),(1057,11585104750433446281245),(1059,2629919),(1060,21542158358),(1061,4501537039218662408240),(1062,157784281120816),(1063,157244794028054),(1064,3383599),(1065,48383880544278),(1066,4612203964823819755545),(1067,515041091275998237371667669128),(1068,227057339383918),(1069,549504033107968088),(1070,549504033107935312),(1071,100617260703894),(1072,33247858386374253621887014),(1073,1059731987519105581603952746522),(1074,563014831788851280),(1075,71334740879529738610278540),(1076,3547423),(1077,8781474434036232544391),(1078,1058448728514674830),(1079,11142698172125318299686),(1080,138554707026089),(1081,563013731203350588),(1082,175926222979119),(1083,235303676592238),(1084,4058495388490882269198),(1085,8929174493463661822102),(1086,14630740083),(1087,128657491705979),(1088,157236270161934),(1089,981890280138301504),(1090,1094477525801844870),(1091,116560246309013),(1092,16242131067),(1093,981849597335265302),(1094,157233853964302),(1095,869298093920854161),(1096,139104596893867),(1097,36874635845224188527067162),(1098,468422745127256111),(1099,127557778735257),(1100,139104530088114),(1101,292766964349321230),(1102,106115288629401),(1103,3121505),(1104,3514721),(1105,2892097),(1106,8781708649257690849419),(1107,3121473),(1108,120407060603014),(1109,4501419935184533995546),(1110,968376736504135827),(1111,1917039),(1112,3416379),(1113,2580767),(1114,139104529948841),(1115,1139514622124392616),(1116,102814874558598),(1117,3121499),(1118,1711436585662898236),(1119,1071957328440713386),(1120,1094495120471548102),(1121,4058576460981360443406),(1122,15385679000908801212475),(1123,2393609086039510827764083023339542),(1124,3449175),(1125,10588962571449663111190),(1126,2547999),(1127,10588962553305237864470),(1128,963875885588340800),(1129,71938207521027039251513483),(1130,139102986346675),(1131,7084401006901038776476),(1132,100617260753046),(1133,9335052420824927125704),(1134,1860051525008474171),(1135,3416445),(1136,1425519),(1137,8228117150570334437518),(1138,106114617417881),(1139,589316285113278448538689577094),(1140,139104530137272),(1141,869297544769192109),(1142,133605830647955),(1143,1139516821147631770),(1144,103366643826827),(1145,8228090126223656927371),(1146,119311173255368),(1147,15385679000908801253435),(1148,414379548592275504),(1149,8781708627814328426662),(1150,1062978718233223343),(1151,139104530219186),(1152,133606502391978),(1153,33247858386374253621854222),(1154,1071957328440713358),(1155,3416411),(1156,139104530268376),(1157,71937986182618902122774670),(1158,127556637876399),(1159,1049431081818857606),(1160,1134992872366907451),(1161,292764765326065678),(1162,1094495120404332698),(1163,66196252509633430609363084),(1164,4058499894839288709134),(1165,9334975834338937225364),(1166,869297544702107818),(1167,842270998598467723),(1168,3481969),(1169,626468388938756412872705859722),(1170,1071985917487980717),(1171,73148203427459771806474379),(1172,11585393033590585901106),(1173,35967941462492770755461134),(1174,1069656364903122776641961361506),(1175,981883135527706767),(1176,114857251076362892229656641),(1177,8966104026902922166476),(1178,36874635845224189064003610),(1179,101716906614955),(1180,1094477526070542490),(1181,292766964886224918),(1182,102816283836477),(1183,238047958614041),(1184,175934544551992),(1185,460568706052179229900936847414),(1186,9335052420824927109274),(1187,1071985919098314891),(1188,1071985919098216587),(1189,1071952929722843179),(1190,11585253403306077151282),(1191,35665710003086613345935382),(1192,37176867300126197023129622),(1193,58337460017978533079220370),(1194,1071960626908471438),(1195,106114214789265),(1196,11585073225236054728730),(1197,1103514963975757970),(1198,8965964399368870363290),(1199,7084198303127103160346),(1200,11806758478171301486648),(1201,1139544860908855483),(1202,1711436585058926652),(1203,95667175825457),(1204,1657393389530382384),(1205,8965964399368870273158),(1206,864790646137094288),(1207,7084401006900703273116),(1208,1135040162575352020),(1209,10589525541744317792315),(1210,999917878961709191),(1211,869297544030929050),(1212,1099011914238410951),(1213,14020579407059728891996),(1214,842272097640358027),(1215,8966117539351138853014),(1216,1071953480082661511),(1217,193520221216793),(1218,16376332457),(1219,73450582451812419820159144),(1220,4538295406734017249302),(1221,1094492919501873287),(1222,50033684881430),(1223,963870379573919758),(1224,999919527894032538),(1225,157236001456153),(1226,1094498968359362743),(1227,1098997068885041322),(1228,414381198463688726),(1229,36876591425294127935930394),(1230,4501500998328492015671),(1231,10588980570453130428442),(1232,139104597278893),(1233,76473487184054515358105775),(1234,114852565085400332491038749),(1235,1441220604597829661),(1236,1630371791766306890),(1237,23019061328),(1238,224306345377817),(1239,157236270161942),(1240,8560262133286075433112),(1241,869298094524833945),(1242,134702725243050),(1243,19260964944),(1244,157234122432534),(1245,515043509127709532471063355532),(1246,118759538204838),(1247,3911052058430999183366),(1248,9335124487216131956941),(1249,8338932742794367131827),(1250,8634076146022420430995),(1251,4353683833214512349206),(1252,36876591425291928644141078),(1253,12214525975),(1254,228706606825582),(1255,4612235522460495839261),(1256,133605831123154),(1257,50476711545373948494864426),(1258,563014831990071384),(1259,869297544769020057),(1260,209465153339502),(1261,21542158350),(1262,1099000919054811287),(1263,309521886043754401739745746992),(1264,119861331779735),(1265,226506777927728),(1266,9003105606939157643476),(1267,14027415752),(1268,36876591425276533602140186),(1269,36876480744811541320515610),(1270,23689642006),(1271,562998336295469085),(1272,36876591425274334310449174),(1273,1711489367120257131),(1274,1099011914238410933),(1275,71636972226331059042861204),(1276,36876591425273784218992662),(1277,1841985993033465862),(1279,157236001693722),(1280,8929061901823307538601),(1281,1925342),(1282,130857052078249),(1283,4058499894839557144590),(1284,133605830877365),(1285,117657945956491),(1286,8781699616766715854990),(1287,1071984269831381206),(1288,139104530301148),(1289,28110329535413350150782982),(1290,1179729),(1291,133604757135541),(1292,1558296054712582203),(1293,8191340772507713495179),(1294,100616656699542),(1295,106114683740217),(1296,869297544366366874),(1297,589324142983486947894005784722),(1298,1441187618577834009),(1299,101167352135815),(1300,134154915684535),(1301,70730351788215666627207306),(1302,4501537039218662375472),(1303,1032515441575152628214060523546),(1304,124258102927526),(1305,1049463520096608434),(1306,1099003115997683890),(1307,1139540462862344379),(1308,563014831788654640),(1309,1071980969417171119),(1310,1004420377198420115),(1311,999917328870596743),(1312,549504033107427350),(1313,238056951521336),(1314,492735802194278781900984565782),(1315,1445715960774066224),(1316,16241320023),(1317,9298230999068712870090),(1318,981902378725728346),(1319,1540278906819895321),(1320,8781442908838840983698),(1321,101167351095319),(1322,324298207041503238),(1323,1139539363350806728),(1324,213858971246598),(1325,1139540462795325640),(1326,999917878961135639),(1327,4058752114562175533104),(1328,8929066404873044705419),(1329,104576584920183399508426778),(1330,73148203422957272563351750),(1331,495446542653251643),(1332,130857052070089),(1333,1139544860908789941),(1334,133606502392010),(1335,139102986633397),(1336,1139544312159592629),(1337,121510666264714),(1338,8929070911222122463402),(1339,93696104969681552925835286),(1340,468418346074177583),(1341,1657518184905670729),(1342,4612235521359776251964),(1343,16309313647),(1344,1819479540909793286),(1345,133602072305773),(1346,1139516821147566234),(1347,1697280620208058351622),(1348,3357703773920434716701),(1349,193522435817501),(1350,36876591452328371358941234),(1351,1089975025887764626),(1352,8929066404872709161106),(1353,50582903799830),(1354,1288079524898250777),(1355,869297544165040273),(1356,73148203431966121018425546),(1357,4612217503660919709744),(1358,8560253129935245729958),(1359,8781699642605306241194),(1360,8929224050653963935945),(1361,111834678169275915844870194),(1362,193522435842136),(1363,599233709365916789913845137612),(1364,1094477526137757862),(1365,1139541010403442861),(1366,4317051569788533702696),(1367,16912711773),(1368,121510733349021),(1369,8929061901822569136274),(1370,122060220735638),(1371,16376070233),(1372,157239760052279),(1373,1053959972763656298),(1374,1657430223237218351),(1375,14564384972),(1376,999917878961954951),(1377,14564294809),(1378,76473561169208987493032109),(1379,869297543829495962),(1380,106114684551321),(1381,127557845917849),(1382,1441220604597854264),(1383,1441220604597854256),(1384,70126036465887687812391086),(1385,139103791669429),(1386,1139539913106481325),(1387,139102986395829),(1388,1765436345381347334),(1389,531485235276636182),(1390,8929070911221921120426),(1391,15570804917),(1392,134155654070471),(1393,8782885053764005172462635744419888),(1394,133605159788725),(1395,972895730300797011),(1396,1071962826737049773),(1397,8228225255655572308142),(1398,1139539913106366621),(1399,127557845835945),(1400,14497013929),(1401,106115490029744),(1402,19194372122),(1403,12765696388745191374907),(1404,9335146997516881985720),(1405,23623073809),(1406,76471494908671857450688685),(1407,133606435135689),(1408,9335110967619747274927),(1409,157233853972505),(1410,1139544311086129367),(1411,869297544769175725),(1412,101167351931015),(1413,124809066774695),(1414,1094478076094898330),(1415,133604757168309),(1416,819738705199775883),(1417,127557845295161),(1418,1103512765757858006),(1419,134702725243034),(1420,495455338544627729),(1421,911230263721087768529964761105),(1422,224854490382385),(1423,626468389160139866903860863147),(1424,157236001693710),(1425,139103925928117),(1426,4612095891077146583065),(1427,133605831139541),(1428,100617059377303),(1429,1071984267952054407),(1430,1089990971155439762),(1431,4612208486016304513072),(1432,14496899225),(1433,16376062121),(1434,27716173846),(1435,12618090910408166268950),(1436,12618090910408166268998),(1437,8228117154419162079405),(1438,4353927047386203873305),(1439,139102717935797),(1440,139102986404021),(1441,4353683833214512341006),(1442,1058448728514699406),(1443,819746951604134034),(1444,14497095849),(1445,28790456400),(1446,869298094189404320),(1447,1135041812513890484),(1448,4353724365611158675470),(1449,4353724365611158855705),(1450,96768768688297),(1452,1657452763359608880),(1453,96768768458887),(1454,15637840044),(1456,562998336295403549),(1457,14362271859),(1458,4612167947572344217617),(1459,224854087524358),(1460,114859759342613975515275317),(1461,1747432393037717551),(1462,222657211752454),(1463,1441187618846318617),(1464,1819489987075645487),(1465,102816485294234),(1466,139103992987762),(1468,1058449279075868826),(1469,133606435135701),(1472,3911052058430999224326),(1473,1071984269831037097),(1474,1094478076094881962),(1479,8117414157133615882380),(1481,139102986313901),(1483,106115557187752),(1484,103366643761299),(1488,1103514961828012178),(1489,16242262139),(1490,1094495120403939478),(1492,9298023808193931911324),(1493,98416425255046),(1494,8966135548799832473746),(1495,1094498968963571890),(1496,73450582456316567458594962),(1497,1860049875405463639),(1498,101167352111254),(1499,8781668101465398689926),(1500,73147133372170714242826386),(1502,765696606766293043),(1505,9335151499467107565724),(1506,4612167936026263920666),(1511,76171108344370893549813914),(1512,130857051480199),(1516,8707921671313585160331),(1517,9664061455),(1518,1540279456911474743),(1519,12885303343),(1520,12483526683),(1521,100617059385486),(1523,96768768688270),(1526,824256600088977543),(1527,102816283992218),(1528,1071980970490773638),(1529,1094505567106941094),(1530,1094505567107219622),(1531,102816753819818),(1534,76473487157030168680571050),(1535,76473560948512811589664939),(1536,1139544861848338604),(1537,130307833036971),(1538,71937949244090909535092874),(1539,1139539913509036205),(1540,8781492448434943377550),(1542,8634076146023963771018),(1543,9334921798841600958624),(1544,12953526444),(1545,8670987648018593210506),(1546,129208187142310),(1547,73146948904731627220058258),(1548,138553096110173),(1550,139104530301116),(1551,869297544769216672),(1552,37783433390979285512552477),(1553,8781708627814932406441),(1555,67103352950441142543122578),(1556,1017936123144822919),(1557,8781442908838773792903),(1558,15906709713),(1562,1139540462124204220),(1564,1067475718978773158),(1565,8781704123665549222057),(1566,1139516821147680944),(1567,139104060137653),(1568,1139516821147615401),(1569,999919524135018579),(1570,1139544860908757149),(1573,139100838273117),(1574,15638102220),(1575,981896331680506002),(1576,36876591425279282112757785),(1578,134704335896755),(1579,14362542169),(1583,15772401839),(1584,1071984816164249742),(1585,98967791960231),(1587,1818799),(1588,1139544311152943261),(1589,71939646533719418238976152),(1590,130856447975590),(1593,106114953126033),(1595,119311374590104),(1600,1099011915781652647),(1603,101167352135855),(1605,981870491076845706),(1606,8781442908838572515472),(1607,4612208486017445404701),(1612,15973703895),(1613,134702188167317),(1614,8781496958631842013357),(1615,842273747646120104),(1616,869297544769167533),(1617,1135041812513841332),(1621,1058449279075877039),(1624,224852074258438),(1625,1841985993033531402),(1626,8191345281055143190685),(1627,1589827848435531823),(1628,6899906535768945041562),(1630,129758144315562),(1631,7121285486199533084817),(1632,1094478076094898346),(1633,139102986403954),(1634,1094477526137757831),(1635,6899911046515666509959),(1636,3099417835539802783793),(1639,1044953322795352199),(1640,139103053717688),(1642,101167351849095),(1643,9298262511619103187123),(1644,8781492450084345192587),(1647,9298230999068712509610),(1649,842274297670369430),(1653,1058452027854938281),(1654,71939166783244619765596315),(1655,1135040162575089844),(1656,1135040159353831593),(1658,134153372008617),(1662,101717107966124),(1663,12416639148),(1664,1139513522210095258),(1665,1094495120404078731),(1668,139104530268344),(1674,33248817612562486891200526),(1676,50180588056981378485435856691575013382),(1677,1288061932712206361),(1678,8966176069101918019757),(1679,175926223011887),(1682,106115154460838),(1686,222654258888719),(1688,10589259829368383569980),(1689,15704383535),(1692,12416549017),(1693,1099011913835569335),(1695,1067475719515660461),(1697,222659493994568),(1700,224308761436232),(1701,6863017558368784269427),(1703,1558357077675171899),(1705,133056477839526),(1709,193522435842065),(1711,133606434791593),(1712,1094503914148323500),(1715,990912328639266843),(1716,8966135553199758000274),(1717,1059713548264130739502110162959),(1720,1071953480082833423),(1721,106115020071065),(1722,589330187723269991831885389990),(1724,133605159870645),(1725,4612235522460495773725),(1728,562999986569568278),(1729,139104530170044),(1730,1139544309005426861),(1735,139104529875113),(1737,139104529825875),(1742,11843327642267988451354),(1743,139101174472872),(1744,50579279888401),(1749,13577366648683972329520),(1750,106115490029728),(1752,1139544859096883372),(1753,1139544860841803964),(1757,8966189605741135184006),(1758,13490380953),(1759,103916131229862),(1760,563014828969910319),(1764,42041805156286080216497951413611749590),(1772,76169411027718040785748122),(1775,130304678666394)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570532 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c4413862b1261 0x59459a87a51482 0x174c3e0852f028a 0x1a1c07680450b96) (w 0x1fd408782bd0576 0x166433943f183aa 0x166628c851b12b6 0x11ec1b485a50a3d)) (q (w 0x166466880550cde 0x19ac2878cbc88f7 0x372433b450f80aa 0xd7c1b1850f0cf2) (w 0x10d433c447b88f6 0x1f043c2835f14ae 0x11ec2b2857f0b12 0xaec15e868707e2))) (q (q (w 0x43c0838309061a 0xfc63fa81d5005a 0x232442d8c430965 0x754633447b8f6a) (w 0x10221f8c3f10ffa 0x143e0a98aa50d2a 0x143a28fc64b1079 0x290428f87b10892)) (q (w 0x1ee404288771142 0x2cda287ca491112 0x143c422883f0d46 0x292444487b51192) (w 0x147e2e586868a1f 0x2854128850f1055 0x3b415e834b088e 0x43c0838cd50016)))) (q (q (q (w 0xc2415781bf003e 0x1f7438e882a803f 0x162c00f882d1062 0xfc4083851f1aa6) (w 0x1fd4087802d03aa 0x7e15e80ed061a 0x75400f8c670ff9 0x75602287fc803f)) (q (w 0xfc655f8ac30225 0x1bc2287c1611971 0x208441c87ef0706 0x125423e4599906e) (w 0x7c18686d6892b 0x23c5f145a58ffa 0x5ea047c01f042e 0x7c2d2835f1652))) (q (q (w 0x14a047c7fd011e 0x5ec57883f10a86 0x354a029c00302c2 0x14ec5e185a58c66) (w 0x169433b464b87ae 0xc1f881170c96 0x170c57881be8b4b 0x18fc3118c4d055e)) (q (w 0x7c02985a50c86 0xc2415e82bb061a 0x2cc128464b8cf2 0x46a128c2af037e) (w 0xa6c1288a410216 0x11418480ed057a 0x10e457881bf0496 0x5a402888890a8e))))) (q (q (q (q (w 0xc1b4814500ae 0x19ac32186230b9e 0x192c18685a50c7e 0xc24047824d00a6) (w 0xaf400f82bb055e 0x46e578817a8217 0x14c2d2810b06c6 0x7c18682bb057a)) (q (w 0x42e25d8a1a80a7 0x33c2128c2130495 0xaf402982af0612 0x2fc4264858286c7) (w 0x248455e44398d0a 0x67c0ff80450d8e 0x3b41b481451066 0x6fc67782130b0a))) (q (q (w 0x7c15782bd06c6 0x116029808f0612 0xd8e36389210bc5 0x2d40b58bdb033a) (w 0x6c3a180b3078a 0x162c50185d3037e 0x16142e7824d01da 0x17c65e85b3185a)) (q (w 0x8741b4814500ae 0xaf40298cef008a 0xc2400f8003055e 0x127440f4045811e) (w 0x249a029c7ed1066 0x5ec28785490216 0x100421980930b16 0x18fc31e83f10932)))) (q (q (q (w 0x44a02fc0030d4a 0x328a049c01b0a9e 0xfc4578863f02f6 0xc049840f0a32) (w 0x2cb424a863e8127 0x1f452487b88217 0xe2412280630b32 0x2bc42b681bf0996)) (q (w 0x22242e780ed082a 0x306434386430216 0xd7c1ae805f0126 0x7c047824d008a) (w 0xf5c15e82bb055e 0x280c184863f19ae 0x1141af801f0236 0x2f6c44d80aa80c7))) (q (q (w 0x9140d889bb02d6 0x2bc40df8389047e 0x335c1ea83d708a6 0x18fc031801b0236) (w 0x1141af836f01da 0xc2400f808f049a 0x13543144063855e 0x17c04980ed00c6)) (q (w 0x934022835f06ba 0xabc184801f011e 0x32e200fc2bd0576 0xabc00f839719e2) (w 0xc24022835d06be 0x9ec597401f857a 0x116419881f105a 0x36aa02fc3fd13cd)))))) (q (q (q (q (q (w 0x18e41c883704f6 0x1a1410e8947179d 0xc03480ac811f 0x63c0eb88f28127) (w 0xc4a08dc01f042e 0x63e00f82af19fa 0x7c0c7830719c5 0x20cc5b087ec831f)) (q (w 0x42c26784d504f6 0x1a6c24e410b8a9e 0x161417a883900c6 0x22bc055810b1492) (w 0x2164387805280c7 0x1ff429788af00c6 0xaf4677801f0576 0x32fc0d74063855e))) (q (q (w 0x18c1a08b070036 0x33bc2b58571011e 0x16415782bd060e 0x2fc2031c11b031e) (w 0xda2047c5650d0a 0x1a405780b700ae 0x22842ab8447142a 0x6c460c88750e2e)) (q (w 0x2cc047854f0156 0x15f402c82130006 0x1a618b86850aca 0x2f62047c8750155) (w 0x2de10981691bbe 0x1aac02285ef0315 0x292405588330256 0x2dc44488591062)))) (q (q (q (w 0x1a4047870f0e8e 0xce419987fd0b9e 0x1640318313062e 0x7c15e811b031e) (w 0x63c59d81d480c7 0x98c0e481be80d3 0x2de27c8008811f 0x24741c38815043a)) (q (w 0x289c0e8808f037e 0x1a469288eb0622 0x326406440698666 0x14144f2408f8d0a) (w 0x1bca085c79f0c0e 0x46e14681c9065e 0x20ca0c7c54b0aad 0xccc32f419d8cca))) (q (q (w 0x1b2c44041c98512 0xf2c1df83c6842f 0x98e1948bb4843b 0x75c13181291379) (w 0x1a7c1ad88128253 0x28540a285590ebe 0x13c41eb8079032e 0x28a402a858909aa)) (q (w 0x160c2cf86750266 0xb43c08203121a 0x44c5058a2319aa 0xac41df81c900d2) (w 0xacc16f82e10542 0x98c09481af190e 0x75c342865f0522 0x12fc4de40698652))))) (q (q (q (q (w 0x87413181d700d2 0x46c0df40698652 0x2bc2034c0690392 0x12bc08a4079897e) (w 0x4563a387fb029a 0x330415e805d0d15 0x2b3c1b787e9161a 0x21d413d8d1f062e)) (q (w 0x80c5b889d28237 0x34b41b78dbf0592 0xaf45868dd91272 0x13b40d1814502a6) (w 0x46c38787fb1326 0x1f9c3ea87eb01ea 0x13cc524862f0d02 0x45438741298cb2))) (q (q (w 0x8d42478aac8267 0x5f44d28b690cce 0x45435c87a502fe 0x14ac315867d029a) (w 0x269c1c183bb03ca 0x1d6c0a7881082fb 0x29b42b18203080a 0x16d4412414f9202)) (q (w 0x19942d9860f029e 0x20920a7c52b0cce 0x182c2b1860f0e6e 0x1eac0b680d711da) (w 0xde440882bd161a 0x4543d2814f06de 0x14ac099817d1006 0x2924317867d02ea)))) (q (q (q (w 0x212443a411589e6 0x76c18b82a501da 0x8343fe8009198a 0x1eac660814502ba) (w 0x4ce5248393161a 0x175c46c8cd91915 0xc443fd8af4829f 0x4a408d83390e1e)) (q (w 0x37640a2814f0ffa 0x45432c84f30266 0x292415e81bd103e 0x7aa08ac62f100a) (w 0x2aa208dc5e307d6 0x4ce0eb812999fe 0x1e84069885f130d 0x57615e89951ad2))) (q (q (w 0x2922099c1331491 0x9ec430417d8ac6 0x5fe101836f0382 0x36fc5058335037d) (w 0x24e40bf8aa9054a 0x1ff425386810ec2 0x5fe52482bd0dfa 0x1d1450b89e10c81)) (q (w 0x15ac0df82e3136a 0x5fc1b0812903a2 0xaf4099817d0dfa 0x129c524815d1492) (w 0x7c43c681be8253 0x45409481828267 0x456409881f09e6 0x2fc40018bd11809))))))) (q (q (q (q (q (q (w 0x25a2094c1d70bae 0x5764198aaf031e 0x7520beca491391 0x189435f417f98ce) (w 0x1fc41bc883e831f 0x22c448383570a02 0x72621686a90d86 0x2bdc0f5c5f11179)) (q (w 0x22c448388df06ae 0x149c44081590d86 0x290452989e8843b 0x5fc03481d4846b) (w 0x7e00f831280d3 0xb6017802d0549 0x13e2017c0270f25 0x20b20bfc36d0472))) (q (q (w 0x282c0cf8d0316da 0x8e409941d581da 0x28bc36141339272 0x1fac41188290342) (w 0x2652131c9db0772 0xdb4069817f0b46 0x4cc58640d3800e 0x4ce15e8311062a)) (q (w 0xc54099857511d9 0x1a1a069c2bd01a6 0xabe15e83150aea 0xac615e81db0629) (w 0x207c4198c8f0fd9 0x5840b48395105a 0xac400481bf0f56 0x4cc34380d300d2)))) (q (q (q (w 0x265422c831503e2 0xabc30482e50c1e 0x33120b0c2bd0622 0x20b44a081cb062e) (w 0x1b0c3fd8a2f0e1e 0x207c3f68833033e 0xe4c6ec814506de 0x1a40de8395057a)) (q (w 0x32046df42af81da 0x1b740e342b185d2 0x51449c820303aa 0x214444d819f010e) (w 0xcd41db870f0ff6 0x77c0e88aa9062e 0x207c0df800904f6 0xbb415885d70ffa))) (q (q (w 0x34c2e582bd00d2 0x584157836f01da 0x33f466240d38d0e 0xabc0698cc505c6) (w 0x21344c940d382c2 0x207c3ee882b04f6 0x43c18b8c670ffa 0x51405b8cc5020e)) (q (w 0x5840698b0d0f56 0x6f45fe40d380d2 0x175c0ec83f682c3 0x75655f83e0838f) (w 0x36ca0efc1671245 0x197a157c3d50c46 0x7c18742b18672 0x77e00381de803f))))) (q (q (q (q (w 0xaee19b81d1003d 0xbd61ea84691289 0xf62184c64d105d 0xcdc00f41d583aa) (w 0x8fc0df41cf839e 0x2de3d580b68653 0x75c1b6817f0441 0x5ec419417f8012)) (q (w 0x5fc5d180b706c2 0x2aa4417864703a2 0xcbe5d18cc50622 0xe441ca81d1037d) (w 0xcbc49c816900ca 0x2aa418880b702fe 0x208a0bfcba3198a 0xdbc032838d1276))) (q (q (w 0x33f2197c1450b82 0xccc4144341872a 0x264c3fd870f0772 0x191c1a088390fca) (w 0xdbc0bf8317105e 0x514197810f020e 0x330449c8bf706da 0xc5c41786531746)) (q (w 0x1ff2197c0ed02fe 0x20a467e820d10ea 0x1c3c199832d062e 0x20e43f289930ff6) (w 0xcbc0bf882f0c8e 0x43e0a28107021e 0x242a1a0c32d02fd 0x1f4460e426584ca)))) (q (q (q (w 0xd840878341039e 0x2d6a087c32f1746 0x43c3c6876104ca 0xc2c5d18003005e) (w 0x33f2001c32f02fe 0xc05b82e30472 0xe0bf8ba3065e 0x1940b4816702c5)) (q (w 0x2e8c0018133054a 0x33045fb88b6805f 0x88411e8c1c816f 0xbc05b805d06c2) (w 0x4cc0bf82a503e2 0xa92017cba30006 0xbc5d1800303ae 0x204432a88248007))) (q (q (w 0x340bb8000805f 0x48408f8351008e 0x1acc1dc81a3017a 0x12cc3a0871910d2) (w 0x364c07a867d1312 0x21fc27986ff1746 0x11c444c40b78006 0xbc05b882b021f)) (q (w 0x1f6443f86ff1746 0x1e1205bc3170006 0x24244d081638b12 0x2dc26a861919fe) (w 0x21fc37f8ba30666 0x28cc47f40b78006 0x1bfc5d181779a12 0x5da05bc0b70006)))))) (q (q (q (q (q (w 0xc37f8ba30672 0x321c00d4003816e 0x5de2ea88a4816f 0x2fd20bfc6190c0d) (w 0x23c08542658ba6 0xa9619584188217 0x2e0a197c5d71301 0x10fc21a43338bae)) (q (w 0xd460038a2a8683 0x231a049c1b90125 0x8fc57e435f8c56 0x876328821c86c3) (w 0x2fa1b6c5951b81 0x86458f40bf8456 0x15fc08b8aee8457 0x162c0e883370626))) (q (q (w 0xbd62a782f4876f 0x1eca1dfc5cf0981 0x173c46143cb8b9a 0xfae2e7886e87c3) (w 0x3721f8c5d70a65 0x191c41740dd89d6 0xec440543fd9066 0x40238b208763)) (q (w 0x1fec3a98a8a8003 0x2afc499440f89aa 0x10664418824882b 0x186433689a119e9) (w 0x203421ac3fd1746 0x21fc1fe8ba3068a 0x2e8c30c843500aa 0x188435f448f87fa)))) (q (q (q (w 0x258c23c860a8933 0x2e8c30c838d06ce 0x1d5a24ec3fd094e 0x1f64286850b0a0a) (w 0x19f430c83450c16 0xc2e281011746 0x123c24e83fd10fe 0x10d621a849d094e)) (q (w 0xdaa247c247037d 0x307423c843f1806 0x26143b9849d8cee 0x129c1fe8ba30c32) (w 0x5a448f44af89ea 0x50e0d981428977 0x25820d9c4d5095d 0x1d044c48719028a))) (q (q (w 0x207c4028bdd0202 0x23fc2b38d09062e 0x19dc21f8c1c8983 0x162c2c4877307b2) (w 0x129c24e450b8c32 0x2e8c1fe84f50c32 0x7c41a38c6a893b 0x142c684849d0ee6)) (q (w 0x6cc25784910982 0xff40018ba308b2 0x226427a8435094e 0x19da001c3fd1746) (w 0x9cc6b841b38ee6 0x35cc0d4847e886b 0x20ac08783fc893b 0xe3ae8ba30006))))) (q (q (q (q (w 0xf22087c20710f1 0x24a257c28912aa 0x1ccc30544c180ae 0x14ae30d89788a1b) (w 0x20b446283790fd9 0x204c35486c31066 0x3bc203863086f3 0x5344c685010022)) (q (w 0x1fb442d8281152a 0x20bc3ae882d0fba 0x21a42a785eb094e 0x15543a987470ebe) (w 0x25245a24407915e 0x337c46a81be8a5f 0x25244808be70486 0x28c400481cd0436))) (q (q (w 0x11d426186090412 0x1a1404787bd0ac6 0x14be2978c128a67 0xddc56788c50e21) (w 0xddc4b988808a8f 0x57c1088d608a93 0x9b22b3c8af0a9e 0x159c10d894919be)) (q (w 0x159e45785630d0a 0x334079813f0fb9 0x2eb41b78203034a 0x240403e88050c1a) (w 0x132425e84c30cf2 0x8040fd865f02b2 0x204c2c1861f18c2 0x14bc0e68333025e)))) (q (q (q (w 0x1a142b38c07037e 0x153c416867f011e 0x187445785330ac6 0x69647088af0a66) (w 0xcce3f080f31011 0x5cc0b780510331 0xe161c2819282df 0xf21bcc54f06f1)) (q (w 0x14be09f813d035a 0x10f2299c1a9100d 0x18cc267443d8d0a 0x180c31f45678c0e) (w 0xd242bfc5670972 0x1a142bd8bb715d2 0xaf408884f7037e 0xd8c0d041118582))) (q (q (w 0x9445ed816b0b66 0x572128c1450982 0xa6c057882f088e 0xda4497825104e6) (w 0x5760d887fd0426 0x574128c36f0089 0x31cc0d7415d8ffa 0x5741c48b07078e)) (q (w 0x16142b8863511e6 0x2ba44d8415d8c1e 0x181c0bf815d0dc2 0x1bc08884bd0986) (w 0x22141ec897d087a 0x13dc53481bf007e 0x2c9c0d2854f0d0a 0xf409d406f857a)))))))) (q (q (q (q (q (q (q (w 0x25f464d82690223 0x15ec56588850992 0x13ac3428a690036 0x50a09dc4f7037e) (w 0x25f41348c9b007a 0x6fc00d8ca10d0a 0x181c09d86350012 0x13ac3428a690582)) (q (w 0x44201ec06f09ee 0x2ba44be8269110e 0x6fc01e84c5110a 0x1a1427b8a6909d6) (w 0xf6037801b164e 0xa8417e83170afd 0x1c41c9819680df 0x67c5ed87ed028a))) (q (q (w 0x1be434e888d152a 0x153c079882d00de 0x160c0e0857b011e 0x1f7415e88050d0a) (w 0xac1608b2701d2 0xf8c2c181d3037e 0x82400d87fd0d0a 0x22ec4bd403d807a)) (q (w 0x20b4419852709fe 0x182430788ff00df 0x183422c8bef028a 0x19e2088c0030a9e) (w 0x57a09dc3951556 0x4443428947042a 0x160c0fa81bf17de 0xf430684c30af6)))) (q (q (q (w 0x111201ec54f0d0a 0x2944145824308aa 0x5cc5db820f00a2 0x1ba03dc07b189e) (w 0x43a037c8ff006a 0x43e41d88170666 0x183c22c87f900dd 0x153c01e860d0c12)) (q (w 0x20b468a808280df 0x2d40cb896717b6 0x2f4401080e9103e 0x2400d87fd078a) (w 0x80c10882370472 0x1c2c21884370822 0x11640d2806f0766 0x18d4188807b11fe))) (q (q (w 0x29a41ec84c50c12 0x15ec0fa81bf164e 0x183423a84c30b06 0x1a142a7808f007a) (w 0x20b42a388128043 0xc1c25c863e80df 0x11d4161858318aa 0x1a1401e80210986)) (q (w 0x18d4264831280f7 0x20e342857d0b06 0x3a625e85710c85 0x3a4088c5670af5) (w 0x1a14041830d060e 0x20e03d80210c0e 0x4420a1c07b02fd 0x1f41bc41118d0a))))) (q (q (q (q (w 0x1a144aa839d02bb 0x99c052824a82e7 0x2d2c38340a58122 0xd4409835503a7) (w 0x10b40e9835a841f 0x65c2238c191026 0x9b4101823b088a 0xd40478685014a)) (q (w 0x572052c54f0836 0x1f44124826d032e 0xa240b983c9014a 0x77404786850692) (w 0x207c4888934814b 0x74e01a8813085a 0xe140cb81a70f8d 0x29456581d300ee))) (q (q (w 0x774047854f0d0a 0x8440af40a5862e 0x15c407480a503a7 0x29625e854f03ba) (w 0x3a64098911103d 0x11fc0c88c19041e 0x111c05382030472 0x1d4145844504d6)) (q (w 0x1a1461c87810122 0x1d62a7841b011e 0x20bc4198bc50fd9 0x29e2a78813085a) (w 0x1dc3e58251032d 0x153c03a87fd014e 0x72414e4075811e 0x30640b58bdb075a)))) (q (q (q (w 0xf140cb803f016a 0x8e400d87fd012e 0x17c21b8203046e 0xecc0af81d3080a) (w 0x2942be863500ea 0x29a40df83d90222 0x3440a1803509ee 0x1400388ed019a)) (q (w 0x181c3078083175a 0xf401082a100f6 0x694047854f0d0a 0xdb44194021964e) (w 0x106a01ec813105e 0x237c0ce405f80b6 0x8e41e240758d86 0x6c1a2828904d6))) (q (q (w 0x1c048407b8d0a 0x1ec44164083800a 0x29e16582ac814b 0x4466c1848f1421) (w 0x85a061c5290185 0x2b8c3c541438cae 0x2a0c40f87b10bca 0x285441688051066)) (q (w 0x6fc1458273057a 0x153c3428c9d15d2 0x18040d981bf034a 0x820afc08f0042) (w 0xb5c552416b8ac6 0x1b0c3fd88df0ea6 0x2a4c0cf844d0892 0x2a0c3ee852701e6)))))) (q (q (q (q (q (w 0x17ac41688051066 0x6c0b5854f00ca 0xaf41b4814502be 0x23c01086010366) (w 0x6463b8818882bf 0x121a0cec065139a 0x1e942ab8aa514f6 0x1dd43b788a10efe)) (q (w 0x20cc0ff81890a4e 0x6942f5819d105a 0x80c10a854f00ca 0x6cc0df855d02be) (w 0x57e04780210c02 0xd240cecab7080d 0x18ea0e4c54f1832 0x9a422a844509d2))) (q (q (w 0x17c013856b0012 0x72400d895504d6 0xd7415e82c10d0a 0x153c12382451752) (w 0xe4c04786010366 0x840df815f0712 0x257a013c0210ac6 0x80c11d84a9015a)) (q (w 0xdbc4788365012e 0x6c40ce860f008a 0x69400d87fd0692 0x4ec60c816b028a) (w 0x2fbc2a78135011e 0x682022c1bf004e 0x1f4305860f00ea 0x241b7895508ea)))) (q (q (q (w 0x1141068cd906ca 0x5ac03281450d0a 0x4d4047813b1832 0x6fc0138bef0a9e) (w 0x67c434892c808b 0x183c2ff84cf01da 0x153c032855d0c7e 0x70437583ea80bf)) (q (w 0x18cc2ac85810ebe 0x12e4222860b088e 0xd2402f84d5157e 0x8f411d801b0ffa) (w 0xd941f18203041a 0x1641c988b90836 0x2fbc0a28685008a 0x6fc013813b0a9e))) (q (q (w 0x116010816b011e 0x16631b84b90c15 0x11ac2c4846510cd 0x1e64305863b02da) (w 0x1a145748bef011e 0x8f42a788f10836 0x1641c483650476 0x13e45a3405f91d6)) (q (w 0x1d634284cf0b02 0x155c3a9876f0311 0x22e42228c19088e 0x1d41ef83e307b2) (w 0x17c2ff861b0c6a 0x80c11e823b00b2 0x6c47883650836 0x11457488eb0712))))) (q (q (q (q (w 0x1945f7855d0d0a 0x6fc013813b0a9e 0x116010816b011e 0x20bc419812b0de1) (w 0x30640a787fd0156 0x2fbc022898b1172 0x6fc013813b0a9e 0x1b0a013c16b011e)) (q (w 0x3b427680458322 0x241018475099e 0x9b4469832f0aee 0x1f402c81af11c6) (w 0x5cc1bc88410792 0x9c01a855d0d0a 0x153c01081bf0512 0x1ec1a28b0a80b3))) (q (q (w 0x840df805909d6 0x149c0798da080b3 0x20cc3fc87dd0f92 0x223c299882d100a) (w 0x9c2a78059073a 0x842b181bf00d2 0x17e103818880b3 0x20143ee80f3109d)) (q (w 0x17c3bb886900eb 0x204c417803500d2 0x1ff42b1805f8aba 0x153c02c807b8036) (w 0x101a02cc0270042 0x15dc26784d5026e 0x12bc4aa88e31082 0x6fc342856302ba)))) (q (q (q (w 0xb0c06880210c0a 0x306402c8069004e 0x842a7807b0a9e 0x16b402f407b804e) (w 0x1dc13684170ffa 0x6a41e1823b0492 0x64c0cb87cb0106 0x33403d839d08ca)) (q (w 0x164161800701aa 0x6fc047854f0d0a 0x16603480270042 0x23c02c839f1b05) (w 0x91c5084059837e 0x23c088405f9b06 0x20cc037881e80ef 0x2d943e6406f84e6))) (q (q (w 0x1ee41d88171046 0x2b640988f7103d 0x1ec29385570eaa 0x2c7203dca151066) (w 0x120400441378632 0x69c0388b8f032a 0x26e417b8acc8277 0x1fb438886c3139a)) (q (w 0x2014409881f015a 0x4ec43f882d1066 0x1a14037807b065e 0x16400d8077011e) (w 0x153c0d281bf004e 0x48c528838480f7 0x17fc2678105024e 0x1a1427588970c76))))))) (q (q (q (q (q (q (w 0x1640138021011e 0x9ac2b585770036 0x1bc03d82390756 0x6fc2a7868500ee) (w 0x6c02c80270042 0x1b02037c0210ac6 0x204c40f87dd06ee 0x20cc03bc8050ff2)) (q (w 0x153c013806f00b2 0x1be0df808f00be 0x1ff203dc08f00bd 0x9cc03e803d120a) (w 0xea201ec5470a92 0xf437687ad0e32 0xf640f868506ee 0x153c01e85271059))) (q (q (w 0x1ec41985631026 0x6fc013805900de 0x1a1461540278042 0x26dc0d0403d851e) (w 0x1be082813880b3 0x1c5c32d88a115f5 0xa1c42583bb0f3a 0x9c0e88a1c80f7)) (q (w 0x289203cc02700f2 0x20143ee8075108e 0x1d640f854f00f2 0x2b60c684bd0c85) (w 0x49e61d81238b16 0x9c34280750ffa 0x49c00d407582d6 0x5ac013868500ea)))) (q (q (q (w 0x514095826280eb 0xc5c2a78dd9103e 0x242c03e858b1212 0x1d434281cd0246) (w 0x63425e89850c02 0x24b2093c021004e 0xee440f41398e32 0x49c4b5836f0272)) (q (w 0x153c03283170aba 0x2614300860f1212 0x1d4091818d097a 0x9c0e6858b199e) (w 0x622093c02102d6 0x4e66c183690406 0xdbc1cb872d049d 0x67c3f681450272))) (q (q (w 0x1fec3b788df152a 0x2894079870f0e22 0x20b4402875d0fba 0x1ff440f808f0a9e) (w 0x157403a81270036 0x1d603c816b0042 0x35d203cc0270dee 0xa340dc868518c6)) (q (w 0x1d445a8026824f 0xd645ed810e8273 0xf141b783af10e6 0x183c2c081c103de) (w 0xd0c31e84d5097a 0x1a14419858b1692 0x153c3fe80690372 0x9c0938079034a))))) (q (q (q (q (w 0x20ca03cc13900ea 0xdbc1c58c1914fa 0x48c30786010dfa 0x2d241a1863d09aa) (w 0x1e403281b90b16 0x8401380750272 0x8601085630a9e 0x23c46a844114dd)) (q (w 0x1d641980278042 0x17a203cc61d0041 0x6740d58a1503fe 0x2a943ac89210f7a) (w 0x10a42c284d50a4e 0xb741e28273078e 0x1e419e8d790972 0x153c416802100ea))) (q (q (w 0x1d419d86c880eb 0x1b2203ac02100f2 0x8430e8021067e 0x8423a82b880f3) (w 0xccc0cd84fe821f 0x1fec3a384ed05ce 0xb8c1dc80bb0e1e 0x116425c863f062e)) (q (w 0x187408780790c16 0x153c0138c190042 0x67425c87bc8247 0x1e409182db0c7e) (w 0x9c60c80210c3a 0xe0c40e41238a9e 0x2ea093c9110fd2 0x48c1b78127056e)))) (q (q (q (w 0x187408780270a9e 0x13544fa41238042 0x3cc592898d08b2 0x208c3ed87eb1052) (w 0x18fa093c61d1006 0x2c3c05d84b905c6 0x49c0918035056e 0x1e430e8027021e)) (q (w 0x9e03a80210a9e 0x840138c6909f5 0x1b2403b4079811e 0x31a403a854f1066) (w 0xadc170808f004e 0x64a05dc02105b6 0x1cb4416410f82de 0x201449f87dc8247))) (q (q (w 0x116441684ff0e9e 0xd9c0a28123161e 0x12e430e863f067e 0x1e405d838f161e) (w 0x84013808f18d2 0x34e431f40798a9e 0x182c25c883300ee 0x23c63480bb037a)) (q (w 0x153c0108075004e 0x9e010861d00f2 0x9c01084b915c9 0x860108027142e) (w 0x29ba013c1e90bc5 0x1d6312863b02c6 0x16c203bc37713bd 0x4c203cc5a90fa2)))))) (q (q (q (q (q (w 0x1b8c004408f8ba2 0x16ba05dc32b054a 0xb643c2887f00d2 0x4c653885ae824f) (w 0x4c42a08127074d 0x49e16c878510fe 0x21fc09388911201 0x19c416c86190f0a)) (q (w 0x2f0c24987bc824f 0x1e1443f8541024e 0x2422093c2d90c32 0xb6457f82d90b12) (w 0x1bfa093c4f5024e 0x174c37f41398ac6 0x1a42093c1270d0e 0x4e452540c5818a))) (q (q (w 0x141c37f868505b2 0x13d201ac127006a 0xd430c810b0ac6 0x1e201ac2d9024e) (w 0x12c2093c563140a 0xa09cc61d1412 0x2d74098c8d50262 0xb64217803500be)) (q (w 0x34240f882648277 0x17c09881bf0276 0x13d416c842f006a 0x235447a860a806b) (w 0xa7a098c1bf0c42 0x89c105413b8436 0x53e1ab8355009a 0x17820aec5cd1031)))) (q (q (q (w 0x16c539415f8b6a 0x5b653985ac82d7 0xa0b7c6191309 0xdd440f41738542) (w 0x287c4ac41898fda 0x1a6436188b10c2e 0xc7441141918d8a 0x27c40441938fc2)) (q (w 0x1409a8a90813f 0x69613d85e4833b 0x2be12080af0535 0x29aa0e4c3391611) (w 0xadc00141d385ca 0xb8c0df420b9746 0x83e6c188e902de 0x23a210bc3ed1425))) (q (q (w 0xc5c3a9855509aa 0x8e659087bf0ff6 0x2094323872f1051 0x8f6001802f0832) (w 0x40459084430d89 0xa8433e807d047a 0xbc00182bd1006 0x15c20c89151042)) (q (w 0x148411c423d80b6 0x20a44018821047a 0xa8415e8605122a 0xc01784190c8e) (w 0x15c02d807d104a 0x174c5f9402f88b2 0x83e02f820e80af 0x8e62a780211111))))) (q (q (q (q (w 0x243a11ec3871709 0x2bfc1ec42458402 0x222442e424796f6 0x1ee228807a8497) (w 0x2252128c0050d4d 0x177c16a426384f6 0x28b2133ca9b0f5e 0x25b2134c27b0b9e)) (q (w 0x41c128429b8376 0x9463f985aa820f 0x1774333889f0aad 0xa1c412429d8bb6) (w 0xddc04d429f8f9e 0xa9607989ae8137 0x1902156cae10995 0x14ac26542b78a1a))) (q (q (w 0xae60108abf07b2 0x155a161c5d71475 0x337c65542cb996e 0x94610c85d504a2) (w 0x32d216acdad08fd 0xc8c51642d98a7e 0x168433c42e784ee 0xac012886c861b)) (q (w 0xae10c89b4804b 0x2362197c3390621 0xe5c655435985b6 0xd8e4fd89ac86bb) (w 0xde60fd81ef1829 0x29043c3834d13e1 0xe0e034881e869b 0xe162b48639099d)))) (q (q (q (w 0x36ea1c7c5b51631 0x27cc1b4439d8ba6 0x164c20282030a36 0x67a1cfc5b51352) (w 0x15c41840018002 0x148c29286ee80af 0x14f429c8414874f 0xebe5d788308757)) (q (w 0x2c6a1efc8c51061 0x30421f5c77f0ea6 0x101e1c683c515d2 0x104623c860312c5) (w 0x2ffa203c5d7080d 0xa240df823d0c42 0x8f61c68407051a 0x101e1c684ad16f1))) (q (q (w 0x240ce85091405 0x8640c28b99080e 0x1a44b18c0116f2 0x6fc607823d071a) (w 0xa340df8625051a 0x67611e80691346 0x8f40ce820d02c1 0x2f6c4c7419d80d2)) (q (w 0x7f41f283f30162 0xf1418b80971aa6 0x1a43fe8005071a 0x18d411d8213033a) (w 0x23bc15083451122 0xf1460b800503ba 0x1a41c68161046e 0x2902002c1b9033a))))))))) (q (q (q (q (q (q (q (q (w 0x1ffc4158a490fbe 0xd1410a8ba3033a 0x5141c68237078a 0x160348161000a) (w 0xf2204bc6191121 0xe3403483c706c2 0x84e6c28c3c83fb 0x8ee002838d068a)) (q (w 0x84e1c682130009 0x24bc01f84530161 0x9241e18749026a 0x6140d78c1d0b86) (w 0x84c4bb81b91b06 0x8ec04b836503fa 0x264a058c38d000a 0x15543eb875f10d2))) (q (q (w 0x18ec01884d500fa 0x142c2b98575006e 0x142434387850012 0x2e6405881690a6e) (w 0x6140d780950a42 0x360c208817f0c32 0x84c18b8977028a 0x25c1b282a103fa)) (q (w 0x20ac1c680050476 0x16bc600400580d2 0x141c680690c32 0x13c41fa83788063) (w 0x7ec0fb849f0c86 0x189400281bf1882 0x88400382c4806f 0x189456e80370dfa)))) (q (q (q (w 0x140ce838d00d2 0x7ec31e40378062 0xdc0df8c4103ee 0xb6c02a4095800a) (w 0x39a04ac037012a 0xbaa04bc4a10196 0x1cf462040b1867a 0x61404b80b1037e)) (q (w 0x2541b3836505aa 0xde002838d006e 0x2562cd859f0af9 0x2b7451b819d0dfa) (w 0x7ec1c6803100d2 0x2b5c0df8c4103de 0x88204bc005006e 0x25c5d08007012a))) (q (q (w 0x2b7462081fb03de 0x258c51b8ad7037e 0xe340348031006e 0x1a1a01bc005033a) (w 0x25601b819d0036 0xc9c034803115b9 0x6741c683c7035a 0x1401b889d187a)) (q (w 0x1742e987d2812f 0x227461e819d012e 0x17604a8037000a 0x25632e885107d5) (w 0x1f0c0808bdb140d 0x172c03480950b96 0x80c13987fd0d0e 0x6b400d805d150a))))) (q (q (q (q (w 0xdc44e8c3d078e 0x20ac1c6819d000a 0xde3068830800b 0x1bf202ec191033d) (w 0xfd460a4095871a 0x2c644c8830812f 0x2842065c8cf1641 0x162404b40e78192)) (q (w 0x4d655f8b3e812f 0x190a0bfc38311a1 0x83a0c2c34718c2 0x1864380810b0936) (w 0x283a0c8c02100ca 0x42c10781110b16 0x67601086850c32 0x302418281c102b5))) (q (q (w 0x1d040df8aeb0df6 0x283c5ee858b0b12 0x404150868509aa 0xdbc4a8802e835f) (w 0x2ba41068be7110a 0xa843428c2912ba 0xec4010882b0202 0x82c00181bf057a)) (q (w 0x1f8c32387e4805f 0x293c017801b03fb 0x9c37c82730e7e 0x281418b85850e0a) (w 0x1e0c0d7863f0c76 0x1164289846f0886 0x19f433f86850c0e 0x8441581010542)))) (q (q (q (w 0x82c0c8819d0762 0xbe0018035057a 0x207c3e4829312a5 0x7f426d8b53077e) (w 0x6c37085850c6a 0xa8433e86850ffa 0x82c00181bf0762 0x1ad459041af806a)) (q (w 0x84e080807d02b6 0x9c460481d90b81 0x84c110c20d0d0a 0x1a1450281bf035e) (w 0x20ac16082a10cfa 0x6440ce83b10042 0xc01a82bd0416 0x1a140178b15005e))) (q (q (w 0x2ae4110402f8042 0x20cc2988a128323 0x260c2ac804707da 0x2d0c08f81211326) (w 0x6c0ee81fd0016 0x16040f881bf0322 0x1cfc45084b507b6 0x1c1437c86b10d3a)) (q (w 0x19f434283b10202 0x20ac00182a10416 0x290c3a0400b862e 0xf6c1fa84b51b66) (w 0xd240f8881f0b02 0x20ac342801b0fbe 0x67631e831709aa 0xa60e680290319)))))) (q (q (q (q (q (w 0x6fc3b98ac50ce9 0x2c018819d0052 0x19f401086850c7a 0xd415e82c10416) (w 0x1354001802f0c02 0xa63c281b28017 0x1b1c1398921004d 0x1a14106819104d6)) (q (w 0xa41fe41918cfe 0xd4005858b0b12 0x2e001802f0c02 0x11c246817908cd) (w 0x47c0cf8bdd0aaa 0x1cfc45084db1686 0x1be40fe86b10d3a 0x4040c887050036))) (q (q (w 0x16240df80290762 0x261418b85850ad6 0x13cc005863f0c76 0xa84105867d0bd6) (w 0xaf4415834b0582 0xbc3008021006a 0x6c1a4400b8006 0x90c2e18c9d15f2)) (q (w 0x6fc3b981b30cea 0xa601080310d0a 0x15142c080f71489 0xd1c26a831703e2) (w 0xa40b78d8f0b16 0x180400586cf00ca 0x82c33e8685005e 0xd415e882b0542)))) (q (q (q (w 0x2b22001c0210006 0x1a1445f400b8522 0x204c42a87ec8053 0xbe41987dd100a) (w 0xc60ac837706ad 0x7941538319029d 0x5be6398bda829f 0x18b4153825913f1)) (q (w 0xa4c5ed417993d6 0x20bc1c788328323 0x13541328d090f92 0x7ec0f781f7052a) (w 0x182a0cec2731692 0x1cc1cc819905be 0x1fb429084710356 0x2a945458555105a))) (q (q (w 0x4e62b18138835f 0x20cc3c488a1035d 0xa6409c8499004e 0x35e42c284d5157e) (w 0x6740df861d0852 0x934402862f1056 0x1a040c8827300d2 0x64430a88308323)) (q (w 0xcf460f419180d2 0x38c275813c833b 0x404079882b0fba 0x6d41aa413d81da) (w 0x78412c876d0d1e 0x185c1828b6714b2 0xb24043813d02f2 0x1dfc40282a7067a))))) (q (q (q (q (w 0x1ed434c881311ba 0x67401a86d30d3e 0x20aa09ec0690b9e 0x1f7408086250d92) (w 0x24a468d81791066 0xa9c01a87ed17c2 0x1a7c09e88051026 0xd443b86d30d3a)) (q (w 0x1a42e7833d033a 0x142de8134827b 0x5e619e818f187e 0x137426f89e30f29) (w 0x19144e788591482 0x5e401a879a831f 0x1f74079818f1066 0x6ac0d680870fda))) (q (q (w 0x1a42e78805027a 0x2f6c418819104e6 0x5e62388830827b 0x20c20c7c5eb058d) (w 0x187441841918566 0x6ce3108830835f 0x20c20eec5631061 0x17ac2b241e5910a)) (q (w 0x7c6302883083df 0x11f20fec5eb0589 0x1864418420b8bd6 0x8ee23788308443) (w 0x20c211ec4751061 0xaf441842498c06 0xa6630d88308527 0x1c32159c2bf1061)))) (q (q (q (w 0x17ac4b842bd8bd6 0xb065088830857f 0x2992162ca171061 0x1e7c41842c78bd6) (w 0xbae536883085ab 0x20c2193c5eb1541 0x17ac55343619182 0xe3e582883086f3)) (q (w 0x20c21d8c5eb1531 0x2ec441843bf95ca 0xf1e2f58ab28787 0x2ee21e4c4b11061) (w 0x17ac53043e58bd6 0xfb6662883087d7 0x21c21f9cc1d1061 0x34ec41843f58bd6))) (q (q (w 0x10465878830880f 0x20c220acd1d1061 0x17ac5a74417974a 0x106e50488308833) (w 0x20c2198c3311061 0x17ac56e44299abe 0xece1d98830885b 0x206a019c0331061)) (q (w 0x11dc418442f8bd6 0xd062f583408863 0x20c221bc5eb10f5 0x324418443d91da) (w 0x11062f58a8e8193 0x354a221c9331061 0x17ac50044538bd6 0x11962f58a7488ab))))))) (q (q (q (q (q (q (w 0x20c2235c9091061 0x17ac5d0446f9af2 0x996132883088e3 0x5f216ec2dd1061) (w 0x34c418417d8bd6 0x42e085883081a7 0x2cb2099c1331061 0x37441844758bd6)) (q (w 0x11de2f5849481bb 0x20c2016c02d1061 0x17ac0b044798a56 0x11f64e8883082c3) (w 0x20c202fc05f1061 0x31a44184127824e 0x446088883088ff 0x20c2010c0211061))) (q (q (w 0x91c41841318262 0xae615c8830848f 0x41a15bc2b71061 0x83c41841078bd6) (w 0x12064bf8830841f 0x92a06cc5eb01b1 0xe74418424b8bd6 0xeae1d58830873b)) (q (w 0x20c2073c0e71061 0xc41841f983f2 0x123653f88308007 0x4f209cc1391061) (w 0x89c1dd413d8bd6 0xbbc347837306a6 0x1a7c38c831b0632 0xb94035830e844f)))) (q (q (q (w 0x190a172c1bd0376 0x69c48b43538ade 0x70e19c81c2891f 0x155a24ac1791819) (w 0x46c2f24499888e 0x126e2268cc88237 0x23a24fc5c30cf5 0x139459b408f854e)) (q (w 0x12c53144a18c56 0x42e0ee810a895b 0x12be38888df0cc5 0x942258c3171225) (w 0x51421d425183ba 0x12e62c4846a8877 0x291a260c8cb0345 0x130e2e78d1f04f6))) (q (q (w 0xebc21e80d1082d 0x117c00c43c38786 0x3de07b835e8033 0x9ac0ad821103dd) (w 0x6fc0adc68504de 0xcd619a835f83ae 0x245f8821b03dd 0xf542c482be887b)) (q (w 0x17344ec8964857f 0x128643e84a0898b 0xef211ac3170469 0xce444b44c99146) (w 0x12de25b8876899f 0x356a272c9ab0965 0x13a622889690a96 0x1e1c425848b05a5))))) (q (q (q (q (w 0xb4e2e683cb098a 0x109408f82170241 0xb3431680c4823f 0x9dc129830305fa) (w 0x1c5c1dc83bd045a 0x21c18e811f0d62 0x22340cf881f010a 0x15640b887fb01e6)) (q (w 0x331c00f40c58aaa 0x28b210bc1bd065a 0x32aa116c2fb05e6 0x2dd41284277972e) (w 0xb3629b8a5684a3 0x210a17dc23b08f9 0x10d40d142fd86ea 0x10d638c8869077a))) (q (q (w 0x122e139807d1225 0xaaa262cbe113fd 0x30844dc80c109ae 0x1f9c0218a8b0a6a) (w 0x2284262880f1002 0xee438787170ff6 0x30641580e9103e 0x3a6316802102fd)) (q (w 0x2a9422c80b11051 0x8441084db149e 0x1d4c18282a1054e 0x1b143fd86991192) (w 0x1f6c40180f3054a 0x5fe40888230706 0x3a607483831005 0x6fa155c0ef1965)))) (q (q (q (w 0x842a841cf839e 0x13b642681a0898b 0x2dac347837f1205 0xc8c19080f10d12) (w 0x21b40ec800881e3 0x30245b981be86ff 0x13d62ea8219168a 0xdc13682a10425)) (q (w 0x20ac28882110427 0x4e40108079037e 0x1a1424684c50852 0x32a214c8050d02) (w 0x56c13681c100fa 0x6fa065c6850422 0xe641d0815b87ea 0x1aaa1d0cc11078a))) (q (q (w 0xe840ac82310196 0x10a4153805d17c2 0x1a041a58069100a 0x8c64cf819e80bb) (w 0x29a1d0c0c70965 0x2c8418285b9008e 0x29e43486fb13fe 0x308a132c58b04c9)) (q (w 0x1a1447d44298d0a 0x74454e858089ef 0x13e62c58685066e 0x2bea27dc1dd1409) (w 0x8450144c98992 0x21c12980a68a17 0x4043dc86d3145a 0x68c03f819e8a1b)))))) (q (q (q (q (q (w 0x54c00a8a5480ff 0x290425b84d9008e 0x193c27984a10f72 0x73a22fc45f0c56) (w 0x2d6432141cf842e 0x248450a8a2d062e 0x27dc06042178d06 0xc5c01a80cd0b56)) (q (w 0x7940048211084e 0x16240e3806b0c86 0x145414c83d9006e 0x5dc20685070a22) (w 0x2dd40ee81270792 0xcd2060c0210d0a 0x6c2a7842f08aa 0x8d43c341278376))) (q (q (w 0xa8417e881e82ef 0x3b4402832f00d2 0x21a434f89b913fe 0x76404180088377) (w 0x113c5ec826b04da 0x1b4c45782110b7e 0x2cc410781bf0c56 0x13542908aaf00ea)) (q (w 0x1d7c50a85590aae 0x204c3f68be10376 0x6c2a7882b0d0a 0x1b944154075806a) (w 0x15620ddc0750a9e 0x153c39d41c789b6 0x6ec3fd875300ea 0x2e0d6800a8377)))) (q (q (q (w 0x1a14609894707d5 0x1f40a284f4846b 0xcc2197cb2113fe 0x1192198ca030a2a) (w 0x1a401089d7093a 0x85421640218716 0x153c24a43358726 0xfae27384428793)) (q (w 0x1bd2213c3170c79 0xbf2217c31d01e6 0x133217ec9b91166 0xdbc1174455820a) (w 0x125612888ae845f 0x1202061c6570185 0x17340af44818a9e 0x127627984a082bf))) (q (q (w 0x23a1f2c06907c9 0x6f419a408f8c5a 0x8ae1c6822a866b 0xe7a09dc5d50275) (w 0x14944d6439f8b9a 0x1f0a250c5590aae 0x250c13a44db96ca 0x20ac31788d11576)) (q (w 0x200426d880e89eb 0x64226dc80b1006 0x2dc08184a9087a 0x13e40e48bb50cbe) (w 0x1a1419c8be303ae 0xa254c01b0a9e 0x5e428c452b8612 0xf9c21280c68a33))))) (q (q (q (q (w 0x18fc15f8626818f 0xd5a299cac3067e 0x2902026c355009a 0xeea29ac9e905de) (w 0x3c00045379b3a 0x1cfc09080bd096a 0x1c1437c86b10d3a 0x47a000c62f01e6)) (q (w 0x15542ac800d02ae 0x2284090819f111a 0x3e07986b10d3a 0x201205ec21b0b19) (w 0x131415082a701b6 0x150c09a40db8a9e 0x5fa08fc3a31682 0xf1440981c106ee))) (q (q (w 0xba4015858110e6 0x135425e860f0832 0x1964321863d112e 0x4d6342854f098a) (w 0xf1465587091025 0x173c3fe88af06de 0x8d42b584f682af 0x84407081be82ff)) (q (w 0x1f7440f84eb0a5e 0x76410d80090a6e 0x9bc136829d054a 0x26bc03e80ed100a) (w 0x5fc4098159043a 0x162c2c481571a62 0x173c3fe865f026a 0x153c2628685115e)))) (q (q (q (w 0x153c41686810472 0x204c1ae87ec81c3 0x21a43ee82a5152a 0x13ac40285550ebe) (w 0x173c3fe88af09aa 0x301a09ac54f105a 0x162c0df8211153e 0x20cc09a8b3f0c86)) (q (w 0x197c45780e10d0a 0x2d42070c5cf0ffa 0x201440f87dd01b6 0x86c137881300fa) (w 0xd1c5aa81cd0852 0x3843408685066e 0x4d62e787fd115e 0x1f7415380f3138d))) (q (q (w 0x204c0ac8157900a 0xcb4171833f1956 0x1ff445783170d02 0x4d40df417f8b9e) (w 0x384416817f1822 0x204a09ac54f098a 0x32f420281610ab6 0x9b403e88330b7e)) (q (w 0x1a1409a82110052 0x153c41688af098a 0x13b209ac5cf0ffa 0x1fb440f829d029a) (w 0x32ac19a8ae906de 0x766108826d00fa 0x204c44088cd09c5 0x70403e880503b2)))))))) (q (q (q (q (q (q (w 0x844135802904da 0x1ff441688af0d0a 0x1c2410e41d98b9e 0x10a4137881300fa) (w 0x76460881bf039a 0x20b43fe817f026a 0x38418b88af0b9e 0x8e42a784c50d0a)) (q (w 0x22c406d835a81c3 0x9bc03e88810d86 0x2d540e682030436 0x56445782390d0a) (w 0x36e2a7882d1026 0x48c3f681d3023d 0x20b429485210a9e 0x86406d41358a9e))) (q (q (w 0x22bc09a81bf16aa 0x2bb43f640db81c2 0x22bc41685290246 0x14842e787fd01b6) (w 0x2b206dc54f01c2 0x6fa056c1f703f6 0x148409a81231726 0x173c3fe80ad0a9e)) (q (w 0x204c0a28b7881c3 0x1d4c3a38a190a02 0x1d0c50a84050aae 0x22bc342823f0516) (w 0x27b209ac5cf0ffa 0x20143ee855501e6 0x327c31f86c909aa 0x2de41b28bf7028a)))) (q (q (q (w 0x6fc457802b0432 0x8e441680e1026a 0x173c3fe80ad0a9e 0x7b42c3417f81b6) (w 0x108421185e90146 0x26fc2288767079e 0x12c23180890d12 0x67c50c84ff0022)) (q (w 0x1ab43a389210342 0x1d7c3a9875910d2 0xc5c0ab40a382b2 0x20cc59f83fb0cd2) (w 0x1354148881f00ee 0x155c2aa8a150bb2 0x9cc34081590146 0x1de2e787fd0b9a))) (q (q (w 0xe1c31f84d50649 0x8640bf8bf706de 0x6fc03b88130056 0x1ff405680e1026a) (w 0x131445785cf105a 0x36c13982390a9e 0x8dc11f836880ef 0x36e1ac8bb48147)) (q (w 0x1ba2070c1d70872 0x22e41b341358276 0x207a0abc2610fda 0xe544b7417f8212) (w 0x224433d86750052 0x74e0eb8c3900d2 0x1cac40988f30fe9 0x74c419812303fe))))) (q (q (q (q (w 0x2ed446c83170c6a 0xffc0708439037e 0x7bc1048a690e96 0x20141c181d70d0a) (w 0x7662a784c50c5a 0x2ed409183170991 0xa2c37486790f92 0x5ac02d8273047e)) (q (w 0x30e45f180290b5a 0x75c2a786850422 0x2b409a40298706 0x2b667f865f176a) (w 0x1a40eb81d90052 0x153c262862d100a 0x7bc03480ac826b 0xa42a784c503ae))) (q (q (w 0xa62a784c503de 0x20cc09182671025 0x18d40df81d311ce 0x38421c8bb5025e) (w 0x8241ff83f706de 0x153c34281d70752 0x1dc09a88590e1e 0xa4034881f0472)) (q (w 0xd14106817e8053 0x204c07987dd1a72 0x1a1418b84e30606 0x20ca056c1c1100a) (w 0x8340b0842d045e 0x2b9c54640e1837a 0x204c56d82a701da 0x13ac2b8860f01c2)))) (q (q (q (w 0x201435588970d92 0x1b4c37d8029015a 0x8e403b88590e1e 0x129c2a784c5026a) (w 0x29040a28bee825f 0x1f7459e80f31026 0x1aac03b8239025e 0xa44028135094e)) (q (w 0x5ae510881e82c3 0xc0c3f68145063a 0x1a740798a951482 0x5fe36986fb10ee) (w 0xac419812312f5 0x7d430781bf0cd2 0x1f7444b86c909d6 0x20143d286ab02fe))) (q (q (w 0x1bec01480ad0382 0x1dc42c870f0da6 0x153c26281350472 0x207a0b0c161094e) (w 0x12434489b3044e 0x1fb407c87dd06de 0x2cf44ac89eb0022 0x138c44080c315b6)) (q (w 0x21dc34e88130ff2 0x46369869f0df6 0x2bec280804b0111 0x2b40b080108093) (w 0x216438786d30df6 0x4d401488050382 0x8e403b84a70d56 0x122008c54f098a)))))) (q (q (q (w 0x1fb41408529029a 0x4bc0fa806a8093 0x3cc3ee88970d92 0x2b400882a1060a) (w 0x1c3c2a784c50382 0x4d436986fb10b2 0xa4402823900ee 0x20c100806e8023)) (q (w 0x11c407081bf141a 0x225c364860f05c2 0x153c2628685062e 0x2a02025c4a70d56) (w 0x1adc14281a116da 0xa8402582ff145a 0x207c36986fb0d0a 0x3f407c80490042))) (q (q (w 0x1a743a68029100a 0x4d442c875310ee 0x129c355824d00ee 0x23445c406b8472) (w 0x9cc1b7826f06ce 0x9fc51687870f92 0x824598815680df 0x183c07085f90aba)) (q (w 0xc5c17786c909d6 0x8440f806b00de 0x3f407c804902ea 0x1aac2a784c50d0a) (w 0x21643a9824d094e 0x1e4443b874d0d3a 0x8e403b81350f6a 0x1260088029100a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1825634768071841216246188777635865),(1,128657826734194),(2,139102583791803),(5,106114617385105),(7,15827716291191156170777),(8,122609976336551),(11,15975375799528831967246),(12,846849518679448265695026667592),(13,14966702233),(15,102816686727334),(16,8228216236909767401625),(18,1058448728514551943),(19,13577938674006570631216),(20,122609976402095),(21,1103511113872875695),(22,896319142465953906),(23,9297996782746333282419),(24,94905289075256004283162674),(25,1139539361203134578),(26,1523835),(27,124258908258418),(28,100616656593046),(30,1004398935513636999),(33,68723436568605),(34,10589566134066428526634),(36,8228216233610427179031),(37,303567598089125089186464182671797518188601),(38,11585104750433446281227),(39,6899906534668695126150),(41,1441290432109838383),(42,1098999819476074648),(43,129205905178738),(44,48383880544270),(46,581899223199808186980099383318),(47,139102986281074),(49,9298163418683137220747),(50,138554170359931),(51,66497856761726133561598091),(52,1581239),(54,6936818046012461826194),(58,8228234247457905778832),(59,14967038063),(60,8781708649256550039720),(61,4612217503660919717905),(63,1824115085355114518),(64,102816485367922),(65,9866182799),(68,1697181528371671154694),(71,36876480731300742438445082),(73,53199119357152700186869899),(74,76473192036149335736828076),(75,129207180533926),(76,224306345418777),(77,86745039779332164417937434),(78,2474746160557867057792241581309974),(79,981886985562406939),(80,869297544030847121),(81,102816216883354),(82,981853446163251280),(83,8782575546688040497038810448838662),(84,4243246565901516333082),(85,122607827943471),(87,515041091312990820105259696264),(88,139102315233394),(89,128103306305670),(90,515041091276092816812334497928),(91,1004403884255756441),(93,824258249356419210),(94,8781713157805120544907),(95,7383589410300383460056998363914283),(96,39050595895806544374679101418463625330),(97,531485235276636189),(98,1022644865005796267395255754777),(99,28110587830386968389304326),(100,121510666362994),(101,2620641128259060720907902666888457304471388182),(105,122058341539954),(108,950359589014364275),(109,100617462079638),(110,986406526162886770),(115,1139540462728306802),(116,122608432373824),(117,139101979648157),(120,149735042578892401623055520711065221578762),(123,284752808613717738307371589657),(131,6863013050369298194547),(132,96722847061618768717815864),(133,1099007516661751922),(135,544759510679549847462585991314),(136,1139531664084762738),(138,7084112739684938604602),(139,14564253847),(140,626469599635621101058905161866),(141,111225234174662199501783084),(143,1139528915574235293),(145,16913219677),(146,76473229064760865743806621),(147,67405694955190008620982387),(148,8338892193903838355629),(149,138548934615101),(150,139103791677554),(152,626464158805286995980201558130),(153,842273745968218226),(154,122609976336503),(155,1842007985548091441),(156,15772065906),(157,71031476240308272547283083),(158,7121258461298937946127),(161,531485235276636174),(164,8670987650767372263578),(167,427414925912373997432589333134469683879982),(173,1135013221050450035),(174,128655343607866),(175,1657393389530579024),(177,139103859089627),(181,842270997390508096),(182,71939794188740649901441162),(183,869293696007659535),(184,3383607),(185,15704481843),(187,453122930969874459895527858202),(188,120410953375858),(189,9334894775043940892811),(190,36876480744827486386831382),(192,8191327264456402460825),(193,12214788183),(194,8781623052823868678286),(196,105563585749051),(197,1558331241366511698),(198,13288988841),(199,837768498751094899),(200,100617462112370),(201,8043645190834743615543),(206,106115422920864),(210,13577299093588237885487),(215,16443154546),(217,139104664068210),(218,1657522582347817005),(219,222104838832168),(221,1004423125910388880),(225,122060220588185),(227,193519885615129),(228,12282175623),(229,120409073868934),(231,102816619528327),(234,8191322759208849825927),(238,15772442738),(239,76473192153242926384005267),(241,472924145463132199),(242,842271545871089778),(243,6491079259499060065926141603659786),(244,16913350765),(245,114852565067372189482188851),(247,15705333875),(248,124808731189362),(249,109962371203209),(252,118759403757682),(254,819754100241612915),(255,15704498285),(261,981901281160478835),(263,139102986633330),(265,2654096330941412020361448472803481609917095991),(267,65287307470987236892745776),(271,819722209773412366),(272,16980549746),(273,71939720181063231424790694),(276,6125560064340632663774546123653162),(277,9334921798841466740907),(278,36876296074706621500284951),(280,4501275802401184628758),(284,14967038075),(285,120410819158130),(286,118211661160562),(290,128102769434758),(291,129207180558450),(292,134704335839346),(293,8043311904122695516240),(295,14020660531776405078076),(296,1058448728984510578),(298,37478951172067865624117276),(299,6493974569610130817105),(305,468422745127395375),(306,129203959021682),(307,37783433399996382183956539),(308,549504030087774255),(314,1135024766056366199),(315,8670839012187721556136),(316,16375947417),(319,4501537039218662375441),(320,157240632500238),(321,1058467422225785007),(329,102816619585650),(331,66498483964537087903039633),(332,16443416690),(333,105565264421008),(335,1053947875585507377),(337,166077403401581804119728164995039771049990),(341,224851805790218),(342,9003033547145962250450),(343,139102919499964),(344,100617126535321),(345,100617327632498),(346,36876591425269935727001614),(347,73753035258635561605455986),(348,968389382297419890),(349,12550856873),(350,8781713153402778771571),(351,138552962261107),(352,139104060407922),(353,124258102993071),(354,115461003321458),(355,67103426741923787801411699),(357,468424944150511663),(358,9335106464020656914632),(361,37783433399998582213845052),(362,124259646742642),(363,7707625171273899948503019140251720),(364,9335052420824390131869),(366,115461405974642),(370,134702456807590),(371,36876591425279281575829529),(373,129758144315506),(378,1139531116678127770),(381,124259512524914),(382,4501298320399858376726),(388,15704481907),(390,1139531665628430507),(403,8191336272207493537907),(404,103915929870504),(407,10552596058890377551927),(408,1058466320365084786),(409,981884784526180375),(416,8744756610466489933939),(422,302093036955887881267272146966),(423,9297861641769612853336),(424,8634076146022420242579),(425,131406136541351),(431,552185941804948060945247436915),(432,986407080079966322),(433,3283862732437419278342),(438,563008781655957551),(444,579423041886100378984556101747),(445,4501537039220407377946),(447,8670811983990874030218),(449,1499200),(450,8597205173675658518678),(455,1139531116812361842),(462,1058463571317407858),(463,63145672581771598898732953908460478562),(464,465525885947263642410482176467681119649798),(467,213311497658440),(468,175934141898812),(469,995415928601813106),(470,4058499894839557177358),(471,1017933926738837618),(472,67103500542410331765948531),(473,129206173671538),(475,15168102569),(479,118759538204786),(480,9335151497266473664664),(481,8338914727845095194738),(483,6863013045421294633075),(484,8634062633022300176498),(485,563014832392855612),(488,3283907800872843280408),(495,15385147570105457541179),(496,292764765259087886),(498,7121285479051029528691),(500,1486237360491945994),(501,8080642294766592663666),(502,842274297670066290),(504,833266548122927191),(505,139104060145778),(506,138551418495091),(507,130857051955366),(508,62871485144761566481203340),(509,139102717927605),(510,16913350779),(511,127558516924591),(513,139100704661673),(515,1098993770350174322),(516,224306345467980),(519,157794482233373),(520,115461271756914),(522,8670816494190054449266),(523,986406526230118514),(525,124257096343666),(531,16376463417),(534,6936818044912748806259),(535,4612203968122623287321),(536,1017933924591100018),(538,130875001411683892525989910),(539,7785363769252576936051),(541,990912328101421083),(542,589324142688321026116717428851),(544,851280397144834163),(545,8080646800016024371314),(549,869295894763380881),(551,9335110969819709972653),(553,127556637737075),(554,8191327264458147045523),(555,1103484724587069579),(559,517974436394754070),(560,391843957598208026),(562,6936818046562150465651),(563,282277532887434866873424109578),(565,139103791939698),(566,999917329071677587),(567,118760209293426),(570,981904029939548275),(571,1103501769634365555),(572,972894631594877042),(573,4503237196296023422879139034226710),(574,124259109847154),(575,1139531664151781490),(576,986407080079573106),(577,8276139231400154659469378485387314),(579,7707625171273899948503019140292680),(580,11585037213481465954351),(581,797215753488498710),(582,15234646127),(583,542279700448223087761007190156),(586,842273197621395567),(588,23624032348),(589,378346903282548785),(590,4243246582945892982806),(591,9335151492319476555933),(592,1837662168121212953),(593,1558304301049856011),(596,1004423125709037710),(598,856691383666142408769810849803),(599,11843372712352948256828),(600,833201668412850190),(603,36876591425291378552782870),(604,139102718074994),(605,986391134678147211),(608,4353827965996921700366),(609,486445938723225647),(610,14967062642),(615,127557778727065),(621,623992509044666608256260112438),(624,869297544567718041),(626,4353827965996922175510),(628,563008783400697873),(630,292764765326098446),(634,5111746640743222241679921342505040),(636,122609909293225),(637,1071985918427340914),(638,8670938089180433309847),(645,15772344434),(646,20273120542336775586025423115068563503),(647,6899906535768945041547),(651,8634076146574324023435),(652,8191345281056015335538),(655,1818735),(661,15705301115),(665,1135019268431356019),(666,302093036955865363269202403354),(667,34759015660898587941142554),(672,139103053611165),(712,60154260306527267330788020411802681354),(715,68625898522088102642450012936014880810),(731,4612176956971091918888),(733,549504030087807023),(739,1139539910891774106),(778,12214788211),(779,11437499272096421175318),(804,842274846889312426),(815,101167352119471),(820,139102717911193),(836,213856219643910),(838,216055242899462),(841,222652312666118),(842,224851335921670),(843,224853617901608),(844,3449143),(846,3514655),(847,3547451),(848,309520677413186298723403530290),(853,14966014038),(855,3449113),(856,3514649),(857,3547417),(861,14362787959),(862,869293694867677329),(863,1139544861848379573),(864,292766964819116057),(868,134154848501913),(870,1139516819335487633),(872,76170370118766395369832528),(873,237502699847790),(874,3187043),(876,139102986346653),(879,842273746773524627),(883,3481903),(884,118209782145162),(885,3547439),(887,213310893555784),(888,4612167954169413992495),(890,37783174906860530037088278),(893,3547447),(897,3383611),(908,3547457),(909,3187015),(911,218258695880776),(912,3318087),(913,222656742391880),(914,224306009833544),(915,3318091),(917,4612172457769041354808),(923,14020088513050675339356),(924,11585037196439035723823),(927,3514711),(929,1071985917487882413),(931,3383643),(933,15168037033),(934,3514715),(936,1441187618846343197),(942,15705260155),(948,106115422724249),(951,3383659),(952,3416427),(956,37480722275694266527842348),(958,1053958323832209555),(962,139103053766856),(966,102816753819802),(967,3416435),(968,3449203),(971,4317051569790144544820),(973,6862891424039952039958),(977,8117553796212875288733),(979,1558296054712647739),(980,224855966539786),(983,549504033107968080),(986,230905630081134),(987,1842129483595890698),(988,549504033107394574),(989,1842040971433844776),(994,968376736571383955),(1007,117659959230487),(1019,963868736749756550),(1020,14631256091),(1021,3383583),(1059,2629919),(1061,4501537039218662408240),(1063,157244794028054),(1064,3383599),(1065,48383880544278),(1067,515041091275998237371667669128),(1068,227057339383918),(1069,549504033107968088),(1070,549504033107935312),(1073,1059731987519105581603952746522),(1074,563014831788851280),(1076,3547423),(1077,8781474434036232544391),(1082,175926222979119),(1083,235303676592238),(1086,14630740083),(1088,157236270161934),(1093,981849597335265302),(1094,157233853964302),(1095,869298093920854161),(1097,36874635845224188527067162),(1098,468422745127256111),(1099,127557778735257),(1104,3514721),(1107,3121473),(1108,120407060603014),(1109,4501419935184533995546),(1110,968376736504135827),(1111,1917039),(1112,3416379),(1116,102814874558598),(1124,3449175),(1131,7084401006901038776476),(1133,9335052420824927125704),(1135,3416445),(1136,1425519),(1138,106114617417881),(1141,869297544769192109),(1143,1139516821147631770),(1148,414379548592275504),(1150,1062978718233223343),(1153,33247858386374253621854222),(1155,3416411),(1161,292764765326065678),(1164,4058499894839288709134),(1165,9334975834338937225364),(1168,3481969),(1170,1071985917487980717),(1173,35967941462492770755461134),(1179,101716906614955),(1181,292766964886224918),(1182,102816283836477),(1189,1071952929722843179),(1190,11585253403306077151282),(1191,35665710003086613345935382),(1194,1071960626908471438),(1195,106114214789265),(1203,95667175825457),(1204,1657393389530382384),(1210,999917878961709191),(1214,842272097640358027),(1222,50033684881430),(1223,963870379573919758),(1224,999919527894032538),(1227,1098997068885041322),(1228,414381198463688726),(1229,36876591425294127935930394),(1230,4501500998328492015671),(1236,1630371791766306890),(1238,224306345377817),(1239,157236270161942),(1246,118759538204838),(1248,9335124487216131956941),(1249,8338932742794367131827),(1250,8634076146022420430995),(1253,12214525975),(1254,228706606825582),(1258,563014831990071384),(1262,1099000919054811287),(1269,36876480744811541320515610),(1271,562998336295469085),(1272,36876591425274334310449174),(1279,157236001693722),(1281,1925342),(1287,1071984269831381206),(1290,1179729),(1293,8191340772507713495179),(1296,869297544366366874),(1298,1441187618577834009),(1302,4501537039218662375472),(1306,1099003115997683890),(1308,563014831788654640),(1310,1004420377198420115),(1311,999917328870596743),(1312,549504033107427350),(1318,981902378725728346),(1323,1139539363350806728),(1325,1139540462795325640),(1326,999917878961135639),(1327,4058752114562175533104),(1329,104576584920183399508426778),(1331,495446542653251643),(1332,130857052070089),(1339,93696104969681552925835286),(1340,468418346074177583),(1341,1657518184905670729),(1347,1697280620208058351622),(1348,3357703773920434716701),(1349,193522435817501),(1353,50582903799830),(1354,1288079524898250777),(1355,869297544165040273),(1357,4612217503660919709744),(1361,111834678169275915844870194),(1362,193522435842136),(1367,16912711773),(1368,121510733349021),(1370,122060220735638),(1375,14564384972),(1376,999917878961954951),(1377,14564294809),(1379,869297543829495962),(1381,127557845917849),(1382,1441220604597854264),(1383,1441220604597854256),(1384,70126036465887687812391086),(1385,139103791669429),(1386,1139539913106481325),(1387,139102986395829),(1388,1765436345381347334),(1389,531485235276636182),(1391,15570804917),(1396,1071962826737049773),(1398,1139539913106366621),(1400,14497013929),(1401,106115490029744),(1408,9335110967619747274927),(1409,157233853972505),(1412,101167351931015),(1416,819738705199775883),(1417,127557845295161),(1419,134702725243034),(1422,224854490382385),(1424,157236001693710),(1425,139103925928117),(1429,1071984267952054407),(1432,14496899225),(1433,16376062121),(1436,12618090910408166268998),(1438,4353927047386203873305),(1439,139102717935797),(1442,1058448728514699406),(1444,14497095849),(1446,869298094189404320),(1448,4353724365611158675470),(1457,14362271859),(1459,224854087524358),(1463,1441187618846318617),(1464,1819489987075645487),(1465,102816485294234),(1472,3911052058430999224326),(1481,139102986313901),(1483,106115557187752),(1484,103366643761299),(1493,98416425255046),(1497,1860049875405463639),(1498,101167352111254),(1502,765696606766293043),(1517,9664061455),(1519,12885303343),(1520,12483526683),(1521,100617059385486),(1526,824256600088977543),(1527,102816283992218),(1528,1071980970490773638),(1540,8781492448434943377550),(1544,12953526444),(1555,67103352950441142543122578),(1562,1139540462124204220),(1570,1139544860908757149),(1573,139100838273117),(1576,36876591425279282112757785),(1579,14362542169),(1583,15772401839),(1587,1818799),(1590,130856447975590),(1595,119311374590104),(1603,101167352135855),(1606,8781442908838572515472),(1615,842273747646120104),(1616,869297544769167533),(1624,224852074258438),(1628,6899906535768945041562),(1633,139102986403954),(1649,842274297670369430),(1653,1058452027854938281),(1654,71939166783244619765596315),(1663,12416639148),(1664,1139513522210095258),(1676,50180588056981378485435856691575013382),(1679,175926223011887),(1686,222654258888719),(1689,15704383535),(1695,1067475719515660461),(1697,222659493994568),(1700,224308761436232),(1701,6863017558368784269427),(1703,1558357077675171899),(1715,990912328639266843),(1717,1059713548264130739502110162959),(1725,4612235522460495773725),(1728,562999986569568278),(1743,139101174472872),(1752,1139544859096883372),(1758,13490380953),(1759,103916131229862),(1760,563014828969910319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570532 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10d4425804b1279 0x1fb41398021103e 0x1f40a2814d04de 0x1a1402487b91482) (w 0x4d436984a70d56 0x44014823900ee 0x285405288328043 0x207c54b8a210456)) (q (w 0x9bc138827318a2 0x290403e87ed028a 0x1f74079888d152a 0x1aac2a786850042) (w 0x4d443b869d094e 0xa440280770472 0x1f44a540218022 0x204c3fc888113d6))) (q (q (w 0xa440280110042 0x1a1409a88770d3a 0x1dc11c854f098a 0x6da008c4a70d56) (w 0x5dc5b7837305ce 0x3bc40286930156 0x2cf43878087010a 0x8642c814315b6)) (q (w 0x246c41782030231 0x334244835b037e 0xa8416d800701aa 0x1a1418a8313078e) (w 0x5b2014c8130d56 0x63c2df8aed000e 0x1a14183811f037e 0x353a003c54f098a)))) (q (q (q (w 0x16fc57685ad0a42 0x1c188832d037e 0x96c1018207105e 0x1c0c3a380290382) (w 0xc8c1de870f10a2 0x20cc5b881b70806 0x6241bb837306e2 0x201405580690d0a)) (q (w 0x204c3fc80210c5a 0x129c355801b0fba 0x153c262823900ee 0xe9a003c0110ffa) (w 0xd5c2fa87a7089a 0x9ec1dd870f0e06 0x218c3a688a10942 0xaac6968689000e))) (q (q (w 0x201405580ed01de 0x204c3fc80210c5a 0x129c355801b0fba 0x153c262823900ee) (w 0x443fe8085010e 0x12e18b88748093 0xa425f89bd1a96 0x1fec38786c31162)) (q (w 0x20cc20180690312 0x67c34e8d6b06ee 0x18b440280ab0092 0x1f7440987f90042) (w 0x1aac00887fd0036 0x131411c8077094e 0x3ac1ec40298a9e 0x190c0df86230b12))))) (q (q (q (q (w 0x12fc18583fb0c7e 0x1224292840a80d7 0x118c15487a70a06 0x1ac00387271a5a) (w 0xddc41984030052 0x22c44838d6b0312 0x1240cf86c30d3a 0x20140558069010a)) (q (w 0x204c3fc80210c5a 0x129c355801b0fba 0x153c262823900ee 0x352a003c0110ffa) (w 0x6244198317023e 0xeec56783bd0382 0x1b9c387827b04be 0x1c44086c70ff6))) (q (q (w 0x18b440280690156 0x131440987f90042 0x1aac03b82390a9e 0x6c3ee87fd094e) (w 0x3c412a40078022 0x18c07782250cb2 0x1b448c8c9f0082 0x7040ed81d10012)) (q (w 0xc84191801f0f8a 0xeec1de836f062e 0xd2c00d87dd00ee 0x443fe80ab000e) (w 0xa613d80aa8043 0x80c00f83371971 0x97c12e81450382 0x1fec42881a10502)))) (q (q (q (w 0x1dc01480210e1e 0x443fe84a70d56 0x48c27f4021800e 0x7bc1c2812508b2) (w 0xc1c1f185830b02 0x32e41b281451172 0x8e42a784c50d0a 0x25f437483930d56)) (q (w 0x129c1968337037e 0x22b41f180088053 0x96c0f781c10b06 0x25f40148203042a) (w 0x1ff42a784c50d0a 0xcdc0df874710a2 0x107c1b14029865a 0x15542ab8501033e))) (q (q (w 0x1d1c3fd8529029a 0x10638b88a10e1e 0x96c45c82031971 0x7c0e081db03a2) (w 0x9ec42887fd0052 0x8e438780410fda 0x1f7425386ab00ee 0x21c05580070036)) (q (w 0x443fe8021010a 0x1ff402580aa8053 0x13a020c0290022 0x7c3e281db03a2) (w 0x2ba020c0070082 0xaf453481f3186a 0x8fc12180a300a6 0x153c26286850126)))))) (q (q (q (q (q (w 0x6c0d880070ffa 0x115c4ee40498022 0x744004804919c6 0x1c00f87c503b6) (w 0x845ed807d00d2 0x10401480110ffa 0x1ff405580290096 0xdec1b140218022)) (q (w 0x21c042885b1482 0x1fb41408529029a 0x5aa014c8770d3a 0x27c412982a118a2) (w 0x10636986fb0606 0x28841c581ab1699 0x10418e881f158e 0x1ee45208bdb028a))) (q (q (w 0x201431680f30052 0x6c3ee80070042 0x129c35580110ffa 0x1dc11c854f098a) (w 0x4615d8402800f 0xe9a010c3170c85 0x3941ec40298d12 0xa541a183cc8083)) (q (w 0x134401182448093 0x9c2011c0070282 0xa5a025c26f126e 0x11b426683d901ae) (w 0x13e003810501be 0x14e00383390301 0x1b4a031c1fd06d5 0x173c13d806b802e)))) (q (q (q (w 0x290452e899a80db 0x135c04e406f800e 0x2a1a03bc45b0c22 0xf9c2ac408d8026) (w 0x14c46a48409096a 0x2c8400983048127 0x27608087fb02e2 0x2ba45cb8c110789)) (q (w 0x14ac56a80348147 0x2ae0038550814b 0x13e2056c00718ad 0x249420a40cd800e) (w 0x1e3431f40d58006 0x35e20881af0a26 0x5ea06fc0071055 0x58c23540e182d2))) (q (q (w 0x1a1427d40e5841e 0x1e3458b863e81e3 0x864015899681fb 0x46645788e10057) (w 0x79a08fc04703cd 0x55438c88690d66 0x4960e388530ebe 0xe82097c00716c5)) (q (w 0xf9c00a8047084a 0x29043dc885b0e7e 0x21f4125887702fa 0x216c063885c826b) (w 0x29043dc8047002a 0x31e43b873f0966 0x3d401a814182fa 0x55e056812f01be))))) (q (q (q (q (w 0x338c00480cf1a01 0x73c67f81bf193e 0x14242e340cf8022 0x33a052c52b014a) (w 0x504052801101c2 0x4bc06f80f5026a 0x502008c157015a 0x44067c8330c8a)) (q (w 0x37c07a812f015a 0x1a74387811e8023 0x29043dc81930d62 0x208c404887710b2) (w 0x3d40a0411f90fa 0x14243c6805482c3 0x58e0038ad70c4a 0x5ae4c785f70981))) (q (q (w 0x1c3c38b88a10189 0x1f45a287fd144a 0x201418e81bf02d6 0x3d40568007103e) (w 0x58c052852b0696 0x4408f815702c2 0x4bc06f80f5093a 0x37c07a80cf015a)) (q (w 0x4c2008c0ad025e 0x2b4c63b85050802 0x1c0df83bf058a 0xc1c63680e4818b) (w 0x14143c280550162 0x88406680c500be 0x28d2062c0070d0a 0x6fc0d7841b0322)))) (q (q (q (w 0x270c1ec40cf99fe 0x91c01b847d023f 0x7741d9840d0a22 0x44c11b886a825f) (w 0x2ed432f8c8701a2 0x20ba068c0070d0a 0x3443fe881306da 0x1c64566881281a3)) (q (w 0x482089c1c70ebe 0x1abc5b387b7001a 0x1c4c6a481550ff6 0x1134395893b0e1e) (w 0x204c0ff8377159a 0x4bc06883170226 0x37c07a8011015a 0x3a406680cf1066))) (q (q (w 0x360558011018a 0x31600384f9019d 0xfb401686351655 0x144c0b484070012) (w 0xa4c0628bef02ce 0x4434280ab001a 0xd9c2c48ade801b 0x31dc289823b07b2)) (q (w 0xb606b84110102 0x37c317800d1009 0x20600880c4801b 0x21dc39f80c70969) (w 0x2b4066c035018b 0x33e06f80f5001a 0x51428a80d51481 0x204067829317de))))))) (q (q (q (q (q (q (w 0x3d400886850156 0xf02040c00d01be 0x33e0038221072a 0x332068c0110989) (w 0x1c01640cd81ea 0x31206ac1bf005b 0x283c07840d7815a 0x1c342858b03ba)) (q (w 0x35406b800301d3 0x34406680f50022 0x35e05680df001a 0x1fb4150816517dd) (w 0x207c18e89ef0002 0x20cc1a584f3100a 0xb40dc8349019e 0x20406880cd01ae))) (q (q (w 0x4405680df001a 0x36c3fb8c868003 0x10d40e08302801b 0xddc6b382308023) (w 0x124440982030b4e 0x25c27882c310d6 0x3402a83c11066 0x36fc4de8117115e)) (q (w 0x75c06d832d05ca 0x1c33f86850706 0x114400a8088801b 0x49407b815502a2) (w 0x207c5a8831d08c2 0x1a044028813054e 0x3400ac82b01ea 0x3d40558001015a)))) (q (q (q (w 0x3612680071056 0xd7c18b848b0095 0xe0c0eb84f91a96 0x3400a80070d0a) (w 0x3d400080ad049a 0x447080071056 0x23f428a8b72801b 0x6f445785c90432)) (q (w 0x75c1f8801e802b 0xcbc4238108805b 0x207c0168805063a 0x1a1445782191056) (w 0x2384000800d000e 0x4e4457400d8002 0x1560068001005b 0x11f401b811f0181))) (q (q (w 0x1e42068511048e 0xde34280e903ba 0x402a88e1115e 0x20ca000c00d0156) (w 0xe9a006c645014a 0x2ce41f380190e36 0x21dc42d885d0e7e 0x1e1430786768033)) (q (w 0x162c2c485f91b3e 0x7042c185810aba 0x1e3c37d82a7060a 0x1b4c409880507b6) (w 0x1401a817d139a 0x20ac31580ad0d0a 0x50202ac00700d2 0x18ac32287df015a))))) (q (q (q (q (w 0x20cc00380691056 0x1a400387df00aa 0x1aea02ac0ab0002 0x3140008069000e) (w 0x1c3ef882b015a 0x522040c00100d2 0x77406a82150662 0x204001803501d2)) (q (w 0xf0202ac0ab00aa 0x1c19e86250736 0x1a3418f8ad88103 0x1bec04e8301060a) (w 0x1d7c3a9815502a2 0x223c50a81c710a6 0x204c01782a70732 0xbe3fe8069100a))) (q (q (w 0xbc00a8c770231 0x2b404085cf0ffa 0x1f7c02a86811056 0x403480070156) (w 0x1ff4146805c802b 0xfd400285cf1026 0x1a400387df115e 0x1740518812805f)) (q (w 0x22bc2e787fd0512 0x1a1400a802f037e 0x1a400387df00aa 0x3a445740158002) (w 0x8441448212805f 0x20141d987fd0a22 0x6fc457848d0b9e 0x2ac00a802d005e)))) (q (q (q (w 0x4034882b0d0a 0x1f7402a8681000e 0x564ea87e48003 0x2c245da81030879) (w 0x10d403e831717c6 0x400386850346 0x9cc516402d83ae 0x2ed406d835f062e)) (q (w 0xe0c01680ed0072 0x1b4c000801b000e 0x1c5b188770d3a 0xc1418d808c805b) (w 0x204c15381510c2e 0x1b4c37d824d100a 0x18ac52087b9008e 0xe640f80071056))) (q (q (w 0x15607e8c09037d 0x1ee40a2807d0072 0x20ac31586851482 0x272c0008b31000e) (w 0x6c26a80071056 0x15201cc001005a 0x2e040d040558d0a 0x1d3434e837b14c6)) (q (w 0x50202ec62b10ee 0xe4003882b0c56 0x1c016882b1396 0xe61da814e805b) (w 0x2b0c598802b037d 0x191400688331602 0xb443e852b006a 0x2ea006c0010036)))))) (q (q (q (q (q (w 0x75c00081bd0276 0xa2c05e8090805b 0xd7c0df804b1a7e 0x2fc40f7802d1a96) (w 0x1a141a58127020e 0xb60eb8001000e 0x2eac0ae81bd0275 0x2ed4643801f1a96)) (q (w 0xce40eb81c909f2 0x32a040c001000e 0x10b411f8ced177a 0x1a140158219037e) (w 0x2cc4003882b0d02 0xae45788050002 0x12cc3f684590f45 0x20cc46487531516))) (q (q (w 0xa0c20686c50ff6 0x2b0c457832f1602 0x401584d5100a 0x404003882b0d02) (w 0x2044158813100a 0xb400d402b800e 0xb600385510002 0x1b542db855f0d41)) (q (w 0xddc37a86ef0636 0x18fc419841d0c1e 0xb2419f86690a66 0x65a040c2a70002) (w 0x103428382bf0082 0x9043a1844f0a2a 0x1060df80cb047e 0x1a04342858f0102)))) (q (q (q (w 0xa9c003882b0202 0x20645780011662 0x1fb426a84d709b2 0x20ac08082a705fa) (w 0x1392046c67f000e 0x1134048c8530876 0x103429e80770102 0x433485331066)) (q (w 0xa9c17e87ed0d02 0x19fc003882b0202 0x1a043428041011a 0x40415382fd0fda) (w 0x2cc433f80071056 0x2d9a020c8af0002 0x2b3c29b870f013a 0x1c941bb82a7163a))) (q (q (w 0x20cc37a80770632 0x113403984450b7a 0x10340488447142a 0x13bc558808d0d02) (w 0x40415382fd0fda 0x2b0c20e867f1056 0x6c00385510082 0x207c40288af0002)) (q (w 0x400d802b005a 0x360038551001a 0x1022015c10114ed 0x6422f837b0f52) (w 0xb43a684a2805b 0x1f402a404190ee 0x1a740cf87b9028a 0x1f40c2405590ee))))) (q (q (q (q (w 0x1a140808b2100aa 0x15643b869d0002 0x2b3203bc99d09aa 0x21643878a9b0072) (w 0xe66e089cd1162 0x27c01684ad0285 0x18ac43b874d1002 0x40422f402d90fa)) (q (w 0x1d2016c82b005a 0x20600680010016 0x162046c8e50001 0x1f400e813f09aa) (w 0x2416f837f004a 0xd940a28169142a 0xe1c5b982911732 0x33ac0df864904ee))) (q (q (w 0x234040821915d2 0x3400086850156 0xe241068464803b 0x9600680691942) (w 0x6b41398a151471 0xe1c19d84e1078a 0x34415862b0002 0x94419815b000e)) (q (w 0x2ac0468081000a 0x74006882f000e 0xc3a006c0010036 0x40eb832b0322) (w 0x12c5da401d801a 0x4637d8010804b 0xe8c0d9810b0065 0x42019c00d08fe)))) (q (q (q (w 0x2b0c25c40118d0a 0x402f80eb0a82 0xddc1694081801a 0x285427a885c8123) (w 0x18bc0808a40812f 0x201404fcbe1013b 0x7409c88af006a 0x4003882b0036)) (q (w 0x27c41540a3801a 0xac44578805000e 0x6fc1458035006e 0x403a801b0146) (w 0x88a04fc0ab001a 0x734147803d073a 0x3400386850372 0x27c01ec0010036))) (q (q (w 0x1d6055800100ea 0xb7204bc8af012d 0x1cc24781990a26 0xcc5588097034e) (w 0x7e426a84ef1586 0x2ac00380350272 0x6c00e807501c6 0x147200ec00d0002)) (q (w 0x240f888a900b6 0x12a405b8ab10566 0xce40e48dbd0252 0x400d800d000e) (w 0xf2c14f40338156 0x441da83190f2e 0x400d82170202 0x28543d785310da6)))))))) (q (q (q (q (q (q (q (w 0x207c419800d115e 0x136c26a84d709b2 0x20ac50a84f5012e 0x6c01b8035000e) (w 0x3401980810002 0x2ac00e81bf00ea 0x2004048880a8023 0xec12b405b9006)) (q (w 0x69c2908ab10aae 0x1f44aa81948077 0x1a144ff8b21028a 0x1a74450805b0076) (w 0xa2c457818310ee 0x20ac00881a700e2 0x6c01b8035000e 0xcc04088330002))) (q (q (w 0x740df8075001a 0x267426d40118156 0x4b41ed84d5142a 0xd1c2c5818d1662) (w 0xd413284f9005e 0x3400881cd007a 0x1c41580010036 0x40c51e81328023)) (q (w 0xa4c25d8bed0012 0x400d800d000e 0x34128401d8156 0xbe00e80010036) (w 0x400d849500a9 0xc003801d1056 0x1da019c00d005e 0x18bc000801b018e)))) (q (q (q (w 0xde003882b0202 0x400d800d0929 0x135401b403b803a 0x20ac402862f0066) (w 0xbc0018007003a 0x46008803b001a 0x35ec26a80330fcd 0x20cc0018183069e)) (q (w 0x125450a800504a2 0x34046800b0376 0x20ac05580010036 0x6003801100d2) (w 0xe0eb80db0049 0x20aa003c083078d 0x2f8a005c1010a16 0x43a006c00309fa))) (q (q (w 0xc9c027820b092e 0x4600081a7099a 0x148c3bc401b86de 0x1d7c3c585550236) (w 0x9ec02c8017089a 0xe2eb8002803b 0x960db85230e45 0xe0eb80070005)) (q (w 0x1d42003c4c7086d 0x1c3c0a583750a6a 0x4633402f90b2 0x29040a2847a8067) (w 0x370441940378002 0x2141f380288077 0x21dc39f81431672 0x1c92014c85d10b6))))) (q (q (q (q (w 0x7ac3d3403d8a4a 0x1c0c3a388df0062 0x13e1bb870f0e22 0x297a02ac4af0771) (w 0x2202cc451050e 0x236a02dc0010a2e 0x13540374071881a 0xf62039c52713aa)) (q (w 0x450140758c46 0x20630a87ae80ef 0x1dfc2f382870f91 0x352c402408390b2) (w 0xb1c2b880830c5a 0x2360008585006a 0x20e01a862b0105 0x18fc59f86230119))) (q (q (w 0xfec0eb804a811b 0x1643e440978bae 0x20c415808d062e 0x1c26640598b0a) (w 0xf8448981c101da 0xffc3fe896717b6 0x1f22041c001062e 0x2014316808d84fe)) (q (w 0x7bc01a82c70106 0x232041c001062e 0x188c041882b0c56 0x164321863b062e) (w 0x16650a803500ee 0x28543fe89671129 0x16426a858518ce 0x1d7c2ac40838002)))) (q (q (q (w 0x1ff44b38bdb002e 0x217204fca15011b 0x27a051c8050c5a 0x402c84d518be) (w 0x7bc1ff808c813f 0x21743168805013e 0xd402c84d50106 0xc5c52f4059942a)) (q (w 0x3234139829b1a96 0xb2a041c1d70006 0x28543fe89670246 0x20c0918080811b) (w 0x16450a8035011a 0x48c3d740818b0a 0x23204fc62b0107 0x1642c280810bae))) (q (q (w 0x1f42588d4a8103 0x323400682730536 0x174c0eb800301da 0x24ac08e89188007) (w 0xfbc24281e307a2 0x6942ac85570856 0x2f6c00b875f0f16 0x20c3fe8967011a)) (q (w 0xffa006c035142a 0x2014006800303de 0x20ac04080830c5a 0xd450a8059013e) (w 0x22c37484cc8007 0xb0c04b8007800e 0x317c0eb81ef1a96 0x6a006c00107f6)))))) (q (q (q (q (q (w 0x3b43f687dd0a42 0x2cf403780a90037 0x204c3fc8adb005e 0x7202cc82d0c5a) (w 0xc8c1908697135a 0x6c200ec27b09da 0x2d45c980af0a82 0x1f74112801d00fa)) (q (w 0x196422487f9037e 0x20b42c58589088e 0x76001858f0ffa 0x62405a85411725) (w 0x81c1d6889300fa 0x204c3fc81bf105e 0x1ff42c4844704f6 0x3456080b3003a))) (q (q (w 0x20141fd80530b16 0x401a800300b2 0x299c2a98018803b 0xd4416862b1026) (w 0x7600e80199056 0x150424f8c45037d 0x9ec55f8a890fda 0x162c2c4882d1026)) (q (w 0xcc3fe863309aa 0xa4416406f803a 0x2ed43fe88130c56 0x40407f80fb100a) (w 0x20ac315813501da 0x7426a863900de 0xe9c2aa401d806a 0x26bc07783630d12)))) (q (q (q (w 0x21404387fb1142 0x1f74276870f0e2e 0x9ec43a88130ff2 0x343fe8029889a) (w 0xc5c0018053105a 0xc9c1ec841d0c86 0x400e863b0c46 0x3402c8804801b)) (q (w 0x92006c003006a 0x7644988f9040a 0x1c9422e85231155 0xc8400e83730d2e) (w 0x1fe43ee80290646 0x1124226827b1026 0x1ff426a8035105a 0x6400684eb0066))) (q (q (w 0x12c0038582801b 0x317c0eb81ef1a96 0xf2003c0010bae 0xc8c19082cb0d2e) (w 0x9ec11284df09ba 0x1f740df826314f2 0x14c1fd8af1105a 0x213c1b185588033)) (q (w 0x21404387fb1142 0x21d4276870f0e2e 0x10743fc87dd04f6 0x18ec18b862307b2) (w 0xc9c00c85850c86 0x1c3fe800100a6 0x1dec05f400787f6 0x2143ee82ab0452))))) (q (q (q (q (w 0xb4411980171026 0x9ec43a8d1f034a 0x24844278abf083a 0x1d6438c86eb10d2) (w 0x13ac26a85590ebe 0x1c01987fd0033 0x10402e400785da 0x2174255882d0ff2)) (q (w 0x1a7442780fb01fe 0x1c415862b10ee 0x6c5204007806a 0xbc59e80a90f5e) (w 0x204c3fc88050c5a 0x340038035105a 0x1354051401b8006 0x3400380350036))) (q (q (w 0xb4416401b8006 0xc00680070036 0xddc02783a88007 0x20b440988330246) (w 0x3614283bc800f 0xc2003c035000d 0x1a7c4098833054e 0x2014416862d0da6)) (q (w 0xe01a8003000e 0x130c0148585084d 0x16cc3fe84eb06de 0x39c633820f1986) (w 0x422482210192 0x1fb423f81be800f 0x299c290852900be 0x204c003882b0037)))) (q (q (q (w 0x1e1108b33105a 0x660648019041d 0x20b41108b330035 0x1c40980191056) (w 0x1e17680330ffa 0x13ac1b786c10fb9 0x66064820f1986 0x56400c809d1055)) (q (w 0xd4402882d1026 0xf7c3884007800e 0x204c41983770752 0x660018007105a) (w 0xbdc12788a71599 0x56404d89af0016 0x48c133883306ee 0x201441688131066))) (q (q (w 0x3618d800c8017 0xc01a80070015 0x161458940038032 0xddc43283cb159a) (w 0x2e0008686800f 0x6600084e715a1 0x6fa00dc0330ff9 0x7659186790b86)) (q (w 0x165c39c85f30b75 0xdbc1d4870f0e06 0xedc3c28a57003a 0x4417820703de) (w 0x942c48018804b 0x40f78c670ffa 0x14b4309849a804b 0x93c331815f004e))))))) (q (q (q (q (q (q (w 0xffc46f89210b0a 0xea43fe87110e2a 0x20cc1bb836d0b6a 0x1dc0f7882f004a) (w 0xedc0df4025806a 0xd041bc8aed0b3a 0x19dc33c83b10c4a 0x624419853f055e)) (q (w 0x1c3c1d4836f06ee 0x94415862b10b2 0x44098003006a 0xa61c780e4804b) (w 0xb61e983d507d5 0xfdc1ec823b08f1 0x91c00481db00ae 0x106c03c840d0826))) (q (q (w 0x174c0ee83b70862 0x14fc0c488f88063 0x1614261403d8a42 0x6fc1b785b315a6) (w 0xf402f8cc30582 0xcc26a87fd04f6 0xce11080e51666 0xb3c2b0804d0b21)) (q (w 0x1c7c3cb87630e62 0x29ec298852d1a86 0x2484450824f0cc6 0x1c5c381876f11be) (w 0xea438787110e2a 0x20cc1bb81ff0122 0x94018882f0066 0xc27980351026)))) (q (q (q (w 0x18fc0c388d6804b 0xbd423484a50b7e 0xf6452d8623055e 0x174c4e08a690f0a) (w 0xce00082ac8063 0xcc2738071157d 0x17e42fe860f08b2 0xf6000855d03de)) (q (w 0x174c4e08abf0061 0x295c1d2801c8063 0x175c3a58a69037e 0x21c1b982a28083) (w 0x23c03685bb02aa 0x12e42c870f001a 0x12c3fe86d90081 0xc43f6882f0a7e))) (q (q (w 0x201401782a7007a 0x204c30a87b50f22 0xbe0018025006a 0x1b6c241804b0389) (w 0x4c18c868d0d2a 0xac1a6815103c2 0x27fc0238813054e 0x1e4440281011642)) (q (w 0x21dc3da869d0d32 0xd4017882b0c56 0x2012017c659004a 0x126c0034031804a) (w 0x14b43ee831909d6 0xe41338a9b159a 0x1c3c4098833085e 0xd4018862d10b2))))) (q (q (q (q (w 0x4c0444007805e 0xec0a8837700f6 0x11c40988330056 0x1a644028b2113fe) (w 0x18ac43b87b50d3a 0x9401a80071056 0x5143604007805e 0x1a7c4a6402b9322)) (q (w 0x110c3d682f11322 0x183c14c866300aa 0x12041b08569056e 0x41bb8179006a) (w 0x2afc01587dc805f 0x7fc048802f09d6 0x204c419882f06ee 0x20141e1802903ba))) (q (q (w 0x94001803502f2 0x24a015c001000e 0xd3454d8267026e 0x1cfc07288131066) (w 0x216443b84d50ea6 0x2014080862f006e 0xc01a802b1056 0x2a1a001c007004a)) (q (w 0x2a94416400783c2 0x16cc17581fe804b 0x237c3a9855505ae 0x113436187fb080a) (w 0x360429389990892 0xd44168833135e 0x330c02f8db08057 0x112c011402f8442)))) (q (q (q (w 0x1fb456581bf0352 0x13ac0fc8b31068a 0xbe441987dd0086 0xbc01580ed01e6) (w 0x54199402b8192 0x1e9a00ac4d509d6 0x116441688330a4e 0x3b40798015099a)) (q (w 0xac43b874d1116 0x1a4064802f1026 0x2902015c001006a 0x20ac080862f0ff2) (w 0x1a440280350056 0x1f940ac80728057 0x183c31f83450666 0x5426684590bf6))) (q (q (w 0x21f43da879100d2 0x8a00ac00101da 0xdbc2a081a90022 0xd1427588970fda) (w 0x1fe43ee80c30152 0x20ac55a8015105a 0x222c076810101e6 0x4015862d054e)) (q (w 0x4603488051026 0x13ac3648aa30999 0x1c1824015868a 0x18b4153861702a2) (w 0x20ac00a87dc800f 0xd4076810101e6 0x440982a70c5a 0x12409e81be802b)))))) (q (q (q (q (q (w 0x6ac1aa836f079a 0x1c5ed82590896 0x11c5f083170026 0x1ee45208617060a) (w 0x1a7c40982a7002a 0x1ed436986990f22 0x1202003c0350c5a 0x3cc41587dd09d6)) (q (w 0x67a009c0ed0202 0x20bc0a28207008a 0xae42ae81dd1322 0x5e41e18029005a) (w 0x319c3fe8069006a 0x6fa00ac0011026 0x11bc59883450896 0x1e6c26a8c5717b6))) (q (q (w 0x20ac31780370f72 0x319c3fe8013002a 0x40088035000e 0x428f8069100a) (w 0x4613e84e8800f 0x4e000847308a9 0xd8200ac00112e9 0x426840238ae6)) (q (w 0xb600084d28057 0x146a017c0010995 0x426640318002 0xe60008a3e806b) (w 0x286a01dc0011581 0x4613403d8002 0x10e00083508083 0x11ea022c0011389)))) (q (q (q (w 0x406940498002 0x13600081d48097 0xe7a027c001058d 0x40e140538002) (w 0x15e00082d880ab 0x1df2000c0010a31 0x9340224059849a 0x17612681de808b)) (q (w 0x62037c24d0129 0x1d431f4019849a 0x1c656186430b12 0x4a039c3d50599) (w 0x1c40f401389d6 0x1d4003800280eb 0x46a001c077115e 0x46a003c5b50702))) (q (q (w 0x216418c83810efe 0x1d613d82690b76 0x1a039c3d700e5 0x162400c400785a2) (w 0x1e61a580028033 0xa03dc3870005 0x79400140818722 0x2260b280028107)) (q (w 0xa045c3670005 0xe34001408d872e 0x2461c48002811f 0xa04ac3950005) (w 0x164001409791d6 0x26e56b800280b3 0xa01ec03d0005 0x1b7c001409d87ca))))) (q (q (q (q (w 0x28e3b48002813f 0x119a052c1cb0005 0x28400140a980f2 0x2ae0bd80028143) (w 0xa056c7c50005 0x22b400140af9172 0x10e02180028167 0x452022c0450005)) (q (w 0x143c00140b580f2 0x12e0258002816f 0xa00fc01f0005 0x23bc001405d80ba) (w 0x1600280028177 0xa029c0530005 0x1bc00140bd833a 0x2fe0e7800280df))) (q (q (w 0x29a02bc0570005 0x1e428640a780f2 0x18e031800280f3 0xc32001c0e10005) (w 0x15e04680570a7e 0x11040fe82db0789 0x9d405a8a4c8183 0xb8435f40b59056)) (q (w 0x2bca037c1bd00de 0x2840df407b80f6 0x6b436640a192ae 0x8b418c8d188187) (w 0x2f7c43a85bb001a 0x21c52080f9103e 0x1b4c37588590e1e 0x1dac0da81b6818b)))) (q (q (q (w 0x18c02b87ec818f 0x1fc05c8147105a 0xdbc59180c71a5a 0x21d42dd800d0632) (w 0x21643bf870f103e 0xc2431686d310d2 0x6c062819b028a 0x6c69983090c5a)) (q (w 0xa840a280ba801b 0xc5c0798301033e 0x5bc06183c50fba 0x1bc5ed88690df6) (w 0x2c04785cb0da6 0x18b4184801b001a 0x1bac5ef825e801b 0x15e00d862d0da6))) (q (q (w 0x15c1798875103d 0x34cc3dc88590e1e 0x15e184862d0036 0x36401a84eb0fb9) (w 0x51402b806f0176 0x3cc08081a11056 0x1b4c3dc886901da 0x18b4184801b1a66)) (q (w 0x3603b8805001a 0x2b2c015856d0015 0x1f9403684eb1052 0x6fc048808a8057) (w 0xad4139807b0182 0xc24022809d0406 0x62c41640579a66 0xd4051805708b2))))))))) (q (q (q (q (q (q (w 0x1b4275881f1692 0x20ac0a2802b0fba 0x2c840d080ed01e6 0x1d3434e800d0f72) (w 0x18b400d8d3310ee 0x282015c0770612 0x2646bd4057817a 0x1fb41a78b031962)) (q (w 0x15c0d681ab0fba 0x20cc0f48075103e 0x340158bdb010e 0x6c69988770d3a) (w 0x201403b83090c5a 0xcdc0e8801e801b 0x70418b892a8057 0x18e086809f015a))) (q (q (w 0x13c23b84930ced 0x25400e404f805e 0x1e14004804d017e 0x82001c00300e6) (w 0x51402784ed0ada 0x240df80ab012a 0x86005803b07f6 0x14a400e808d0fd9)) (q (w 0x135455f85550a42 0x1d7c001882d0042 0x173c036801700c6 0x641db827b0612) (w 0xa010c01b03de 0xfe2001c01b00ba 0x1fb40d885290932 0x14404a80af009e)))) (q (q (q (w 0xfec00481bf0156 0xee41680690076 0x215c04d83290039 0x111c2908009007e) (w 0x11d42ac85550072 0x1a401d84d5157e 0xedc00c800300aa 0x3403b81ef0036)) (q (w 0x2cc2bc802c803b 0x1fa016c10d00b2 0xc8c063869301de 0x24841d4887505a2) (w 0x1d7c3ac871910d2 0xc416802d003a 0x1f45ed8085010e 0x15400c87dd0042))) (q (q (w 0x7bc1db83830b9e 0x1dc00d800d0016 0x216c625811a8007 0xd4c0df84d5044a) (w 0xdbc168801f1646 0x9a42dd877f062e 0x20ac417862b1766 0x173c00583b70006)) (q (w 0xe0c13d830903de 0xe00d800d00ee 0x9ec481800707c1 0x184429686608033) (w 0x29ec00c844903c6 0x1e2c3d68027034a 0x173c03580170ebe 0x1dfc00340178612))))) (q (q (q (q (w 0x1e42c82690b76 0x660ed83e308a5 0x2abc0188061016d 0x14c2f686610a42) (w 0xc240228009014a 0x13fa00ec82f1066 0x1cdc34a85ef02a6 0x20b40128123135a)) (q (w 0x133c3ee8019003a 0x9c0d285850892 0x1d7c3bb878b0f5a 0x21c042802b0e9e) (w 0x20bc00381e9002e 0x20cc034881f17be 0x2200bc5cf0612 0x2b410181db016e))) (q (q (w 0xe0418b8229003e 0xea443a837d0256 0xbb400b87190dd6 0x207c419802b0b9e) (w 0x2d8c00d806917be 0x207c5ef882f000e 0x173c00680691066 0xc03b83090036)) (q (w 0x1e0408b228007 0x363ee831d1009 0x3cc1348173129d 0x6c3ee8805001a) (w 0xa200bc81f00ee 0x135400740198006 0x64064882d041e 0x20140068a250e2e)))) (q (q (q (w 0x1aec001801b0fba 0x3142007c81f002e 0x34cc3ee880507fa 0x5e00d827b0036) (w 0x105c1e480431621 0x48c16b8024803b 0x29ec0a28449003a 0x2484450819f12d2)) (q (w 0x1c5438b87fb11be 0x7a4512870f0e22 0x207c001801b17be 0x1dc41788330cfa) (w 0x5c40287dd01e6 0x5e007881f00ee 0x201400683fd00f1 0x60c00d8d330006))) (q (q (w 0x1dc00780171056 0xc025400d903e 0x322006c00d001f 0x23c0018cc30032) (w 0x5e0068005800a 0x1040cf840f0fd9 0x1140bc81450112 0x1a4001801b003a)) (q (w 0x5c4198077001a 0x2a4c46f84868033 0x26340a686c309be 0x15c0d587ed152a) (w 0x20b409180110f92 0x20cc07980030036 0x315c3178036803b 0x3400e80191056)))))) (q (q (q (q (q (w 0x20bc079801b1a66 0x7a403b801707fa 0x20143ee8077002e 0xd2006c00d00d2) (w 0xc006823d020a 0x9e429d8110802f 0x1c07282211586 0x200cc00d0006)) (q (w 0x604480030756 0x3b408084171055 0x2abc3788832803b 0x7e00d882f0256) (w 0x641fe40218032 0x1c84063884a8033 0x12dc05383dd04a6 0x11c054877f010e))) (q (q (w 0x136426b831b0632 0x290442c86d30f72 0xc00c804900f2 0x18bc044817509e6) (w 0x22400e801b1a66 0x84000882b0006 0xf4219854c8003 0x4c1d7808300b6)) (q (w 0xbec00680dd02f2 0x440f40138006 0x27c2000c80500ee 0xa8431781010eba) (w 0x124c01980b11056 0xc5c2c483d905aa 0x10fc561807108d6 0x6fc02f809507e6)))) (q (q (q (w 0x34003822104f2 0x1e00d8d330006 0x440f8077003e 0x1f241b780668033) (w 0x20bc00480110de2 0x20cc09180af105a 0x13ac00b80150192 0x2600d8003001a)) (q (w 0x1ebc41d83e91351 0x1cd4049807f0ac2 0xe043dd81b70eca 0x29c129884b1066) (w 0x232434e8087010a 0xc6c18c87710ea6 0x1ed443b86d30f72 0x40403c89cd10b2))) (q (q (w 0xc004882b016a 0x1c032801b1a66 0x440f801900ee 0x14000c00f100a) (w 0x13ac0118012800b 0x3400180a30016 0x1af2003c0050002 0x3400081ad017a)) (q (w 0x20ac1fe821e8013 0x173c0028069000e 0x2400d8bdb00ee 0x92404b40078002) (w 0x2d242b681bf005e 0x13ac44b86c908de 0x41a280030016 0x28c36886bb001a))))) (q (w 0x34cc0008069001a 0x1c03b80650036 0x48a15000a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h16 h31 h39 h79 h95 h97 h103 h112 h115 h120 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u56 := (R (R (R Z4110 u39 39) u103 103) u120 120)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have u123 := (R u127 (R u124 (R u115 Z3049 115) 124) 127)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have good : Claims4 f s2570532 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4034,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1012 82),(R u98 Z1839 98),Z2947⟩,⟨(R u15 Z305 15),(R u56 Z1197 56),(R u34 Z2122 34),(R u63 Z3241 63)⟩,⟨(R u15 Z531 15),(R Z1364 u31 31),(R Z2300 u47 47),Z3585⟩,⟨Z698,Z1515,(R (R u115 Z2645 115) u123 123),Z3827⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4068,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1072 u81 81),(R u34 Z1911 34),Z2998⟩,⟨(R Z378 u16 16),Z1235,(R u98 Z2161 98),Z3341⟩,⟨(R Z590 u16 16),Z1406,Z2329,Z3635⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1542,Z2736,Z3866⟩⟩,⟨⟨⟨Z194,Z4159,Z194,Z194⟩,(R u82 Z1114 82),(R u98 Z1949 98),(R u124 (R Z3121 u123 123) 124)⟩,⟨(R u1 Z420 1),Z1280,Z2205,Z3460⟩,⟨Z616,Z1437,Z2374,Z3724⟩,⟨Z917,Z1646,Z2789,Z3900⟩⟩,⟨⟨(R u65 Z239 65),(R Z1155 u31 31),Z2080,(R Z3198 u64 64)⟩,⟨Z488,(R u82 Z1323 82),(R Z2247 u60 60),Z3521⟩,⟨Z652,Z1481,(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),Z3765⟩,⟨(R u18 Z972 18),Z1781,(R (R u56 Z2880 56) u64 64),Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4040,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z1044 u17 17),(R (R Z1874 u33 33) u39 39),(R (R Z2960 u123 123) u125 125)⟩,⟨(R Z323 u39 39),Z1210,(R u34 Z2132 34),Z3317⟩,⟨Z547,Z1370,Z2306,Z3596⟩,⟨Z707,Z1528,(R u124 (R u115 Z2681 115) 124),Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4078,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1081 18),(R u34 Z1918 34),(R Z3016 u114 114)⟩,⟨Z391,Z1254,Z2173,Z3395⟩,⟨Z598,Z1421,(R u48 Z2333 48),Z3644⟩,⟨Z815,Z1548,(R Z2747 u125 125),Z3875⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1121 82),(R u56 (R u48 Z2025 48) 56),(R u63 Z3127 63)⟩,⟨(R u1 Z426 1),Z1288,Z2214,Z3465⟩,⟨(R u15 Z620 15),Z1441,(R Z2378 u112 112),Z3735⟩,⟨Z948,(R (R Z1656 u95 95) u128 128),(R (R Z2805 u114 114) u120 120),(R (R Z3906 u39 39) u103 103)⟩⟩,⟨⟨Z276,(R Z1176 u95 95),Z2091,(R Z3203 u64 64)⟩,⟨(R Z509 u66 66),(R u82 Z1332 82),Z2258,Z3542⟩,⟨Z664,(R (R Z1497 u95 95) u125 125),(R u115 Z2623 115),Z3794⟩,⟨(R u18 Z984 18),(R u34 Z1810 34),(R (R u56 Z2885 56) u64 64),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4050,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1053,Z1888,Z2971⟩,⟨(R (R Z348 u79 79) u103 103),Z1216,(R u98 Z2145 98),Z3324⟩,⟨(R Z559 u79 79),(R (R Z1390 u95 95) u123 123),Z2313,Z3615⟩,⟨Z719,Z1533,Z2721,Z3837⟩⟩,⟨⟨⟨Z139,(R (R Z4111 u39 39) u103 103),Z139,Z139⟩,(R u18 Z1093 18),(R u98 Z1932 98),(R (R Z3042 u51 51) u60 60)⟩,⟨Z402,Z1264,(R Z2191 u47 47),Z3437⟩,⟨Z604,Z1426,(R u48 Z2343 48),Z3665⟩,⟨(R (R Z826 u79 79) u112 112),Z1552,(R Z2752 u125 125),Z3881⟩⟩,⟨⟨(R u65 Z225 65),Z1133,(R u56 (R u48 Z2031 48) 56),(R u63 Z3137 63)⟩,⟨(R u65 Z446 65),(R u18 Z1299 18),(R Z2221 u123 123),Z3491⟩,⟨(R u15 Z630 15),Z1457,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3756⟩,⟨(R u115 Z952 115),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2821 63),Z3915⟩⟩,⟨⟨Z287,(R Z1181 u95 95),Z2102,Z3223⟩,⟨(R u15 Z517 15),Z1345,(R Z2271 u112 112),Z3560⟩,⟨(R Z668 u79 79),Z1501,(R u115 Z2630 115),Z3803⟩,⟨(R u82 Z998 82),(R u34 Z1814 34),Z2922,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4060,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1064,(R (R Z1901 u97 97) u103 103),(R u124 Z2992 124)⟩,⟨Z353,(R Z1231 u120 120),(R u98 Z2154 98),Z3333⟩,⟨(R Z564 u79 79),Z1395,(R Z2325 u125 125),Z3619⟩,⟨Z723,Z1538,Z2729,Z3849⟩⟩,⟨⟨⟨Z184,Z4123,Z184,Z184⟩,(R u82 Z1107 82),(R u98 Z1942 98),(R u124 Z3117 124)⟩,⟨Z406,Z1271,Z2197,Z3451⟩,⟨Z612,(R u124 Z1430 124),Z2362,Z3706⟩,⟨(R u82 Z906 82),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u56 Z2768 56),Z3885⟩⟩,⟨⟨(R u65 Z232 65),Z1141,Z2064,Z3177⟩,⟨(R u65 Z452 65),(R u18 Z1308 18),(R u48 Z2228 48),Z3498⟩,⟨(R u15 Z634 15),(R Z1471 u31 31),(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),Z3761⟩,⟨(R u115 Z962 115),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u56 Z2862 56),Z3924⟩⟩,⟨⟨(R Z296 u66 66),Z1190,(R Z2112 u97 97),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u15 Z524 15),Z1357,Z2286,Z3578⟩,⟨Z678,Z1510,(R u115 Z2639 115),Z3813⟩,⟨(R u82 Z1008 82),(R u98 Z1829 98),Z2934,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4035,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1023,(R u98 Z1841 98),Z2948⟩,⟨(R u15 Z308 15),Z1199,(R u34 Z2125 34),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u64 64)⟩,⟨Z541,(R Z1366 u31 31),(R Z2302 u47 47),Z3589⟩,⟨Z700,Z1516,(R (R u115 Z2646 115) u123 123),Z3828⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4069,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1074 u81 81),(R u34 Z1912 34),(R u124 Z3003 124)⟩,⟨(R Z379 u16 16),Z1236,(R u98 Z2163 98),Z3352⟩,⟨Z594,Z1411,(R u48 Z2330 48),Z3639⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1545,Z2739,Z3868⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4161,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1115 82),(R u98 Z1950 98),(R (R u124 (R Z3122 u123 123) 124) u128 128)⟩,⟨(R u1 Z421 1),(R Z1282 u81 81),Z2207,Z3462⟩,⟨Z617,(R u124 Z1438 124),Z2375,Z3726⟩,⟨Z922,Z1649,Z2799,Z3901⟩⟩,⟨⟨Z244,Z1156,Z2083,(R Z3199 u64 64)⟩,⟨Z497,(R u82 Z1325 82),(R u124 Z2252 124),Z3536⟩,⟨Z653,Z1490,(R u115 Z2525 115),Z3773⟩,⟨(R u18 Z974 18),(R u115 Z1792 115),(R (R u56 Z2881 56) u64 64),Z3935⟩⟩⟩,⟨⟨⟨⟨Z88,Z4045,Z88,Z88⟩,(R Z1046 u17 17),(R (R Z1875 u33 33) u39 39),(R (R Z2961 u123 123) u125 125)⟩,⟨Z329,Z1211,(R u34 Z2134 34),Z3318⟩,⟨Z548,Z1375,Z2307,Z3602⟩,⟨Z713,Z1529,(R u124 (R u115 Z2682 115) 124),Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4103 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1083 18),(R u34 Z1922 34),(R u63 Z3030 63)⟩,⟨Z398,(R Z1259 u17 17),Z2174,Z3397⟩,⟨Z599,Z1423,Z2339,Z3649⟩,⟨Z817,Z1549,(R Z2748 u125 125),Z3878⟩⟩,⟨⟨(R u1 Z207 1),Z1126,(R u48 Z2026 48),(R u63 Z3128 63)⟩,⟨(R u65 Z437 65),(R u18 Z1290 18),(R Z2217 u123 123),Z3467⟩,⟨(R u15 Z621 15),Z1447,(R Z2379 u112 112),Z3738⟩,⟨Z949,(R (R Z1657 u95 95) u128 128),Z2806,Z3907⟩⟩,⟨⟨Z277,(R Z1177 u95 95),Z2093,Z3220⟩,⟨(R Z510 u66 66),Z1337,(R u124 Z2259 124),Z3543⟩,⟨(R Z665 u79 79),(R Z1498 u125 125),(R u115 Z2624 115),Z3799⟩,⟨(R u18 Z985 18),(R u34 Z1811 34),Z2912,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4053 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1057,Z1898,Z2972⟩,⟨(R (R Z350 u79 79) u103 103),Z1222,(R u98 Z2148 98),Z3325⟩,⟨(R Z560 u79 79),(R (R Z1392 u95 95) u123 123),Z2315,Z3616⟩,⟨Z720,Z1534,Z2722,Z3840⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z4113 u39 39) u103 103),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1094 18),(R u98 Z1936 98),(R u124 Z3111 124)⟩,⟨Z403,Z1265,(R Z2193 u47 47),Z3439⟩,⟨Z606,(R u124 Z1427 124),(R u48 Z2344 48),Z3668⟩,⟨(R (R Z827 u79 79) u112 112),Z1606,Z2753,Z3882⟩⟩,⟨⟨(R u65 Z226 65),Z1135,(R (R (R Z2058 u103 103) u112 112) u120 120),(R u63 Z3138 63)⟩,⟨(R u65 Z447 65),(R u18 Z1303 18),(R Z2222 u123 123),Z3493⟩,⟨(R u15 Z631 15),(R Z1468 u31 31),(R u48 Z2446 48),Z3758⟩,⟨(R u115 Z953 115),(R u98 Z1735 98),(R u127 (R u115 Z2843 115) 127),Z3917⟩⟩,⟨⟨Z288,Z1182,Z2103,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u15 Z518 15),Z1349,Z2276,Z3561⟩,⟨(R Z670 u79 79),Z1502,(R u115 Z2632 115),Z3806⟩,⟨(R u82 Z999 82),(R u98 Z1826 98),Z2927,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4062,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1065,(R (R Z1904 u97 97) u103 103),(R u124 Z2994 124)⟩,⟨Z363,(R Z1232 u120 120),(R u98 Z2157 98),Z3335⟩,⟨Z565,Z1399,(R Z2326 u125 125),Z3620⟩,⟨(R u15 Z735 15),Z1539,Z2730,Z3854⟩⟩,⟨⟨⟨Z185,Z4128,Z185,Z185⟩,(R u82 Z1108 82),(R u98 Z1943 98),(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨(R u1 Z408 1),Z1273,Z2200,Z3452⟩,⟨Z613,Z1432,Z2363,Z3716⟩,⟨(R u82 Z907 82),(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2778 u50 50),Z3886⟩⟩,⟨⟨(R u65 Z233 65),(R Z1151 u31 31),Z2067,Z3185⟩,⟨Z455,(R u82 Z1316 82),(R u48 Z2230 48),Z3500⟩,⟨Z643,(R Z1473 u31 31),(R (R u48 (R Z2461 u16 16) 48) u64 64),Z3762⟩,⟨(R u115 Z963 115),Z1746,(R u56 Z2863 56),Z3925⟩⟩,⟨⟨(R Z298 u66 66),(R u56 Z1191 56),(R Z2114 u97 97),(R Z3229 u128 128)⟩,⟨(R u15 Z525 15),Z1361,Z2295,Z3579⟩,⟨Z679,Z1512,(R (R u115 Z2641 115) u123 123),Z3817⟩,⟨(R u82 Z1009 82),(R u98 Z1836 98),Z2935,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4038 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,Z1852,Z2958⟩,⟨(R u15 Z314 15),(R u56 Z1200 56),(R u34 Z2128 34),(R u127 Z3260 127)⟩,⟨Z542,(R Z1367 u31 31),Z2303,Z3591⟩,⟨Z701,Z1525,Z2647,Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4074,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,(R u34 Z1916 34),(R u124 Z3004 124)⟩,⟨Z381,Z1247,Z2166,Z3375⟩,⟨Z595,(R Z1418 u60 60),(R u48 Z2331 48),Z3641⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1546,Z2742,Z3873⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4166,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1119 82),Z1955,(R u63 Z3125 63)⟩,⟨(R u1 Z423 1),(R Z1285 u81 81),Z2209,Z3463⟩,⟨Z618,(R u124 Z1439 124),(R Z2376 u112 112),Z3732⟩,⟨(R (R Z940 u17 17) u51 51),(R (R Z1654 u95 95) u128 128),(R (R Z2801 u114 114) u120 120),Z3902⟩⟩,⟨⟨(R Z270 u2 2),Z1159,(R Z2088 u33 33),(R Z3200 u64 64)⟩,⟨Z498,(R u82 Z1329 82),Z2253,Z3538⟩,⟨Z654,(R (R Z1495 u95 95) u125 125),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3774⟩,⟨(R u18 Z981 18),(R (R Z1794 u97 97) u103 103),(R (R u56 Z2883 56) u64 64),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4047,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1051,Z1886,(R (R Z2964 u123 123) u125 125)⟩,⟨Z332,Z1213,(R u34 Z2135 34),Z3319⟩,⟨Z554,Z1381,Z2309,Z3613⟩,⟨Z716,Z1530,(R u124 Z2693 124),Z3833⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4104 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1087 18),(R u34 Z1923 34),(R u63 Z3031 63)⟩,⟨Z400,(R Z1260 u17 17),Z2180,Z3399⟩,⟨Z600,(R u124 Z1424 124),(R u48 Z2341 48),Z3651⟩,⟨Z820,Z1550,(R Z2750 u125 125),Z3879⟩⟩,⟨⟨(R u1 Z211 1),Z1129,(R u56 (R u48 Z2028 48) 56),(R u63 Z3135 63)⟩,⟨(R u65 Z440 65),(R u18 Z1293 18),(R Z2219 u123 123),Z3488⟩,⟨(R u15 Z622 15),Z1453,(R Z2381 u112 112),Z3739⟩,⟨(R u115 Z950 115),(R Z1658 u128 128),(R u63 (R u56 Z2808 56) 63),Z3908⟩⟩,⟨⟨Z282,(R Z1179 u95 95),Z2094,Z3221⟩,⟨Z512,Z1341,(R u124 Z2265 124),Z3553⟩,⟨(R Z666 u79 79),(R (R Z1499 u95 95) u125 125),(R u115 Z2626 115),Z3800⟩,⟨(R u18 Z986 18),(R u34 Z1812 34),Z2914,(R (R Z3949 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4054,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1058,(R (R Z1899 u97 97) u103 103),(R (R Z2989 u50 50) u60 60)⟩,⟨(R (R Z351 u79 79) u103 103),Z1225,(R u98 Z2151 98),Z3327⟩,⟨(R Z561 u79 79),(R (R Z1393 u95 95) u123 123),Z2317,Z3617⟩,⟨Z721,Z1535,Z2724,Z3841⟩⟩,⟨⟨⟨Z172,Z4114,Z172,Z172⟩,(R u18 Z1095 18),(R u98 Z1937 98),(R u124 Z3112 124)⟩,⟨Z404,Z1267,(R Z2195 u47 47),Z3445⟩,⟨Z609,Z1428,(R u48 Z2345 48),Z3670⟩,⟨(R u18 Z890 18),Z1617,(R u56 Z2755 56),Z3883⟩⟩,⟨⟨(R u65 Z227 65),Z1136,(R (R (R Z2061 u103 103) u112 112) u120 120),(R u63 Z3139 63)⟩,⟨(R u65 Z449 65),(R u18 Z1305 18),Z2223,Z3495⟩,⟨(R u15 Z632 15),(R Z1469 u31 31),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z3759⟩,⟨Z960,(R u98 Z1736 98),(R u127 Z2847 127),Z3918⟩⟩,⟨⟨Z289,Z1184,Z2106,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u15 Z519 15),Z1350,Z2282,Z3572⟩,⟨Z671,Z1503,(R u115 Z2633 115),Z3808⟩,⟨(R u82 Z1000 82),(R u98 Z1827 98),Z2928,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4064,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1069,Z1905,(R u124 Z2995 124)⟩,⟨(R Z374 u16 16),(R Z1233 u120 120),(R u98 Z2158 98),Z3337⟩,⟨Z575,Z1400,(R Z2327 u125 125),Z3632⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z1540,Z2732,Z3857⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4130,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1109 82),(R u98 Z1944 98),(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨(R u1 Z411 1),Z1274,Z2201,Z3456⟩,⟨Z614,(R u124 Z1433 124),Z2364,Z3719⟩,⟨(R u82 Z910 82),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2787,Z3895⟩⟩,⟨⟨(R u65 Z237 65),(R Z1153 u31 31),Z2070,Z3186⟩,⟨Z459,(R u82 Z1319 82),(R u48 Z2236 48),Z3505⟩,⟨Z650,Z1478,Z2488,Z3763⟩,⟨(R Z964 u81 81),(R (R (R Z1769 u33 33) u39 39) u51 51),(R u56 Z2869 56),(R (R Z3928 u39 39) u103 103)⟩⟩,⟨⟨Z300,(R u56 Z1192 56),(R Z2115 u97 97),(R u63 Z3237 63)⟩,⟨(R u15 Z529 15),(R Z1362 u31 31),(R Z2297 u47 47),Z3581⟩,⟨(R Z694 u16 16),Z1513,(R (R u115 Z2642 115) u123 123),Z3823⟩,⟨(R u82 Z1010 82),(R u98 Z1837 98),Z2938,(R (R Z4022 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4039,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1038,Z1872,(R (R Z2959 u123 123) u125 125)⟩,⟨(R u15 Z317 15),(R u56 Z1202 56),(R u34 Z2131 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z546,Z1369,Z2304,Z3595⟩,⟨Z703,Z1527,(R (R (R Z2671 u50 50) u51 51) u60 60),Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4076,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1077 18),(R u34 Z1917 34),(R u124 Z3007 124)⟩,⟨Z388,Z1248,Z2170,Z3385⟩,⟨Z597,(R Z1420 u60 60),(R u48 Z2332 48),Z3642⟩,⟨Z814,Z1547,Z2745,Z3874⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1120 82),Z2011,(R u63 Z3126 63)⟩,⟨(R u1 Z424 1),(R Z1286 u81 81),Z2211,Z3464⟩,⟨(R u15 Z619 15),(R u124 Z1440 124),(R Z2377 u112 112),Z3733⟩,⟨(R (R Z941 u17 17) u51 51),(R (R Z1655 u95 95) u128 128),(R (R Z2802 u114 114) u120 120),Z3903⟩⟩,⟨⟨Z275,Z1167,(R Z2089 u33 33),(R Z3201 u64 64)⟩,⟨(R Z507 u66 66),(R u82 Z1331 82),(R u124 Z2257 124),Z3540⟩,⟨Z663,(R (R Z1496 u95 95) u125 125),(R u115 Z2621 115),Z3793⟩,⟨(R u18 Z982 18),(R u34 Z1800 34),(R (R u56 Z2884 56) u64 64),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4049,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1052,Z1887,Z2965⟩,⟨(R Z347 u79 79),Z1214,(R u34 Z2137 34),Z3321⟩,⟨Z558,(R (R Z1389 u95 95) u123 123),Z2311,Z3614⟩,⟨Z718,Z1532,Z2700,Z3835⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4109 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1089 18),(R u34 Z1924 34),(R u63 Z3037 63)⟩,⟨Z401,Z1262,Z2186,Z3434⟩,⟨Z603,Z1425,(R u48 Z2342 48),Z3661⟩,⟨(R (R Z825 u79 79) u112 112),Z1551,(R Z2751 u125 125),Z3880⟩⟩,⟨⟨(R u1 Z212 1),Z1132,(R u48 Z2029 48),(R u63 Z3136 63)⟩,⟨(R u65 Z443 65),(R u18 Z1297 18),(R Z2220 u123 123),Z3489⟩,⟨Z628,Z1456,(R u127 Z2420 127),Z3741⟩,⟨Z951,(R u34 Z1719 34),(R u63 (R u56 Z2815 56) 63),Z3913⟩⟩,⟨⟨Z283,(R Z1180 u95 95),Z2096,Z3222⟩,⟨(R u15 Z513 15),Z1344,(R u124 Z2269 124),Z3559⟩,⟨(R Z667 u79 79),Z1500,(R u115 Z2627 115),Z3801⟩,⟨(R u82 Z997 82),(R u34 Z1813 34),Z2915,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4055,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1063,(R (R Z1900 u97 97) u103 103),(R (R Z2991 u50 50) u60 60)⟩,⟨(R (R Z352 u79 79) u103 103),(R Z1230 u120 120),(R u98 Z2152 98),Z3328⟩,⟨(R Z563 u79 79),Z1394,(R Z2323 u125 125),Z3618⟩,⟨Z722,Z1536,Z2726,Z3848⟩⟩,⟨⟨⟨Z174,Z4119,Z174,Z174⟩,(R u82 Z1103 82),(R u98 Z1938 98),(R u124 Z3113 124)⟩,⟨Z405,Z1268,(R Z2196 u47 47),Z3449⟩,⟨Z610,(R u124 Z1429 124),Z2361,Z3697⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1628 u31 31) u64 64),(R u56 Z2767 56),Z3884⟩⟩,⟨⟨(R u65 Z231 65),Z1139,(R (R (R Z2062 u103 103) u112 112) u120 120),(R u63 Z3140 63)⟩,⟨(R u65 Z450 65),(R u18 Z1306 18),(R u48 Z2224 48),Z3496⟩,⟨(R u15 Z633 15),(R Z1470 u31 31),(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),Z3760⟩,⟨(R u115 Z961 115),(R u98 Z1739 98),(R u127 (R u115 Z2850 115) 127),Z3923⟩⟩,⟨⟨Z293,Z1187,Z2109,(R (R Z3226 u125 125) u128 128)⟩,⟨Z522,Z1351,Z2283,Z3575⟩,⟨Z677,Z1504,(R u115 Z2636 115),Z3809⟩,⟨(R u82 Z1007 82),(R u98 Z1828 98),Z2931,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z4067 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1070 u81 81),(R u34 Z1906 34),Z2997⟩,⟨(R Z377 u16 16),(R Z1234 u120 120),(R u98 Z2160 98),Z3339⟩,⟨(R Z588 u16 16),Z1402,(R Z2328 u125 125),Z3633⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1541,Z2733,Z3861⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4132,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1113 82),(R u98 Z1948 98),(R (R u124 (R Z3120 u123 123) 124) u128 128)⟩,⟨(R u1 Z417 1),Z1277,Z2203,Z3458⟩,⟨Z615,(R u124 Z1436 124),Z2365,Z3722⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1643,Z2788,Z3896⟩⟩,⟨⟨(R u65 Z238 65),(R Z1154 u31 31),Z2076,Z3187⟩,⟨Z486,(R u82 Z1322 82),(R u48 Z2241 48),Z3517⟩,⟨Z651,Z1479,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51),Z3764⟩,⟨Z970,(R u115 Z1780 115),(R u56 Z2875 56),Z3929⟩⟩,⟨⟨(R u15 Z302 15),Z1196,(R u34 Z2119 34),(R u63 Z3238 63)⟩,⟨(R u15 Z530 15),(R Z1363 u31 31),(R Z2299 u47 47),Z3582⟩,⟨(R Z695 u16 16),Z1514,(R (R u115 Z2644 115) u123 123),Z3826⟩,⟨(R u82 Z1011 82),(R u98 Z1838 98),Z2946,Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
