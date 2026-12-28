import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2559922 : Store4 := (node (node (node (node (node (lf 155655) (lf 133602945179827) (lf 119311441666201) (lf 3359083)) (node (lf 1812111379) (lf 12416622745) (lf 130307900334251) (lf 128657222615126)) (node (lf 120407060603019) (lf 1745101) (lf 8389615707) (lf 120407060603019)) (node (lf 58827831894059) (lf 663629) (lf 3326247) (lf 58827831894059))) (node (node (lf 11208417415) (lf 4094107701) (lf 120960977551514) (lf 3449251)) (node (lf 99516339658901) (lf 12550824107) (lf 130307833036972) (lf 99516339658901)) (node (lf 8117414157133615939732) (lf 15638143177) (lf 139104597410012) (lf 8117414157133615939732)) (node (lf 4094009387) (lf 120410953375891) (lf 3424567) (lf 4094009387))) (node (node (lf 11476770955) (lf 31339772698647) (lf 139103053717661) (lf 119856431841296)) (node (lf 118207768879251) (lf 103916399665309) (lf 133605898215603) (lf 118207768879251)) (node (lf 1482921) (lf 128656552321162) (lf 3195139) (lf 1482921)) (node (lf 1433647) (lf 16443449557) (lf 3178821) (lf 1433647))) (node (node (lf 3154255887) (lf 828762948696850582) (lf 15638225095) (lf 102266795671606)) (node (lf 7969822186296669536392) (lf 1532087) (lf 16443416757) (lf 7969822186296669536392)) (node (lf 3825606697) (lf 15906480269) (lf 3490077) (lf 3825606697)) (node (lf 35737416605713) (lf 119311441649815) (lf 3211609) (lf 35737416605713)))) (node (node (node (lf 1204363) (lf 102816619585683) (lf 977398781112287384) (lf 3244397)) (node (lf 5570256915) (lf 7084382990303170461848) (lf 129758144512170) (lf 1785946)) (node (lf 837755303000948874) (lf 4899528711) (lf 8255332411) (lf 837755303000948874)) (node (lf 10994736874783114616842) (lf 5436416017) (lf 3359023) (lf 10994736874783114616842))) (node (node (lf 110510650499207) (lf 7852236853) (lf 6241869901) (lf 3391869)) (node (lf 1677910023) (lf 35738222026797) (lf 909359) (lf 1677910023)) (node (lf 19193348118) (lf 1663051) (lf 1056891) (lf 19193348118)) (node (lf 7315267629) (lf 1089988771796639890) (lf 3391803) (lf 7315267629))) (node (node (lf 13624500363) (lf 65424633258007) (lf 1135028616763703452) (lf 102264782405656)) (node (lf 118209782145159) (lf 139100906021021) (lf 133605831098546) (lf 118209782145159)) (node (lf 30239724216359) (lf 6241787981) (lf 3326211) (lf 30239724216359)) (node (lf 61026184060943) (lf 1761367) (lf 3211591) (lf 61026184060943))) (node (node (lf 385039) (lf 35737953558569) (lf 15571108006) (lf 1490998)) (node (lf 3959660571) (lf 1581121) (lf 7986667575) (lf 3959660571)) (node (lf 15637749927) (lf 7449747527) (lf 3473695) (lf 15637749927)) (node (lf 106114751766673) (lf 118761685827734) (lf 3490139) (lf 106114751766673)))) (node (node (node (lf 1543626759) (lf 837769598330101906) (lf 12765696388745191309338) (lf 3359091)) (node (lf 10403111059) (lf 11585104750433446281258) (lf 1941613) (lf 1982578)) (node (lf 51131384569877) (lf 14430036103) (lf 114852675792889672658419804) (lf 51131384569877)) (node (lf 129204227498123) (lf 50033618214931) (lf 3522863) (lf 129204227498123))) (node (node (lf 900812294115631238) (lf 16443154611) (lf 6241820701) (lf 3383707)) (node (lf 3691175955) (lf 33539064438813) (lf 65428660052019) (lf 3691175955)) (node (lf 88521223381137) (lf 7181262859) (lf 1007727) (lf 88521223381137)) (node (lf 15906218155) (lf 7852433491) (lf 3277117) (lf 15906218155))) (node (node (lf 112710479126669) (lf 11437512781245968597014) (lf 193522637176920) (lf 1245208)) (node (lf 10330573028832560988168) (lf 139101174472861) (lf 1675407238955171892) (lf 10330573028832560988168)) (node (lf 11745435815) (lf 14832738507) (lf 3514795) (lf 11745435815)) (node (lf 11142328842320922066958) (lf 48934106488855) (lf 3490127) (lf 11142328842320922066958))) (node (node (lf 6493974569610265067656) (lf 35737953443865) (lf 1908937) (lf 119859250413626)) (node (lf 6107127827) (lf 1441222253865304112) (lf 15638143161) (lf 6107127827)) (node (lf 12416524425) (lf 7449698319) (lf 3195173) (lf 12416524425)) (node (lf 32439284441139) (lf 5973401673) (lf 3408225) (lf 32439284441139)))) (node (node (node (lf 9597689991) (lf 1482805) (lf 121510733373595) (lf 3539315)) (node (lf 14161240211) (lf 12685107379) (lf 139104127639757) (lf 14161240211)) (node (lf 121508719763613) (lf 5973352521) (lf 139104664527069) (lf 121508719763613)) (node (lf 837765199746654346) (lf 133605092925651) (lf 3277107) (lf 837765199746654346))) (node (node (lf 1812062219) (lf 16443154581) (lf 121510733455517) (lf 3506559)) (node (lf 5838659591) (lf 68723839311917) (lf 111830139851395168316571698) (lf 5838659591)) (node (lf 105563922071704) (lf 129206375243915) (lf 8658067521) (lf 105563922071704)) (node (lf 12684992653) (lf 14564368595) (lf 3473729) (lf 12684992653))) (node (node (lf 1140973579) (lf 12416639143) (lf 23757406307) (lf 119857237147676)) (node (lf 101715094462601) (lf 9298023808194401697964) (lf 139104664576213) (lf 101715094462601)) (node (lf 12282290311) (lf 15906513101) (lf 3490073) (lf 12282290311)) (node (lf 1450033) (lf 12618104419557713788950) (lf 3408215) (lf 1450033))) (node (node (lf 7674638256168252850312) (lf 101717107875993) (lf 61030211084363) (lf 119859653066816)) (node (lf 85232590957988797898440714) (lf 869298094524989600) (lf 134155989614776) (lf 85232590957988797898440714)) (node (lf 32438747504683) (lf 1504262754050588686) (lf 3326245) (lf 32438747504683)) (node (lf 63225878470707) (lf 12691760790363645214744) (lf 3539297) (lf 63225878470707))))) (node (node (node (node (lf 141838208024582) (lf 102816485367955) (lf 14564384921) (lf 3441003)) (node (lf 1812127763) (lf 12953526441) (lf 130307900137643) (lf 1753174)) (node (lf 120409073885339) (lf 14228750536) (lf 8389615675) (lf 120409073885339)) (node (lf 58827026554891) (lf 663625) (lf 3244331) (lf 58827026554891))) (node (node (lf 13355901063) (lf 3825639445) (lf 120410617757850) (lf 3187075)) (node (lf 954862087519248530) (lf 846779546229620890) (lf 138554371571884) (lf 954862087519248530)) (node (lf 8117414157133615939724) (lf 14564270217) (lf 139104597409980) (lf 8117414157133615939724)) (node (lf 7315234859) (lf 133605092909203) (lf 3506487) (lf 7315234859))) (node (node (lf 10403045515) (lf 65424767508519) (lf 139103053652125) (lf 1179664)) (node (lf 118207768879239) (lf 139100906021045) (lf 134156727894226) (lf 118207768879239)) (node (lf 1482925) (lf 1679437) (lf 3227907) (lf 1482925)) (node (lf 26941189349415) (lf 16443482325) (lf 3195205) (lf 26941189349415))) (node (node (lf 3154239499) (lf 1515577) (lf 15638225063) (lf 117659958689846)) (node (lf 7969822190145161576584) (lf 1532079) (lf 1135041812513849524) (lf 7969822190145161576584)) (node (lf 3288670217) (lf 8707854109071898132620) (lf 3359007) (lf 3288670217)) (node (lf 35737416572945) (lf 118211661586583) (lf 3359067) (lf 35737416572945)))) (node (node (node (lf 9799024774) (lf 133603213631667) (lf 1794139) (lf 3309933)) (node (lf 10134659219) (lf 1531963) (lf 129758144315562) (lf 138553095848026)) (node (lf 981886983818403986) (lf 1468220762355195910) (lf 8255266907) (lf 981886983818403986)) (node (lf 129204361732267) (lf 1728595) (lf 3408175) (lf 129204361732267))) (node (node (lf 92919001391241) (lf 12416622771) (lf 8389369947) (lf 3416479)) (node (lf 3691192343) (lf 35738222026781) (lf 1990771) (lf 3691192343)) (node (lf 19193348110) (lf 6107537483) (lf 1056887) (lf 19193348110)) (node (lf 7315365933) (lf 1089990970819895442) (lf 3440955) (lf 7315365933))) (node (node (lf 7453250302387237781643) (lf 65424633159703) (lf 1135028616763637916) (lf 117657945423896)) (node (lf 819738705199775878) (lf 139101174472885) (lf 2007157) (lf 819738705199775878)) (node (lf 30239724199943) (lf 7315529805) (lf 3350935) (lf 30239724199943)) (node (lf 61026049810447) (lf 65426915254355) (lf 3342667) (lf 61026049810447))) (node (node (lf 95667176464522) (lf 35737953558553) (lf 127558517047462) (lf 138550679928886)) (node (lf 6107144219) (lf 35738222010417) (lf 16443580633) (lf 6107144219)) (node (lf 12416589993) (lf 5436399631) (lf 3490079) (lf 12416589993)) (node (lf 106114751733905) (lf 118211594469526) (lf 3539291) (lf 106114751733905)))) (node (node (node (lf 2617368583) (lf 1089973376620331187) (lf 12765696388194831515674) (lf 3391859)) (node (lf 12013723795) (lf 11585104750433446281242) (lf 68726792478797) (lf 2064508)) (node (lf 10478164998020038606868) (lf 117661167575174) (lf 114852675792889672658288700) (lf 10478164998020038606868)) (node (lf 129205167055019) (lf 63228026183699) (lf 3178801) (lf 129205167055019))) (node (node (lf 900812294652502150) (lf 12685090997) (lf 8389369933) (lf 3408255)) (node (lf 5838659603) (lf 68723570860077) (lf 67627683307571) (lf 5838659603)) (node (lf 106113677893785) (lf 12175328519691929477130) (lf 974959) (lf 106113677893785)) (node (lf 12685025453) (lf 7852466261) (lf 3350935) (lf 12685025453))) (node (node (lf 112711552868493) (lf 11437512780695877238806) (lf 193522637176912) (lf 138548666662936)) (node (lf 101715094462613) (lf 139100905971869) (lf 16980549875) (lf 101715094462613)) (node (lf 12282306727) (lf 15906480331) (lf 3547567) (lf 12282306727)) (node (lf 11879702699) (lf 65426915254295) (lf 3539279) (lf 11879702699))) (node (node (lf 7674566190327676371080) (lf 101717107974297) (lf 1908905) (lf 128655343566906)) (node (lf 3959644171) (lf 1441222253865271344) (lf 16376463576) (lf 3959644171)) (node (lf 15637881001) (lf 7449665551) (lf 3227941) (lf 15637881001)) (node (lf 63225610018867) (lf 5973401625) (lf 3440993) (lf 63225610018867)))) (node (node (node (lf 13355786375) (lf 3825639475) (lf 120960977617098) (lf 3309941)) (node (lf 14161436819) (lf 12685107371) (lf 139104127639725) (lf 14161436819)) (node (lf 121508719730829) (lf 14564270279) (lf 139104664527037) (lf 121508719730829)) (node (lf 1053937981860438154) (lf 133605361361107) (lf 3326259) (lf 1053937981860438154))) (node (node (lf 2885804043) (lf 1499191) (lf 139103053766861) (lf 3539327)) (node (lf 5838921751) (lf 68723839311901) (lf 134706483716307) (lf 5838921751)) (node (lf 434221) (lf 129207314768011) (lf 1056833) (lf 434221)) (node (lf 15906349229) (lf 14832804051) (lf 3506497) (lf 15906349229))) (node (node (lf 1140973575) (lf 12416639127) (lf 23757471843) (lf 1277980)) (node (lf 119307280507017) (lf 1581243) (lf 139104664576181) (lf 119307280507017)) (node (lf 819750800968704134) (lf 14027432077) (lf 3522841) (lf 819750800968704134)) (node (lf 35737416622125) (lf 12618104419557713690646) (lf 3424599) (lf 35737416622125))) (node (node (lf 7674638256168252833928) (lf 12416639145) (lf 109412288176133265261609002) (lf 128655746220096)) (node (lf 102814874558611) (lf 178126521466952) (lf 15571026104) (lf 102814874558611)) (node (lf 58827026571307) (lf 1504262754050555918) (lf 3162407) (lf 58827026571307)) (node (lf 11289920813158069854226) (lf 14564384981) (lf 3162467) (lf 11289920813158069854226))))) (node (node (node (node (lf 1138823) (lf 133603213615283) (lf 14564368537) (lf 3457387)) (node (lf 3422740499) (lf 12953526425) (lf 129207851638955) (lf 138552827412566)) (node (lf 120409073868947) (lf 1630279) (lf 8255332459) (lf 120409073868947)) (node (lf 58827831861259) (lf 663569) (lf 3309867) (lf 58827831861259))) (node (node (lf 13356032135) (lf 7852204085) (lf 1810525) (lf 3219847)) (node (lf 1237015) (lf 1548349) (lf 909419) (lf 1237015)) (node (lf 8117414155484147122316) (lf 15638012041) (lf 139104597278908) (lf 8117414155484147122316)) (node (lf 4094042157) (lf 133605361344659) (lf 3522871) (lf 4094042157))) (node (node (lf 11476885643) (lf 65424767508503) (lf 1135028616763703500) (lf 138548129792016)) (node (lf 118209782161559) (lf 103916399599773) (lf 134156727894194) (lf 118209782161559)) (node (lf 12081004712) (lf 5436448843) (lf 3285391) (lf 12081004712)) (node (lf 26941189349391) (lf 16443416725) (lf 3293509) (lf 26941189349391))) (node (node (lf 122891) (lf 35737953558581) (lf 15637995687) (lf 119858981978166)) (node (lf 7969822190145161560200) (lf 1499311) (lf 7986896983) (lf 7969822190145161560200)) (node (lf 11879653543) (lf 7449747531) (lf 3408159) (lf 11879653543)) (node (lf 11215841098488869093392) (lf 118761685926086) (lf 3391835) (lf 11215841098488869093392)))) (node (node (node (lf 1105927) (lf 133602945163411) (lf 12765696388745191374922) (lf 3285391)) (node (lf 12013707411) (lf 33539064487979) (lf 1062978719843958954) (lf 1917034)) (node (lf 981886983818403978) (lf 14430052551) (lf 8255266875) (lf 981886983818403978)) (node (lf 102815948431499) (lf 63228026200147) (lf 3457327) (lf 102815948431499))) (node (node (lf 110511187435657) (lf 12685058227) (lf 6241869853) (lf 3506557)) (node (lf 5838675991) (lf 68723839311931) (lf 65428794531891) (lf 5838675991)) (node (lf 19193315342) (lf 7181393995) (lf 1056879) (lf 19193315342)) (node (lf 11879686315) (lf 5973385299) (lf 3506491) (lf 11879686315))) (node (node (lf 112709673787531) (lf 11437512781245968695334) (lf 1135028616360984732) (lf 119856968712216)) (node (lf 1253401) (lf 106115557073053) (lf 68727329415221) (lf 1253401)) (node (lf 1324083581899038726) (lf 5436448781) (lf 3449251) (lf 1324083581899038726)) (node (lf 11142328842871013457934) (lf 48934106587159) (lf 3359055) (lf 11142328842871013457934))) (node (node (lf 95667176464518) (lf 31339772715033) (lf 15570878630) (lf 105565599039546)) (node (lf 50031738724379) (lf 11806492703664571351088) (lf 16443580601) (lf 50031738724379)) (node (lf 11879653513) (lf 7449747471) (lf 3522847) (lf 11879653513)) (node (lf 864788446912544936) (lf 1777753) (lf 3318163) (lf 864788446912544936)))) (node (node (node (lf 4764852231) (lf 1089971177462849682) (lf 121510733439179) (lf 3424627)) (node (lf 14161207443) (lf 11585104750433446215706) (lf 68726792478765) (lf 14161207443)) (node (lf 10478164998020038606860) (lf 1646665) (lf 114852675792889672121417788) (lf 10478164998020038606860)) (node (lf 129204361715851) (lf 12470512451469814947858) (lf 3211569) (lf 129204361715851))) (node (node (lf 1138699) (lf 16443187381) (lf 8389369885) (lf 3441023)) (node (lf 47832446984211) (lf 68723570860061) (lf 111830139851395719213367378) (lf 47832446984211)) (node (lf 106113677893777) (lf 129207314784459) (lf 1720445434587955310) (lf 106113677893777)) (node (lf 11879686285) (lf 5973385237) (lf 3375425) (lf 11879686285))) (node (node (lf 918828892453707914) (lf 12416639155) (lf 193522637144144) (lf 102265050841116)) (node (lf 101715631349911) (lf 139100905906333) (lf 16443662549) (lf 101715631349911)) (node (lf 12282355879) (lf 13758980237) (lf 3383707) (lf 12282355879)) (node (lf 11745452199) (lf 65426781003799) (lf 3162451) (lf 11745452199))) (node (node (lf 7674638247921714299016) (lf 12416639157) (lf 15638012073) (lf 1523770)) (node (lf 6107127819) (lf 12953559225) (lf 16376463544) (lf 6107127819)) (node (lf 15637749897) (lf 1504262754050588742) (lf 3260709) (lf 15637749897)) (node (lf 63225878454323) (lf 5973385241) (lf 3490145) (lf 63225878454323)))) (node (node (node (lf 11208351879) (lf 4094074931) (lf 990912328639266970) (lf 3342709)) (node (lf 7748434236364146507923) (lf 12685107355) (lf 130307900154029) (lf 7748434236364146507923)) (node (lf 6936696433977169445004) (lf 15638012103) (lf 139104664395965) (lf 6936696433977169445004)) (node (lf 1417261) (lf 120410819158163) (lf 3359031) (lf 1417261))) (node (node (lf 2885902347) (lf 31339772796951) (lf 121510733389981) (lf 102264245534736)) (node (lf 47832446984199) (lf 95509714816837451367415836) (lf 134706483716275) (lf 47832446984199)) (node (lf 160532187676712) (lf 128657491853515) (lf 3162371) (lf 160532187676712)) (node (lf 15906218125) (lf 16443416787) (lf 3522881) (lf 15906218125))) (node (node (lf 3154255887) (lf 101717107859607) (lf 16309379299) (lf 138548935098396)) (node (lf 6789122479188201341064) (lf 1581239) (lf 16980549845) (lf 6789122479188201341064)) (node (lf 3288670247) (lf 15906611405) (lf 3244315) (lf 3288670247)) (node (lf 35737416622121) (lf 12618104419007622332438) (lf 3490135) (lf 35737416622121))) (node (node (lf 1204243) (lf 12416639129) (lf 109412288176132714901618730) (lf 1572928)) (node (lf 120407060603027) (lf 1679561) (lf 8389615731) (lf 120407060603027)) (node (lf 58827831877675) (lf 1504262753647902734) (lf 3211559) (lf 58827831877675)) (node (lf 11289920815357093109778) (lf 119311441764505) (lf 3309923) (lf 11289920815357093109778))))) (node (node (node (node (lf 1204359) (lf 133602810945683) (lf 14564270233) (lf 3539307)) (node (lf 3422773267) (lf 12416524441) (lf 129758144512202) (lf 128657491050586)) (node (lf 120409073868939) (lf 5839069255) (lf 8255332443) (lf 120409073868939)) (node (lf 10994520702001000833034) (lf 5436448785) (lf 3326251) (lf 10994520702001000833034))) (node (node (lf 84122371432583) (lf 4094074901) (lf 6241869909) (lf 3375485)) (node (lf 1677910035) (lf 35738222026805) (lf 7449960495) (lf 1677910035)) (node (lf 1812127759) (lf 8560262142083443769480) (lf 139104060407996) (lf 1812127759)) (node (lf 3288702989) (lf 981902380739747986) (lf 3359035) (lf 3288702989))) (node (node (lf 13624369291) (lf 65424633258023) (lf 995415378645057692) (lf 100065759117336)) (node (lf 118209782145171) (lf 139100906021037) (lf 134156727763122) (lf 118209782145171)) (node (lf 1368103) (lf 6241755211) (lf 3293443) (lf 1368103)) (node (lf 61026184060971) (lf 9003002018649834406036) (lf 3342661) (lf 61026184060971))) (node (node (lf 122887) (lf 31339772813337) (lf 15571108038) (lf 128655075131446)) (node (lf 1269787) (lf 105565600006318) (lf 7986896951) (lf 1269787)) (node (lf 12416524455) (lf 5436432399) (lf 3440927) (lf 12416524455)) (node (lf 11215908654132547092496) (lf 118761685926038) (lf 3473755) (lf 11215908654132547092496)))) (node (node (node (lf 1006706695) (lf 133603213598867) (lf 12765696388745191374874) (lf 3482023)) (node (lf 14161191059) (lf 33539064422427) (lf 129207784521898) (lf 138554169589866)) (node (lf 1286173) (lf 118210990497927) (lf 8255135803) (lf 1286173)) (node (lf 129205167038635) (lf 63228026216531) (lf 3506479) (lf 129205167038635))) (node (node (lf 110512261243017) (lf 12148170901) (lf 8389369941) (lf 3359103)) (node (lf 47832447000599) (lf 68723570860085) (lf 64329148424243) (lf 47832447000599)) (node (lf 157231907782670) (lf 6107521035) (lf 1007735) (lf 157231907782670)) (node (lf 12684992683) (lf 6241820755) (lf 3522875) (lf 12684992683))) (node (node (lf 95118293082253) (lf 11437512781245968695318) (lf 6241853521) (lf 128653061865496)) (node (lf 10330573028832560988180) (lf 139101174472877) (lf 1675403390463148084) (lf 10330573028832560988180)) (node (lf 1324087979945549830) (lf 7315496973) (lf 3482023) (lf 1324087979945549830)) (node (lf 11142328842871013425166) (lf 65426915254343) (lf 3457359) (lf 11142328842871013425166))) (node (node (lf 95667109314694) (lf 35737953542169) (lf 15168225446) (lf 117660227125306)) (node (lf 3959644179) (lf 1441222253865304120) (lf 16443449529) (lf 3959644179)) (node (lf 15637815465) (lf 5033746447) (lf 3178789) (lf 15637815465)) (node (lf 1466419) (lf 5973401685) (lf 3375457) (lf 1466419)))) (node (node (node (lf 2617434119) (lf 1089973376486105234) (lf 121510733439131) (lf 3506547)) (node (lf 12013756563) (lf 11585104749883086422042) (lf 1639370194860736556) (lf 12013756563)) (node (lf 103914386186389) (lf 5436416071) (lf 114852675792886373586534460) (lf 103914386186389)) (node (lf 129205167022219) (lf 120410953392339) (lf 3162419) (lf 129205167022219))) (node (node (lf 1006739467) (lf 16443220149) (lf 139103053766869) (lf 3473791)) (node (lf 3691175943) (lf 68723839311925) (lf 111830139851395719213367346) (lf 3691175943)) (node (lf 106113677861009) (lf 120410282221707) (lf 1056893) (lf 106113677861009)) (node (lf 15906250925) (lf 7852433429) (lf 3408193) (lf 15906250925))) (node (node (lf 1171471) (lf 101717107957911) (lf 1859683) (lf 105563585773596)) (node (lf 119307817394327) (lf 7084401006900703232156) (lf 16443662517) (lf 119307817394327)) (node (lf 11745419399) (lf 14832771277) (lf 3424537) (lf 11745419399)) (node (lf 792729753094504590) (lf 12618104419557713788998) (lf 3359063) (lf 792729753094504590))) (node (node (lf 7674638256168252850316) (lf 12953526455) (lf 1925227) (lf 138550948364346)) (node (lf 6107389979) (lf 12953559201) (lf 16376332472) (lf 6107389979)) (node (lf 1400875) (lf 1504246260973486094) (lf 3309861) (lf 1400875)) (node (lf 32439284424723) (lf 5973286937) (lf 3514795) (lf 32439284424723)))) (node (node (node (lf 13355835527) (lf 7852171315) (lf 120960977617050) (lf 3252619)) (node (lf 86321931657363) (lf 103916399648939) (lf 139104127393965) (lf 86321931657363)) (node (lf 8117288054694580748428) (lf 14027399305) (lf 139104127525053) (lf 8117288054694580748428)) (node (lf 3288703019) (lf 133605361377491) (lf 3408183) (lf 3288703019))) (node (node (lf 10403029131) (lf 65424767508531) (lf 139103053766813) (lf 105562780467216)) (node (lf 100615582834835) (lf 139101174472891) (lf 134706483585203) (lf 100615582834835)) (node (lf 1417385) (lf 119860459298954) (lf 3187075) (lf 1417385)) (node (lf 8707709976289488486540) (lf 14832836821) (lf 3547567) (lf 8707709976289488486540))) (node (node (lf 139279) (lf 100617327796375) (lf 16242262243) (lf 1425454)) (node (lf 7969822190145161576596) (lf 1581231) (lf 16980549813) (lf 7969822190145161576596)) (node (lf 3825541159) (lf 14832738445) (lf 3391773) (lf 3825541159)) (node (lf 35737416622097) (lf 119311441748167) (lf 3539287) (lf 35737416622097))) (node (node (lf 1543675923) (lf 12953526453) (lf 130307900334283) (lf 138551351017536)) (node (lf 102814874558603) (lf 1745097) (lf 8389615723) (lf 102814874558603)) (node (lf 32438747488267) (lf 1712209) (lf 3309863) (lf 32438747488267)) (node (lf 100617462112403) (lf 14564384969) (lf 3342691) (lf 100617462112403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16d434ac6310ac5 0x1a6631885b48d2f 0x16ea2dec5530b79 0x1a6e2b582f30aa2) (w 0xc0a34ec45d08cd 0x18c42c444018802 0x1a8634a85ee8d3f 0x18bc29a46a3825a)) (q (w 0x18c42f746a58aaa 0x17bc318862e8d4f 0x1aae22a86a98a6a 0x16222d3c6310b4d) (w 0x154c2b645898d32 0x196a357c12b0d5b 0x14d2358c689085a 0x154c31d46398c72))) (q (q (w 0x15a22b6c56d0a6a 0x196a359c58d0c1e 0x30c1f446b58556 0x142c28686708d6f) (w 0x1aee07b812a8d73 0x73235ec1530cd1 0x83c00546bf8302 0x15bc31185968d83)) (q (w 0xbb22cbc13d03f6 0x1acc09542ed855a 0x1b16055812c8d87 0x148a363c22b0421) (w 0x16d2364c1af0362 0xbbc14886cb8b4e 0x48a366c537055a 0x554234412385a2)))) (q (q (q (w 0x1b3e20184fa82ab 0x189a368c4d3098d 0x17dc2fa45558aaa 0x173a369c5bb0beb) (w 0x17dc2e845cf8c1e 0x168236ac58f0ba3 0x15542b1454d8a9a 0x158e35084528aab)) (q (w 0x1686314862b0b6d 0x17bc36bc6310bc5 0x19c428086768db3 0x1b762a885ac8db7) (w 0x15942d4c62b0b51 0x1b7636e85e88dbf 0x2a370c53b0cf1 0x1b8e07d80ff81fe))) (q (q (w 0x15e417d854b0b8d 0x18d631a85348dcb 0xf921fec3fd0801 0x153c2c64401873e) (w 0x16362dc81cf0a9f 0x42e08680090215 0x16d4086c6310b39 0x1b9e0f782928b73)) (q (w 0x944374c5510b45 0x18842ed46eb8ad6 0xf6c376c5670bb7 0x175e31885d68ddf) (w 0x1642378c54d0acd 0x13a433545918aa6 0x1bd621d83028de7 0x18a237bc5d70bdd))))) (q (q (q (q (w 0x15442b546f98c56 0x15ae20184f68aa3 0x166237dc4fd0a25 0x7f62ba81fd0a8a) (w 0x15e22a2c5c105f5 0x171c2a5c13d0a96 0x107a111c2fb0446 0x134c27b4579812a)) (q (w 0x1b4e36982f08b33 0x122237ec4d30989 0x163417846ff88ba 0x173631885cc8b1b) (w 0x18ac2f247018bde 0x13222ecc5d90e07 0x134c279470588ba 0x1c262e785688e0f))) (q (q (w 0x1ae4339850f0d0d 0xab4155865c8d73 0xbc434c862e8e17 0x1a6c096470d8a6a) (w 0x1c3e11780a28d37 0x4b2388c43d023d 0x129c32f47138ada 0x6ec24547158d1a)) (q (w 0x18c43004717835e 0x185631086148c03 0x18c430847198b56 0x1c6e25b85b50c23) (w 0x167a38ec5a105dd 0x14f238fc6130c56 0xc2b787218c46 0x5ec0c18723827a)))) (q (q (q (w 0x184e31586128e4b 0x1c9e25b871f049d 0xc2394c18103a1 0x1624178472b8646) (w 0x14f40014589839a 0x1b2c14a453d8a7e 0x154e2a985ae8a7f 0x16be0228047091d)) (q (w 0x106c21bc4370de9 0x4141d084228d97 0xbbc2dc824e8deb 0x1cbe082841e8e5b) (w 0x1cc629382370a41 0xa42399c1f90525 0x188c2ea47358aa6 0x137429245d58b82))) (q (q (w 0x1ce60ef86428e6f 0x195a39dc39f0845 0x941f5473d856a 0xefc181473f8042) (w 0x1d0e18d83028e83 0x13cc27d823509c5 0xc39085c08e8b 0x7dc39145c185f6)) (q (w 0x1b9409e472183e2 0x14dc29d867e8dcb 0x1d2618d83128e8f 0x112a3a5c6d308a1) (w 0xf9a224c4490602 0xcd4210444b873e 0xff435b474d8876 0x1d3e1e184c28d6f)))))) (q (q (q (q (q (w 0x1cb23a8c39b083e 0x1142396c52f0a52 0x13da3a9c52907e6 0xf9a0b9c4f302e6) (w 0x4f23aac3eb0636 0xd7c03a41fd83fa 0x1bb41ec475786ae 0x11423acc52f0252)) (q (w 0x107a3adc1290d42 0x4a23aec42306a2 0x18ac2b2475f815a 0xa4c36f812a8ec3) (w 0x1aa42284763855a 0x1d9638186328d53 0xcae195832f0b81 0x1482197c6df0529))) (q (q (w 0x11c1a047678376 0x4b23b4c41f0836 0x5123b5c24f0de2 0xaec177476d8376) (w 0xf841e3476f8a72 0x1bdc22a477187c6 0x3dc09446f787b6 0x17963b085e48ee7)) (q (w 0x1034302860f0bcd 0x1152302c32d08fa 0x1d86095860f8d42 0x4a23bac05f070a) (w 0xe5c19f477781d2 0x6401947798606 0x104200cc07b00ee 0x11423bdc5010856)))) (q (q (q (w 0x1df620786d98db2 0x17723bfc499090d 0x1bc412746e98dd2 0x4a23c0c1290de3) (w 0x1bbc094460f8c1e 0x17c422846ef8176 0x1e1631985348f07 0x1aa23c3c4d50985)) (q (w 0x18ac31947898856 0xbea319c5350c52 0x14043c445c78b8e 0x1676353859c8f13) (w 0x114a2d0c5a10a29 0x17dc2ee46a78bde 0x84400481988bbb 0x1e362a9863a8f17))) (q (q (w 0x4a23c7c535052e 0x16fc2d247918d42 0x14d4127863b0b4b 0xf9401183e68f27) (w 0x114c350812a8f2b 0x1e5e05d81288d43 0x17ce2f985db07b1 0x11cc234816709f5)) (q (w 0x1e6e12a84c48f33 0x54e239815308d1 0x1e7626b82010989 0x18a6314862b0f05) (w 0x93a36cc6d90819 0x9418947838176 0x1e86233879f88d2 0xa5a3d1c4d30a41))))) (q (q (q (q (w 0x18c435347a581ee 0x1404317c5350c5e 0x3dc20846318856 0x17162e282fa8d4f) (w 0x1c061bc870108a5 0x175417d47a780be 0x17a62fb85e88bab 0x14d23d4c1070845)) (q (w 0x1a642f1478d8f1a 0x121c024833e8bc7 0x1e3414946998912 0x14d43b2840e8f1b) (w 0x1eae02f812a8ecb 0x1c3a13bc27709ed 0x14ec22a470f811a 0x1d2e29d874a8f5b))) (q (q (w 0xa3b1c5030ec5 0x152400145478a8e 0x15062a080028a93 0x4f2001c5430005) (w 0x15c409e45438ade 0x15c62b9813c8adf 0x4f22b9c5750279 0x170c17d413d8aee)) (q (w 0x15d631d853485f7 0x157a29ac6370a69 0x18842ab455f8c56 0x15662fb85588aaf) (w 0x156a2b0c5f70ac1 0x188c2fd455b8b7e 0x15ee311857a8aef 0x15ba2a0c6250a81)))) (q (q (q (w 0x189417d456f8c4a 0xe30f800285f7 0x15ca2b8c61f0ae1 0x17b42a345738c1a) (w 0x16fe2f685c48a8f 0x161a2c0c5b30b01 0x16cc2cd45878b66 0x15262d985488b37)) (q (w 0x1b32176c53905d9 0x14dc3c445b38a06 0x171629b86308b87 0x26c0058311074d) (w 0x95e12b86c68bdb 0x16d22fbc2ab05dd 0x169412745fb8d4a 0x187e1dd874e8c1b))) (q (q (w 0xdf4310c7090255 0x14940dd84a08c47 0x2e405985488c4b 0xae42a5462b825a) (w 0x18c604d83a68573 0x7bc31bc38b098d 0x1b3618883ea8c77 0x1d3e31c85510251)) (q (w 0xbba1c9c3930655 0x179420745fb8bf6 0x1ebe2e7837c8f13 0x1e023d8c4af0a25) (w 0xb2429247b383f2 0x1ede0d884a28f6b 0x182a3dcc0a507d1 0x6ac3ddc4970b7e))))))) (q (q (q (q (q (q (w 0x1ef6048800a8357 0x14823dfc2330289 0x1f0626e86258c4a 0x10823e1c0e7083d) (w 0x14823e2c32901ce 0x172418547c789ba 0xe562ea83948f93 0xc0a2eac0670b81)) (q (w 0x149c3e5c4410886 0xf9404a83aa8f9b 0x182424b47cf87d2 0x1f4618684668c13) (w 0x130a3e9c45d090d 0x11b226cc4d90732 0x136c26247d5861a 0x1f661a983408faf))) (q (q (w 0x144a366c0c90d99 0x6bc0cc47db8c52 0x41c19d8420835f 0x5362bf814c8fbb) (w 0x15fe237831d08d1 0x5323efc29d0a4d 0x17cc228414d8a8e 0x1f4c1a886988be7)) (q (w 0xc441f447e188ba 0x1f962b181288fc7 0xea23f3c5b505e5 0x1c323f4c4210132) (w 0xc343e747eb855a 0xca421047ed85fe 0x1fc61a084208fdf 0x38c072808b0145)))) (q (q (q (w 0x1e263c481288fe7 0xc0a3fac54b0c39 0x1eda3fbc43d0872 0x1ede243848f06ba) (w 0x160e2b885830311 0x11a4233802502b5 0xc341ff83e88ff3 0x13ec12c87f88ff7)) (q (w 0xc0a3fec4690f32 0x6623ffc3ff07f6 0x121c247849d008a 0x1f4623887d09003) (w 0x1e82401c0c90fc5 0xc0a402c4670636 0x1752202c407080a 0x1fa420d45d580ca))) (q (q (w 0x126c38b85268fd3 0x13ec12d83e88e2f 0x202614284fa900f 0xbc2405c2ad05dd) (w 0x9740ad480d855a 0xfa4235802102ce 0x203e0f7826088d7 0x204626f827509e9)) (q (w 0x11ae186846b09f5 0x149a3bfc3350efd 0x1f7a409c49b058e 0x138a3efc74d0932) (w 0xb542934237846e 0x9ec0a244e38936 0x11cc13d84fa902b 0x206624f8526902f))))) (q (q (q (q (w 0x1d2a1c6c38d0725 0x3dc2074393855a 0x1c7638e85129037 0x1e8a40ec3a50991) (w 0xc8434e481f886e 0x11c427948218636 0x209605581289047 0x209e1ae83530835)) (q (w 0x1ffa414c43b0f45 0x131a415c39f104e 0x20a2416c4d7040a 0x1c2414c7ff1056) (w 0x18c4262404f809e 0x11743e846318986 0x20be27084f69057 0x7960f2856f0b29))) (q (q (w 0xc0a2cac49b0a45 0x1f1c18147c18f82 0x1fdc21047c7886e 0x13340f984b69063) (w 0x133617f844683e7 0x165a419c0bb0259 0x186c267421b8436 0xd443a048358b7e)) (q (w 0x1fd63fa84ce906f 0x8a441ac3b31069 0xe8c06383e68453 0x20ee1cc87869073) (w 0x8a628a82290a21 0x4ba41ec22d0421 0x20fe07b84110bca 0xeaa420c18508f9)))) (q (q (q (w 0x177430b48438772 0x11cc14384fa8c2f 0x211e0c28722908b 0x2126239827b09e9) (w 0xf5a425c38f07b1 0x1b7414a43d7871e 0x213626f84f68dbb 0x1daa427c4df0a45)) (q (w 0x154c14a476b8156 0x214e14184fa90a3 0x2a42ac0ed081d 0x199a42bc021012a) (w 0x10ac1c94859894a 0xd341da82228727 0x4540898161034e 0x88e22e848e834f))) (q (q (w 0x15221dac5a11019 0x144a2d0c0ef01e6 0x89615b82ef044a 0x216e0ed81dd0a85) (w 0xab4281853f1019 0x1a9e28786a690bb 0x217e07880f50a8d 0x2186153826f05dd)) (q (w 0x4f239bc4410e6d 0x130a431c1db03ba 0x1174432c3c10772 0x21a6116852490cf) (w 0x21ae21080990835 0x623f5c5030fd5 0xc9603d8175064a 0x21b60d981b70a4d)))))) (q (q (q (q (q (w 0x1312437c3210605 0x212a438c20509ae 0x3ac095484b89ca 0x21d621b841e90e7) (w 0x12da43bc51f0545 0x1c7c128487983f2 0x13ec2658263096a 0x215c1f444b589e6)) (q (w 0xefc20f471f87ca 0x14fc17848578606 0x21ee049800a8a7f 0x132426182310421) (w 0x21fe1cf84c890fb 0xe7c26182310991 0x220e0d087229103 0xe7c44082110991))) (q (q (w 0x215e3ae88569103 0x119c237816902b5 0x221e188846e910b 0x215a444c35d0945) (w 0xc0a445c3e70eaa 0xd74223488d861a 0x932447c5250a46 0xc741f4489183f2)) (q (w 0x147411b48938642 0x7400f846e846f 0x7e18683e8803b 0xa4244ac3bb0751) (w 0x5120f8c1f1055e 0x8ac15084890936 0xabe27b81730d8e 0x149420a87ff0c61)))) (q (q (q (w 0x13141508299091e 0x13d244bc4d30986 0x225c437c6c710de 0x1314261809b055e) (w 0xa7c10842af89a6 0x148c1a8822d091a 0x148a14fc4990a42 0x8ac0a2849b058e)) (q (w 0x123627b81730d8e 0xa7c2468865055d 0x134c26284c30136 0xa2409f84a2853f) (w 0x1014181832109ea 0xa8443882db0912 0x130c04d829f10de 0x123a157c865098a))) (q (q (w 0x1d8a246c48906a6 0x19d433e869300be 0xf7c18947638c86 0x21be0028195110a) (w 0x6c03a81ef0ec5 0x1084073801d03a6 0x2c0ab846f0bda 0xa8410881430332)) (q (w 0x21bc0cc82df0136 0xd741ac835306c2 0xa84108814305fa 0x11ba00dc09b091a) (w 0x18c40cc83df03aa 0x6c24383350672 0x123415082110286 0x130c04d829f055e))))) (q (q (q (q (w 0x1c4a00dc865098a 0x13a41ec401d80d2 0x3a432d40758176 0xc4c44241d38cea) (w 0xe6c171833f000a 0x123c24683031076 0x8ac0a286c7031e 0x26c00d817309ee)) (q (w 0x13cc23884c50986 0x1cd42ba401b8036 0xabe28182ad0543 0x11ba189c5470b09) (w 0x1174234433f88ba 0x148c1ae84a086b3 0x6c425045858a4a 0x62c24d84888943))) (q (q (w 0x10ac216865c8bdb 0x1cd62e683788cbb 0xd021bac32d06e9 0x179a3b1c4230eba) (w 0x1ebe20683050f5e 0x197432c84350d15 0x20ee26985228cbb 0x1c403c835b00a9)) (q (w 0x18de265863686b7 0x21961f387950195 0x21be19d81010841 0x215244bc0470211) (w 0xcb420848558a1e 0xb4e16985249133 0x1e6e22e879b0035 0x11a244dc43b0a41)))) (q (q (q (w 0x11c4181489d88e6 0x12fc04d8216913f 0x185c25c42178462 0x13ea25fc38f1096) (w 0xb4a30bc3e5063a 0x126429342d389b6 0x228618d846c89b7 0x7ae0f481eb0289)) (q (w 0x39241fc50f107d 0x129c35f40a18142 0x101414080a08d7f 0x14416b85268143) (w 0xf0c11b436186c2 0x228e16e8668846f 0x7c2406c5391019 0x13941eb41f18a06))) (q (q (w 0x229629d82ee87af 0x1c7230bc3ff0c2d 0x14e4112471d8a72 0x14e0298360844b) (w 0x1b21b0c4e70969 0x2172035c06b000a 0x1294302406d8a72 0x181629c87ea896b)) (q (w 0x1f7a157c539055d 0xd7c02947df8876 0x1fae212841e80a7 0x1e7e34e845d0f3d) (w 0x66242ec5f508a1 0x66624484870092 0x229e244848d0945 0x1e522b9c5730b61)))))))) (q (q (q (q (q (q (q (w 0x2a42a445b1873e 0x22ae08184209153 0x1d023d4c33b0f51 0x22b61f383eb0636) (w 0x22be26e83bf09ed 0x144a3f5c38b0fd5 0x13d231bc40f0c6e 0x7e412748b18506)) (q (w 0x22c413f81449167 0x9d440a48b189ea 0x114024873a902b 0x22de14484f6916b) (w 0x19623b3c7670a49 0x4ac35d88b981d2 0x12dc30a85669177 0x22fe26984f4917b))) (q (q (w 0x22e2460c50d0529 0x2ac32548b981ee 0x12941ba464b8176 0x191c056866286eb) (w 0xe7c445464b8c96 0xc7419084008cc7 0x187c2308400863b 0x1cec18e8303106e)) (q (w 0x230e1cf841f0eba 0x942351c0690d45 0x3a441248c58176 0x232613582ee918f) (w 0x2a0fbc1f704a5 0x214a465c0c10186 0x1a4096485388e6 0x133c2cd861c919b)))) (q (q (q (w 0x19f20fdc21f03f6 0x5ac0f6421f8e72 0x1cc0b681ec8b37 0x82c263416d80ee) (w 0x1ce604983e68417 0x1b7628786dd0821 0xae2467c42f0b7d 0x10bc2e342b9856e)) (q (w 0xcec247442f8866 0x233e21988ce91a3 0x180414a87c508f9 0x3cc29e447d8b4e) (w 0x1f160a8889c8c03 0x15d22b8c5710c11 0x1c0c31b460990a2 0x233c09e46378df2))) (q (q (w 0x135c13f84f690a3 0x234e05b853c913b 0x1fc00883190b81 0x144c1a68037076e) (w 0x4ac094845108a6 0x17d431381150226 0x16b42d385610aa2 0xad407484350526)) (q (w 0x1f9201bc5370a06 0x1fe29b80f70856 0x2092089c4d30a49 0x22fa1a6c5b50d2a) (w 0xfb441143b788e6 0x3cc009814c8ac3 0x5361d884d08027 0x1cca268c1470499))))) (q (q (q (q (w 0x5f442347338a12 0xbbc11f8292908f 0x16d42d3873291ab 0x2366167814491af) (w 0x21e246dc47109f5 0x3bc30048798996 0x234a46ec5430c03 0x60415048d38162)) (q (w 0x53425c42a1894e 0x53630e8459096e 0x15de2a1854b0aee 0x236246fc45d053d) (w 0x11cc45848d98596 0x10dc29248b191b2 0x5362ff814c91c3 0x18da2ffc6b30399))) (q (q (w 0x1b9c281842b01ee 0x1a9a31bc50301ee 0x17841fc46a7865a 0x6dc24543f985f6) (w 0x60414841b7835a 0xa44043821a8bc3 0x8cc2914087852a 0xc843e5421b846a)) (q (w 0x1b9e2cc88bf0226 0x1f5a471c02d01c1 0x1022100c45d0402 0x101c27d47d79142) (w 0x1aea472c27d08e2 0x140434348e780d2 0x157407c468789fe 0x13f426740038006)))) (q (q (q (w 0x18741a585150a2e 0x994431854b0b7e 0x74207cc1db04d2 0x1e5a28bc12d0d66) (w 0x1e422aec0bb0de2 0x14bc3be845107aa 0xf2c1e9878887ab 0x15cc15e43cb87aa)) (q (w 0x10ac2808512857b 0x127624e848a87ab 0x1bda2b9c2650a85 0xc1e18383f10706) (w 0x7230ec18f0939 0x14dc349401d8952 0x1bc61c286428d67 0x11b23adc0eb0eb5))) (q (q (w 0x1674127479188e6 0x167627f866a849f 0x19ae13580af0e59 0x13d41df83210811) (w 0x2b446648e989ee 0x137c14084f691d7 0x18c6269863091db 0xae015828701c1)) (q (w 0xf362f483cd081d 0x1d3a0b2c1650ff1 0xf363548639079a 0xf2e1e6852f0795) (w 0x20ca1e6c42d0eb5 0x11cc27a475b8dda 0x77c030858891df 0x14ee29d867c83bf)))))) (q (q (q (q (q (w 0x12602484830fb1 0x1902241c33b0915 0x1c3a322c6450856 0xaec349470f878a) (w 0x3ac34447d98cb6 0x143c1e548f18cb6 0x71c17843cb81ee 0x1a542d485b5052a)) (q (w 0x1a2a0e3c5310aca 0x72c03642958a06 0x3dc0e386bb0392 0x71435d406d855a) (w 0x18e430286090aa2 0x143c07b82ad00da 0x144c1a581aa80db 0x11c419341ab8a22))) (q (q (w 0x1c0c1a28410864f 0x10a43c2862f0697 0x1c5622e871491e7 0x19d247ac2a5037d) (w 0xa5247bc6930a06 0xc4423642958a1e 0x16a42da88d491f3 0x20ea46ac5650d2a)) (q (w 0x1b247dc49b05aa 0x7e43c6406d8a72 0xe3420748fd89ce 0x13fc346438d8822) (w 0x142c34748ff8d26 0x1a22343c6870d16 0x1a22480c68d0a16 0x151a481c6930a02)))) (q (q (q (w 0x1bcc34249058076 0x1bce14388ee8d0b 0x47e16c81b9023d 0x1c20dcc4031089) (w 0x36e06d8405009a 0x51216cc1810f49 0x158c43947a5835a 0xb2c2c2442d885a)) (q (w 0x140c33949078286 0x143427f86768ce7 0x198428686669213 0x19d40c0868c9217) (w 0x243e35d8676921b 0x1b6a47ec50911f9 0xcec0054295852a 0x193428786488db7))) (q (q (w 0x199428786609223 0x226628588989227 0x196a13ac2751099 0xbe248ac693086a) (w 0x19ca0f4c13503d2 0x143433a46739212 0x1bb43b949178d1a 0x19cc34749199096)) (q (w 0x243c34546739212 0x7a616681e88d1f 0xb3633b80f70d15 0x17432080f70c79) (w 0x1cd2345c12d0252 0x123a39ac5ef070a 0xb3c2ca4909832e 0x8c1f087488b2b))))) (q (q (q (q (w 0x195407586708047 0x1ddc3b9865881d7 0x196636181cc87c3 0xc0419a87b70fd1) (w 0x19441f986828d87 0x19241f9866e8e93 0x1dc18f80328cdf 0x139c448407180e2)) (q (w 0x12d628584b4863f 0x22ca448c4e91189 0x13a43c148b389ce 0x178628685e08f07) (w 0x77a150c50d0541 0x142c16c41df8952 0x12fe27284be85b3 0xe320e3c52d038d))) (q (q (w 0x143423e438d8a0e 0x142e22e84c288fb 0x15721eac53707a9 0x13a4377455d89d2) (w 0x35e06b80da8ddf 0x3e206dc5370c6d 0xc043f840f98a72 0x18de3b183a90776)) (q (w 0x19220d8c1b10289 0x1a4a3f8c64f0a1a 0xc143dc44fd89fa 0x23161cf841a8f73) (w 0xad4487c0e90525 0x15f4000814e9237 0x8740ae856f0b2e 0xb6446081d1034a)))) (q (q (q (w 0x16a42a781810d7e 0x3dc25385650ad2 0x129e28486748003 0x4473456f8d22) (w 0x18a41ea400180d2 0x10942f945978856 0x17ce21184210716 0x18a604f813101b9)) (q (w 0x19e2468c19511a1 0x107a48ec66d0a1e 0x1cac06e491f887e 0x143c344472b81be) (w 0x4448249218cea 0x8bc0924905827a 0x8be106881c824b 0x21a2195c0670655))) (q (q (w 0x8cc16b481d8462 0x25c04c84c890d3 0x249630f84449247 0x249e2d482ad01b5) (w 0x24a610683a30991 0x1cba495c3370835 0x24ac3b4492d8742 0x1da419d841a9257)) (q (w 0x1ccc38c84b8925f 0x183630686068e33 0x1da6180839b0ed1 0x2a498c88d0801) (w 0xd4419e4933832e 0x1296252868c867b 0x24d63b985e51035 0x1fd21c9c3930cf9))))))) (q (q (q (q (q (q (w 0x14540b083b1092a 0xab4112880b07aa 0xcb420683930cfa 0x17bc36b85f90b7a) (w 0xe4e22885f10df2 0x2322353c6a70d11 0xbfc222434d869a 0x1cd4229493785fa)) (q (w 0x1b72030c38500c2 0xd744924735865a 0x1eaa492c7e108ba 0x197a3d5c3850ac6) (w 0xe8c108493985be 0x1a3448687349277 0xe0c1ca47358516 0x17d42068453127b))) (q (q (w 0x24fe2da85bb0dae 0x203411281610fe9 0xe4c1d9893f1016 0x144c2498495065a) (w 0xe0449e44938a2a 0x17d42068453075a 0x124c313862d0dae 0x19f21c9c32d0726)) (q (w 0x2141494493855a 0x15943b983930aa6 0x1a9c07b89270bd6 0x1a341e4867d0956) (w 0xa5421289250926 0x24c12b40858516 0x1ae035804a84af 0x21604285390cf9)))) (q (q (q (w 0x159406dc5a901b5 0xd5c1af83248727 0x13cc23084c28927 0x1e1412482d8892b) (w 0x19a42f587030aa6 0x3dc1968899107e 0x197c16e868d00d2 0xa2c14a842505be)) (q (w 0x2160428925094a 0x130c262827f1275 0x212124c27709ee 0x12541f240858a6e) (w 0x1a4c042868884ef 0xc3e18786b6810b 0xf9c43e80930991 0xd7426c84468c5b))) (q (q (w 0x1332353c7e108ba 0x143c40d44cd85fa 0x124c035800a8fc3 0x4e4144880305ca) (w 0x22e43f2406b86be 0x1ec37889350dc2 0xfa405280d901aa 0x9f436386fd08c2)) (q (w 0xb5c0d986c900d6 0x223c1ab835f0466 0xe2c1d183bb088e 0xcf435c817304ee) (w 0x109426984f30b32 0x1ae14580850216 0x13cc03584710f95 0x1e6a035c08509a6))))) (q (q (q (q (w 0x143c49a40d989a6 0x166406c806a8217 0x1b7c14b406b810a 0x143c07b82928927) (w 0xc0c1dd83e48d8f 0x20ec1ae847108c2 0x13cc0b9824911b2 0x214145806b09a6)) (q (w 0x92635a867c80d7 0x103a35ac53b08a1 0x154c07b86c70c76 0x1ad42f786d70bf2) (w 0xa9414586b907da 0x1ac26983bf111e 0x1cd231dc425010a 0x18ec49c865b01da))) (q (q (w 0xefc44782a5084a 0x1a24035808509a6 0x51414183b681db 0x2143e580ec8c77) (w 0x212076c06b07fe 0xffc3e580ed0d4e 0x19a2035c08500d6 0x182042c65104d6)) (q (w 0xe143d340ed865a 0x1b1e39c88648d6b 0x18fa370c0c30fc5 0x3b6254867b01da) (w 0xf9c1f4838b0f5d 0x5460a887908c7f 0x1cd626487950d81 0x1ce6188815708dd)))) (q (q (q (w 0x1e4603582e30ce9 0x2407d819b0545 0x3ee0a2884510ca 0x34c06080ff0239) (w 0x3ec09f828901aa 0xf0c25e844506be 0xb84230827709f6 0x20b41f3879507ca)) (q (w 0x1ac22487910cea 0xdf4196868c81a7 0x17bc2e6806901ab 0x32c1f5830508a2) (w 0x3ee3a383ed094a 0x1a406a86d50399 0x11b43ab8305043e 0x6b409f815b0066))) (q (q (w 0xa8c27581770336 0x24107806f098e 0xb8432f86e301f6 0x1ffc20184a5084a) (w 0x197c35184508067 0xcc18883eb014a 0x1d1c49b80d307da 0x1ac22487910cea)) (q (w 0x12d43464033884a 0x1b8c069c2a302ee 0x1a435740fb88ae 0x1094073840f0bd6) (w 0x13dc0a1828881ff 0x3fc151819b02e6 0x197c00287e30186 0x1d1c073877c81ff)))))) (q (q (q (q (q (w 0xb8407f83ed01a6 0xe2c26084bb01f6 0x115c33a86870066 0x109403584490f22) (w 0x1a434d80ec8067 0xd5c052807b043e 0x166c0b8844507ce 0x13ec1e184bb04c6)) (q (w 0x197c212874702e6 0x59c23640d388e6 0x132c26384f507be 0xa9414c86930fb6) (w 0x1a1c06983ed08e6 0x51408c811b0e8e 0x19d401982c50582 0x1e44212806b0892))) (q (q (w 0x1cd41d1800a8067 0x19a412182f281a7 0x164429a81cf0cfa 0x3542e985cf0b7a) (w 0x6fc02581d900ae 0x1b8c0698145031a 0x12944428799060a 0x21c41af835d0e8e)) (q (w 0x11ba025c65f0cea 0x12c00283110e3e 0x3b2025c67505c2 0x512069c4530da6) (w 0x12c16288710f32 0x2ac466404b8cea 0x3ee334865101db 0x197c22885f90d5a)))) (q (q (q (w 0xfb43a3842505c2 0x111433a804b0806 0x1ac3c880330c3e 0x1a2419e86870892) (w 0xcc16d86748067 0xf0c105403380d6 0x5cc45b404b8776 0x3fe1dd83c3105a)) (q (w 0x208a019c9250065 0x1ac33a41198ffe 0x46e37588cc80d7 0x3fa08ec6a70065) (w 0x34c33c40ff877e 0x87c29d86f10e96 0xfb42cd817100f6 0x134c2398173117e))) (q (q (w 0x512069c1390cbe 0x34c0b8c2c70586 0xa94163835706be 0x109407f888f088e) (w 0x1e4401984d300d6 0x223c163814481a7 0x5cc14082770776 0x1ac06984030b32)) (q (w 0xb6c08e803309a6 0x110c08c40d380d6 0xcc06987cb09a6 0xcc170806a8067) (w 0xdc41b286a08067 0x4ac1b6845280d7 0x17ac36b86ad0bde 0x75a035c06b0822))))) (q (q (q (q (w 0x9440ec8057028e 0x1ab42d282f3025a 0x9fc41740d38b7a 0x4662ee83da81ff) (w 0x4b208ec6ed07b9 0x14ac46a418d80be 0x1ee41bd41ad8a5e 0xfd41fb85c6837f)) (q (w 0x82e11a828883af 0x1a4121c2e50cbd 0x9de034837a84a3 0x13dc13082e1042d) (w 0xe042148452842f 0xb0642e85ba8513 0x1522162c0e90255 0x17fc096433d814e))) (q (q (w 0xebc04485c086af 0x5c0af88828113 0x73c0e68083007a 0x1ab42c8812d0256) (w 0x16f417982f10442 0x33c0408128802f 0x12643ff4081814e 0xd7e03486228443)) (q (w 0xd961c585d707b1 0x137c27b82330a49 0xebe2f284128467 0xde21dfc1f90ce9) (w 0x39c31144118c42 0x110e20d88750652 0xebe07b83af0d75 0x148a222c6a50fcd)))) (q (q (q (w 0x1094229444789da 0x12ee22e84a48893 0x104c097836f07b9 0xdbe171865e825f) (w 0x199a1eec42b08a1 0x13ca25ec68109d2 0x20143cc44c188c2 0x82c27d44ed88e6)) (q (w 0x1f1432f420b89e6 0x166420288e88a6b 0x170604d82148b37 0x50e0a184df0b09) (w 0xeec20b8099074d 0x105e1968412874f 0x171a2c2c6330a29 0x1822ffc3ef07e2))) (q (q (w 0x46431c40618952 0x188628486a48233 0x3c0d282270e45 0xbcc04080cf02c6) (w 0x1612007c12d01a2 0x1512040c2ad0a06 0x107a068c3870712 0xdf20b1c41b112e)) (q (w 0x9e40a242278f72 0x3c177427384e6 0x31c064800a801f 0x9e615686dc818f) (w 0xe1e34480f70ce9 0xe2627381f90f1d 0x22ca2c2c6df1235 0x202a311c3db0dd2))))))))) (q (q (q (q (q (q (q (q (w 0xf6a319c8b30b72 0x2374095468186e6 0x2dc13282690552 0x1c4c222870d0d5a) (w 0x1a86174853b0aea 0x234c14982a70a85 0x18042b946a3824e 0x1c84351874f0f26)) (q (w 0xba429d85750aa6 0x9a403280670ae7 0xbc417986a10552 0xba429d86a50b6a) (w 0x93414682ee8d43 0xba429d815d02c2 0xa360488578849b 0x3820a8c1510cbd))) (q (q (w 0x1b3c1d48095011e 0xbf40178405050e 0xc3a017c47505fe 0x9ac3b5430f85fa) (w 0x37c19187408753 0x1d0c27d432381ba 0xdf22bcc4f509ba 0x141c34446a380d2)) (q (w 0x20ca357c6910d4f 0xf6208ec0bb023a 0x18d42ed86a90fd6 0x1b5627286908da7) (w 0xeaa36ec53b0c71 0x5d43f943ab877a 0x19f43ec82f082eb 0x210c1d584f6877b)))) (q (q (q (w 0x1ba619c848a8757 0x1bae46687090d45 0x1aea1e7c3cf06f5 0xd7c32f456d8ada) (w 0x1bb621583ca86bf 0xb84384c4e90cd1 0xf6a39ac6750e43 0x11323a1c3f3015e)) (q (w 0x25c005444d8786 0x46636a81188e8f 0x241a2c2c5850eed 0x12bc1ea46d589be) (w 0x1c0c37c82931036 0x1aec07b85650b52 0x41c00544af8856 0x55e0ab857e8eaf))) (q (q (w 0x23823abc1050ead 0x21d23b5c2ff09ba 0x1a323c7c2ff072e 0x1e4634885058a0a) (w 0x1436336850d0cf5 0x10da33dc39f0da1 0x14e4405479b88e2 0x9de25482768f4f)) (q (w 0x1a8a1eec53707b9 0x13a43a146a38952 0x12fe28384be8e87 0xeba283c5370b2d) (w 0x13a408e43af8a1e 0x16162818584823b 0x1f6a2cbc77f0d85 0x129406a45378a6e))))) (q (q (q (q (w 0x188e272862281ab 0xef2319c5390c65 0x142425743bd8a76 0x1ae296806a895f) (w 0xbc207cc2eb01f1 0x16d4361c2e90a76 0x2023d7c12d0d2a 0x100c2d840818a72)) (q (w 0x16762ce86668a73 0x24c2333c0690cbd 0x128415147b98ffe 0x149441d83a706ba) (w 0x134c0b98171074f 0x245c1e488ff0f22 0x14941ae883a8943 0x11c40b883030f8b))) (q (q (w 0xe9a3edc4d308e6 0x23fc48b84d30792 0xa1c3eb43a78f22 0x22fc1d3817102ce) (w 0x1e4425083b90fb6 0x1b4448b83c911fe 0x23fa0b3c8ff0f22 0x1e440b386830cf6)) (q (w 0x154409543a79202 0x19ee12b84c68943 0x51224ac4d50929 0x179409547d7903a) (w 0xe4c35d440f881e 0x128c34c4393855a 0x1a66254865e8bcb 0x1f6e32680ab0cc9)))) (q (q (q (w 0xc208fc11f0241 0xc607080df026e 0x22ea070c0f7082d 0x132220bc8b9065e) (w 0x1e8a3f3c3a3041e 0x15b23b6c1130eda 0x87c32c450f8a1e 0x1e8a038c07100d2)) (q (w 0x46a0ddc1130376 0x30404e456d8156 0x195415d86768cb3 0x225421142bb8e16) (w 0xab41da46558842 0x121c0d8848e876b 0x1fa4110848a8363 0x106c21083b9008a))) (q (q (w 0x6bc24540458676 0x11419a84990a4e 0x4e41ad40458876 0x6de41b81b6835f) (w 0x10dc35c82dd11bd 0x80446f42218ade 0x1f2c11082d68403 0x15bc21b86b90402)) (q (w 0x88436486fe8443 0x15bc26984370d72 0xeec28542218a3e 0x1ae43e58221111e) (w 0x8862b784d3086e 0x11c4383435b899a 0x15bc410856f091f 0x2b41ec450b8442)))))) (q (q (q (q (q (w 0xfcc3a985ef0bae 0xe7c45646778a5e 0x109412b86770d06 0xd6c11082fd074e) (w 0x23a233bc56f0a16 0xc7626988bf063a 0x95423684d11215 0x1c1c2fc831b0b4a)) (q (w 0x22b434184710ea6 0x98c12b86770716 0x109429787f1063a 0xe9c0f7822105fa) (w 0x9562b7850b06b6 0x88412a8407091d 0xa1c0a242558ade 0x1ae212bc40711da))) (q (q (w 0x95421f86e701b2 0xd9426342558ade 0x1cb417781ef0b6a 0x2444489891d015e) (w 0x9ec14182d7087e 0x134c2978529028a 0x86c13182a50ade 0x14a4160421b8a3e)) (q (w 0x36428642c187da 0x15bc29482c105de 0x1a0c10d82cf04c6 0x10941f6840707fe) (w 0x123c12a82a50442 0x166206cc2210ade 0x88406c88bf0642 0x100c1f340d98ade)))) (q (q (q (w 0x36606c88f68437 0x88622e87990361 0x95626b879d0035 0xcec1f387bd083d) (w 0xb06462839f0f2a 0x6c216bc45d1245 0xe2c3ac425584aa 0x108420d864b01ce)) (q (w 0x16d41b286d08637 0x2bc33582ef03de 0xc6c4888913123a 0xa0c13d829f08fe) (w 0xa94297852904c6 0x1a0c20283ed0226 0x245c24c81730ffe 0x3642b784d30f46))) (q (q (w 0x15bc47b83b711ee 0xa7c1008144853f 0x36447b81bb122e 0xe0c21740d98ade) (w 0x160a100c45108aa 0xa4c148803d033e 0x69e18c81a6853f 0xfa41f38465042d)) (q (w 0xde2062c0c504fa 0x22e40754217865a 0x5ce269817281d7 0xc6e326826b0cf1) (w 0x19f429d821f002d 0xf6c1b487ac863b 0x17bc2b385db0a66 0x69c228435b8d2a))))) (q (q (q (q (w 0x17bc17882ef08a6 0x159434a855f0b6a 0x176442a42f18556 0xca1b2c38f1096) (w 0x2d40fb44658e76 0x1e4410283a6816b 0x16640b987be83ef 0x1c7c2bf42058226)) (q (w 0x123e22e830d1042 0x166a102c1bb0409 0x208418144d189a6 0x3dc209450b90ce) (w 0x174321438f871e 0x104e35786aa80bb 0x23d2286c4d30f89 0xbbe17982ef03b2))) (q (q (w 0x6b228fc5a70521 0x20f409241ad855a 0x13041f241258422 0x15be33d84f88983) (w 0x1ffc181849507c9 0xf94230862c8b07 0x118404983ea8b37 0x1f9a2ecc4c3098e)) (q (w 0x13ac1f2859b08c2 0x16c300459b8bb2 0x22aa02dc12d0252 0xb8406c45d9887e) (w 0xca421287008c9b 0x106a335c423083e 0x1a5419485ef0892 0x19ac073812b0822)))) (q (q (q (w 0xe44059812e8823 0xcf619e81d6825f 0x6fe02f81bf0319 0x9e219fc33f0d21) (w 0x10a42a242798856 0x70c1484391884e 0x48a18fc1f9063e 0x10e43dc4123887e)) (q (w 0x21fc348441b887a 0x36e06d86908853 0x2be32880af0cd1 0x10e629d82db1219) (w 0xa1423d864b0c19 0x130c268845704c6 0x24c04d8491115a 0x134c089850d1076))) (q (q (w 0x19a40a182130422 0xb74296852b0a52 0x1a3429d82db03de 0x84a108c6b30872) (w 0x1acc15f82cf0c76 0x844116853b05ba 0x112626486908423 0x11a20f5c1eb0a75)) (q (w 0x20640a2416582ca 0x15fc23987cb0606 0x17428b814708d2 0x10e42968737026a) (w 0x124a09ac53b0daa 0x4d432d88c701d2 0x117c21c85290156 0xb6c33a869103f2))))))) (q (q (q (q (q (q (w 0x124c16241358a76 0x4dc32d805d01d2 0x14a409a86510266 0x19d434881f90872) (w 0x196a09ac53b05b6 0x21b40748689087e 0x16a40a2829705b2 0x7340b2858b08e6)) (q (w 0x14a40ec81eb00ba 0x10e40e082dd0a5a 0x1a440fc845f0daa 0x59629d82db0cea) (w 0x10fc09181bd0a4d 0xb6432d80e70d12 0x15442d488c7052e 0x2ac45985a30b3e))) (q (q (w 0xa0c14281450ca2 0x4d40b282f904c6 0x10e4294869103f2 0x14ec16d86750daa) (w 0xffc03a86828247 0x180c27985db07da 0xeec181847b08e2 0x143422b84910716)) (q (w 0x20ec26986d10226 0x14b429481230dfa 0x19a434682110872 0x14ea091c53b05ba) (w 0x100c3d041359146 0x19443cc8473080e 0xa442d68551118e 0x18ec348845f03f2)))) (q (q (q (w 0x14a433a81450cb6 0xb2c16782a50872 0x14ec09182d1057e 0x15da091c6b3026a) (w 0xb6c0cc41358562 0x122c1a8889e82cb 0x147417c816f0f4a 0x14ec35984df0a32)) (q (w 0x6f627b83c30246 0x146c0a2816f05f1 0x1acc091853b0936 0xb440ba814482df) (w 0x13740b78527059e 0x13dc0de86b309be 0x5be29d82851012 0x1140fc84bf0d11))) (q (q (w 0x115c23988bf0d22 0xfb4142814502ca 0x1a0c33480bb0cea 0x101424c82dd0806) (w 0x48c0e0853b05b6 0x6dc17c40458d66 0x213a0bac2cf0a4e 0x12640ba80450596)) (q (w 0xa1409186b3080a 0x1160b784070a76 0x10dc34883650d11 0x2ec26d850d084a) (w 0x1acc33a865b080a 0x101c20186830cd2 0x48c16d82dd07da 0x14ec022813305ee))))) (q (q (q (q (w 0xc0c23a814482df 0x115c244848d0936 0x184c14b84b702ee 0x1a442b281f90b52) (w 0x166426e80e9058a 0x19d402e865b109a 0x14ac29486690d66 0x4dc09182db05ba)) (q (w 0x132c40480450266 0x14ec142816f09ee 0x98c22b8726808b 0x13cc27d87f90996) (w 0x214c16e852b0a52 0xbd4223405d8a76 0x115c45e41378a76 0x10dc1a8848707c2))) (q (q (w 0x51416784db0f96 0x4dc27b884d0996 0x14ac29482fd0932 0x19d40fc805d10a6) (w 0x48c46f869105b6 0x11432880ab0d66 0x70429d82dd0cd2 0x3fc2ca8144826f)) (q (w 0x4dc238830309ba 0x214c34881f900ba 0x1acc09181c111be 0x19a405582db0cea) (w 0x114328853b05ba 0x7a421f868a80bb 0x186435688c70cb6 0x7e43fc8457096e)))) (q (q (q (w 0x13ac26985270d22 0x165424d84cb09de 0x14ac2948145059e 0x1acc02e81230382) (w 0x19a405582db0cea 0x114328853b05ba 0xc8424c874081ff 0x137c27a85230a4a)) (q (w 0x4de29d827f0596 0x196c0a388a10f95 0x1ab42d288c704a6 0x7e422b84b70c32) (w 0x134c28c869102ca 0x14a447784cb09d6 0x19a405586750a56 0x4fc022865105ba))) (q (q (w 0x1acc09b80ff0506 0x48c0e082db00ba 0x1ab43bb416f8a76 0xb4425b865b0c32) (w 0x14a40b2852708ae 0x1acc09181c10a56 0xb6c33a81f90156 0x59629d82dd0cd2)) (q (w 0x11fc25f87e90d11 0x1a0c348812308ae 0x12643ff857908ce 0x134c34881f902ca) (w 0xfb426583c109d6 0xb7433480ab0cea 0xa0c09f80450ca2 0x174359813701fe)))))) (q (q (q (q (q (w 0x5bc29d812305b6 0x5963688690808b 0x3fc141804511dd 0x48c29d86b3026e) (w 0xcc3d1404580ba 0x3fe46f869080bb 0x11629d80451271 0x1e42091c4a10c71)) (q (w 0x2400383a70d82 0x19f4124870c826f 0x1ec20b7c0450cea 0x1a943c687650c4e) (w 0x20ca0bac0450a06 0x17bc35685d70d02 0x48a0dbc0bb0bf2 0x48e02284a900d2))) (q (q (w 0x6f632784ff0ca5 0xa7a097c0f1025d 0x7ae0b081f904ca 0x4b41b9836d0ded) (w 0x14cc05683f306b6 0x158c0c64211808a 0xa5a0c6c045070a 0x1bfc348427f848e)) (q (w 0xa7e1cf86908507 0x1a42103c2070d21 0x131434842b189ae 0xb3e26186908597) (w 0x1a4217ac4c70d21 0x1b0434842f788ba 0xd96255845e85f3 0x852179c04505e5)))) (q (q (q (w 0x11422a42158956 0xf060228450873f 0x1a421f0c4d30d21 0xe6c34843998732) (w 0xe961d286908737 0x14421d1c3a30d21 0x11428a4439808a 0x11460228452888f)) (q (w 0x84a229c0450a25 0x135434842138956 0x83e107869088ab 0x1bea106c20d0d21) (w 0x114389445d808a 0x11a6022869a88bf 0x1bda23ac73b0d21 0x12ac3a2447b808a))) (q (q (w 0x122602286a8890f 0x1dd2249c7510d21 0x1143c944a1808a 0x130e3d18690897f) (w 0x1df2262c0450c1d 0x12ac3e744c7808a 0x134e26c86908993 0x1a9226ac69d0d21)) (q (w 0x1142ba44d7808a 0x136e022863489b3 0x18e2277c0450f09 0x187c34844ff808a) (w 0x1446022874e8a1b 0x1a42289c82b0d21 0x12ac3f645158fa6 0x8a602282288a33))))) (q (q (q (q (w 0x1a42200c4010d21 0x12ac3f4451b9052 0x149641c86908a3b 0x1622294c04510c1) (w 0x2204348452b808a 0x6e00d86908a5b 0x1a4229dc0450d55 0x12ac11b454590e2)) (q (w 0x158e37e8690846f 0x1a422bac79f0d21 0x11431745898b62 0x165602287e48b17) (w 0x1a422cfc83b0d21 0x21f434845b1917e 0x180e45a86908baf 0x1e32306c81f0d21))) (q (q (w 0x114464460f808a 0x18be46186908c3f 0xa8231ac6630d21 0x44c34842a1808a) (w 0x16662cc86908227 0x1a4231cc6e70d21 0x88c348463b8f3a 0xf2e02283ca8447)) (q (w 0x6aa1e6c0450799 0x11400e41ab808a 0x193e02288f2803b 0x1a42304c0450c11) (w 0x1140ef46638e2a 0xc1e022830683bf 0x10b22c6c0450b19 0x11447e442d808a)))) (q (q (q (w 0x165e25585968cef 0x1a4233dc9290d21 0x1142f9422f845e 0x1a0602286d88be7) (w 0xd32345c9230d21 0x1143d5434d808a 0x18602280608d37 0x1a42019c0330d21)) (q (w 0x1da4348462d8c5a 0x34e02280d28d3b 0x1a42352c8fb0d21 0x11435a46a99262) (w 0x12e02586908d57 0x5a144c0450511 0x12ac31b4017808a 0x111602284448c6f))) (q (q (w 0x1a42318c6310d21 0x227434846af8e0e 0x17de02285f68d67 0x3a1c4c0450711) (w 0xd64348400f808a 0x1886022862086b3 0x1b4a017c4ab005d 0x11408c46b5808a)) (q (w 0x11437641198956 0xeae25583aa8d73 0x1a4229cc5390d21 0x1e1c3484495892a) (w 0x195625586548d83 0x1a42364c0450ec1 0xb0434841bb8376 0x119623286908583)))))))) (q (q (q (q (q (q (q (w 0x1a42110c2210d21 0x1db434842d385a6 0x17ee02285fa8da3 0x143a1dac0450769) (w 0x5cc348450f808a 0x806022820082e7 0xbc2369c7e70d21 0xe4c34842f1808a)) (q (w 0x95612a86908727 0x1a42247c48f0d21 0xb5c34844d189a2 0x142e285869085af) (w 0x1a422c1c5830d21 0x814348456f8ade 0x112e2258690840b 0x19aa177c04505dd))) (q (q (w 0x12ac2e0466b808a 0x11425584128b83 0x12ae2cd86908827 0x14fa208c0450821) (w 0x1c143484045808a 0x106e20d86908a7f 0x1a421dbc3b70d21 0x12ec348405d80ba)) (q (w 0x92612486748977 0x1c42203c40711c5 0x314367459b8262 0x1a4613e8403018b) (w 0x17ea36ac29f0ec5 0x1f7c28246d984d6 0x10ec28e46e78d4e 0x1142376c301066a)))) (q (q (q (w 0x221237bc5bb0bea 0x1122002c005111a 0x8e438780a3011e 0x24c31a40a3878a) (w 0x8e629684290d16 0x6aa1e2c7ff0d51 0x189c22883c107ea 0x8b4109452d8bde)) (q (w 0xaec39e867e845b 0x1a2e13e86ce8cff 0xaee33f82bb0cd9 0x18f631e87e10c81) (w 0x2192320c4a91271 0xcd428e467f8ffe 0xe2c0b243018602 0x1bee15c88a48a3b))) (q (q (w 0x189c2da80f90b8e 0x90422240f983ba 0x3f409042418496 0xe6c36041218fee) (w 0x171e155890e888b 0x1b0619a8779083d 0x19603280f50255 0x7b237ec0a71151)) (q (w 0xc0a00cc0190366 0xcd418141b389c2 0x24c1d0888a8dff 0x3b434b861e8e03) (w 0x173411388cc81db 0xdba113c0690d2a 0xe5c181461f80d2 0x108443581088d2f))))) (q (q (q (q (w 0x1c1620a88ac8213 0x2a383c61f01b1 0x1ffc46d470b8dea 0x1c3e181870d84c6) (w 0x1414353878f0e9a 0x1dac387471189fa 0x13f4373829d0d4e 0xa40d7429d8e22)) (q (w 0x4e40b64029861e 0x1c1433588cb06fe 0xa4005870b0742 0xa6c293843f00aa) (w 0x64c0cb87070a62 0x1d343c78303031e 0x15627e86a70a0a 0x1242ec80290e15))) (q (q (w 0x1e3c3a6830300aa 0x63c0cb84fd0d4e 0x134c18140298a0a 0x123a024c4990902) (w 0x17202ac6a7032e 0x15435389030092 0x15619781288093 0x1d4a044c08907b1)) (q (w 0x1b2c339416d849e 0xc440058107008e 0x18d43aa83eb012e 0x64e48083a7053e) (w 0xbdc225877f0a15 0xc0c285801e835f 0x7c24c805c803f 0x17617b84d3035e)))) (q (q (q (w 0x13ac00d41938326 0x135419f8159035f 0x93e17b87e30622 0x142c00f839907cd) (w 0x54c31d8144803f 0x103c338429b85ee 0xaec0758069082e 0xac416581250cba)) (q (w 0xf7c1c582210d66 0x197c14d88850bae 0x6540c8819708ca 0x242d780410672) (w 0x7c2468177049e 0x1e2a020c05d05ee 0x81c0ea815b027e 0x19ec255844906b2))) (q (q (w 0x10400583a30da6 0xbdc00f848d049e 0x18d43a384288083 0x1b4c499405d8c06) (w 0x1740208193052a 0xbdc127801f091a 0x1061708668803f 0x6aa02ec7210d05)) (q (w 0xf7418c83ef099e 0x1a5437c85ef08a2 0x1942075c42b0aca 0x128432141258806) (w 0xf3c1cf419183a6 0x13620c9c5d309b2 0x1ab4274874306d2 0x14ea0d5c5670bb6)))))) (q (q (q (q (q (w 0x81e1cf84e9036e 0x88603288d30721 0x14ec24485510706 0xe0c3e4429589fe) (w 0x2dc1bc837d0a82 0xa6e27f845f0ba2 0x19a432880af02d9 0x224c3ea416d8a5e)) (q (w 0x1c342b686508563 0x13f437383030d6e 0x93c32686690a5e 0x1cfc01283e90772) (w 0xb8c32f81470042 0x13541f18448804b 0x122a15dc01f05ee 0x65c08387dd10ee))) (q (q (w 0x46a083c00b0db6 0xe84445829d014a 0x1a9c27e8107020a 0x940ad81690576) (w 0x14bc0a382e30cbe 0xa8a012c64d0cd2 0x190c0ec82a50052 0xa7433e846901da)) (q (w 0x1bc16d86510d56 0x1c1432f80a50182 0x1d341718329084a 0x2c08286f5125a) (w 0x193433485310f52 0xa638384fd0d4e 0x13f401483a1020d 0x69c1e040298d4e)))) (q (q (q (w 0x16d42f786c3114a 0x10b42b286950abe 0x23c4358806910e6 0x197c15282c90cb6) (w 0x19f434482e30546 0x11c111410785b6 0x2c4818049020e 0xa429f83a3053e)) (q (w 0x11e188833e8053 0x130a012c0250052 0x134c00241078932 0xb8c14182f70932) (w 0x12432689030016 0x1a9c4808025041e 0x93c0108046800b 0x24043538005004b))) (q (q (w 0x19f4478834c800b 0x11e15282bf0592 0x19a402380330225 0x11e061865105c2) (w 0x12617080fb06dd 0xbec1ee83ad0819 0xc2c2e482890856 0x1a43518217062e)) (q (w 0x173c2f782e30cbe 0x15942b486950e06 0xcb402386930092 0x1a241e480c3094a) (w 0x94346800d000a 0xfb42158680801b 0x1ed43588680808f 0x1a4c1f6868907c2))))) (q (q (q (q (w 0xe2c3f18005008e 0xcb4188800d07d6 0xcc012868d0d12 0x44c1ee8692801b) (w 0x3b434a82a50bde 0x100c334865101f6 0x197c344867d07da 0x155422340478066)) (q (w 0x12634987d90256 0x454112834f0ae1 0x1be42af87d90092 0x1a4c3b781610aca) (w 0x1a542da83bd0cb6 0x1240d482e90256 0x4ac34a85b5077a 0x41406c404985d2))) (q (q (w 0x456128866881f7 0x14442a880ab058a 0x41433a80e709fe 0xbd208dc0fd0cb6) (w 0xad429b84cb095a 0x1b2c2128693006e 0x1ffc08d83350212 0x241f3875507da)) (q (w 0x19d404c80970122 0x194407e865b020a 0x139416b403781f6 0xdc34180ad0a22) (w 0xde32880e701f6 0x14a44608161108d 0x16f42a985f70d86 0xca4172835e81f7)))) (q (q (q (w 0x17e41e089150d96 0xb7433e824901f6 0x1f405580a90cd2 0x41433a809901ce) (w 0x110a07dc0fd0cb6 0x109448a84310baa 0xe0c1c085ef0782 0x3ec09484c50d2a)) (q (w 0xf9c3aa830507da 0x1f434684a507d6 0x196c04c809101ce 0x4d439940fb81fa) (w 0x16a4309826d04ce 0x231c0fc85650f02 0x197c17286690156 0x14c423b84350952))) (q (q (w 0x209408a411b8a66 0x45633a865b058a 0xf0401b811b05ad 0x196c33a80cd01f6) (w 0x41408a86950bde 0xf9c1f680fd01ce 0x9242fd40378132 0x9241a640fb8cfa)) (q (w 0x46e16f81158cfa 0x15443cb821b0d05 0xb7c33e85c70b5a 0x244073811b0ca2) (w 0x129c07e865b0132 0x19a4082867503f2 0x154403482c4826b 0x1a3448688c10b5a))))))) (q (q (q (q (q (q (w 0x196c33a80e705ae 0x197c07e81050492 0x15440e282c482b7 0x19d427f816f0c12) (w 0xf9a0b4c2490cb6 0x13943418037024a 0x11204cc0990122 0x71c16281c90396)) (q (w 0x39c06c809902d2 0x414124865b0cea 0x197c0ad80fd0cfa 0x58448282c4808b) (w 0x5bc2a881f5033e 0x1444307860901f6 0x92432d867509fe 0xb5c2524099894e))) (q (q (w 0x5be172813482b7 0x24e20adc15b0d32 0x13fc2a882c500d2 0x56c32d81050cea) (w 0x25c16b83a701fa 0x716092844a834f 0x69c2748683006e 0xde16e86690122)) (q (w 0x129c0b781230cbd 0xb74334803709ce 0x183a01bc10501ce 0x19d428880fb047a) (w 0x100c22540fb8492 0x194407d84e90d06 0x19a416b8115074e 0xdc02282e5026a)))) (q (q (q (w 0x41404b809101ce 0xd0201bc0fd02b6 0x1d74211804585ee 0xdc00483a5045e) (w 0x25e063888a8123 0x139407dc6830742 0xdc00486690122 0x11d43ae80448123)) (q (w 0x139c34183a50472 0x24048823b09d2 0x5840434045806e 0x16f42a986c3114a) (w 0x139407d86688123 0x3ee01b800909ce 0x19a427486d50d05 0xe9422482f705c2))) (q (q (w 0x2400380fb05f2 0x1aa2022c045006e 0xf0c1e240fb87fe 0x1d7431a809305ea) (w 0x4161d28037083e 0x1d2435a81b70781 0x107c2128045015e 0x41434183a5006e)) (q (w 0x342057c0d90cd2 0x6d40a2405b80b6 0x1cc05080e502d6 0x190c098802d00f2) (w 0x74c3fb809f00b6 0x15441bf83ef00ae 0x162c244845f0a22 0x19d4212804509fe))))) (q (q (q (q (w 0x20ca02bc40501b2 0x113427b405b86da 0xbc433e828509a2 0x19d4212865b03a6) (w 0x1e9c33e4073880a 0x39403cc263050a 0x27c0988693005a 0x16d4039891f0fee)) (q (w 0x101433a841f0d2a 0x1ce1d280370eba 0xb407285bd00f1 0x27c09885f90d26) (w 0x74c228891f0fee 0x1094039879700b6 0x2ec02b84050cea 0x1d7420f81050d06))) (q (q (w 0x190a02bc3a5006e 0x2bc05d8057031a 0xe9401b841f084a 0x15e33481050d06) (w 0x114c31384bb09ad 0x19f417a82ad0996 0x11416e820d045e 0x19d447b8693074a)) (q (w 0xdc20f842502ca 0x15e1d28057041a 0x15c00382f90a7d 0x243b18009074a) (w 0x14ea02bc3a5006e 0x1d2402dc11906d6 0x1944056821108be 0x9f419140738d06)))) (q (q (q (w 0x247c098811f087a 0x16a418e85c70cb6 0x12a403484ef09b2 0x11401b82e50cbe) (w 0x2443d808d03de 0x129c33a809b000e 0xb7433e81ff00ae 0x107c212869a80f3)) (q (w 0x2142050c64303a6 0xc1c0c681e103c6 0x2ec02f82ad0f5e 0x247c09986930cfa) (w 0x1c321872b0142 0x19a433a8045006e 0x2862c2865a80bf 0x48405040af8262))) (q (q (w 0x7bc05780dd005a 0x1c004887b011a 0x1a4c2038874815f 0xdc02f80bb015e) (w 0x1c004887b011a 0x8b433486750136 0x84c11582190282 0x2ec466405f80ae)) (q (w 0x2be25484ff0aa2 0x1e402f40d18cbe 0xc8442b405f8d06 0x26c01b84f509ee) (w 0x1e602b82130456 0x1e206ec7490781 0x154447540e585ca 0x39432f84a90dba)))))) (q (q (q (q (q (w 0x17c328807905ba 0x15c25380450d06 0x39601b870080f3 0x1e2082c0371115) (w 0x2443d80371116 0x34203cc09b000e 0x1a0c1048669008a 0x346072807905c6)) (q (w 0x51432884050055 0x148c034849b0752 0x197c03086430532 0x13f416d867d05c6) (w 0x19a4194876301a2 0x80c3ae8423084a 0x26c03c872f0412 0x1c0f7808d10f6))) (q (q (w 0x15c02280370012 0x101401683268057 0xdfc18285ef01ba 0x20cc20886eb0d2a) (w 0xb8403486690176 0x1a0c21280610c86 0x21d43a6853100c3 0xb8c32f872f09fa)) (q (w 0xdc2118329026e 0x1c014808d80ae 0x2212068c02b026e 0xca423f86eb060a) (w 0xdc00384210a42 0x37633480bb0cbe 0x105434185610be5 0xb8433480bb01ba)))) (q (q (q (w 0xe841ce86830606 0xb8c298804501a2 0x13f409b80370e9a 0x12a41b740d180ae) (w 0x2660e9809881bb 0x18ca08ac1d30091 0x8c4109411f8156 0x47a03cc05700f2)) (q (w 0x304456411f84d6 0xca403083028243 0x1cbc3ae84230786 0x2443d80371116) (w 0x12a4015809b000e 0x2ba015c2e30cbe 0xb843348045011a 0x18634182e30cbe))) (q (q (w 0x1bb4046c89f08d9 0x4dc27e8147060a 0xe740578517023a 0x1a0c05d80610716) (w 0xb843348057008a 0x1a4151817701ba 0xdc01582e30cbe 0x294014801c80c3)) (q (w 0x1841d0888b0ec6 0x1c01582e30cbe 0xa602280370012 0x41434180bb0081) (w 0xdbc022801d014a 0x34411b841e8057 0xdc01480570056 0x194407680408057))))) (q (q (q (q (w 0x197c3768303005e 0xb0c33e814505c6 0x4dc27e82bf058e 0xe8401482a500ae) (w 0x102014c02b073a 0xb8c32f8683015e 0x114014802b0742 0x19f402f80728053)) (q (w 0x11403c82dd01ca 0xae02b8029094e 0x16a017c4a90485 0x81c0d586c506da) (w 0x2b433e82dd0cd2 0x1a0c32880730e92 0x1444009845e8083 0x94c009c15f003a))) (q (q (w 0x1f426d84bf0a9a 0x19d40fc8045094e 0x1a0c05d80570052 0xc041ce830280b7) (w 0x51202fc7f7083e 0x13cc11a843f09c6 0xbfc23884fb090e 0x129402b803700be)) (q (w 0x1ddc36f85c680bf 0x196c422805e80c3 0xfb416f867d00c2 0xa433a81f9094e) (w 0x197c34180bb00ae 0x1d6c1ed405f8952 0x2ec103836906da 0x129c020868300be)))) (q (q (q (w 0x16c02280570052 0x764027827280b7 0x5c098802d0c52 0x197c0378069063a) (w 0x19f405f8009000e 0x1442cd400785ba 0x1c1818069063a 0x274172839d0cbe)) (q (w 0xbc26c8099013e 0x16c33482dd017e 0x11401b807d0082 0xac02b8029094e) (w 0xdc0048096800f 0x107a00bc0070742 0x196c13186170fee 0x194405588c7097e))) (q (q (w 0x19a40fc84ff0aa2 0x2640918938805b 0xb432c809f03a6 0x11401b807d002e) (w 0x15c01484a70cea 0x5e00383a10056 0xf92015c1d30235 0xac3fb830d07fe)) (q (w 0x48406386510cd2 0x197c20f875d1116 0x1c1d080170952 0x1e01480370012) (w 0x5e21586f70f4d 0x19f415682e10ce9 0xe1c3d9402985ba 0x16c2015c4e70cea)))))))))) (q (q (q (w 0x1b2016c56308c6 0x1492017c6b90a66 0x1a4c01786830806 0xb9433a865f005a) (w 0x1a2413e826105c2 0xb7433e820d000e 0xa4349402f817e 0x154c0fd82928053)) (q (w 0x141c26385f90762 0x1a4c014842b07ba 0x1f4170867502ca 0x83411d80070d12) (w 0x14941f6864d0746 0x205401682608053 0x1a4c0b281bb012a 0x17bc1e083dd084a))) (q (q (w 0x1a0c3a4875f0d2a 0x83401786510052 0x1472014c0070d12 0x2484149807503de) (w 0x1ed415283ed0cea 0x1a4c1f08113040a 0x1a2421286b10856 0x159c2ed85650b52)) (q (w 0xe2c08581fc805f 0xbcc0b2821d02ba 0x19f40ce81ef114a 0xa140a288910aba) (w 0x5cc2cc88ed04c6 0x16d42b3854d0176 0x1bc7970d2a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4206339583997645340719),(1,27202970889757340920266758),(2,119861197365371),(3,1794195),(6,981902928817217650),(7,6491079259499060065926141603659786),(9,302093036955860858568855175186),(11,4612095889978306289720),(12,34563984847754646280370220166768894092),(13,1099007516862759026),(14,67078128525334),(15,129207045898354),(17,14564253847),(18,129207045775474),(20,100615179878426),(21,8043618148893732560918),(22,1139511872741236850),(23,86748470851227271299522586),(24,4381495708741934918596408827347078),(25,121510666362994),(27,42041216746016463043190636899350036498),(32,963853891329245299),(35,65894464024304765183049842),(36,623968932408279615214501183502),(37,995412628188094578),(41,76472122120488911333630093),(42,4501275802401184628758),(43,14698045554),(46,14362828919),(50,19193880587),(53,549500183609303066),(56,2141111125762285635662218743189460865559904282),(58,1540279456911474743),(63,562999986569568278),(64,37783285790013895976951867),(66,100065759207481),(67,52174673570798058536599606361535627304),(68,465525885947263642410482176467681119649798),(70,116561924374694),(72,8782585450207543132351165773479978),(80,702630265306365974),(81,1103506163989913714),(87,549504031564161071),(90,93696104843580763359461395),(98,972895729361543321),(99,118209782145162),(105,1072108970798171903644198690838),(106,1504330924509675534),(107,65590719657141344337510539),(108,1523835),(109,15385147570105457541179),(112,12765696396991528583227),(117,7545766987924404587965954159992884),(124,560806111739330409044261174512556693659695),(125,8080642294766592663666),(127,139103992987762),(131,1139539913106628722),(132,8117553791813754781834),(134,3383607),(137,139102986403954),(138,623978000606377387237992570894),(140,36876480744827486386831382),(143,4612203968122623287321),(145,67078128525338),(146,14564384792),(151,856757880895147315218327724051),(158,222104838832168),(161,139103925928117),(166,8276139231400154659469378485387314),(168,13288939566),(169,15168102569),(170,127558516924591),(171,124258304254087),(177,8117553796211801292946),(178,139102315233394),(179,128654806835287),(180,475425195892131760848375242778),(182,55011733156657372693200946),(184,139100906021032),(186,2535593389066406164736285002391578),(198,6174195729),(200,102265051545688),(201,130576975575707475910459406),(204,8707921672960638042284),(214,86745039779332164417937434),(215,8671019177616044638322),(216,1058470170803470504),(217,134703866249397),(219,13023932801823774793783),(220,14429790361),(221,139102986281074),(222,1135035759159369752),(223,100955858448327422346133521),(226,986406525961388056),(233,12483526683),(235,224306345377817),(239,292766964282376209),(242,1918682085339255078928),(244,869295894763380881),(245,427414925912373997432589333134469683879982),(248,11585118260682304167978),(249,916113412504581402556717522997),(251,128655411290235),(256,224323995410520),(258,139102986633330),(261,8560262133286075433112),(266,819754100241612915),(271,105562780344367),(272,10551956494959820333079),(274,114859759342613975515275317),(275,15237983500608484229167),(276,7707625171273899948503019140251720),(279,1017933924591100018),(281,139102986633397),(284,8338914727845095194738),(288,36876296074706621500284951),(289,1499182),(292,105565599793213),(294,6491138631658601492537318637396009),(296,1499151),(298,1058470170803372146),(299,1139521219059875993),(314,139102717927605),(315,183623811121199),(316,37782289503680687361048602),(319,777463221299307890986755350554),(324,23623065677),(326,120960977133715),(330,36876591425293577978568727),(333,2474746158743408354146031400763402),(335,120410953375858),(336,4353913519544891490351),(343,37783285789990254262239274),(344,118210990227606),(348,1842040971433844776),(350,37478951172067865624117276),(352,8670960626972531286130),(354,157234122432526),(358,1135026965348057115),(359,134155586912370),(361,1139531664151781490),(363,129203019341938),(364,11585037213481465954351),(374,11806479192865622130736),(375,96722773211589328304087096),(376,10588845465213088276506),(377,175926222979120),(378,134154512908402),(379,15772442738),(384,8670960626972396986483),(387,64877025107990),(393,164378196393990),(397,8043645190834743615543),(398,15975745138133146394638),(399,52178486683627208446127590441239322671),(402,70427603630808318149271692),(405,3357685765020355543055),(414,3283862732437419278342),(415,129205905178738),(421,126035018114760275527311386),(422,292766964819116057),(427,4058499894839557144590),(428,129208186880114),(429,10588931046252271378454),(432,4706053855020639513415508895776790),(434,15705333875),(439,1531950),(442,1504261105521393734),(451,14631256091),(452,36876480744811541320515610),(454,104576326562183575138156550),(455,104576584920183399508426811),(456,213311497658440),(457,4612199478817049763854),(458,34457559077345613054541842),(460,118211795902578),(461,120410819158130),(463,23623041104),(465,118211661160562),(468,4353724365611158675470),(469,981900729592725619),(471,409872651033993230),(474,37783433354950488493613104),(475,139100570329202),(479,102262299353139),(480,23623073880),(485,495446542653251643),(486,50033684881430),(490,1711436585662898236),(491,12618090910408166268998),(494,193522435842136),(496,16980549746),(508,3283907800872843280408),(510,119311441690777),(512,986407080079966322),(514,14564294809),(519,4501419935184130883598),(520,986403774497685518),(521,8043311904122695516240),(525,995415928601813106),(532,1017933926738837618),(535,224308761436232),(539,139103053766856),(540,14020088513050675347548),(546,124259512524914),(547,14020088513050138345532),(548,124258908258418),(549,986407080079573106),(552,23623073872),(554,16443416690),(558,14020088509752073224252),(559,549504033107394574),(564,292764765326065678),(565,8560307182478703534254),(573,4353827965996787875862),(574,8377179926118172841947374037721130),(577,1062978719373934731),(579,1135034663943438451),(580,549504033107968088),(582,129207784546474),(585,1017933926604423282),(586,972894631594877042),(590,1058458625931321514),(594,1917039),(595,12483256435),(599,4612203982416341590030),(602,3948044635120968810538),(606,1053959972763656298),(608,1099003118145429714),(612,8043753311868605218931),(614,121510666248348),(619,227057339383918),(620,237502699847790),(621,230905630081134),(625,1139539913106366621),(630,15168356521),(631,228706606825582),(638,16912441459),(639,235303676592238),(642,15704481907),(645,129207180558450),(646,124259646742642),(647,531485235276636174),(648,549504033107427350),(649,129207046316146),(650,129758144315506),(651,4058495388490882269198),(652,981903480452620403),(653,1139531116812361842),(655,15237560077027937501226),(660,1441187618846318617),(661,33247858386374253621886990),(662,1020100375804544333500784377881),(666,15167987758),(668,986406526162886770),(669,549504033107935312),(670,213856219643910),(672,216055242899462),(673,213308745809960),(674,124257364779122),(675,222652312666118),(676,224851335921670),(677,224853617901608),(678,3449143),(679,3481903),(680,3514655),(681,3547451),(683,3449113),(684,3514649),(685,3547417),(686,391843957598208026),(693,134154848501913),(695,73753035258635561605455986),(696,4021867631414115401768),(697,166077403401581804119728164995039771049990),(698,1058473470143823986),(699,61479310125936249069473611737521815592),(700,1139538262765396152),(701,3186983),(703,15168250022),(704,3350823),(705,968389382297419890),(706,562982392370012182),(707,3350827),(708,986407080079450226),(709,549504033107968080),(710,33247858386374253621854222),(712,3547439),(714,50582903799830),(715,8670987648570161209459),(718,1135035761172635702),(719,139104060145778),(720,224854087524358),(722,3547447),(723,3383611),(724,3416379),(727,129207784136843),(729,4611978784842518511658),(732,2629943),(734,3547457),(735,222656742391880),(736,950359589014364275),(737,563014831990071384),(738,563014831990071376),(742,3383631),(743,3481935),(744,3514703),(747,8338874179505261527154),(749,3449175),(750,3514711),(752,11585037196439035723823),(753,2842945),(754,9298217483321491423404),(756,3514715),(758,1139539913509036205),(762,3514721),(763,1441187618846343197),(765,4501537039218662408248),(767,224306345467980),(768,213858971246598),(770,4612217503660919709744),(774,1139540462795292786),(775,36876591425276533602140186),(776,3383667),(777,3416435),(778,3449203),(782,1058458625931436205),(783,1531919),(784,1860051525008474171),(785,284752808613717738307371589654),(786,1139544861848600780),(789,1842129483595890698),(790,68312278770055771986509938),(791,1049459124130234482),(792,9335070434673949311090),(794,986406526230118514),(795,70730241085215083955568755),(796,1139514072167063666),(797,124257096343666),(798,104580127014830262679388176),(799,4381532833944873261639934736416782),(800,1581167),(802,1135026962529230864),(805,117659959230487),(807,4501537039220407377946),(810,8080637785666051260531),(817,124806247628911),(819,1425423),(823,963872585039945786),(827,4243246565901516333082),(831,7933045819779256090770),(832,4501419935184533995594),(834,1135024766056366199),(835,138554170359931),(837,127557778727065),(839,10552672637127211581454),(840,14429905049),(842,3383583),(843,986406530055766216),(844,1425519),(846,1053963273782337650),(847,3383599),(848,36876591425279282381250608),(849,183623408468015),(850,1139539909952118898),(851,14630740083),(852,8080646800016024371314),(854,3547423),(855,139103791939698),(856,14631010397),(857,118760209293426),(858,542264285352588762849248731158),(861,157236270161934),(862,11342766134),(863,11142315338119512449038),(864,581898317464849823625718743178),(865,175926223011888),(867,7969961829223347151000),(868,48383880544270),(869,1139531116342493384),(870,118211594346631),(871,127557778735257),(872,1139531664084762738),(873,1017931725836279922),(875,3383643),(876,36876591425279282448359449),(879,2580767),(880,118761685459079),(881,102814874558598),(882,3099395317540793450536),(883,1139523418216947827),(884,1062978718434410635),(885,495436645638987798),(886,9335110967620351402099),(887,396364600662482970),(888,1179729),(889,16375947417),(892,3416445),(893,15090877872899011051560),(894,224851805790218),(895,1058466323184050376),(897,3416411),(900,12214788183),(907,1139539913106604205),(908,20273120544809028702647381591798988826),(909,97020798561116511823216690),(910,37783433390979285512585272),(912,12550332503),(913,1918659564040838266886),(914,32340684347767820887670790),(916,91277958146518317667762190),(920,139104060407989),(921,11585073225236054728730),(922,7986667578),(924,124259243778183),(932,14362542169),(933,414379548592275504),(934,1139539913039519898),(939,120409073868934),(942,120410617782426),(943,157236001456153),(947,139104597278893),(949,139102919499964),(951,1441220604597829661),(952,73752592532275843088703636),(953,157236270161942),(957,1558314196654440474),(959,1139539913509396685),(960,4353683833214512349206),(961,1396163716999209010),(964,4501419935184130883606),(967,1139531116678127770),(970,118761685926023),(971,157236001693722),(973,139103859089627),(979,1441220604597854264),(980,1058466323049701515),(982,193519952724033),(983,292766964349321230),(987,1135036313882042570),(989,4021867635813772754988),(992,1139539363350806728),(993,120960977616923),(995,1139540462795325640),(997,139103053611165),(998,1139540461520126109),(1000,15168364745),(1003,1139531664017686696),(1005,981884784526180375),(1006,1058466873409495179),(1009,118761685434503),(1015,120960977158219),(1019,121510733349021),(1020,1044959370579132584),(1021,14430052502),(1022,127558517194926),(1023,14564384972),(1024,71032730754029767500349595),(1025,118761685704839),(1027,1044953875235782839),(1028,127557845917849),(1030,1441220604597854256),(1031,828762947891413043),(1032,139103791669429),(1033,1139539913106481325),(1034,12416639148),(1035,14497013929),(1042,157233853972505),(1043,130306826453197),(1048,986399382491603098),(1049,157236001693710),(1050,4317051572538923614260),(1056,896305464738879200474060775435),(1058,14496899225),(1060,16376062121),(1061,12618090910408166268950),(1062,139102717935797),(1065,14497095849),(1068,128655075172406),(1069,1747432393037717551),(1071,222657211752454),(1073,1819489987075645487),(1074,7969961829223346929810),(1076,7084401006901038776476),(1077,120960977551507),(1078,139102986313901),(1079,1058466873409249419),(1084,916149680279169841431958741047),(1085,98416425255046),(1090,1017922379652120710),(1091,124259243704455),(1092,138554371711148),(1094,118211728736455),(1095,9335151499467107565724),(1101,1139544861982810317),(1103,15638102220),(1105,1581110),(1106,175926223011896),(1107,1135036313881641130),(1111,139103053717688),(1112,1139544859096883372),(1113,11437499272096421175318),(1126,19193520150),(1127,222659493994568),(1128,1058470171944280203),(1129,213858702778378),(1131,11843327642267988451354),(1134,2176950012070290743302),(1138,13490380953),(1139,157236270161967),(1140,1098999819476074648),(1141,157236001628185),(1142,139102717911193),(1143,16376070313),(1144,14631010331),(1148,127557778587783),(1151,16913350779),(1152,15705260155),(1153,16913219707),(1156,1058470170803527819),(1158,128655343083563),(1162,16912711773),(1164,4243161012903638163478),(1168,14631256187),(1173,1053963273782313099),(1175,990912328639283339),(1180,1581102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2559922,get4 s2559922 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2559922 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x186c24b813b01d5 0x8a42df84790c16 0x240c3bd8511068a 0xfc41f780370d26) (w 0xf042ca83ed0e92 0x1c0c37c85ef005e 0x1a243cb85650d2a 0xbe34180bb09d2)) (q (w 0xa4334800700fa 0x1160028920806f 0xe52027c0c107cd 0x1e242ca85650696) (w 0xfd41fb842b0252 0x3040b286510d26 0xfb41f380a50126 0xe8c1e4868900fa))) (q (q (w 0x16e0038037008a 0xa94168834d0cf9 0xf7421286930226 0x1a5432d85ef0782) (w 0x17e0558129079a 0x17c3288403009d 0x19a401b83a300b6 0xa600386890052)) (q (w 0x16f4452826311dd 0x1ac433e83c10bf2 0xa941648171057e 0x1e0c341403787c2) (w 0x160c131866903de 0xeec457804b02ca 0x148c1ae888f099a 0xf042fc85a507c2)))) (q (q (q (w 0x12e01b8113084a 0x16e205803300b9 0x1a9440a825702d9 0x122415e8901043a) (w 0xbcc0ee88a503b6 0xb6c318867d0cc6 0xb8c32f80330d06 0x18e43e5826300b6)) (q (w 0x16f4025810f0882 0x44c21283c10bf2 0x102c1458693006e 0x1a6439085c2806f) (w 0x89a025c0370d06 0x197c2058047065a 0xbdc34682db05c2 0xcb428a868c80b7))) (q (q (w 0x11c113405d8652 0x124402e865f05b6 0x242434640618816 0x10e2036c329065a) (w 0xe2c16784cb00c2 0x34005806d0d02 0x102c02d86d305c2 0x1be42f7842b0a02)) (q (w 0x12c01b83dd0be2 0xde171865f0952 0x1184105404b87da 0xbdc0cd405b827e) (w 0xa9417182a300b6 0x1a4c265842b0e3a 0x11240b282f50012 0x19a4363886504d6))))) (q (q (q (q (w 0x1432882db0cfa 0x1e5437183e50816 0x3e40c3400985c2 0x229417983750342) (w 0x116c2de85cf096a 0x17f42f585e70dae 0x75c2df840d0b0e 0xc0c3468343065a)) (q (w 0xfa4182830d003e 0x9ac1fb83f507da 0x2c01a80cb0856 0x19a41cc83a30716) (w 0xfb401982050d26 0x102c3a4800505c2 0xa2c16d867d0ca2 0x162058749001a))) (q (q (w 0x19fa02dc7570c69 0x18d43ae80c90186 0xf02030c007053e 0x155c2f780cf0222) (w 0xd3441285670d2a 0x1942036c26b0156 0x40c32d806d0a72 0xb6c33e806101ce)) (q (w 0xb84334858907da 0xc14375836e80c3 0x129406583fd07ca 0x2943d4832905c2) (w 0x16c00584230eba 0x1c14f80610eae 0x10ac30f863e80b7 0xcc02282050d26)))) (q (q (q (w 0x7c346832d094a 0x1a24025805b0d12 0xb6c023404b80b6 0x1032023c2e300b6) (w 0x8a41d6849100ba 0xa24228838307f2 0x1a5438186f90bde 0xf2406688cd0aca)) (q (w 0xa202ec42b014a 0x14065800911e2 0xcc102869300ba 0x11c0068037008a) (w 0x1a2402582e30cbe 0x2d2002c2e100b6 0xa3c0e6400989d2 0x7e428f400d8d86))) (q (q (w 0x229433a88590b6a 0xdac1ed40298bf6 0x1160808830806f 0x2102023c1d302d1) (w 0xf4149404b8662 0x9c005403d8522 0x4c406f80e3013e 0x183c11e851080b7)) (q (w 0x18646b86c280bb 0x1b613580ab0055 0x16940c2824d0ae5 0x13641c4850f0b6a) (w 0x139c25286a10c42 0x5f401440738d1a 0x129c34680730552 0x2dc34484e70476)))))) (q (q (q (q (q (w 0xa633a83870056 0xdc42a482790299 0x440fc84e700ca 0x67c09480b10256) (w 0x16ac30a8689094e 0x169c2da88a504ca 0x18439985ad0aa2 0x1961c386750cee)) (q (w 0x150c0f2805911a5 0x724134826500ca 0x16d40958129114a 0x1842d685a70aa2) (w 0xe1c33a86770e66 0x16402d864280cb 0x2944698403006a 0x4ac3cb81290d06))) (q (q (w 0x1594309857680b3 0x98c134854300b2 0xe1c0fc84e7094e 0xaa4153806d0ca2) (w 0x19415682e90492 0x175a02cc67508ee 0x654241407385ee 0x1f61df866880f3)) (q (w 0x1e02035c0f700d5 0x10ac34940938156 0xd1c2c540958d12 0x13fc2e8838106f2) (w 0x4ac033838c812f 0x1ebc0d484468133 0x16d411282b9027a 0x4b42b286f90d2a)))) (q (q (q (w 0x27606a86888137 0x26628882210131 0x26204fc53d0721 0x13fc2f485510706) (w 0x564443409989ce 0x2fe17b87f8816b 0x18f2060c40311d9 0xcdc41840c38c8a)) (q (w 0xe8407e841c8193 0x33e1dd8302819b 0xa8a062c27d0189 0xe0c41a40d1842a) (w 0x170c1ea8175044a 0x193c156842b0b8a 0x135c2da84ef0df2 0x37600e893881ab))) (q (q (w 0x37e16f88cd0cbd 0x4a071c0f10a21 0x1e5c459825301de 0x8143cd86ae8027) (w 0x3ae15686d881cb 0x17bc294854b0401 0x1a540ed81dd0b6a 0x2b403488eb0f5e)) (q (w 0x10941e040ed855a 0x117c2ee803681e3 0xe7a01bc53b09fe 0xd6c0db812d06da) (w 0xe41a4808881f3 0x12242ee8317002a 0x13fc08c851108be 0x19d200ac6a70826))))) (q (q (q (q (w 0x3d4007403981da 0x1ab42ad826b0ebe 0x177c330866d0b7a 0x226056884b1232) (w 0x15642a885b5001d 0x1e042d1810d01e6 0x19c413581f91166 0x2b404486790cca)) (q (w 0x2262e18652801f 0x11ea056c2eb03d5 0xd6c096836d06e6 0x1c00540ed8a66) (w 0x3f605d891881eb 0x40e26c831d0cbd 0x16d430280ad0f4d 0x2b627785a909ae))) (q (q (w 0x36e15680db0ac9 0x1a0a082c1db0121 0x42e05280bb003e 0x1142086c1230485) (w 0x802087c3810866 0x9bc2a5811183ae 0x218c2c64119821e 0x46e138826f029e)) (q (w 0x17d4087833d0401 0x15f408d87a70b76 0x2a437e85410a8e 0xc4c0c4411b855a) (w 0x17441f681be823b 0x136427f853b0d5a 0xe0c18483768243 0x17f42a388cf00ce)))) (q (q (q (w 0xe2c19484b908b2 0x11dc212841f0842 0x68c1c187ba8253 0x11741da84510766) (w 0xa4408781290e96 0x173430886f90bea 0x39c07980ef0b4e 0x1842da85b70b76)) (q (w 0x7e42848477101a 0x1b044184061855a 0x43c2ff412990de 0x144403385ef0b42) (w 0x140c22f803709ae 0xd642d7862e806f 0x94214825f10f6 0x1ca099c2f7003e))) (q (q (w 0xbdc249839b05ae 0x107c064869680e7 0x4643d341358202 0x80209bc5b50bde) (w 0xe14090413b8bfe 0x17fc2df809a8243 0x26e1e983ef089e 0x3a4155805d0bed)) (q (w 0x15202ec4d70b6a 0xbc202ac17701ce 0x74c0b182c5084a 0x3a603480070cb6) (w 0x1ad209fc0b70259 0x4120a0c51101ce 0x1a4c4868605055a 0x27a082c4d90cea))))))) (q (q (q (q (q (q (w 0x143c1eb8063062e 0x14ec24484ff0bba 0x27e19a86ca80c7 0xc0a0a6c2f10255) (w 0x139c334415b89ba 0x1a41c386c882bb 0x19a4273853a82bf 0x1a241c3809882c7)) (q (w 0xa943e682488133 0x1b94213840e82d3 0x1b0c14981610962 0x16d42948169114a) (w 0x126c2b286950b52 0xe041c188e7033a 0x19d40a2865100d2 0x58634480d9070e))) (q (q (w 0x11c406c8387021a 0xb620b5c65f08e6 0x15941d785a90962 0x1a3403488e7065a) (w 0xe1c086816d8cea 0x314172865f02d6 0x1a2404c866904ea 0x239c33a416b81b2)) (q (w 0x5be27284ff0aa2 0xb9404cc0990cd1 0x364344816f0cbe 0x5ae0b5816f8d06) (w 0x12642f780f10a41 0x434095816d0d2a 0x1a2403483870606 0x13ac1f6847101b2)))) (q (q (q (w 0x5ac172865f07f6 0x1a22078c0d90132 0x197c33a84e500c6 0x2e4059866905ca) (w 0x1a0c27280150176 0x3640b583ed01e2 0x1a240b0816c802b 0x197c1c3810d00c7)) (q (w 0x31428c80d905ca 0x5427984df102e 0xa4a059c0d90132 0x16a401180c5901e) (w 0x12642b2846d02d2 0x5b447386bd04f6 0xe1c33a830300c6 0x1a24408823b01b2))) (q (q (w 0x197c06c8387021a 0xffc1fd801505ca 0x36404c80b30806 0x96c27b401582de) (w 0xc1426483e909ba 0x239c2b485cf06f6 0x197c34480690cea 0xfb40af406385ca)) (q (w 0x18e03182e50cbe 0x174429d83d104ed 0x139427f8551119a 0x36403182430d06) (w 0x1f2c271802880c7 0x211412482eb028a 0x19dc27386a10182 0x19d4334806d0ca2))))) (q (q (q (q (w 0x18c28c80d9070e 0xfb40b14029802a 0x5403180d90052 0xe3c195850e8053) (w 0x17742a88665025e 0x1b627284ff0bd2 0x19d403683870f2d 0xfc41f784ff0aa2)) (q (w 0xa434184e50a76 0x5606c801500c6 0xab41728667095d 0xa634486930cea) (w 0x19d433482ad0ced 0x5401483870d26 0x4083868c802b 0xb94102865f0ffe))) (q (q (w 0xeda000c23b0066 0x6ec169814504f6 0x1a0c1e584250d62 0x634486750002) (w 0xfb4201805f0ca1 0x38a014c033040a 0x1a0c01780bb09d2 0x19d407b80d90052)) (q (w 0x600086690d12 0xb9432f80690725 0x434486750d26 0x178c3d34029802a) (w 0x1dcc1b382450ef6 0x1a4c06a81ad0d76 0x19a4344867501ee 0x17e033813e805f)))) (q (q (q (w 0x171400b824500fd 0xbc33a86690d26 0x5434480d90002 0x56447c40018052) (w 0xc141f68806802b 0x174c2fc82770f5a 0xa643681ec802f 0x2c0a2833b0e2d)) (q (w 0xbe003880304ea 0x1ffc27584991135 0x11c42398437005e 0x96c158843680c7) (w 0x205c27d802f04b2 0xcd40298362805f 0xffc3ff84370932 0x20441bf86f1005e))) (q (q (w 0x1fec3a68302805f 0x233409580a501ce 0x104400b83970d5a 0xb9432f8069005e) (w 0x5e00080630002 0x4d402681390649 0xb9405a80290016 0xdfc3788007086e)) (q (w 0x1f041b281530d22 0x1c2017c471086e 0x74c09c8043007e 0x2c19b81350842) (w 0x197c05a8029121a 0x10dc3e0815305ca 0xbc20880010742 0x197c034869108e2)))))) (q (q (q (q (q (w 0x5c1b2800105ca 0xbe0a6865a8053 0x109421f803f83a6 0xb5409c8018809b) (w 0x1f04029849f0a4e 0x14e1ff846a8033 0xdfc37880190289 0x119c1ef87fc8033)) (q (w 0x14c21b80190822 0xd940a980291022 0x197c3488069002e 0x45200bc00105ca) (w 0x12200cc4250fee 0x312014c1d3122a 0x4ac2b285a909e2 0x3d406380e71006))) (q (q (w 0x6401481350252 0xab4238847701b2 0x6623182510d26 0x16bc024c7b70841) (w 0x6405a800b0676 0x132c2964019800e 0x97446684f90d2a 0xc343fd846d014a)) (q (w 0x11dc21287f707fe 0xa44378045062a 0x197c34580690ca2 0x1a4c005833b05ca) (w 0x5423b80d9000e 0x400b86750032 0x10943fb803e802b 0x74c48a802e8033)))) (q (q (q (w 0xbe05a80f48053 0xba01fc0a70235 0xd9400c8029026a 0xb9432f806908e2) (w 0x433a8017002a 0x233434a8136808b 0x14ac01f81dd03b6 0xbc32882ad006a)) (q (w 0xd9411d890d0d26 0x55432f868b00d2 0x5c00a804506ca 0x16a00ac6750002) (w 0x13413e840510de 0x29410f8651008e 0x1a400e800d11d6 0x16d437682e50cbe))) (q (q (w 0x164427f855109ae 0x36434184e509b2 0xb9402d8102801b 0xcec0528127080a) (w 0x195401b827d066a 0x1c349804103a6 0x1a0c272810d01ce 0x19d4000800d01b2)) (q (w 0x5434184e5021a 0xcdc3e0400d81b2 0x195431b88e5087e 0x364003804103a6) (w 0x434073868309ca 0x5e06c868309ca 0x43c05c85a10275 0x5c017c693006e))))) (q (q (q (q (w 0x139408684d70bde 0x5400680d90d06 0x392006c6750002 0x3a412140158a36) (w 0x3ea00bc29f0836 0x3d201ac2fd05fe 0xa7c36680171256 0xe6c24a40178266)) (q (w 0x56419f857f0606 0xcd419d850b0016 0x54c117863b0362 0x10c06b403785ee) (w 0x1084084819104c2 0xd4c13e82d3005a 0x10240a281ed0fae 0x10dc34e81bb0f82))) (q (q (w 0xf8442480370c1a 0xb617280e507da 0xb417e804d0c49 0xf84172865f00d2) (w 0x404064402d806e 0x1dc013806f007f 0xe4328813100f6 0x64c1bf83830136)) (q (w 0x76c02880910bf2 0x14ac32181d903ba 0xa408282ad03be 0x197c0348693121a) (w 0x6434e83030686 0x364172865f00d2 0xb401b86830476 0x433a800d002e)))) (q (q (q (w 0x43c04d83c08033 0x76c04885f90326 0x414156852b03ba 0x9e0348693121a) (w 0x229431586df010d 0x11f430385b50096 0x7740ed845b0122 0xab4467852b0bfa)) (q (w 0x1a34349890d085e 0x197c013842500d2 0xb400c831505ca 0x1a0c11d80d9006e) (w 0x433a800d002e 0x7e405d8012801b 0x136c2a684ff0aa2 0x51c1c583608027))) (q (q (w 0x1fec23683e5014a 0x21a200bc471061a 0xf1c24d84f7022e 0x13743b5878f072e) (w 0x6621b83030f8e 0x1ffa013c77f0fa2 0xe2c26083ff013e 0xd9425b84b90996)) (q (w 0x1ffc013402988ae 0xfc00540278efe 0x10dc3e080070cb6 0xa402e87390fa2) (w 0xb626d861503f2 0x3bc02687ef0535 0x48c03480e701e6 0x3641e4802d0cbe)))))))) (q (q (q (q (q (q (q (w 0x19a40fc8029004e 0x19d40ae84db0c2a 0xa6000800d01b2 0x139433480130ce9) (w 0x3406c80290d06 0xa34497800a8027 0x13041f387950786 0x227c2434029872e)) (q (w 0x3433440298052 0x67c0778722805b 0x19dc01e826904ca 0x1a8415687a7055e) (w 0x154c26b85b50d26 0x13fc2a8805f09b2 0x36433a81f909ce 0x282016c013005a))) (q (q (w 0x106c265871d047e 0x1184495856f084a 0x162420080a50016 0xbdc14f80d90896) (w 0x5434982ad000e 0x1d74073834c806f 0xdc20187ff0ca2 0x5414f8693055a)) (q (w 0x194429c800a806f 0x196c075841b026a 0x17401a80070d26 0x19d400a80d9006e) (w 0x3400086690472 0xbc33a4015805a 0x135c2f780bb0a22 0x5041f680e509d2)))) (q (q (q (w 0x1a0c33480bb09d2 0x3400080d9002a 0xb643444001805a 0x153c3468729048e) (w 0x1a42b285690b52 0x3616f865f119a 0x18b416f83e31109 0x3400f802505ee)) (q (w 0xacc46e400d85ba 0x1a4c14b85e103e2 0x16a4123814b0292 0x1a40c085650a2e) (w 0x3643468939119a 0x6bc0118466802b 0x3400a801f05ee 0x6ec458400d85ba))) (q (q (w 0x27200ac3e10226 0x1a4394858f0ba2 0x2941f483051272 0x2ac12581250d1a) (w 0xcc00a800d0216 0x13fc2a880de801b 0x1184051402381b2 0x2024018856b03d2)) (q (w 0x51409080c3050a 0xfa41c580e10fb6 0x1acc42983e70fc6 0x36427f85e905ba) (w 0x1f6a017c0a50ff6 0xbc1f684030112 0x8c08580ab0d1a 0xcc00a8675001a))))) (q (q (q (q (w 0x13a4011400d85ba 0x228c00686830176 0x15444738938801b 0x1a9c34484e709fe) (w 0x23c1d54015801a 0x214c1f387e30062 0x19241f687fb050a 0x2ec05582950d06)) (q (w 0x5433880dd014a 0x228c00686a709ce 0x5240d281e6801b 0xccc15087290d7e) (w 0x3cc2e585930536 0x48c04b85a10c02 0x10dc3f7401580d2 0x8e182830d0d46))) (q (q (w 0xf9c1f483971119 0xb7c00a865e805f 0x164420582e903f2 0x13fc2a8805f09b2) (w 0x139c06c86830242 0x3405d80b10cea 0x5606c84e701ba 0x2ec05581c50d05)) (q (w 0xc600a800d014a 0x19d4486827f0e51 0xbdc3ae868d01ce 0xa7c11c80350b06) (w 0x15a434185a90a9e 0x117c09684e90aca 0xb7406c80690062 0x5400682df0cbe)))) (q (q (q (w 0xff4017400d9146 0x36320800c802b 0x2c401d81a10239 0x4600886770712) (w 0x197a018c3a1009d 0x70417340338316 0xde0ea865e806b 0x66201cc1c11001)) (q (w 0x234432f403b8382 0xfe069865e807b 0x197a021c7390cbd 0x55c32f40458bda) (w 0x12e03c865e808f 0x13da026c1c1017d 0x4a027c47102b6 0x442884013801a))) (q (q (w 0x1ab4056868f059a 0x15c4040401189b2 0x14e135809280a3 0x16e45285b90f05) (w 0x2405e85490275 0xc7c1764009821e 0xab42de85a50aa6 0x137423084c880bb)) (q (w 0x17e201856b0d9e 0x23b2031c00d0cf9 0x1e6c1054067880a 0xfb4076406d8466) (w 0x514033806d00df 0x14d403180bb0026 0x1a0c3bf8035008a 0x1c611d800d004e)))))) (q (q (q (q (q (w 0x3dc0fc80530ca1 0x51434486750182 0x3f433a407789ce 0x1e647683ed0d12) (w 0x34337800f0c91 0x2ec015400f8d06 0x14d403b802b8d06 0xd40318071008a)) (q (w 0x2132038c23b001a 0x2ec009814500de 0x14d4013868300df 0x8ec0068035008a) (w 0xc6c07e800e804f 0x514426807907da 0x8ec00680770d06 0x98c022853509ce))) (q (q (w 0xd40388263004e 0x3e031823b001a 0x62013c00d0059 0x36400687ff002e) (w 0x5141888150802f 0x42406687170016 0x10ec19a804b0e62 0x3401a80170932)) (q (w 0x19d200bc4570476 0x11c430c84f310f2 0x126c01987c7007e 0x3640338405028a) (w 0xfb407c401989ce 0x1a0c05d84e7005b 0x11c424d87c6807f 0xfc036820b028a)))) (q (q (q (w 0x2ec37684570032 0x3c00b86830026 0x8ec006803500c6 0x15e414380408033) (w 0x36400c847302a2 0x3c00b86ed09ce 0x6611d800d006a 0x1f1c238802d09f5)) (q (w 0x542016c0bb0936 0xb403784730af2 0x139c009801904c6 0x1a0c031800d006a) (w 0x3c00b86ed0476 0x8cc06784c08027 0x5e26f87ff0a32 0x126429182a500c9))) (q (q (w 0x5e23b84df002e 0x13743b383bb0981 0x663ff85190606 0xbbc0fc84cb0e35) (w 0xd441aa86750ece 0x126c019848b0032 0x6622b84e701b2 0x7e402981b90ca1)) (q (w 0x139c344867501ee 0x9ac02f8650805b 0xb40a2801904c6 0x4c007802b002e) (w 0x8ec006803500c6 0x101402784fa801f 0x4c02c800e802f 0x16cc32b400f80c6))))) (q (q (q (q (w 0x1dc413185850fee 0x13dc00580a50116 0xf43ff8043005e 0xfcc32840138606) (w 0x6613182810c46 0xee437788e90f85 0x6427b83ed080a 0x7e400986830176)) (q (w 0xc0c27086930cea 0x514237857f060a 0x5dc01d8535006e 0x3c00688a70946) (w 0xe4021800a8027 0x1243db886b0b5e 0x3c00983350b2e 0x34013866c8027))) (q (q (w 0x39c1c584228033 0x18540fc83890972 0x121400c84e709b6 0x6622b80d902ee) (w 0x9e01886e10015 0x6ca014c7ff0051 0x13ec27b814508e2 0x19441318405108a)) (q (w 0x7e4156811f00b6 0x3434986750cfa 0x3c00980290d06 0x194420180268057) (w 0x1a4c33a867d023e 0x282013c00f001a 0x1a4c33a81f90176 0x9c3418301087a)))) (q (q (q (w 0x9e015800f0096 0x19f40fc82ad0e31 0x108407386930cea 0x9c413835d0716) (w 0x3c27380d9001a 0xac19a801308ae 0x122c2548018804f 0x9c01583350026)) (q (w 0x185403e84b88033 0x209c1c584a909b6 0x36411d80270032 0xac009845709ce) (w 0x34008867c8027 0x19d427380d908ee 0x2540354011801e 0x19d406c80110d12))) (q (q (w 0x660098011801e 0x5e40ee826500a1 0xabc302805d0856 0x7e434486930512) (w 0x11dc00686750cfa 0x135c2f784d9001e 0x9e27380d90952 0xa2009c0130032)) (q (w 0x2c01e833b093a 0x194420180310dc2 0x6633e8033023e 0x1a4c00c84a90001) (w 0x3c00986750cfa 0x233c0c64019801a 0x18409e830703ca 0x2ec02d826504d2))))))) (q (q (q (q (q (q (w 0x67415681f909ce 0x19f434980190d06 0x3400780130cea 0x5fc00482528027) (w 0xabc2f785a50386 0x12a426b84d90c0a 0x1a4c00c86830026 0x3433a81f90cfa)) (q (w 0x2600784e701b2 0x2600480270021 0x122007c00d0001 0x4619a848d00aa) (w 0xc0c02380570015 0xf434982ad0022 0x19f417b80d900e6 0x2407f810b0cea))) (q (q (w 0x1dca008c00d0476 0x44344869301b6 0x8ec07f800d0cfa 0x2600486750216) (w 0x24254800100c5 0x3c0314001801a 0x600084a50013 0x600082430cd1)) (q (w 0x600084a90011 0x2004c10f0221 0xb6c000400d8516 0x461618000801f) (w 0x2009c18f0001 0xa8c0004019832e 0xa61708000804f 0x2015c2c70001)))) (q (q (q (w 0x204c000402d8fba 0xce2a280008063 0xa01ac61d0001 0x3439a4003801a) (w 0xde1b78000801b 0x201cc1f70001 0x1b9c000403b8da6 0xfe0b88000807b)) (q (w 0x2002c0050001 0x34341400181a2 0x1060348036801b 0xdc18280230139) (w 0x8c20183e88047 0x29427f85d10ca2 0x1ab409580e70156 0x117c05d868309b2))) (q (q (w 0x141427380370952 0x10e12081ce8047 0x8e33480410045 0x11619d80190915) (w 0xfc0a28013004d 0x30442283e70b82 0x4ac07386510806 0x117c35680a50156)) (q (w 0x112013c4e709b2 0x1b840a2800b0936 0x11600380c1108a 0xc4401083970119) (w 0x1c02280cb10ca 0x1a9c01e87ff005e 0xdc2548023004e 0x420c848a8043))))) (q (q (q (q (w 0x51400980310936 0x10140338845007e 0x1d2403a4001800e 0x432883a90966) (w 0x1a9c376868309ce 0x20cc22f85670bb6 0x8c01086830176 0x19f401b84a909ce)) (q (w 0x19a401b8069001e 0x222400c86e88003 0x86007867c8033 0xcd401a80190059) (w 0x100c37080150016 0x29405580070ca2 0x1e27384fd08be 0x139c05d84fd08bd))) (q (q (w 0x11640f940158952 0x1a2442f85fd10c6 0x2dc021812b0d26 0x117c2c886ad0c2a) (w 0x13f400384d909b6 0x139c01080150d06 0x401b84a908ee 0x9943b740078082)) (q (w 0xcb4469800310b6 0xfa418286a30662 0x10c34686510806 0x2dc05580b1014a) (w 0x4ac2de85d10042 0x154441986830d26 0x13642c8845f09fe 0x139c00385050952)))) (q (q (q (w 0xdc03480370002 0xe39281d08003 0x601480010cd1 0x1bea003c0110285) (w 0x240ed81dd0232 0x742008c5b50bde 0x160437e814f0306 0x53c00140158152)) (q (w 0xe0ee885b0af6 0xc13782b71149 0x5400485f90b7a 0x233404180a903ba) (w 0x1a400886950256 0x3fa001c0110d3e 0x32a004c0010052 0x9417b801f0076))) (q (q (w 0x11a434a8010802b 0x194434986691066 0x214325868300d2 0x5400480370cfa) (w 0x11c437f40098002 0x46276804d04aa 0x12004c0290011 0x1e0c33440058002)) (q (w 0xedc47486d0802b 0x98c00a401987c2 0x153434180010032 0x59c01c856703de) (w 0x1a0c01b801d119a 0x5600480050c96 0x5400287090d05 0x6f40f783a8802b)))))) (q (q (q (q (w 0x1a400e859d02ce 0x5ec08c4019806e 0x11a41ab85ef04e2 0x191c09680030d2a) (w 0x1a1425e84e900d2 0x14341864b0032 0xdc00484a9002a 0x15d2001c0290cfa)) (q (w 0x17940a282fd08e6 0x2617b80330026 0x1eda001c00f0005 0x100c16086a906a2) (w 0x417b84450006 0xdc07f84450022 0x3e00082f70052 0xc0c005833904a9))) (q (q (w 0x144c012803b108a 0x417b80030806 0x123444f804c8017 0x2c01b800909da) (w 0x3fc17b801b08aa 0x26014800f0002 0x1014379843b0da1 0x400380e507c2)) (q (w 0x2ec00e88ff0006 0xdc002868309d2 0x1572005c6690012 0x59434181ef11e2) (w 0xc0c28683bb0982 0x1abc13184710f96 0x167c1ae8405002e 0x1bcc0a281bb0056)))) (q (w 0x4001800707c2 0x1a0c00680ae8003 0x43438037000a 0xa4334800b0012) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h16 h31 h56 h79 h95 h97 h103 h112 h115 h120 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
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
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u39 := (R (R (R Z4110 u56 56) u103 103) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2559922 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1265,Z2258,Z3801⟩,⟨(R u1 Z411 1),(R u124 Z1436 124),Z2733,Z4119⟩,⟨Z653,(R u98 Z1739 98),(R u63 Z3127 63),Z653⟩,⟨Z1038,(R u48 (R u39 Z2013 39) 48),Z3506,Z1038⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1299 18),(R (R Z2326 u111 111) u125 125),Z3861⟩,⟨Z497,(R u95 Z1484 95),(R (R Z2802 u114 114) u120 120),Z497⟩,⟨Z720,(R u98 Z1839 98),(R (R Z3224 u125 125) u128 128),Z720⟩,⟨(R u18 Z1081 18),Z2103,Z3575,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1349,Z2374,Z3908⟩,⟨Z542,Z1532,Z2958,Z542⟩,⟨(R u82 Z907 82),(R (R Z1901 u97 97) u103 103),Z3319,(R u82 Z907 82)⟩,⟨Z1129,(R u98 Z2157 98),Z3632,Z1129⟩⟩,⟨⟨(R u39 Z310 39),(R Z1391 u123 123),(R u115 Z2623 115),Z4034⟩,⟨Z615,(R u127 (R u95 Z1592 95) 127),(R u124 Z3007 124),Z615⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),Z3456,(R u18 Z981 18)⟩,⟨Z1196,Z2205,Z3726,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1273,(R Z2271 u112 112),Z3813⟩,⟨(R u1 Z424 1),Z1441,(R (R Z2748 u119 119) u125 125),(R (R Z4129 u56 56) u120 120)⟩,⟨(R Z665 u79 79),(R u39 Z1753 39),(R u63 Z3137 63),(R Z665 u79 79)⟩,⟨(R Z1046 u17 17),(R u48 Z2029 48),Z3536,(R Z1046 u17 17)⟩⟩,⟨⟨Z174,(R u18 Z1306 18),(R u48 Z2331 48),Z3874⟩,⟨(R u15 Z517 15),Z1502,(R u63 (R u39 Z2826 39) 63),(R u15 Z517 15)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1852,(R u63 Z3232 63),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1089 18),(R Z2114 u97 97),Z3591,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1357,(R Z2378 u112 112),Z3924⟩,⟨Z558,Z1536,(R (R Z2964 u123 123) u125 125),Z558⟩,⟨Z922,(R u34 Z1916 34),Z3327,Z922⟩,⟨Z1139,Z2170,Z3644,Z1139⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1399,(R (R (R u115 Z2642 115) u119 119) u123 123),(R (R Z4046 u56 56) u120 120)⟩,⟨(R u15 Z621 15),Z1606,(R u63 Z3037 63),(R u15 Z621 15)⟩,⟨(R u82 Z1000 82),(R u39 Z1964 39),Z3464,(R u82 Z1000 82)⟩,⟨Z1222,(R (R Z2221 u111 111) u123 123),Z3739,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1282 u81 81),(R Z2300 u47 47),Z3833⟩,⟨(R u65 Z443 65),(R Z1469 u31 31),Z2753,(R (R Z4162 u56 56) u120 120)⟩,⟨Z690,(R u115 Z1792 115),Z3198,Z690⟩,⟨Z1059,Z2077,Z3543,Z1059⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1323 82),(R u48 Z2342 48),Z3881⟩,⟨(R u15 Z524 15),Z1508,Z2928,(R u15 Z524 15)⟩,⟨Z814,(R u39 Z1868 39),(R u63 Z3238 63),Z814⟩,⟨(R u82 Z1109 82),(R u34 Z2125 34),Z3602,(R u82 Z1109 82)⟩⟩,⟨⟨Z288,(R Z1366 u31 31),(R u48 (R (R Z2458 u16 16) u47 47) 48),(R (R Z3936 u56 56) u120 120)⟩,⟨(R Z590 u16 16),Z1542,(R (R Z2991 u50 50) u60 60),(R Z590 u16 16)⟩,⟨(R u115 Z950 115),(R u98 Z1936 98),Z3337,(R u115 Z950 115)⟩,⟨(R Z1155 u31 31),Z2179,Z3686,(R Z1155 u31 31)⟩⟩,⟨⟨Z400,Z1411,(R u124 (R u115 Z2681 115) 124),Z4055⟩,⟨(R u15 Z631 15),(R (R Z1630 u16 16) u31 31),(R u124 Z3117 124),(R u15 Z631 15)⟩,⟨(R u82 Z1010 82),(R u39 Z1974 39),Z3489,(R u82 Z1010 82)⟩,⟨Z1236,(R u48 Z2228 48),Z3759,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1288,Z2311,Z3841⟩,⟨(R u65 Z450 65),(R u95 Z1474 95),Z2787,(R u65 Z450 65)⟩,⟨Z713,(R u34 Z1810 34),Z3220,Z713⟩,⟨(R Z1070 u81 81),Z2093,Z3559,(R Z1070 u81 81)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1334 82),Z2362,Z3885⟩,⟨(R u15 Z530 15),Z1515,Z2938,(R u15 Z530 15)⟩,⟨(R (R Z826 u79 79) u112 112),Z1888,(R u63 Z3268 63),(R (R Z826 u79 79) u112 112)⟩,⟨(R u82 Z1119 82),(R u98 Z2145 98),Z3617,(R u82 Z1119 82)⟩⟩,⟨⟨(R u15 Z302 15),(R u95 Z1372 95),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51),Z3951⟩,⟨Z599,Z1548,Z2997,Z599⟩,⟨(R u115 Z963 115),(R u98 Z1943 98),Z3437,(R u115 Z963 115)⟩,⟨Z1182,(R Z2193 u47 47),Z3718,Z1182⟩⟩,⟨⟨Z404,Z1428,Z2703,Z4069⟩,⟨Z643,(R Z1658 u128 128),(R u124 (R Z3121 u123 123) 124),Z643⟩,⟨Z1025,(R (R u39 Z1982 39) u47 47),Z3496,Z1025⟩,⟨Z1248,(R Z2247 u60 60),Z3764,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1267,(R u124 Z2259 124),Z3805⟩,⟨(R u1 Z417 1),(R u124 Z1438 124),Z2736,(R (R Z4120 u56 56) u120 120)⟩,⟨Z654,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3128 63),Z654⟩,⟨Z1039,(R u48 (R u39 Z2016 39) 48),Z3521,Z1039⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1302 18),(R (R Z2328 u111 111) u125 125),Z3866⟩,⟨(R Z510 u66 66),(R Z1498 u125 125),(R (R Z2805 u114 114) u120 120),(R Z510 u66 66)⟩,⟨Z721,(R u98 Z1840 98),(R (R Z3225 u125 125) u128 128),Z721⟩,⟨(R u18 Z1083 18),Z2106,Z3578,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1350,Z2375,(R (R Z3914 u56 56) u120 120)⟩,⟨Z547,Z1533,(R (R Z2959 u123 123) u125 125),Z547⟩,⟨(R u82 Z910 82),Z1905,Z3321,(R u82 Z910 82)⟩,⟨Z1130,(R u98 Z2160 98),Z3633,Z1130⟩⟩,⟨⟨(R u15 Z314 15),Z1394,(R u115 Z2624 115),Z4039⟩,⟨Z616,(R u127 (R u95 Z1594 95) 127),(R Z3016 u114 114),Z616⟩,⟨(R u18 Z982 18),Z1955,Z3460,(R u18 Z982 18)⟩,⟨Z1199,Z2211,Z3733,Z1199⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1274,Z2276,Z3816⟩,⟨(R u65 Z434 65),Z1447,(R (R Z2750 u119 119) u125 125),Z4132⟩,⟨(R Z667 u79 79),(R (R Z1770 u33 33) u51 51),(R u63 Z3138 63),(R Z667 u79 79)⟩,⟨Z1053,Z2064,Z3538,Z1053⟩⟩,⟨⟨Z184,(R u82 Z1316 82),(R u48 Z2332 48),Z3875⟩,⟨(R u15 Z518 15),Z1503,Z2912,(R u15 Z518 15)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u39 Z1854 39),(R u63 Z3233 63),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1094 18),(R Z2115 u97 97),Z3593,(R u18 Z1094 18)⟩⟩,⟨⟨Z244,Z1361,(R Z2379 u112 112),Z3929⟩,⟨(R Z559 u79 79),Z1539,Z2965,(R Z559 u79 79)⟩,⟨Z934,(R u34 Z1917 34),Z3328,Z934⟩,⟨Z1145,Z2173,Z3670,Z1145⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1400,(R (R u115 Z2644 115) u123 123),Z4049⟩,⟨(R u15 Z622 15),Z1617,(R u124 Z3111 124),(R u15 Z622 15)⟩,⟨(R u82 Z1007 82),(R u39 Z1965 39),Z3465,(R u82 Z1007 82)⟩,⟨Z1225,(R (R Z2222 u111 111) u123 123),Z3741,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1283 u81 81),(R Z2302 u47 47),Z3835⟩,⟨(R u65 Z446 65),(R Z1470 u31 31),Z2761,(R (R Z4164 u56 56) u120 120)⟩,⟨(R Z694 u16 16),(R (R Z1794 u97 97) u103 103),Z3200,(R Z694 u16 16)⟩,⟨Z1064,Z2083,Z3545,Z1064⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1325 82),(R u48 Z2343 48),Z3882⟩,⟨(R u15 Z525 15),Z1509,Z2931,(R u15 Z525 15)⟩,⟨Z815,(R Z1877 u33 33),(R u63 Z3241 63),Z815⟩,⟨(R u82 Z1113 82),(R u34 Z2131 34),Z3613,(R u82 Z1113 82)⟩⟩,⟨⟨Z289,(R Z1367 u31 31),(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3939⟩,⟨Z594,Z1545,(R u124 Z2992 124),Z594⟩,⟨(R u115 Z952 115),(R u98 Z1937 98),Z3339,(R u115 Z952 115)⟩,⟨(R u95 Z1157 95),Z2180,Z3688,(R u95 Z1157 95)⟩⟩,⟨⟨Z401,Z1423,(R u124 (R u115 Z2682 115) 124),Z4060⟩,⟨(R u15 Z632 15),(R (R Z1631 u16 16) u31 31),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R u15 Z632 15)⟩,⟨(R u82 Z1011 82),(R u39 Z1977 39),Z3491,(R u82 Z1011 82)⟩,⟨Z1239,(R u48 Z2230 48),Z3760,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1290 18),(R (R Z2323 u111 111) u125 125),Z3848⟩,⟨(R u65 Z452 65),(R u95 Z1475 95),Z2788,(R u65 Z452 65)⟩,⟨Z717,(R u98 Z1827 98),Z3221,Z717⟩,⟨(R Z1072 u81 81),Z2096,Z3561,(R Z1072 u81 81)⟩⟩,⟨⟨(R u1 Z206 1),Z1341,Z2363,Z3886⟩,⟨(R u15 Z531 15),Z1516,Z2946,(R u15 Z531 15)⟩,⟨(R u18 Z894 18),Z1898,(R u63 (R u48 Z3274 48) 63),(R u18 Z894 18)⟩,⟨(R u82 Z1120 82),(R u98 Z2148 98),Z3618,(R u82 Z1120 82)⟩⟩,⟨⟨(R u15 Z305 15),(R u95 Z1373 95),(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),(R (R Z3957 u56 56) u120 120)⟩,⟨Z600,(R u127 (R u95 Z1583 95) 127),Z2998,Z600⟩,⟨(R Z964 u81 81),(R u98 Z1944 98),Z3439,(R Z964 u81 81)⟩,⟨Z1184,(R Z2195 u47 47),Z3719,Z1184⟩⟩,⟨⟨Z405,(R u124 Z1429 124),Z2722,Z4074⟩,⟨Z650,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u124 (R Z3122 u123 123) 124) u128 128),Z650⟩,⟨Z1027,(R (R u39 Z1983 39) u47 47),Z3498,Z1027⟩,⟨(R Z1259 u17 17),(R u124 Z2252 124),Z3765,(R Z1259 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1268,(R u124 Z2265 124),Z3806⟩,⟨(R u1 Z420 1),(R u124 Z1439 124),Z2745,Z4123⟩,⟨Z663,Z1746,(R u63 Z3135 63),Z663⟩,⟨Z1043,(R u48 (R u39 Z2020 39) 48),Z3524,Z1043⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1303 18),Z2329,Z3868⟩,⟨Z512,Z1500,(R u63 (R u39 Z2820 39) 63),Z512⟩,⟨Z722,(R u98 Z1841 98),(R (R Z3226 u125 125) u128 128),Z722⟩,⟨(R u18 Z1087 18),Z2109,Z3579,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1351,(R Z2376 u112 112),Z3917⟩,⟨Z548,Z1534,(R (R Z2960 u123 123) u125 125),Z548⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1906 34),Z3324,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1132,(R u98 Z2163 98),Z3639,Z1132⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1395,(R u115 Z2630 115),Z4040⟩,⟨Z617,(R u127 (R u95 Z1597 95) 127),(R u63 Z3030 63),Z617⟩,⟨(R u82 Z997 82),(R u39 Z1961 39),Z3462,(R u82 Z997 82)⟩,⟨(R Z1205 u56 56),(R (R Z2217 u111 111) u123 123),Z3735,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨Z88,Z1277,(R Z2297 u47 47),Z3823⟩,⟨(R u65 Z440 65),Z1452,(R Z2751 u125 125),(R (R Z4158 u56 56) u120 120)⟩,⟨(R Z668 u79 79),(R u115 Z1780 115),(R u63 Z3139 63),(R Z668 u79 79)⟩,⟨Z1057,Z2070,Z3540,Z1057⟩⟩,⟨⟨Z185,(R u82 Z1319 82),(R u48 Z2333 48),Z3878⟩,⟨(R u15 Z519 15),Z1504,Z2916,(R u15 Z519 15)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u39 Z1866 39),(R u63 Z3234 63),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1103 82),(R u34 Z2119 34),Z3595,(R u82 Z1103 82)⟩⟩,⟨⟨Z277,(R Z1363 u31 31),(R Z2381 u112 112),Z3930⟩,⟨Z565,Z1540,Z2972,Z565⟩,⟨(R (R Z940 u17 17) u51 51),(R u34 Z1918 34),Z3333,(R (R Z940 u17 17) u51 51)⟩,⟨(R Z1153 u31 31),Z2174,Z3680,(R Z1153 u31 31)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1402,(R (R (R u115 Z2645 115) u119 119) u123 123),Z4050⟩,⟨Z628,(R Z1628 u31 31),(R u124 Z3112 124),Z628⟩,⟨(R u82 Z1008 82),(R u39 Z1968 39),Z3467,(R u82 Z1008 82)⟩,⟨(R Z1230 u120 120),Z2223,Z3756,(R Z1230 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1285 u81 81),Z2307,Z3837⟩,⟨(R u65 Z447 65),(R Z1471 u31 31),Z2762,(R u65 Z447 65)⟩,⟨(R Z695 u16 16),Z1799,Z3201,(R Z695 u16 16)⟩,⟨Z1065,(R Z2088 u33 33),Z3546,Z1065⟩⟩,⟨⟨Z194,(R u82 Z1329 82),(R u48 Z2345 48),Z3883⟩,⟨Z528,Z1510,Z2933,Z528⟩,⟨Z817,Z1886,(R u63 (R (R Z3247 u31 31) u47 47) 63),Z817⟩,⟨(R u82 Z1114 82),(R u34 Z2132 34),Z3614,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u95 Z1368 95),(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3945⟩,⟨Z597,Z1546,(R u124 Z2994 124),Z597⟩,⟨(R u115 Z961 115),(R u98 Z1938 98),Z3341,(R u115 Z961 115)⟩,⟨(R u95 Z1166 95),Z2186,Z3697,(R u95 Z1166 95)⟩⟩,⟨⟨Z402,(R u124 Z1424 124),(R u124 Z2693 124),(R (R Z4061 u56 56) u120 120)⟩,⟨(R u15 Z633 15),(R u95 Z1633 95),(R (R u124 (R Z3119 u123 123) 124) u128 128),(R u15 Z633 15)⟩,⟨(R u82 Z1012 82),(R (R u39 Z1979 39) u47 47),Z3493,(R u82 Z1012 82)⟩,⟨Z1242,(R u48 Z2236 48),Z3762,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u18 Z1293 18),(R Z2324 u111 111),Z3849⟩,⟨Z455,(R u95 Z1476 95),Z2789,Z455⟩,⟨Z718,(R u98 Z1828 98),Z3222,Z718⟩,⟨Z1076,Z2097,Z3572,Z1076⟩⟩,⟨⟨(R u1 Z211 1),Z1344,Z2364,Z3902⟩,⟨Z532,Z1525,Z2947,Z532⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1899 u97 97) u103 103),Z3317,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1121 82),(R u98 Z2151 98),Z3619,(R u82 Z1121 82)⟩⟩,⟨⟨(R u15 Z308 15),Z1375,(R u115 Z2525 115),Z3960⟩,⟨Z612,(R u127 (R u95 Z1586 95) 127),(R u124 Z3003 124),Z612⟩,⟨(R u18 Z971 18),(R u98 Z1948 98),Z3445,(R u18 Z971 18)⟩,⟨Z1187,(R Z2196 u47 47),Z3722,Z1187⟩⟩,⟨⟨Z406,(R u124 Z1430 124),Z2726,(R (R Z4075 u56 56) u120 120)⟩,⟨Z651,(R u98 Z1735 98),(R u63 Z3125 63),Z651⟩,⟨Z1032,(R (R u39 Z1984 39) u47 47),Z3500,Z1032⟩,⟨(R Z1260 u17 17),Z2253,Z3773,(R Z1260 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1271,(R u124 Z2269 124),Z3809⟩,⟨(R u1 Z423 1),(R u124 Z1440 124),(R (R Z2747 u119 119) u125 125),Z4128⟩,⟨Z664,(R u39 Z1751 39),(R u63 Z3136 63),Z664⟩,⟨(R Z1044 u17 17),(R u48 Z2026 48),Z3525,(R Z1044 u17 17)⟩⟩,⟨⟨Z172,(R u18 Z1305 18),(R u48 Z2330 48),Z3873⟩,⟨(R u15 Z513 15),Z1501,(R u63 Z2821 63),(R u15 Z513 15)⟩,⟨(R u15 Z735 15),Z1850,(R (R Z3227 u125 125) u128 128),(R u15 Z735 15)⟩,⟨(R u18 Z1088 18),(R Z2112 u97 97),Z3589,(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1356,(R Z2377 u112 112),Z3923⟩,⟨Z554,Z1535,(R (R Z2961 u123 123) u125 125),Z554⟩,⟨Z917,(R u34 Z1910 34),Z3325,Z917⟩,⟨Z1133,Z2166,Z3641,Z1133⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1397,(R (R (R u115 Z2641 115) u119 119) u123 123),Z4045⟩,⟨Z618,(R u95 (R Z1600 u79 79) 95),(R u63 Z3031 63),Z618⟩,⟨(R u82 Z998 82),(R u39 Z1962 39),Z3463,(R u82 Z998 82)⟩,⟨(R Z1208 u56 56),(R (R Z2219 u111 111) u123 123),Z3738,(R Z1208 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1280,(R Z2299 u47 47),Z3830⟩,⟨(R u65 Z441 65),Z1455,(R (R Z2752 u119 119) u125 125),Z4161⟩,⟨Z671,Z1781,(R u63 Z3140 63),Z671⟩,⟨Z1058,Z2076,Z3542,Z1058⟩⟩,⟨⟨Z187,(R u82 Z1322 82),(R u48 Z2341 48),Z3880⟩,⟨Z522,Z1507,Z2922,Z522⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u39 Z1867 39),(R u63 Z3237 63),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u82 Z1107 82),(R u34 Z2122 34),Z3596,(R u82 Z1107 82)⟩⟩,⟨⟨Z287,(R Z1364 u31 31),(R u48 Z2446 48),Z3935⟩,⟨(R Z588 u16 16),Z1541,(R (R Z2989 u50 50) u60 60),(R Z588 u16 16)⟩,⟨(R (R Z941 u17 17) u51 51),(R u34 Z1924 34),Z3335,(R (R Z941 u17 17) u51 51)⟩,⟨(R Z1154 u31 31),Z2178,Z3684,(R Z1154 u31 31)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1406,(R (R (R u115 Z2646 115) u119 119) u123 123),Z4054⟩,⟨(R u15 Z630 15),(R (R Z1629 u16 16) u31 31),(R u124 Z3113 124),(R u15 Z630 15)⟩,⟨(R u82 Z1009 82),(R u39 Z1971 39),Z3488,(R u82 Z1009 82)⟩,⟨Z1235,(R u48 Z2224 48),Z3758,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1286 u81 81),Z2309,Z3840⟩,⟨(R u65 Z449 65),(R Z1473 u31 31),(R (R Z2776 u50 50) u56 56),(R u65 Z449 65)⟩,⟨Z703,(R u34 Z1800 34),Z3203,Z703⟩,⟨Z1069,Z2091,Z3553,Z1069⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1332 82),Z2361,Z3884⟩,⟨(R u15 Z529 15),Z1513,Z2934,(R u15 Z529 15)⟩,⟨Z820,Z1887,(R u63 (R u48 Z3267 48) 63),Z820⟩,⟨(R u82 Z1115 82),(R u34 Z2137 34),Z3615,(R u82 Z1115 82)⟩⟩,⟨⟨Z300,Z1370,Z2488,Z3946⟩,⟨Z598,Z1547,(R u124 Z2995 124),Z598⟩,⟨(R u115 Z962 115),(R u98 Z1942 98),Z3434,(R u115 Z962 115)⟩,⟨(R Z1178 u119 119),(R Z2191 u47 47),Z3716,(R Z1178 u119 119)⟩⟩,⟨⟨Z403,(R u124 Z1427 124),Z2700,Z4064⟩,⟨(R u15 Z634 15),(R u95 Z1635 95),(R (R u124 (R Z3120 u123 123) 124) u128 128),(R u15 Z634 15)⟩,⟨Z1023,(R (R u39 Z1980 39) u47 47),Z3495,Z1023⟩,⟨Z1247,(R u48 Z2241 48),Z3763,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u18 Z1297 18),(R (R Z2325 u111 111) u125 125),Z3854⟩,⟨Z486,Z1478,Z2799,Z486⟩,⟨Z719,(R u98 Z1838 98),Z3223,Z719⟩,⟨(R u18 Z1077 18),Z2102,Z3574,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1345,Z2365,Z3903⟩,⟨Z541,Z1530,Z2948,Z541⟩,⟨(R u82 Z906 82),(R (R Z1900 u97 97) u103 103),Z3318,(R u82 Z906 82)⟩,⟨Z1126,(R u98 Z2154 98),Z3620,Z1126⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1381,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z4030 u56 56) u120 120)⟩,⟨Z614,(R u127 (R u95 Z1588 95) 127),(R u124 Z3004 124),Z614⟩,⟨(R u18 Z972 18),(R u98 Z1949 98),Z3452,(R u18 Z972 18)⟩,⟨Z1190,Z2198,Z3724,Z1190⟩⟩,⟨⟨(R u1 Z408 1),(R u124 Z1433 124),Z2732,Z4078⟩,⟨Z652,(R u98 Z1736 98),(R u63 Z3126 63),Z652⟩,⟨Z1037,Z2011,Z3505,Z1037⟩,⟨Z1264,(R u124 Z2257 124),Z3774,Z1264⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
