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
private def s2568132 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375457) (lf 90119) (lf 90119)) (lf 1384489) (lf 1876173) (lf 15168225446)) (node (node (lf 9887797121271134789642) (lf 9663963152) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 61026184060971) (lf 14832771277) (lf 13651113095330339110962)) (node (node (lf 1237015) (lf 16241680498) (lf 1237015) (lf 1237015)) (lf 7852204085) (lf 7852433429) (lf 1056865)) (node (node (lf 981886983818403978) (lf 16912449614) (lf 981886983818403978) (lf 981886983818403978)) (lf 12550824107) (lf 120960977551514) (lf 3162419))) (node (node (node (lf 4764803079) (lf 3391851) (lf 4764803079) (lf 4764803079)) (lf 15637815465) (lf 5973286983) (lf 130307900334283)) (node (node (lf 5301723147) (lf 102264782405656) (lf 5301723147) (lf 5301723147)) (lf 35737416622125) (lf 100949364644900102929465358) (lf 16443662549)) (node (node (lf 118209782145171) (lf 102266795671606) (lf 118209782145171) (lf 118209782145171)) (lf 31339772698647) (lf 65426915254343) (lf 3424519)) (node (node (lf 8117414157133615939732) (lf 15704342624) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311901) (lf 121510733455517) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3539313) (lf 13355901063) (lf 13355901063)) (lf 96218878664843) (lf 15638143177) (lf 139104127639757)) (node (node (lf 6493974569610265067656) (lf 10469531676) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 864788446912544936) (lf 14027423944) (lf 16376463576)) (node (node (lf 101715631349909) (lf 119859250413626) (lf 101715631349909) (lf 101715631349909)) (lf 12416639127) (lf 118761685926038) (lf 3522841)) (node (lf 352291) (lf 7084401006900703232156) (lf 6376087631) (lf 3293511))) (node (node (node (lf 1812062219) (lf 3187075) (lf 1812062219) (lf 1812062219)) (lf 7315267629) (lf 129207314768011) (lf 13577380159482921549904)) (node (node (lf 10134659219) (lf 12885426211) (lf 10134659219) (lf 10134659219)) (lf 133603213615283) (lf 133605361377491) (lf 139104597410012)) (node (node (lf 6107127827) (lf 138551351017536) (lf 6107127827) (lf 6107127827)) (lf 12416622745) (lf 14564368537) (lf 3309861)) (node (lf 1482925) (lf 12953559217) (lf 1876069) (lf 3408215)))) (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (lf 7046766631) (lf 47834058006599) (lf 1908937)) (node (node (lf 112710479126669) (lf 105562780467216) (lf 112710479126669) (lf 112710479126669)) (lf 61026049810447) (lf 15906480269) (lf 134706483585203)) (node (node (lf 5838675991) (lf 102266258800686) (lf 5838675991) (lf 5838675991)) (lf 12685058227) (lf 14295916693) (lf 3187075)) (node (node (lf 10478164998020038606860) (lf 15369683030) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1548349) (lf 53332555817037) (lf 3424567))) (node (node (node (lf 2617434119) (lf 3539307) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123400) (lf 7047094345) (lf 129758144512170)) (node (node (lf 81605370723237347941498886) (lf 117657945423896) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 35737416622097) (lf 53331750412365) (lf 16980549845)) (node (node (lf 1253401) (lf 117659958689846) (lf 1253401) (lf 1253401)) (lf 65424633258023) (lf 65426781003799) (lf 3178765)) (node (node (lf 1812127759) (lf 15705350250) (lf 1812127759) (lf 1812127759)) (lf 103916399665309) (lf 139103053717661) (lf 3473729))) (node (node (node (lf 9740205152083657170950) (lf 3506547) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 129204227498123) (lf 50033081294923) (lf 1067481769849749676)) (node (node (lf 7674638256168252850312) (lf 10469769244) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 864788446778294416) (lf 63228026200147) (lf 15571026104)) (node (node (lf 7969822186296669536392) (lf 128655343566906) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558581) (lf 1777753) (lf 3490077)) (node (lf 1400995) (lf 1532087) (lf 778319) (lf 3195211))) (node (node (node (lf 5033385995) (lf 3416479) (lf 5033385995) (lf 5033385995)) (lf 12684992683) (lf 1679437) (lf 1990771)) (node (node (lf 12013723795) (lf 1335374) (lf 12013723795) (lf 12013723795)) (lf 133603213598867) (lf 981902380739747986) (lf 1139544861982818492)) (node (node (lf 50031738707987) (lf 786499) (lf 50031738707987) (lf 50031738707987)) (lf 12416524441) (lf 51133398278171) (lf 3309863)) (node (lf 1368103) (lf 869298094524989600) (lf 958565) (lf 3211609)))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 1335431) (lf 1335431)) (lf 7046897705) (lf 12027664485213765386246) (lf 59930565173323)) (node (node (lf 918828892453707914) (lf 9664462864) (lf 918828892453707914) (lf 918828892453707914)) (lf 11142328842320922066958) (lf 61028331806791) (lf 134156727763122)) (node (node (lf 3691175943) (lf 117659421818926) (lf 3691175943) (lf 3691175943)) (lf 16443187381) (lf 16443482325) (lf 3293443)) (node (node (lf 103914386186389) (lf 14630518874) (lf 103914386186389) (lf 103914386186389)) (lf 68723839311931) (lf 68725987057749) (lf 3359035))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (lf 58827831877675) (lf 7047028745) (lf 1941613)) (node (node (lf 95667176464522) (lf 128653061865496) (lf 95667176464522) (lf 95667176464522)) (lf 4362477613) (lf 6510223439) (lf 7986896983)) (node (node (lf 10330428896601853558792) (lf 15369420854) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11437512781245968695334) (lf 103367511432038939215151126) (lf 3490065)) (node (node (lf 1288081172219478030) (lf 16913309820) (lf 1288081172219478030) (lf 1288081172219478030)) (lf 139100906021021) (lf 1135028616763703452) (lf 3178821))) (node (node (node (lf 110511187435657) (lf 3342709) (lf 110511187435657) (lf 110511187435657)) (lf 6862972516324592599178) (lf 58829174300683) (lf 909359)) (node (node (lf 1812111379) (lf 133051376877596) (lf 1812111379) (lf 1812111379)) (lf 63225878454323) (lf 63228026183699) (lf 68726792364093)) (node (node (lf 1946378259) (lf 12885540928) (lf 1946378259) (lf 1946378259)) (lf 35737953443865) (lf 53332287332377) (lf 3440927)) (node (lf 434211) (lf 1581121) (lf 12987084341976450695256) (lf 3408207))) (node (node (node (lf 10403045515) (lf 3359103) (lf 10403045515) (lf 10403045515)) (lf 15906250925) (lf 6241787981) (lf 64329148555315)) (node (node (lf 14161436819) (lf 14631067738) (lf 14161436819) (lf 14161436819)) (lf 8929061900174174208146) (lf 5973385299) (lf 1056863)) (node (node (lf 120407060603027) (lf 16912449603) (lf 120407060603027) (lf 120407060603027)) (lf 33539064422427) (lf 12765570287955625000986) (lf 3244331)) (node (lf 10846928731713944436742) (lf 811075) (lf 2007269) (lf 3440987)))) (node (node (node (node (lf 89070240874630) (lf 3211625) (lf 89070240874630) (lf 89070240874630)) (lf 11342766217) (lf 14430036103) (lf 13355938164705535475786)) (node (node (lf 3154255887) (lf 138548129792016) (lf 3154255887) (lf 3154255887)) (lf 11745452175) (lf 43435743043599) (lf 68727329415221)) (node (node (lf 118207768879251) (lf 15369355310) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 1761367) (lf 3482023)) (node (node (lf 121508719730837) (lf 133055537627226) (lf 121508719730837) (lf 121508719730837)) (lf 68723570860061) (lf 68725987057693) (lf 3506491))) (node (node (node (lf 10134610055) (lf 3441009) (lf 10134610055) (lf 10134610055)) (lf 58827831861259) (lf 13490512009) (lf 68726792478765)) (node (node (lf 44533509398543) (lf 95667980976156) (lf 44533509398543) (lf 44533509398543)) (lf 97318524526737) (lf 53331750395921) (lf 16443580633)) (node (node (lf 84122774184073) (lf 105565599039546) (lf 84122774184073) (lf 84122774184073)) (lf 12416639155) (lf 119311441748119) (lf 3211543)) (node (lf 106113677861009) (lf 139101174472877) (lf 6510338135) (lf 3293509))) (node (node (node (lf 1138699) (lf 3277175) (lf 1138699) (lf 1138699)) (lf 4094009387) (lf 99740291233316286277107722) (lf 7449976913)) (node (node (lf 3422773267) (lf 12214255651) (lf 3422773267) (lf 3422773267)) (lf 63225878437907) (lf 120410953392339) (lf 14020102025498287898684)) (node (node (lf 32437539397651) (lf 12885729344) (lf 32437539397651) (lf 32437539397651)) (lf 12416639145) (lf 119311441764505) (lf 3178789)) (node (lf 1417379) (lf 1441222253865304120) (lf 13060772240729089523746) (lf 3162451))) (node (node (node (lf 13624369291) (lf 3473791) (lf 13624369291) (lf 13624369291)) (lf 8707709976289488486540) (lf 14027432139) (lf 65428660052019)) (node (node (lf 99516339658901) (lf 1335397) (lf 99516339658901) (lf 99516339658901)) (lf 4094074931) (lf 7852466261) (lf 1720445434319454302)) (node (node (lf 120409073868947) (lf 827470) (lf 120409073868947) (lf 120409073868947)) (lf 1414162721943142426) (lf 121510733439131) (lf 3408175)) (node (lf 12282355879) (lf 1679561) (lf 15571108038) (lf 3178845))))) (node (node (node (node (node (lf 155655) (lf 3408225) (lf 155655) (lf 155655)) (lf 3288670247) (lf 1876181) (lf 1908841)) (node (node (lf 86321394720907) (lf 95667175669776) (lf 86321394720907) (lf 86321394720907)) (lf 26941189316623) (lf 15906513101) (lf 13651122102529593851954)) (node (node (lf 1677910035) (lf 16912449571) (lf 1677910035) (lf 1677910035)) (lf 4094074901) (lf 14564368595) (lf 1056833)) (node (node (lf 981886983751221386) (lf 119861129461846) (lf 981886983751221386) (lf 981886983751221386)) (lf 12550824091) (lf 120410617757850) (lf 3309875))) (node (node (node (lf 1543626759) (lf 3441003) (lf 1543626759) (lf 1543626759)) (lf 12416524425) (lf 7047028807) (lf 130307900137643)) (node (node (lf 3154239495) (lf 105563317338136) (lf 3154239495) (lf 3154239495)) (lf 3288719405) (lf 100949364644900102929432590) (lf 16443662517)) (node (node (lf 118209782145159) (lf 105565330604086) (lf 118209782145159) (lf 118209782145159)) (lf 65424767508519) (lf 48934106488855) (lf 3178761)) (node (node (lf 8117414157133615939724) (lf 16241279072) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 95509714816837451367415836) (lf 139103053766861) (lf 3375425))) (node (node (node (lf 13356032135) (lf 3359091) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 14564270217) (lf 139104127639725)) (node (node (lf 7674566190327676371080) (lf 10469621788) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 797232803100295312) (lf 14027423888) (lf 16376463544)) (node (node (lf 6789122479188201341064) (lf 12483035194) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107859607) (lf 972895731106496662) (lf 3244315)) (node (lf 417827) (lf 1581243) (lf 778331) (lf 3342663))) (node (node (node (lf 2885804043) (lf 3219847) (lf 2885804043) (lf 2885804043)) (lf 7315365933) (lf 128657491853515) (lf 13577380159482921549872)) (node (node (lf 12013707411) (lf 12886237248) (lf 12013707411) (lf 12013707411)) (lf 133602810945683) (lf 120410953375891) (lf 139104597409980)) (node (node (lf 3959644171) (lf 639043) (lf 3959644171) (lf 3959644171)) (lf 106115288604825) (lf 14564270233) (lf 3326245)) (node (lf 1876141) (lf 12953559201) (lf 827491) (lf 3424599)))) (node (node (node (node (lf 9518817198302440800262) (lf 3514795) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825606697) (lf 43435608825863) (lf 1908905)) (node (node (lf 112711552868493) (lf 9664315408) (lf 112711552868493) (lf 112711552868493)) (lf 11142328842871013457958) (lf 8707854109071898132620) (lf 133605898215603)) (node (node (lf 47832447000599) (lf 105564793733166) (lf 47832447000599) (lf 47832447000599)) (lf 12148170901) (lf 14832836821) (lf 3195139)) (node (node (lf 103914654638235) (lf 128657222615126) (lf 103914654638235) (lf 103914654638235)) (lf 35738222026805) (lf 68725987057755) (lf 3506487))) (node (node (node (lf 4764917767) (lf 3178861) (lf 4764917767) (lf 4764917767)) (lf 1400875) (lf 5436416009) (lf 129758144315562)) (node (node (lf 96216999387275) (lf 119856968712216) (lf 96216999387275) (lf 96216999387275)) (lf 4362477615) (lf 5436465229) (lf 16980549813)) (node (node (lf 31337759301653) (lf 119858981978166) (lf 31337759301653) (lf 31337759301653)) (lf 65424633258007) (lf 65426780905495) (lf 3195149)) (node (node (lf 157236471218198) (lf 16241279077) (lf 157236471218198) (lf 157236471218198)) (lf 139100906021045) (lf 139103053652125) (lf 3506497))) (node (node (node (lf 84122371432583) (lf 3539315) (lf 84122371432583) (lf 84122371432583)) (lf 129205167055019) (lf 58829174317131) (lf 1135037413527748780)) (node (node (lf 7674638256168252833928) (lf 10469810204) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 63228026216531) (lf 2072701)) (node (node (lf 7969822190145161576584) (lf 133053390143546) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558569) (lf 53332287348821) (lf 3522845)) (node (lf 1466531) (lf 1532079) (lf 53332555800657) (lf 3244363))) (node (node (node (lf 5033517067) (lf 3473789) (lf 5033517067) (lf 5033517067)) (lf 15906218155) (lf 5436448843) (lf 65428794531939)) (node (node (lf 14161207443) (lf 14362001443) (lf 14161207443) (lf 14161207443)) (lf 6863008549520194945170) (lf 1089988771796639890) (lf 1139544861982818492)) (node (node (lf 50031738707979) (lf 1876035) (lf 50031738707979) (lf 50031738707979)) (lf 7084382990303170461848) (lf 51133398212635) (lf 3326247)) (node (lf 30239724216359) (lf 581699) (lf 1876195) (lf 3293529)))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 1204363) (lf 1204363)) (lf 7046766601) (lf 14430052551) (lf 59930565173291)) (node (node (lf 1171471) (lf 9664503824) (lf 1171471) (lf 1171471)) (lf 11879702699) (lf 44535523106831) (lf 133605831098546)) (node (node (lf 5838659591) (lf 119858445107246) (lf 5838659591) (lf 5838659591)) (lf 12685058197) (lf 14832803989) (lf 3326211)) (node (node (lf 103914386186381) (lf 14630559834) (lf 103914386186381) (lf 103914386186381)) (lf 33539064504349) (lf 53332555767837) (lf 3391803))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (lf 32438747488267) (lf 99135754527527676485877768) (lf 8389501035)) (node (node (lf 95667176464518) (lf 133051108442136) (lf 95667176464518) (lf 95667176464518)) (lf 4362477609) (lf 53331750412305) (lf 7986896951)) (node (node (lf 10330573011789929414664) (lf 128655075131446) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 11437512781245968695318) (lf 103367511432038939215052822) (lf 3522833)) (node (node (lf 88521223381137) (lf 133056611369066) (lf 88521223381137) (lf 88521223381137)) (lf 106115557138589) (lf 1135028616763637916) (lf 3195205))) (node (node (node (lf 110512261243017) (lf 3162487) (lf 110512261243017) (lf 110512261243017)) (lf 8633859947400709554314) (lf 58829979607051) (lf 7449960527)) (node (node (lf 1812127763) (lf 138548935098396) (lf 1812127763) (lf 1812127763)) (lf 32439284424723) (lf 102157552558725185994768402) (lf 14020102025498824900700)) (node (node (lf 1946378251) (lf 117660629778496) (lf 1946378251) (lf 1946378251)) (lf 11511025036863824265240) (lf 53332287234073) (lf 3473695)) (node (lf 368681) (lf 35738222010417) (lf 12987084341976450695248) (lf 3457359))) (node (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (lf 12684992653) (lf 7315529805) (lf 64329148424243)) (node (node (lf 29138736029715) (lf 786467) (lf 29138736029715) (lf 29138736029715)) (lf 8929061901273685835922) (lf 6241820755) (lf 974959)) (node (node (lf 102814874558603) (lf 14362001486) (lf 102814874558603) (lf 102814874558603)) (lf 1414163272303001642) (lf 12765570287955624935450) (lf 3309867)) (node (lf 11745435815) (lf 630857) (lf 15638225095) (lf 3473755)))) (node (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 117661167575174) (lf 13355938164705535475754)) (node (node (lf 5301739535) (lf 10939990040) (lf 5301739535) (lf 5301739535)) (lf 11745419407) (lf 61028197556239) (lf 13724904574675183108148)) (node (node (lf 100615582834823) (lf 128654538260526) (lf 100615582834823) (lf 100615582834823)) (lf 31339772796967) (lf 48934106587207) (lf 3514795)) (node (node (lf 121508719730829) (lf 138553095848026) (lf 121508719730829) (lf 121508719730829)) (lf 35738221977629) (lf 105180088500219139439820828) (lf 3522875))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (lf 90067113590792198824411146) (lf 14564335817) (lf 8389501005)) (node (node (lf 10035389090457605750796) (lf 100066027552796) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 97318524493969) (lf 6510223433) (lf 16443580601)) (node (node (lf 101715094462613) (lf 12482797626) (lf 101715094462613) (lf 101715094462613)) (lf 101717107957927) (lf 119311441649815) (lf 3277079)) (node (lf 105563922071704) (lf 139101174472861) (lf 6510338127) (lf 3342661))) (node (node (node (lf 1006739467) (lf 3309943) (lf 1006739467) (lf 1006739467)) (lf 7315234859) (lf 129207314784459) (lf 7449976881)) (node (node (lf 5570256915) (lf 12215148598) (lf 5570256915) (lf 5570256915)) (lf 92487031301390908245950482) (lf 133605092925651) (lf 139104664527069)) (node (node (lf 32437539397643) (lf 15369502784) (lf 32437539397643) (lf 32437539397643)) (lf 12416639129) (lf 14564384969) (lf 3195173)) (node (lf 1417385) (lf 1441222253865304112) (lf 13060808269526108487714) (lf 3277139))) (node (node (node (lf 13624500363) (lf 3506559) (lf 13624500363) (lf 13624500363)) (lf 1433647) (lf 14832738507) (lf 13651122103080490647634)) (node (node (lf 117108525703317) (lf 15704342563) (lf 117108525703317) (lf 117108525703317)) (lf 7852171315) (lf 5973385237) (lf 1056893)) (node (node (lf 120409073868939) (lf 1876046) (lf 120409073868939) (lf 120409073868939)) (lf 12685107379) (lf 120960977617098) (lf 3457327)) (node (lf 11745419399) (lf 1745097) (lf 15571108006) (lf 3244381))))) (node (node (node (node (node (lf 286727) (lf 3440993) (lf 286727) (lf 286727)) (lf 3825541159) (lf 125358554317000) (lf 7047028777)) (node (node (lf 95118293049483) (lf 100065222246416) (lf 95118293049483) (lf 95118293049483)) (lf 61026184060943) (lf 15906611405) (lf 134706483716307)) (node (node (lf 1677910023) (lf 16912769148) (lf 1677910023) (lf 1677910023)) (lf 7852236853) (lf 14832804051) (lf 8657838145)) (node (node (lf 1286173) (lf 14362083414) (lf 1286173) (lf 1286173)) (lf 102816351084699) (lf 1810525) (lf 3359031))) (node (node (node (lf 2617368583) (lf 3457387) (lf 2617368583) (lf 2617368583)) (lf 15637881001) (lf 4899528713) (lf 129207851638955)) (node (node (lf 5301723143) (lf 10201096216) (lf 5301723143) (lf 5301723143)) (lf 35737416622121) (lf 100949364644899552838074382) (lf 139104664576213)) (node (node (lf 819738705199775878) (lf 12214362166) (lf 819738705199775878) (lf 819738705199775878)) (lf 65424767508503) (lf 65426915254295) (lf 3211529)) (node (node (lf 8117414155484147122316) (lf 16912449632) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 95509714830349899516968988) (lf 121510733389981) (lf 3408193))) (node (node (node (lf 40133852209159) (lf 3391859) (lf 40133852209159) (lf 40133852209159)) (lf 102815948431499) (lf 15638012041) (lf 130307900154029)) (node (node (lf 7674638247921714299016) (lf 117658213859356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 864788446912544912) (lf 14027391120) (lf 16376332472)) (node (node (lf 7969714099905612644488) (lf 12483076154) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 828762948696850582) (lf 118761685827734) (lf 3326235)) (node (lf 811043) (lf 1581239) (lf 6376054863) (lf 3424585))) (node (node (node (lf 5033287691) (lf 3375485) (lf 5033287691) (lf 5033287691)) (lf 7315234829) (lf 119860459298954) (lf 13577380159482921353264)) (node (node (lf 14161191059) (lf 1335363) (lf 14161191059) (lf 14161191059)) (lf 133603213631667) (lf 133605092909203) (lf 139104597278908)) (node (node (lf 6107127819) (lf 14362001475) (lf 6107127819) (lf 6107127819)) (lf 12953526441) (lf 977398781112287384) (lf 3162407)) (node (lf 1876149) (lf 12953526449) (lf 860261) (lf 3490135)))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (lf 3288670217) (lf 47834057990151) (lf 15638012073)) (node (node (lf 112711552966797) (lf 117657408552976) (lf 112711552966797) (lf 112711552966797)) (lf 11142328842871013457934) (lf 44535523139655) (lf 134156727894226)) (node (node (lf 3691175955) (lf 11677491246) (lf 3691175955) (lf 3691175955)) (lf 16443154611) (lf 16443449557) (lf 3227907)) (node (node (lf 121506840682651) (lf 133055269191766) (lf 121506840682651) (lf 121506840682651)) (lf 35738222026797) (lf 53332555816989) (lf 3522871))) (node (node (node (lf 4765048839) (lf 3244397) (lf 4765048839) (lf 4765048839)) (lf 32438747504683) (lf 7047159881) (lf 1062978719843958954)) (node (node (lf 96216999387271) (lf 10201333784) (lf 96216999387271) (lf 96216999387271)) (lf 3288719377) (lf 53331750412361) (lf 16443416757)) (node (node (lf 48929945346057) (lf 12214599734) (lf 48929945346057) (lf 48929945346057)) (lf 65424633159703) (lf 103367511432038939215151174) (lf 3244303)) (node (node (lf 157236471218190) (lf 16242221170) (lf 157236471218190) (lf 157236471218190)) (lf 103916399599773) (lf 1135028616763703500) (lf 3522881))) (node (node (node (lf 92918464454791) (lf 3277173) (lf 92918464454791) (lf 92918464454791)) (lf 129204361715851) (lf 58829979639883) (lf 909419)) (node (node (lf 1204243) (lf 15369207836) (lf 1204243) (lf 1204243)) (lf 32439284441139) (lf 50033618214931) (lf 68727329366109)) (node (node (lf 7969822190145161560200) (lf 138550948364346) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558553) (lf 53332287348809) (lf 3359007)) (node (lf 1859747) (lf 1499311) (lf 106390194929471084095537232) (lf 3342667))) (node (node (node (lf 10403029131) (lf 3506557) (lf 10403029131) (lf 10403029131)) (lf 12685025453) (lf 6241755211) (lf 65428794531923)) (node (node (lf 12013756563) (lf 14362632278) (lf 12013756563) (lf 12013756563)) (lf 8929061901273753084066) (lf 1089990970819895442) (lf 1056887)) (node (node (lf 85232590957988797898440714) (lf 15704342595) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1531963) (lf 50033349713947) (lf 3162411)) (node (lf 30239724199943) (lf 614467) (lf 1908965) (lf 3359067)))) (node (node (node (node (lf 1335435) (lf 3342691) (lf 1335435) (lf 1335435)) (lf 11879653543) (lf 118210990497927) (lf 59930564976683)) (node (node (lf 1140973579) (lf 128652524994576) (lf 1140973579) (lf 1140973579)) (lf 97318524477583) (lf 61028331806735) (lf 2007157)) (node (node (lf 5838921751) (lf 11677728814) (lf 5838921751) (lf 5838921751)) (lf 16443220149) (lf 16443416725) (lf 3350935)) (node (node (lf 121508719763613) (lf 15369715802) (lf 121508719763613) (lf 121508719763613)) (lf 68723570860085) (lf 68725987057741) (lf 3440955))) (node (node (node (lf 11208302727) (lf 3375473) (lf 11208302727) (lf 11208302727)) (lf 58827831894059) (lf 14564270279) (lf 7315742797)) (node (node (lf 95667109314694) (lf 138548666662936) (lf 95667109314694) (lf 95667109314694)) (lf 4362477585) (lf 5436465169) (lf 7986667575)) (node (node (lf 10330573028832560988180) (lf 133053121708086) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 11437512781245968597014) (lf 103367511432038389123694614) (lf 3424531)) (node (node (lf 106113677893785) (lf 138554169589866) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472885) (lf 1135028616360984732) (lf 3227973))) (node (node (node (lf 900812294115631238) (lf 3211639) (lf 900812294115631238) (lf 900812294115631238)) (lf 1417261) (lf 99739700883462732043010058) (lf 7449960495)) (node (node (lf 3422740499) (lf 11677319203) (lf 3422740499) (lf 3422740499)) (lf 63225878470707) (lf 102158438002440724053245970) (lf 14020102025498824900668)) (node (node (lf 3959660571) (lf 119859653066816) (lf 3959660571) (lf 3959660571)) (lf 12416639157) (lf 12691760790363645214744) (lf 3490079)) (node (lf 434217) (lf 1441187618913452080) (lf 12987084341976450662480) (lf 3490127))) (node (node (node (lf 13624270987) (lf 3408255) (lf 13624270987) (lf 13624270987)) (lf 15906349229) (lf 5436448781) (lf 65428660183123)) (node (node (lf 10182981059645553156114) (lf 1335392) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1482805) (lf 7852433491) (lf 974943)) (node (node (lf 120407060603019) (lf 14630469710) (lf 120407060603019) (lf 120407060603019)) (lf 1414163272303001626) (lf 12765570287405265141786) (lf 3326251)) (node (lf 12282306727) (lf 696393) (lf 15638225063) (lf 3490139)))) (node (node (node (node (lf 1006706695) (lf 3342697) (lf 1006706695) (lf 1006706695)) (lf 12416589993) (lf 1646665) (lf 13355938164705535279146)) (node (node (lf 43433863553039) (lf 95667712540696) (lf 43433863553039) (lf 43433863553039)) (lf 792729753094504590) (lf 61028197523471) (lf 13724936101521842143284)) (node (node (lf 118207768879239) (lf 133052584837166) (lf 118207768879239) (lf 118207768879239)) (lf 31339772796951) (lf 65426915254355) (lf 3547567)) (node (node (lf 6936696433977169445004) (lf 827488) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723839311925) (lf 105181121517887267174711324) (lf 3277117))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (lf 90068884478223274941366282) (lf 15638077641) (lf 8389500973)) (node (node (lf 10035389090457605750792) (lf 102265050841116) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 106114751766673) (lf 53331750363153) (lf 16443449529)) (node (node (lf 101715631349911) (lf 12482887738) (lf 101715631349911) (lf 101715631349911)) (lf 101717107957911) (lf 118211661586583) (lf 3424537)) (node (lf 105563922038928) (lf 139100905971869) (lf 794719) (lf 3162439))) (node (node (node (lf 1812045835) (lf 3342711) (lf 1812045835) (lf 1812045835)) (lf 4094042157) (lf 120410282221707) (lf 7449747505)) (node (node (lf 5570453523) (lf 12482723875) (lf 5570453523) (lf 5570453523)) (lf 92487031319405306755432466) (lf 118211795902611) (lf 139104664527037)) (node (node (lf 50031738724379) (lf 128655746220096) (lf 50031738724379) (lf 50031738724379)) (lf 106115288703129) (lf 119311441666201) (lf 3227941)) (node (lf 1482921) (lf 1441222253865271344) (lf 16309379299) (lf 3342675))) (node (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 26941189349415) (lf 15906480331) (lf 13651122103080490647602)) (node (node (lf 954862087250813074) (lf 15704809578) (lf 954862087250813074) (lf 954862087250813074)) (lf 4094107701) (lf 7852499029) (lf 8658067553)) (node (node (lf 837755303000948874) (lf 15704342606) (lf 837755303000948874) (lf 837755303000948874)) (lf 12685107355) (lf 990912328639266970) (lf 3506479)) (node (lf 12282290311) (lf 1876169) (lf 127558517047462) (lf 3342685))))) (node (node (node (node (node (lf 548871) (lf 3473761) (lf 548871) (lf 548871)) (lf 2751782921) (lf 1630279) (lf 1621353596925313064)) (node (node (lf 95118293082253) (lf 102264245534736) (lf 95118293082253) (lf 95118293082253)) (lf 25841409253391) (lf 14832738445) (lf 134706483716275)) (node (node (lf 3691192343) (lf 100067235512366) (lf 3691192343) (lf 3691192343)) (lf 12416622771) (lf 16443416787) (lf 3162371)) (node (node (lf 10478164998020038606868) (lf 14362124374) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 846779546229620890) (lf 53332555817045) (lf 3408183))) (node (node (node (lf 4764852231) (lf 3506539) (lf 4764852231) (lf 4764852231)) (lf 15637749897) (lf 5973352521) (lf 129758144512202)) (node (node (lf 5301985295) (lf 10201186328) (lf 5301985295) (lf 5301985295)) (lf 3288719401) (lf 1712209) (lf 139104664576181)) (node (node (lf 963870385950048390) (lf 12214452278) (lf 963870385950048390) (lf 963870385950048390)) (lf 30239992635415) (lf 65426781003847) (lf 3326217)) (node (node (lf 8117414157133615890572) (lf 15704342629) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472891) (lf 139103053766813) (lf 3440961))) (node (node (node (lf 9740205152083120300038) (lf 3424627) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 129205167038635) (lf 1663051) (lf 139104127393965)) (node (node (lf 7674638256168252850316) (lf 119857237147676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 864788446912512144) (lf 1728595) (lf 134155989614776)) (node (node (lf 7969822190145161576596) (lf 15369453626) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515577) (lf 118211594469526) (lf 3391773)) (node (lf 1368227) (lf 1581231) (lf 778327) (lf 3162443))) (node (node (node (lf 2885902347) (lf 3391869) (lf 2885902347) (lf 2885902347)) (lf 11879686315) (lf 128656552321162) (lf 13577380159482652917808)) (node (node (lf 10403111059) (lf 639011) (lf 10403111059) (lf 10403111059)) (lf 133602945163411) (lf 133605361344659) (lf 139104060407996)) (node (node (lf 6107389979) (lf 14630469699) (lf 6107389979) (lf 6107389979)) (lf 12953526425) (lf 1794139) (lf 3211559)) (node (lf 1026919682631073954) (lf 12953460897) (lf 893029) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (lf 7046832169) (lf 12027628456416746422278) (lf 1925227)) (node (node (lf 918828891648401546) (lf 119856431841296) (lf 918828891648401546) (lf 918828891648401546)) (lf 11142328842871013425166) (lf 61028331806795) (lf 134156727894194)) (node (node (lf 5838659603) (lf 11677581358) (lf 5838659603) (lf 5838659603)) (lf 12685090997) (lf 14564368533) (lf 3260675)) (node (node (lf 86322065875085) (lf 138552827412566) (lf 86322065875085) (lf 86322065875085)) (lf 35738222026781) (lf 68725718605853) (lf 3211577))) (node (node (node (lf 79187223900077411688054791) (lf 3309933) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 58827026571307) (lf 5973286921) (lf 129207784521898)) (node (node (lf 79174434898054) (lf 15369175064) (lf 79174434898054) (lf 79174434898054)) (lf 35737416605713) (lf 5436465225) (lf 9298262528114529304756)) (node (node (lf 48932092846103) (lf 12214640694) (lf 48932092846103) (lf 48932092846103)) (lf 11437233557518980268054) (lf 103366625961301253300994070) (lf 3457297)) (node (node (lf 157236471185422) (lf 16912449637) (lf 157236471185422) (lf 157236471185422)) (lf 139100906021037) (lf 995415378645057692) (lf 3547567))) (node (node (node (lf 92919001391241) (lf 3309941) (lf 92919001391241) (lf 92919001391241)) (lf 129205167022219) (lf 50033081278475) (lf 909391)) (node (node (lf 1543675923) (lf 128653330300956) (lf 1543675923) (lf 1543675923)) (lf 63225610018867) (lf 63227757748243) (lf 68727329366077)) (node (node (lf 1269787) (lf 12885450816) (lf 1269787) (lf 1269787)) (lf 35737953542169) (lf 53332287348761) (lf 3408159)) (node (lf 368675) (lf 105565600006318) (lf 12986944728738600517712) (lf 3359055))) (node (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (lf 11879686285) (lf 7315497035) (lf 65428794531891)) (node (node (lf 14161240211) (lf 14630469667) (lf 14161240211) (lf 14161240211)) (lf 8929043885775664726162) (lf 1744981) (lf 1056879)) (node (node (lf 102814874558611) (lf 16241279043) (lf 102814874558611) (lf 102814874558611)) (lf 33539064487963) (lf 12765570287955625001034) (lf 3195179)) (node (lf 10846892702916925472774) (lf 680003) (lf 1941733) (lf 3391835)))) (node (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (lf 12416524455) (lf 13490512007) (lf 58830516477995)) (node (node (lf 1140973575) (lf 133050571571216) (lf 1140973575) (lf 1140973575)) (lf 11745452199) (lf 61028197556295) (lf 68727329415253)) (node (node (lf 84023517546404981246148614) (lf 11677769774) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 16443154581) (lf 9003002018649834406036) (lf 3449251)) (node (node (lf 103914386137229) (lf 128657491050586) (lf 103914386137229) (lf 103914386137229)) (lf 68723570860077) (lf 53332555702301) (lf 3473723))) (node (node (node (lf 13355786375) (lf 3408241) (lf 13355786375) (lf 13355786375)) (lf 58827026554891) (lf 15638012103) (lf 7315742765)) (node (node (lf 1187857) (lf 10469269532) (lf 1187857) (lf 1187857)) (lf 106114751783085) (lf 6510223437) (lf 1684411689229533238)) (node (node (lf 10330573028832560988168) (lf 138550679928886) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 11437512780695877238806) (lf 119311441748167) (lf 3277077)) (node (node (lf 106113677893777) (lf 138554706460786) (lf 106113677893777) (lf 106113677893777)) (lf 106115557073053) (lf 6510338139) (lf 3260741))) (node (node (node (lf 900812294652502150) (lf 3252619) (lf 900812294652502150) (lf 900812294652502150)) (lf 3288703019) (lf 99740291179273090748661770) (lf 7449731119)) (node (node (lf 5570224147) (lf 11678277678) (lf 5570224147) (lf 5570224147)) (lf 63225610002451) (lf 102158438020455122562727954) (lf 14020102025498824769596)) (node (node (lf 6107144219) (lf 12885688384) (lf 6107144219) (lf 6107144219)) (lf 12953526455) (lf 14564384981) (lf 3522847)) (node (lf 10773348927599370633250) (lf 11806492703664571351088) (lf 1859683) (lf 3539279))) (node (node (node (lf 11476885643) (lf 3441023) (lf 11476885643) (lf 11476885643)) (lf 15906218125) (lf 7315628109) (lf 65428660183091)) (node (node (lf 86321931657363) (lf 1876003) (lf 86321931657363) (lf 86321931657363)) (lf 3825639475) (lf 6241853525) (lf 909407)) (node (node (lf 120409073885339) (lf 786510) (lf 120409073885339) (lf 120409073885339)) (lf 1414163272302936090) (lf 121510733439179) (lf 3359023)) (node (lf 11342766215) (lf 11953940565911115726914) (lf 15637995687) (lf 3539291)))) (node (node (node (node (lf 2617319431) (lf 3359083) (lf 2617319431) (lf 2617319431)) (lf 11879653513) (lf 5436416071) (lf 13355938164155175485482)) (node (node (lf 3154239499) (lf 100065759117336) (lf 3154239499) (lf 3154239499)) (lf 1450033) (lf 100949364644900102929465414) (lf 16980549875)) (node (node (lf 118209782161559) (lf 138550143057966) (lf 118209782161559) (lf 118209782161559)) (lf 65424767508531) (lf 48934106587159) (lf 3383707)) (node (node (lf 8117288054694580748428) (lf 1876064) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311917) (lf 139103053766869) (lf 3326269))) (node (node (node (lf 11208417415) (lf 3506545) (lf 11208417415) (lf 11208417415)) (lf 90068884532266470469812234) (lf 14027399305) (lf 110016824868412175078228012)) (node (node (lf 97316510998665) (lf 105563585773596) (lf 97316510998665) (lf 97316510998665)) (lf 106114751733905) (lf 6510223377) (lf 15638143161)) (node (node (lf 101715094462601) (lf 117660227125306) (lf 101715094462601) (lf 101715094462601)) (lf 12416639143) (lf 118761685926086) (lf 3490073)) (node (lf 319523) (lf 139100905906333) (lf 6376087639) (lf 3211591))) (node (node (node (lf 5033271307) (lf 3449251) (lf 5033271307) (lf 5033271307)) (lf 3288702989) (lf 129206375243915) (lf 7315529777)) (node (node (lf 82814444134824463330082835) (lf 12483584058) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 133602945179827) (lf 133605361361107) (lf 139104664395965)) (node (node (lf 3959644179) (lf 133053792796736) (lf 3959644179) (lf 3959644179)) (lf 12953526453) (lf 14564384921) (lf 3260709)) (node (lf 1876137) (lf 12953559225) (lf 1089999767986790562) (lf 3359063))) (node (node (node (lf 1155085) (lf 85771570872336) (lf 1155085) (lf 1155085)) (lf 26941189349391) (lf 13758980237) (lf 13651122103080490516530)) (node (node (lf 954862087519248530) (lf 16241279011) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825639445) (lf 6241820693) (lf 8658067521)) (node (node (lf 981886983818403986) (lf 16241279054) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916399648939) (lf 120960977617050) (lf 3522863)) (node (lf 6715398561535624495238) (lf 1745101) (lf 15570878630) (lf 3318163))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242a4dcc5e70c7d 0x22224ddc2ad056a 0x26ee4dd88830556 0x12c432785bb093d) (w 0x26fe21d8404937b 0x1e8c4e0c8730e99 0x1e8a4e2c1ab1387 0x270c1ed49c790e6)) (q (w 0x1eb638e87ac9393 0x1d541ee871b0f55 0x27360b389429397 0x10124e7c5dd0bf1) (w 0x21cc3bb455d8aba 0x274e42f880493a3 0x20024eac5bd0ba9 0x27660d789d79382))) (q (q (w 0x276e38f88710df1 0x21c24eec8731001 0x277e37c880110e6 0x21cc3c849e18baa) (w 0x278e4e387768f23 0x20d24f2c479137d 0x27a643889e790e6 0x6b44f5c71d0ead)) (q (w 0x1ed442b882c93db 0x1cc231fc3f70c7e 0x274441a47319016 0x27c615583dc93df) (w 0x21f24f9c87b0df1 0x1d5e3ab86f90e3a 0x27d63bd883d0ea5 0x15124fbc4bf0ba9)))) (q (q (q (w 0x59c0d649f9823a 0x27f611a828c93f7 0x27fe0e582e90031 0xb6c3ac88610f01) (w 0xe441eb42db83ae 0x280601a80568f03 0x6ba501c9f50359 0xc1c1754a05820e)) (q (w 0x9a413586e2940f 0x282e3c887a29413 0x1bf41c883d906e6 0x283e0da8956941b) (w 0x1ed2508c3bb0345 0x166c1fb87fb10ae 0x284e0fc85fa8b37 0x1a4250ac55f0d91))) (q (q (w 0x270c0d74a178d3e 0x21a44014a1987b6 0x23b400c4a1b90ce 0x287e4058808943b) (w 0x288e2e98a218f56 0x1f523e9c83d0fa5 0x28963be87d59016 0x174a38bc7170f11)) (q (w 0x21a43d2478993ae 0x5d400c4a2790ce 0x21cc3f64a2982e2 0x1e62516c8011457) (w 0x21a43c94a2f8e36 0x1fd2518c74f0f27 0x1bf44b04a2f945e 0x2692507c1b5141e))))) (q (q (q (q (w 0x283c3828a338dfe 0x26443828954941f 0x237c5148940946b 0x23c647880189453) (w 0x28a40bb816f02e6 0x28de51588649453 0x6251cc9050031 0x23d400c48e391c6)) (q (w 0x237e46f801891eb 0x1d8c1fb87150f75 0x21de43b86f89477 0x14fa2aec5590ab9) (w 0x1c643bd4a3d89c2 0x28fe3d4828f0ef7 0x1dde38f8777051d 0x5fe0c0801302fd))) (q (q (w 0x6062e485c712e5 0x1e8c3c2c8730f09 0x290e16583749483 0x1b82522c71b0f15) (w 0x1f8a523c5ef0be2 0x292e3a88a4990be 0x21cc3ef4a4d8a66 0x1d364f3874c8fbf)) (q (w 0x2102527c7170ea1 0x248a528c6670e3a 0x62529c9530d6a 0x1c743bf48db91b6) (w 0x295e35a893694ab 0x200252cc5a30809 0x21a44334a5b8fbe 0x1c6e38d875494bb)))) (q (q (q (w 0x1d6a3aac55f0d89 0x297e0eb878f10c6 0x23b64c488ed03cd 0x1b8a530c7b107ed) (w 0x79a531c5ef0be2 0x2542482c9b1120a 0x1c543b14a658c9e 0xbfc3dd871583ae)) (q (w 0x3ac2bf42ff87ee 0x299e34f86c48ec7 0x29a62f585f10d1d 0x1502535ca2107b5) (w 0x92c3154a6d89c6 0x254c358895e94df 0x29ce34f868e94e3 0x18a253ac0770031))) (q (q (w 0x28fc1ed4a778bba 0x29ee43987ce94f3 0x21a43f74a7d9002 0x1b02540c7e114ff) (w 0x1f4c3a94a838d3e 0x260a543c4a3150b 0x17fa544c5c70b86 0xe3c4694a8b83f2)) (q (w 0x271c4384a8d8722 0x252a547c6f907b6 0x247a548c8d1071e 0x2542549c8b90742) (w 0x6ba54ac90b0cae 0x297c1a949cb9396 0x2a5e46b801894bf 0x3fa474c8e90031)))))) (q (q (q (q (q (w 0x17c43464a998616 0x27d40d74a9b8bd6 0xefc0d24a9d851e 0x13742a04a9f8b56) (w 0x202c43d45598ab2 0x1d5e3ab81ae90f7 0x2a862f685f10d85 0x246a551c7191075)) (q (w 0x177a552c6510c9a 0x2642553c0790c56 0x163e46489a50b1e 0x2aa613482750c55) (w 0xf72555c873103d 0x217c4234a3f947e 0x210a556c795108f 0x19f43d1884390e6))) (q (q (w 0x207e4e3881e955f 0x1e1a4e3caab10c9 0xdd2558c84510d2 0x2ad61ec8ab39416) (w 0x1d6455bc8610e0d 0x8dc55cc1d70016 0x21a44224abb845e 0x19f45588332908b)) (q (w 0x2afe11a8290957b 0x2b0614689e307b5 0x1c1e38487070015 0x1b52384ca5d106d) (w 0x282c1bb4ac38d2a 0x1c7638e879a958b 0x21923cdc39112a1 0x1e43174ac78f22)))) (q (q (q (w 0x18c436a4ac980ee 0x1f3e4f387ce9597 0x25da38cc7190f51 0x20ea4f3c5bd0b92) (w 0x167c52c47198e32 0xcca52cc57b1077 0x1d62566c3d91482 0x2b3e0eb87d910c2)) (q (w 0x2092568c1790afd 0xc543704ad3907a 0xb541ba4ad58dce 0x2b6611a861c95af) (w 0x1b9a410c8691041 0x2b761c48adb8c62 0xa3256fc71d06e5 0x21843ec49ef93de))) (q (q (w 0x1f1a570c7b10fb3 0x11543d887c790c2 0x1aa43724ae387ee 0x10e421b822895cb) (w 0x2ba631986d895cf 0x1992575c4e10b05 0xe6445f4aed8c66 0x2bc6285840495df)) (q (w 0x1012579c6950d81 0x8d449c4af5886a 0x1b2418886ae95ef 0xc241e04af98d82) (w 0xb1c0ed82c495f7 0xb1e3018af2858b 0x1992579c6030d91 0x29443bf4afd93de))))) (q (q (q (q (w 0x226e44d80188eff 0x1c7e38f88650db1 0xfdc0058ab70f61 0xb341698ab894a3) (w 0x2141db819c956f 0x1b042f88af895ff 0x2c0e30186c29603 0x1b9a51dca3b03ad)) (q (w 0x14343704b058712 0x260c0ae88c4960f 0x1bf438289609613 0x2c3621a841a9617) (w 0x16ca587ca6b0ba1 0x20fa2d8c5b107fe 0x13842a045b39016 0x168c22d85809623))) (q (q (w 0x27e62ae89f89627 0x15fc58ac5110d19 0x156c3604b1789be 0x8943624b198c1a) (w 0x10d42a042258d82 0x2644424b1b8a8e 0x121c0624b1d920e 0x99451d4b1f8902)) (q (w 0x2c864eb85d084cb 0x2c8e2c1847b0afd 0x2c962e381090355 0x6b2593c8690e9d) (w 0x2ca61c883751462 0x21d2595c9df0ba1 0x1be42b78b2d94fe 0x11242278a50965f)))) (q (q (q (w 0x2cce51883769663 0x119a59ac2750dc1 0x2cde2bf857b00f2 0x2ce61998a4f035d) (w 0x1b84187827503cd 0xf6259dc6c5044a 0x1fb259ec6ff0742 0x145a38fc56f0e3e)) (q (w 0x173259fc53d0a76 0x193c25884a114fa 0x193431986189683 0xdc21c80569687) (w 0x14cc52d85d4968b 0x2d260b381aa968f 0x2d24593cb270fdd 0x15ca5a5c1670ae6))) (q (q (w 0x1fca5a6c44d02ae 0x15bc412c825107a 0x17525a7c44d0c3e 0x12cc0d68b5193ae) (w 0x5540d54b538136 0x1aec19f85fa96ab 0x101426c846496af 0x31c018805696b3)) (q (w 0x162c2b940318196 0x2d7651685d096b7 0x1e843e64b5f8ae2 0x2d8600584570e26) (w 0x20225b1c6410c4d 0xb9434745b38b66 0x175453e849e96cb 0x291652287e496cf))))))) (q (q (q (q (q (q (w 0x6ac5b4ca4f0665 0x1f8c4e985d096d7 0x274e5a881aa8fc7 0x6aa5a8c4b10cc1) (w 0x1f92526c115149a 0x21ee29986f910f6 0x1be25b6c8030ba1 0x16645954b6f90ea)) (q (w 0x2dce350868c96e3 0x2caa5bac3b11171 0x21a443a4b778b16 0x1eec1fb487590ce) (w 0x2de60a781aa8f77 0x2dca5bdc8650da9 0x289c36c4b7d8bba 0x2e0640085d296ff))) (q (q (w 0x277643889dd0b99 0x21ea3f2c80b0fc9 0x93c4ff487b822a 0xbac00982509707) (w 0x2e1e38e887c970b 0x6aa5c4c6f906f2 0x1eb459e4b8b93ae 0x1ebc3c64b3d901a)) (q (w 0x1be4199887d0f1b 0x14fc0208540971b 0x1be443a86d4971f 0x19842d985cc90eb) (w 0xe161c282509723 0x26f45c9c7cf0cc1 0x1e3419b4b958962 0x174c4eb81ac972f)))) (q (q (q (w 0x2e6e1e2890a9733 0xe125cec4b10cc9 0x2e0c5c2438580ee 0x17e42fd804303ea) (w 0x18bc18681e70c16 0x19142ee868d0d26 0x235c5be840508fa 0x28b42e94b859232)) (q (w 0x24240b38571173f 0x6aa5d0c5b70792 0x27a437c4ba3822a 0x203c43087b093d3) (w 0x1ffc42747b187ee 0x1b1c19d8a06974b 0x93c34a868f0677 0x14dc43680190da6))) (q (q (w 0x17e42fd880b0832 0x2e442e686031012 0x247c2c5890f0962 0x244c23e86410c5e) (w 0x136c27284e1080a 0x2e14318891911ae 0x202637a86f30bba 0xf24484816716bd)) (q (w 0x241c263858b0dea 0x9425d3c9110d6a 0x18bc2c080770792 0x101423e84850c8a) (w 0x1b125d4c5dd09be 0x101434785030672 0x2e9c48f86410d3e 0x1ad44838ba91226))))) (q (q (q (q (w 0x246446b88091222 0x1b22404c5dd170a 0x2e9e30585fb042e 0x1a3c3628381140d) (w 0x2e845d381e70d46 0x243c258891911ae 0x101423e86450c5e 0x244426d84e51743)) (q (w 0x17745c284c71232 0x79a5d5c58b0a92 0x141c35184050c8a 0x17745d386c5175b) (w 0x241c44e835b175f 0x235c5d586b50a9e 0x2eae2a48b851232 0x2ea448886b5120d))) (q (q (w 0x2e1448c88d709c2 0x1a3c18381e69753 0x190c34f8ba7175e 0x20242a48bab123e) (w 0x17745c2891911ae 0x1a3a404cba91226 0x202448a4ba98672 0x182c0fa85fa9013)) (q (w 0x1a8c16f868e9757 0x141459d86e4975f 0x190434f84050a06 0x219c4348b6c9677) (w 0x16dc2c586d310cf 0x139c53a858096db 0x18bc0fb8b6d1226 0x182c23e84850bf6)))) (q (q (q (w 0x1a7c5d68405123e 0x246446b86950a0e 0x29d62ee8b850c62 0x106429b8b830675) (w 0x2e4430185f90bf6 0x18bc487864f0962 0x235c20284e908fa 0x1a3c07886311232)) (q (w 0xcee5c285dd14ea 0x103c34d8ba50f81 0x12c425d83050056 0x1734369852d0a62) (w 0x21a440088650fc2 0x1c7c3f687ef10e6 0x9ac31784470ade 0x13bc26d864b1222))) (q (q (w 0x16dc2c5833b07fe 0x246448b890d0ace 0x2e1426386310cd2 0xcee36588090bba) (w 0x191431783850b01 0x137c202847d090a 0x1a3c48983858bba 0x247c2ee8a750676)) (q (w 0x235c48c8b851676 0x1ed41fb433b922a 0x17745d38bac8f6b 0x235c48c8b850a92) (w 0x17742638ba08fdf 0x246459d891f0b16 0x20265c280f111ae 0x1edc1fb84b70ba5)))))) (q (q (q (q (q (w 0xc1434d884d1066 0x21cc40088650da6 0x111c2b7871f0fda 0x2444135854d0c5e) (w 0xffc27784db0c96 0x162c3f7868f1012 0x19a448b890d0b6e 0x15242ee84c70c62)) (q (w 0x2e1459d891f0676 0xcee48a88d71232 0x1dc2fd81f70031 0x2eb431785810c16) (w 0x1014347847d090a 0x244c26f84e7070a 0x2e1448c88d70676 0x454199433b8bba))) (q (q (w 0x198438486d2870b 0x17ec021841a8e13 0x247a3f7c5f90fdb 0x235c19d8b3b0df6) (w 0x1b8219dcb851232 0x111c31548098d3e 0x59c1bc48d78456 0x2e0259dc90914eb)) (q (w 0x21c637c887110e6 0xb7c34848738b16 0x59c2b94b6d8d46 0x1ee63dc83f69703) (w 0x1be25c1c2610c7d 0x29f42e949dd93ba 0x55c5ba8908970b 0x2b841fb4b7582ce)))) (q (q (q (w 0x2e8640587f495c3 0x1be25d2c17b0b05 0xe0459d4b87970e 0x174259dc2cb0456) (w 0x1ec2324b3d967a 0xdd25d6c6290c4e 0x1b8448f4b87970e 0x189a5d8c5850b16)) (q (w 0x2cb42b84bb3888e 0x59c5ad4b2d8df2 0x24243cc880b0fea 0x247c2db83811676) (w 0x244c349868d0d3e 0x24545be840508b6 0x177431384471232 0x6b23fac33b14ee))) (q (q (w 0x101c2514b3b8136 0x2ed61a683dc96fb 0x2a1e04d8a870359 0x28025dbc3570d89) (w 0x38c54c42198432 0xbc60e582f09403 0x1aba0ffc1c703fd 0x7342ef46af8be2)) (q (w 0xbbe0e582ee8bbf 0x94a128c1c904a1 0x72c17942538392 0xbb60e582ec85e7) (w 0x1922175c1cb05d5 0x17bc32546498bde 0x281e0e58a068c97 0x8f254cc3d11375))))) (q (q (q (q (w 0x1c144ea423d8382 0x10461f584109773 0x115a22cc3ed08b1 0xfb422a445787da) (w 0x8fe0e0823e88ab 0x1a72303c5e50c0d 0x17a434d469d8bd2 0xb760e182dc8d37)) (q (w 0x134a26bc3ef09ad 0xfbc26a44d387de 0x8ee0e0823a89ab 0x7ba0f8c1bf03e1) (w 0xfac20741ef837e 0x176e0e285da881f 0x28122ecc1c50bb1 0x4642ac4a058b7a))) (q (q (w 0x2360468a9e8ab3 0x2d6a54fc5c31691 0x1c044fb4b498b6e 0xb6e0e182da93ef) (w 0x2e525a0c7011681 0xfb45b04b5b8e02 0x2a9e0e68aa696c3 0x2d1a55dc1c11575)) (q (w 0xfb459845b98b72 0x2c3e3828b0e9663 0x2d4a5a3c5bb16cd 0x16dc5bb4b538b92) (w 0x274e2de89d296cf 0x2d7a5bbc7011721 0x1ad443d4b5f8b6e 0x2a1e2e48a8690f7)))) (q (q (q (w 0x2de2439c5bd10e5 0x1c440054b798b7a 0x1c4e389800a8e23 0x2a385c70b0015) (w 0x1c3c005470d8e1a 0xbe390802e8017 0x75a06fc73501bd 0x1d6c0eb470f8eb2)) (q (w 0x1cd63ae81d68e43 0x75a3acc75f03ad 0x1ecc1fb41d78ec2 0xfde3db83f68eb7) (w 0x1ada219c7c50865 0x215435b475d90b2 0x1d8642d86b68ebf 0x1ada3d9c85d0d6d))) (q (q (w 0x21f437c46b790a6 0x1be643c86f88f6f 0x1cf23a3c8690e8d 0x217c017473d90be) (w 0x37e42f80de805f 0x1cba219c85f0865 0x202c39f472f907a 0x1d2640587488e7f)) (q (w 0x1d02399c7af0e65 0x1ebc3a547418f5e 0x1ebe430880e8e97 0x1d923dec8610f79) (w 0x21843b6476590c2 0x1ade43086b68edb 0x1caa3e2c8631021 0x218c3b7472b90c6)))))))) (q (q (q (q (q (q (q (w 0x1f2643187c88edf 0x1c82385c8630e15 0x218c3ad472190c6 0x1c3642b870c8eb7) (w 0x1ed239ac8570e69 0x20cc00547b590ae 0x1d6641987588017 0x1f021fbc83307ed)) (q (w 0x1ffc3f547c18ffe 0x1c463ff87108fd7 0x1c9a3dcc7ff0f71 0x1e843a247278f42) (w 0x1dae3d0876a8e8b 0x1e7a3bac7a10ee9 0x1e84389479f8f42 0x71e0e380188e27))) (q (q (w 0x620e6c1cd0031 0x72c00c41c98392 0x7660ec80188397 0x623d0c8e50031) (w 0x240400c47ff91f2 0x6647e80189017 0x79a008c01103cd 0x5c0f34015802a)) (q (w 0x79e1f885da802f 0x79a2ecc3f10bb1 0x178c2ec41e78bc6 0x176e2f585de8bb3) (w 0x2e8a2efc6ff0f01 0x16ec5a047818b8e 0x20463278b5a901f 0x2a9a419c5c31695)))) (q (q (q (w 0x1bf45b3483d80ee 0x21562e3887a90a7 0x13a242bc6fd10e5 0x216607881cb0832) (w 0x281a42dc79306e9 0x440e5433d867a 0xe3c1ec485d802a 0x21864ed87a290bf)) (q (w 0x1872431c9e90cc9 0x1c64332486986e2 0x1e0e388878290e7 0xcca42dc85b0e9d) (w 0x141458a48798f1a 0x1a3c283869290f7 0x239654281ac90fb 0x9d432448f9894a))) (q (q (w 0xe7c38a48fd8dca 0x10342048a509203 0xe4438c83da954f 0x2d065518664962b) (w 0x13a25a5c0eb09d1 0x175c3494b5b81e2 0x79c389881496cf 0x21ce43983da9723)) (q (w 0x2a5a5cac86107b9 0x2e8e00a80170022 0xb2c5ddc4c70d21 0x12d447284a0977b) (w 0x131c5b348e58136 0x8c451d4b678596 0x2f063198862977f 0x6aa5e1c4190a8d))))) (q (q (q (q (w 0x2cc25e2c9f30e36 0x1eb41ec4bc789a2 0x2f2e32789da9793 0x1c7e319844d0e3d) (w 0x24641af83651745 0x218643083d8979b 0x127a5e7cb270ae1 0x2f4632786610f9e)) (q (w 0x192a5b5c2d516d5 0x4042a24bd384d6 0x2f5e318866097ab 0x1a5433d4bd98dc2) (w 0x1ee440d4bdb8bae 0x2e3c0738a9697bb 0x1e454b4bdf8a82 0x2e3c2bd857f01ce))) (q (q (w 0x2f8e26c8be18a82 0x28ea43ac63310e9 0x19825f2c63d0c76 0x18cc3304be793d2) (w 0x190c1878ba297d3 0x89436286e10dca 0x103a5f5c9190d52 0x1b825f6c7130f86)) (q (w 0x2fbe35488fd91fa 0x16025f8c14f0afd 0x2fd62238bf3829e 0x15ea5fbc6a90dc1) (w 0x131c2a04bf9888e 0x2ff634a86c497f7 0x1c643334bff868e 0x1efc2084c0187ba)))) (q (q (q (w 0x2e8e48c8ba29807 0x2cba570cae109a9 0x1732597c653089a 0x287c296856f091a) (w 0x2dbc4f98a4914fe 0x12442e6448d90ee 0x29fc52488030a5a 0x296c2964c058fe2)) (q (w 0x15bc24784970b9a 0x1042246c48d180a 0x12844de8497804e 0x1732602c4b10c9e) (w 0x12c44ee4c07943e 0x132c24649dd8c9e 0x9c38987c2891b 0x128460284d100c2))) (q (q (w 0x12c42b78573137a 0x16a42d58404980b 0x22e4605c6e71813 0x2dd648c815716ea) (w 0x131c31384470add 0x2c1a606c7f50bba 0x2dd42b94b078a16 0x101c263853e981f)) (q (w 0x14fc07584ec9823 0x176433e4c138a8a 0x305e20985f8982b 0x125e2508497093d) (w 0x18401380db1721 0x12842b9856f0c32 0x29ec5158aab093e 0x2e4622685cd1002)))))) (q (q (q (q (q (w 0x1efc26a83f5092d 0x36c005870b0fb6 0x15cc2b78061004e 0x29ec515849f0942) (w 0x189a60cc5cd1002 0x136c3464c1b8bba 0x307e0fa85fe983b 0x127a60ec6a51839)) (q (w 0x1c4a610c47108da 0x128c24f80650046 0x14cc06b84d69847 0x308c3ee4c258a5a) (w 0x14b429980d709ae 0x30a623e8466984f 0x309e2568409184d 0x1f6c3fa841d07ed))) (q (q (w 0x245c2968c25098e 0x1fd2612c91d121a 0x30ae48c840509be 0x1672616c3bd1745) (w 0x2a5a3fdc7b50ff6 0x15ec2c084e302ea 0x30c61d98014985f 0x128c24f806508b1)) (q (w 0x157423f80c29867 0x40c01b889d0366 0x28408087130a8e 0x1eec0d681ab0126) (w 0x245c48c84a7095a 0x16442ca88d5121a 0x175400d85991172 0x2a5c5ef8b531106)))) (q (q (q (w 0x15fc0a7807902e2 0x22e42c284e10af6 0x48c5e148838b32 0x30de2718a96986b) (w 0x2e0a61cc0010821 0x2e0e330866708ee 0x20725f0c4e117c1 0x116c6154c3b8e2a)) (q (w 0x30fe43386d6987b 0x14fa620ca210ba1 0x1fd420989cf0882 0x311613482509887) (w 0x19842028603182d 0x311e31386310c82 0x104c4de883b17f1 0x7ba624c53f080e))) (q (q (w 0xfe432547698ed2 0x306c317833b04d6 0x105c3004c4b8bba 0x17741738a9703fa) (w 0x180421b85fa882f 0xdf61be86e6989b 0x2c3a3b4c7110ed1 0x16642e84c4f871e)) (q (w 0x306c23d8bac98a3 0x10642a24c538bba 0x315e3c481aa98ab 0x13aa62cc7a307b9) (w 0x17e262dc58101de 0x17e262ec603080e 0x175c62e4c5f8c06 0x31861c88a8e98bb))))) (q (q (q (q (w 0x12ac631c63b0cc1 0xfec2098c1298cb 0x31a60808bfa98cf 0x15fc635c4c70cfd) (w 0x31be223858098db 0x4c07784670b01 0x3fa275cb3709d6 0x31c60a5814d01c2)) (q (w 0x2ae25e7cbcf0355 0x40c639c1050142 0x6b412e839b0566 0x27ac1ec83dd0356) (w 0xfec57c439b8f5a 0x31de1a383d898eb 0x31e62d285a10809 0x189c317848517a5))) (q (q (w 0x1cd43b8823c97a7 0x2f765ee860698f7 0x83c21685910b2a 0x198433285d30baa) (w 0x1be44f98aa3143e 0x174c50d86d898fb 0x7fa63fc5990732 0x32062fd85f90086)) (q (w 0x22e2641c5490ba9 0x8ec20e8c7f18f2 0x20743b884510c0e 0x1c5439a8b430c36) (w 0x83c12e86990cd6 0x198433286d30db2 0x235448b89190c66 0x2a8c4008aab0ca6)))) (q (q (q (w 0x174c4018a5d100e 0x156c2a24c858b0a 0x12c42e94c878826 0x27cc50f85851913) (w 0x1b2419f8c809917 0x101219fc5fb174e 0x14dc2ab857b08b6 0x10c19f8b0d086a)) (q (w 0x241a021c5f90bf6 0x2a5c34181fd05ae 0x1c1c2ec80cd099e 0x24442048a610f5e) (w 0x2842778be30c02 0x12842028407004e 0x111c22d8461137a 0x198463286310c4e))) (q (q (w 0x246419f86030c12 0x183c46a890d122e 0x43c5bc44cf8962 0x2842778a610e0e) (w 0x12842028409004e 0x111c22d8911137a 0x24642bd857f0a7e 0x12c446a890d122e)) (q (w 0x19ec36685d289df 0x198463284ef098e 0x211c30186090be6 0x1be455187d310ee) (w 0x12c44f98a1f0e36 0x16544ee46cd8bae 0x26f4203851b09de 0x244433d857b088e))))))) (q (q (q (q (q (q (w 0xfec5f186950a0e 0x175c3668af90d82 0x247c48e8919099e 0x2a8c3e98877108e) (w 0x320c4f9871b0df2 0x27cc50f89150962 0x155c20244cf8c9e 0x133c48944ef8ab6)) (q (w 0x191403b8250899f 0x2b2a366c6270c5e 0x1d3c34a883d14ba 0x48c0d586c5152e) (w 0x17cc2a281010682 0x1604271814f0d9a 0x1824202845b0af6 0xe4448c8be315f2))) (q (q (w 0x242c48f83c91212 0x3546394acb878a 0xdd415982b105ee 0xf6c1ec81ab035a) (w 0x1eb44f5871d029e 0x116c44e880d0b02 0x1524277855f1772 0x242425883911596)) (q (w 0x241c1e283c91216 0x133c35886b31222 0x235448689171232 0x247c4898915123a) (w 0x2b2e3048c16899f 0x2a5a091c12318a9 0x160431784e300ee 0x2b2c202845b0af6)))) (q (q (q (w 0x138c29f4b799232 0x11842028a970826 0x173260bc91908b6 0x1fba632c5910a96) (w 0x1012639c5f9086a 0x17522b0c5630ac2 0x12c44f04c8d943e 0xcfa648c64f191f)) (q (w 0x144457c4c9398e6 0x142c24089be992b 0x1b5c5ff83d8937f 0xf2448589090722) (w 0x1acc4838bff878a 0x200c3d689db14ba 0x24742e9880d1002 0x12c43278585123e))) (q (q (w 0x32660aa8376992f 0xf2448589091526 0x18ac11588b9078a 0x13bc22d84850b4a) (w 0x203448889070e3a 0x27742e686b10d66 0x247448c8c970a92 0x325e48a84b10b0a)) (q (w 0x193c64dc4b110e1 0x244c64b84ce993b 0x10c5ed86c0899f 0x127c202851b0c12) (w 0x15ea021c44708b6 0x10c2ea4bdb98b6 0x247448c891117b6 0x182401f85fe8087))))) (q (q (q (q (w 0x305c2028c550832 0x2e8a60bc91908b6 0x8945548c5b861e 0x19ec34a86e50d8a) (w 0x131c60b8c470bae 0x247448c80431892 0x10e258864f17d6 0x311e3218aa90dcd)) (q (w 0x1b2435583691745 0x22745c186030d82 0x175427b854f0a9a 0x1b2c48689170ba6) (w 0x2a8c50f80429707 0x1be44f988470fa6 0x1512021c64f10ee 0x327e3648c978682))) (q (q (w 0x10143048ca18826 0x138c0be883d0c82 0x16045bc8c2f0792 0x241c60b81230af6) (w 0x10c35886b31222 0x10e48e891917d6 0x9425bcc5491921 0x311c3158627107a)) (q (w 0x116c58986410792 0x1acc488890709de 0x24640218b790d62 0xd9c3644043923a) (w 0x244c0218914982f 0x104c64b4043899e 0x1ac43598911120e 0x1824364864f13e6)))) (q (q (q (w 0x27ca648c9191076 0x156c32789110d62 0x12c42e98a1f1922 0x133c02185851076) (w 0x2454489891d1232 0x243448b8c7c8087 0x117461b853e899f 0x18244088405080e)) (q (w 0x30bc57c84470c06 0x6ba61bc91917c6 0xf62096c0bd025a 0x206c3034c918722) (w 0x2f761078bdc992f 0x328e3308665085a 0x174c2cc8c371171 0x244435989070246))) (q (q (w 0x247c25884cf0d62 0x2f8c57c4c37923a 0x201c55186610c06 0x133c3588911186e) (w 0x247448f89190962 0x32960b8857e986f 0x30bc22e8a9709c6 0x194c3198c36985f)) (q (w 0xe441ed4c37923e 0x14dc5fc8b46994f 0x1b0a5fcc549080e 0x2a4c34a890b06ae) (w 0x22e42cc86d90da6 0x2fe42fe81fd185e 0x241c33084ef0c06 0x1acc5518a5d1222)))))) (q (q (q (q (q (w 0x31f440388030d62 0x243448b89190baa 0x18cc2588549123e 0x194c2ed891d186e) (w 0x2454489891f1236 0x148c5aa4a938086 0x111c1d789bd1212 0x1aa43558bdb1746)) (q (w 0x18d437086e70ff6 0x180c30586610c62 0x1b2c329890d122e 0x153427b84b11226) (w 0x2c141ec4c379222 0x242c275864718fb 0xd9c1b486a91746 0x1b2436083470622))) (q (q (w 0x2274489891b186e 0x1e8c48a89110a9e 0x27cc3ea871b106a 0x2a4c25885d50ba6) (w 0x246c32989db1002 0x242261bc9150086 0xefc1d788b91932 0xe2433d8ba30c26)) (q (w 0x1b8437386950d56 0x180c30586610c62 0x85c1a181fe8c27 0x32662a285fd007e) (w 0x31242638613067d 0x276c41a8919186e 0x21dc42389f30faa 0x12c43298b6f0f26)))) (q (q (q (w 0x10c48d85db1526 0x184e48a891d1226 0x15ec2bf845d17bd 0x30de16c8ab897bf) (w 0x6b41ba82f7014a 0x1eb44f5871d07b2 0x1a041688c369893 0x26f42518611014a)) (q (w 0x1a0631b84b10ca6 0x47c0dd80570181 0x212c34084070a8a 0xacc0aa8c490fae) (w 0xebc48589bb1212 0xe245d183b904e6 0x1b8437386950d56 0x199c3188637053e))) (q (q (w 0x235448689170cc2 0x22e448a84b10ca6 0xd1c16583448d03 0x242c1c783d906ea) (w 0x4042a285f7078a 0x1eb44f5871d16aa 0x53c0bd88411212 0x11742c080710d02)) (q (w 0x131c2718a9700b2 0x101461788b917be 0x246430186090c16 0x241c19f812317c6) (w 0x184c35886b31222 0x10c2ed891b123a 0x320a309c9131526 0x1ae45ec46818962))))) (q (q (q (q (w 0xd543614bd98c06 0x8e46244bdf8d56 0x5541bb83db0566 0xee41d7890b1212) (w 0x95432386e70712 0x30bc45c8bdf1746 0x2f642fe81fd03ea 0x244448384ef17f2)) (q (w 0x276c55186b10d66 0x200440387ad0e3a 0x24642588681101a 0x194c46a890d122e) (w 0x244c48e8a930c26 0x10c48d85db122a 0x321431984ce8c27 0x246c329891d0962))) (q (q (w 0x326436444cf923e 0x1824549c4130d03 0x322c358891109de 0x184c267883b0b46) (w 0x10c48d85db0ca6 0x2454489891d1232 0x133e22d8b628087 0x184e32183af0dcd)) (q (w 0x2d8e35583ab0dc9 0xdf25f1c76703dd 0x2be21becb130c82 0x1b6221ec3fb087a) (w 0x162c64e4c2f8cbe 0x30de0218915123e 0x200c3d68a5d17fd 0x241c25885d3101a)))) (q (q (q (w 0x162c48e8c370d66 0x2ffe48a8043123e 0x10342588c230a69 0x176434180d91662) (w 0x1eec26586b111aa 0x245c22487b91026 0xb1c330440d921a 0x29744038aa30da6)) (q (w 0xd5436242c79006 0x4042638542986f 0x1aba2a1c1ab0ae2 0xefc3734c49862a) (w 0x22e45c18c838c86 0x193c30785850b1a 0x152c2064b838962 0x12342b8856f0a9a))) (q (q (w 0x1f945d088471706 0x21dc40088350faa 0x132c32789db13e6 0x183c48e80430d62) (w 0x30b2206cbff122a 0x31f2246c6e5044a 0x276c20287a30c82 0x241c2ff86b30826)) (q (w 0x2f341ac82171216 0x2e8c30586c9068e 0x22e4641848d0d56 0x24642c2858d17d6) (w 0x24443278c9b091b 0x10c48a8bff081a 0xd645d14b83923a 0x180c3648bdf17d7))))))))) (q (q (q (q (q (q (q (q (w 0x30b631886430cc2 0x31f630583590d91 0x2dd42d5839b1171 0x243448b8919080a) (w 0xf641c486e711aa 0x15b42a1439b8f5a 0x193c20e8413180a 0xd5c1cd890a990b)) (q (w 0x1b0436486a9068e 0x189c39d85f3022e 0x28405284470016 0x6ac0d685430ae6) (w 0x24342688c8516ea 0x29ec40689eb11aa 0x2a8c61688011456 0x244424685d3100e))) (q (q (w 0x1acc4838043081a 0x2454258891d1706 0x2e8a2a1cbff0c9e 0x24243158bdf048e) (w 0x2dd40b384470c12 0x31f42a185710ade 0x201c5158aa3185a 0x1acc48385d31002)) (q (w 0x193c258848d1706 0x2474021840d1222 0x199a206cbff122a 0x42c483448d962a) (w 0x150e1ac8369113a 0x18cc39dc2c70ba5 0xefc5d14b158962 0x22e43738b83877a)))) (q (q (q (w 0x3012616c5850b1a 0x2cbc4ee84cb0842 0x26f43308631185a 0x2354486860b0962) (w 0x180c5ff8915089a 0x2e843ea89db106a 0x103448d865313e6 0x8ea642c91d0086)) (q (w 0x2143244c8b82ce 0x13741ff8a97034a 0x14fc60981230a12 0x186433a8575029e) (w 0x101c41a8a2b1556 0x159c31888110cc2 0x244448d844d0ca6 0x247435989070d62))) (q (q (w 0x22e45c186e70962 0x182c30185850b1a 0x29ec5158c0489bb 0x19845bb88350842) (w 0x12c422686531022 0x30165cf8c0e9023 0x12c426e88110c62 0x180c64286b10c12)) (q (w 0x113448e88d5121a 0x2454021840d1236 0x108c5ee44dd97fe 0x12c44de86650cc2) (w 0x204648689170c62 0x101c61682170bf9 0x16243648811137a 0x27cc41a87d50b0e))))) (q (q (q (q (w 0x113432985db13b6 0x2454021840d1236 0x1b9a616c4dd17fe 0x319c2028c858c8e) (w 0x1aac63e8b831746 0x1b0448889070d52 0x22e461686b10d66 0x247448c85850b1a)) (q (w 0x2ffc48a80430ace 0x20446074c2d89ba 0x2444633840508d2 0x1f545d084cb0992) (w 0x276c4f98b2f106a 0x194c48e85671232 0x10c206891b089a 0x1b043548c2d122a))) (q (q (w 0x3012408cbff09ba 0x10145d186470962 0x24444838c6718fa 0x1aac40886b10d66) (w 0x159c48c86c10d52 0x103448d844d123a 0x13745ff89150086 0x13245e3440d985a)) (q (w 0x10342a489dc89bb 0x3d2408c0430b16 0x55c09b813305fa 0x1cdc53084250202) (w 0x2c38385470dae 0x131c33684c909a2 0x15bc203802700c2 0x297424f84a11692)))) (q (q (q (w 0x200c3a08a7b1456 0x245c2e6880d1002 0x1bcc2c588d5121a 0x152448e86b11222) (w 0x102c302843281eb 0x1c343da8735008a 0x18f41ca823d0ee2 0x15b436986d706f2)) (q (w 0x19b426484d10cf2 0x113446a890d122e 0x59c2b84045889e 0x13bc23480450267) (w 0x24442af889d1232 0x1c74402891d0d62 0x29744008a2b101a 0x10c2c585cd1006))) (q (q (w 0xf24484840d0a92 0x1acc48384b101ea 0x13bc234855f113a 0x246448e86b11222) (w 0x116021840d1022 0xb0458780311375 0xe2455481bb1216 0x11ec2d58487078a)) (q (w 0x2ec437086e3137e 0x24542a489190c82 0x187c3b98c8a81eb 0x18426886750e22) (w 0x127c2b9856f004e 0x200453d8a2b1556 0x203c5bb85cd0c6e 0x12c437988d5121a)))))) (q (q (q (q (q (w 0x1096646883e8817 0x1bac31884338cc2 0x16142c688b91706 0x12c407a891b0816) (w 0x10c30186b90c16 0x2454022891f0a92 0x13bc35989070de6 0x24442af855b1232)) (q (w 0x3d6206891d0d62 0x28ac2a384c70ae9 0x274c40084070202 0x2dd425885d5168e) (w 0x247c2a480430c82 0x246427786f3008a 0x247435889110ab6 0x101c5a3440b881a))) (q (q (w 0x12c437985490bf2 0x245407a840b0bb6 0xe3438740f5881a 0x1c1c1bb8351069e) (w 0x40c082871d0736 0x12c42ea89d3101a 0x24241e2890b16ea 0x235448689170792)) (q (w 0x156c35989070a92 0x113c2af889d0aae 0x13bc320862b0456 0x103448e86b11222) (w 0x113448d84471232 0x11448f804301ea 0x2de42064043922a 0x1732021c9150086)))) (q (q (q (w 0x303453f84b11006 0x116c60d40458676 0x31cc29b87f481eb 0xe6e4e785dd086a) (w 0xcec60684b1173d 0x102e48f858b0c12 0x30da206c4370a7d 0x102c02144378d46)) (q (w 0x113e5d38c808817 0x101c2238b851379 0x102c25889cf1896 0x102e48f80430b16) (w 0x155e3048c3d1895 0x1a4a2b6c4e11885 0x2a5c20b860589ce 0x1fbc0fe8c4b08c2))) (q (q (w 0x1ad448385dd0bf6 0x244c2ab856d1222 0x102e02189150816 0x110419d8bb10089) (w 0x11634f839b0a92 0x182419d8c531011 0x159c02286c1082f 0x2022022c69f122a)) (q (w 0x15b648c833b1076 0x18de21a8441139d 0x18dc336c6090d81 0x1a7c02289130ada) (w 0x3062022c0430816 0x102e46a890d0962 0x18cc5bb46758de6 0x201630187378962))))) (q (q (q (q (w 0x1bcc02186690815 0x12c43198b908817 0x2354486891f0b16 0x1bcc48a80430cd2) (w 0x20462a480451236 0x16343728b831171 0x19d43058b2f8b0a 0xf6451085d48ceb)) (q (w 0xeec258890b16eb 0x163437288b90712 0x1b0c20583470b0a 0x113433485190cea) (w 0x10c34f85491236 0x26f4293856e8817 0x17344008a7b1456 0x182c59785278962))) (q (q (w 0x11342a485268ceb 0x204420589111236 0x1b92293c915008a 0x16145d88b7984ea) (w 0x2f7c1ac8ba30a4e 0x1ad448386750d86 0x204434f840b1222 0x113448a80430a92)) (q (w 0x2c52205c0451236 0x149e48d86f30b16 0x247a33ac5b30ba5 0x2f5c60745278a4e) (w 0x20044038a2b1546 0x18242e984b10de6 0x1b04301844d0962 0x149c48d80430d3e)))) (q (q (q (w 0x149c34f8225165e 0x11448a80430816 0x1a6c1fa86068817 0x1d64390884d1032) (w 0x1b64107830504ba 0x2a8c52e86650da6 0x1cdc2e688071006 0xfd633484b10c66)) (q (w 0x15ea293c1070355 0xfd239bc48508fa 0x246c37988d5122e 0x2022408c0430a92) (w 0x204448f8b158b46 0x246427084ef0e6e 0x15241fa48118086 0x247c02188d5122e))) (q (q (w 0x245437980451236 0x12c43188b7687eb 0x180c220883b1012 0x32a5bbc5491232) (w 0x9dc2218a990376 0x1b8c41d85a7137e 0xf6414f83890dca 0x174440687ad07ba)) (q (w 0xd5c1ac890b1746 0x2f7c361834706b6 0x241c1fa869f16ee 0x246440889110d6a) (w 0x244c02286f3122a 0xfd62a480430816 0x2fe44e981010a8d 0x12c42bf814f0a92))))))) (q (q (q (q (q (q (w 0x1ec40f3481189c2 0x2f445a184090f63 0x2ee45cd49bf8c66 0x180c330883f143e) (w 0x244435a89070a92 0x244c1fa85851022 0x12c402186f30816 0x11448d8633122a)) (q (w 0x24241c88b7496ef 0xd1c1ab82e51216 0xb9602186c30d22 0x7f41a286871925) (w 0x5c42b28a970236 0x2cdc2bf83f902ea 0x67a08dc6bd0d42 0x46c1724a9782ea))) (q (q (w 0x244435a89070a92 0x16142cc88b91022 0x114205891307ea 0x245425880430de6) (w 0x114411d411b96ee 0xf645a1861b0722 0x20040f387ad1556 0x17543ba8813101a)) (q (w 0x107412a87bb0f72 0xd642b2890b1746 0xd1c1aa835b06ae 0x1524334890d122e) (w 0x1ad448385950b22 0xfd42c288111222 0x10c379840b1226 0x246c31989150962)))) (q (q (q (w 0x1a1463942e5808a 0x46c28182e50d86 0x244c1fa85851022 0x245402186f30816) (w 0x13ba08dc91f16ee 0x2f62172c4e10e6e 0x11462a484b1084a 0x11445ef8beb0d85)) (q (w 0xb9448886b5120e 0x1a7c40486e504ea 0x24641fa85850236 0x102c48986f3122a) (w 0x161439d411b8086 0x247c31984b117c2 0x1cee240840487eb 0xfd648d86f307e9))) (q (q (w 0x1a5444e835b0d89 0x180c40287090a9e 0x15ea402c6330962 0x26fc22388118b0a) (w 0x243448b88050b2a 0x20d455580430cd2 0x198441f8a1f18ca 0x2dd625886030c66)) (q (w 0xd6c44e854f0ba9 0x24241c88b9a913b 0x1a5436a858102ee 0x16142cc88b90d8a) (w 0x227441b8a5d100a 0x18cc330883f143e 0x26fc22384b10c06 0x2dd426f840508d2))))) (q (q (q (q (w 0x20fc5558a1f18ca 0x12c43198661106a 0x245c48c86030c12 0x20160218669121a) (w 0xf641c883c91211 0x2274485880d0f5a 0x12c4364834706ae 0x244435a8907100a)) (q (w 0x246c48f804307ea 0x103441d43578de6 0xfd648c8be109c2 0x2e8c41d8b791011) (w 0x1ad448384370c12 0x1b0411283f51222 0x244c08d83570d3e 0x10c48c80450816))) (q (q (w 0x162c4ee4045922a 0x46e2a48045122a 0x2caa1abc39b0085 0x27cc400871b1106) (w 0x1fd448d865313b6 0x11448a84e10ab6 0x10c08d89130a92 0xcec07a8c2a87eb)) (q (w 0x12c45f440f59226 0x246c4ed88350677 0x180c220864f01ea 0x10c08d8045122a) (w 0x1a8c170869081eb 0x3d607a83568817 0x19942ca8c2717b9 0x18cc19d89dd18ca)))) (q (q (q (w 0x276c41a88010962 0x194c4f987e50faa 0x244407a891b06af 0x245c48f811b07ea) (w 0x10c33488d5121a 0x3d62a48045122a 0x10c07a84170735 0x11041cd411b8ace)) (q (w 0x3d408d89130ada 0x2cbc4ee411b8086 0x152402289150c16 0xe6e02180f50d3e) (w 0x152402289dd1229 0xe241ec890a87eb 0x161459786e506ca 0xe6c361834707ea))) (q (q (w 0x10c07a869f122a 0x246c32989db0f46 0x2c521cdc0450236 0x14c2172c4ef05ca) (w 0x1e143ef8333177a 0xd6448383d90f46 0x2f345d1890b0a86 0x11443618347061e)) (q (w 0x2024372838904ea 0x11448a83f50b0a 0x246c329869f0a92 0x244c17289110236) (w 0x246402180f50736 0x162c0228c9a81eb 0x46e48f864f122a 0x276c4008c891229)))))) (q (q (q (q (q (w 0x101c4e7439b808a 0xcec2ab891a87eb 0x276c41a891f122a 0x46c489864f008a) (w 0x1ed2206c6030086 0x30cc61287cb0a9a 0x243448b860f07ea 0x328c1ab43f58cd2)) (q (w 0x12c41fa891b0c66 0x19a446a890d122e 0x1f943ea89db106a 0x16542c8804513e6) (w 0x2f844888915123e 0x244c327839b0b0a 0x103407a80430236 0x46e327839a808b))) (q (q (w 0x2024372827518b5 0x894362811b0b0a 0x10c07a80450d3e 0x1a345ad868e8087) (w 0x3d62ee8aca808b 0x1b0a08dc00d0249 0x80c51d43578d2a 0xfd635686c48737)) (q (w 0x19ec34182fb0d39 0x105e32186e2881b 0x1012228cbef0809 0x1b1a2a1c83b17ee) (w 0x15b634a8557868e 0x16023fac5b30cc9 0xac207480598f2 0x1c52441c5310a5a)))) (q (q (q (w 0x6ba44ec2b10566 0x213c34d48b9822a 0x11ec578484f8f72 0xc1427c884e91ab) (w 0x245e26d8b729213 0x242636c89090da5 0x246627381790b05 0xbaa48dcb2113f5)) (q (w 0x115430c491f8612 0x2c562738ca4937f 0x2122590c50309d9 0x1a5433f48498fca) (w 0x182c1b486c8965f 0x2dd610a81fe96b7 0x2dde30583590d85 0x27dc5bcc5b30ccd))) (q (q (w 0x132c2984b83897e 0x14b6265852c970b 0x243a5c8ca2f06ed 0x1aac36240438086) (w 0x2e7e35586e49737 0x1b8a5d1c1071065 0x1c0448a4bb18d56 0x2ce60838b38922b)) (q (w 0x10a5e3c71d06ed 0xd943644043922a 0x2f3628686ae922b 0x1fd625f87f513ed) (w 0x15c25e8cbfd0dad 0x3ac0e34bd782ba 0x13ec17f4bd9807e 0x61c105825f08ea))))) (q (q (q (q (w 0x166459e42ff8312 0xe842cc8b0e967b 0x1e8c53d84a297bb 0x2df42a24be1880e) (w 0x288c6534b7d94f6 0x17743174a238b16 0x2bb63268aec97d3 0x2bb25bfcb7f194d)) (q (w 0x11344954beb8e32 0x278e4f1828c97df 0x2fde0af81630e25 0xe741ec83010dad) (w 0xa84152870e97f3 0xe445628ca697fb 0x5840b2871097ff 0x30362c68c4e980b))) (q (q (w 0x303e1c5834f07b1 0x236a60cc5a915c9 0x30964988017002a 0xa5601d829516e9) (w 0x2d7a5bac64f124d 0x446124c278b1a 0x1434281868c984b 0x30b64eb89fa9857)) (q (w 0x2d8261bc5dd1855 0x3bc2bd4b6180ca 0x140c5a54c3d8b02 0x310e53e84a09697) (w 0x27ca612c9311849 0x87c5a24c4b8e0a 0x30925a2c0c3018e 0xc2627c3b70766)))) (q (q (q (w 0x316e0658227088a 0x322e13682710dcd 0x1012646c4b1124d 0x27fc3024c938882) (w 0x1a8c3474c9991b6 0x1ac45c242e185c2 0x55c2e181ac970b 0xd342af88ac9937)) (q (w 0x328e41d857e993b 0x19f264acc950d81 0x2ac419a4ca585aa 0x1b2434a83470cf6) (w 0x2f642a24ab18d82 0x1dfc1474bd98a7e 0x2bb411a89ee8eff 0x1014285857e93df))) (q (q (w 0x2b1656283da9953 0x1bc4566c34d1599 0x3a40e546f18dea 0x1604282873a8397) (w 0xc34175473b8b06 0x1b52655c6930d1a 0x13843494cad8c72 0x1a341868692995f)) (q (w 0x96455c4cb189c2 0x32c417586929967 0x2c8c6544cb589c2 0xad45f58ca69953) (w 0x180410d81fe97d7 0x8d4145421b8bf2 0x32e611a89a0996f 0x24b265dc38f07b5)))))))) (q (q (q (q (q (q (q (w 0x32e44a14c9d993a 0x32f620c86009973 0x32a265fc4850c95 0x101258dc5411636) (w 0x12142d74ca98826 0x19fa660c6e50dc6 0x1db43874cc385aa 0x1a542a486c08edb)) (q (w 0x331e422867e998b 0x2ed2664c2d50661 0x178c55c4bb58556 0xe443784ccb87e2) (w 0xec01e8600999b 0x333e30186628077 0xdca668c4130a89 0x2172669c2cd072a))) (q (q (w 0x17b41c086290c86 0x8943608a07060e 0x13bc0224cd58d8a 0x18bc37285ef0aee) (w 0x1a3c1c0837b0c52 0x1b0a66bc69f0d1a 0xbac50381e51926 0x3c466a8cd71927)) (q (w 0x335634f868f0d1a 0xc24316837f05d5 0x190437086e308f6 0x190c1d786e286ff) (w 0x281c18385ed10ba 0x18b636282250d82 0xdfc3168c2b19a9 0x1a7c347868d01e2)))) (q (q (q (w 0xdac0ed864a86ff 0x158420284410d86 0xb841e186290bde 0x3c41bf8c930702) (w 0x18b6615868f0d1a 0x324e314847d0c5d 0x335632784b5150d 0x222c4c082b517fd)) (q (w 0x24f466a888699af 0x193c37d8b8899b3 0x336e4a8896114a6 0x7ec30084190ac9) (w 0xbac0f081c904a2 0x106a66ec0f10702 0x34126821b0a6e 0x223442a888499bf))) (q (q (w 0x336c66b864f19aa 0x33740a18a0f19b2 0x281c11585490596 0x60402084070616) (w 0xa4c01b80c50832 0x16040be814f0076 0x7240fd860110b2 0xe0417581e104a2)) (q (w 0x337c12883c701e2 0x1214241847d0912 0xe0417581e107f2 0x1802149c0f11926) (w 0x1141288537052e 0xa4c313845b08be 0x324c1c082eb03c2 0x1a34078837f0c5a))))) (q (q (q (q (w 0x222a149cc2b0d1e 0x199a316c0a70132 0x12c42194855896a 0x29c3ab44338e02) (w 0x12c462185d490b3 0x1ad42984a0f8e02 0xe844644c2b822a 0x24f40aa88c29887)) (q (w 0x10ce327843299ab 0x260a66bc1071395 0x86a66cc92b0d6a 0xf2c232800d0836) (w 0x324c202891709be 0x217450382470c5e 0x17b411286c5060e 0x1a3407882930d82))) (q (q (w 0xa4c36086090d1e 0x106e37d86608527 0x2542232c4b10941 0x198c2588cdb8556) (w 0x1c045a84cdd8cc2 0x2b7e56f87b696a3 0x29c4a84cdf8722 0x54008880a99c3)) (q (w 0x4446f4ce3935a 0x2002672c947002a 0x5c6724b7d96fa 0x15e428284ec99cb) (w 0x5400b88e28af3 0x512673c95b0022 0x17743004ce98a92 0x33b62ee85fa99d7)))) (q (q (q (w 0x1b9437184850c91 0x90c321862899df 0x162c2c688d299e3 0x250c2c688bc99e7) (w 0x33de53d84a099eb 0x33e638a881503cd 0x119a67dc44d093d 0x266a233c5831646)) (q (w 0x33ce67988c70b32 0x2e1267ec69f0dc5 0x1a545dd47e38fc6 0x163e679858e9777) (w 0x33ce2a08b8f0249 0x3024240883b0b5d 0x5d42c04cff8a22 0x199a681c4611a03))) (q (q (w 0x7c0244d058ca2 0xfe4262401f885e 0x8402444c38986 0x2f42ea84a3085e) (w 0x33fc37340218966 0x1e40be40498dc6 0x1aac1d586e2898b 0x341e226857299ff)) (q (w 0x2f9a684c1770afd 0x1b925f3c6fb0c66 0x2ea41494d0b877a 0x168c3704ba98bba) (w 0xa3403083769a1b 0x8d432a89d10f22 0x344611a861a9a1f 0x1b9a689c60b0bf5)))))) (q (q (q (q (q (w 0x18242024d158b0a 0x2c2c51989569a2f 0x30241df86ea9467 0x1c141a68b949617) (w 0x1a2407882f0972b 0x11344da42f1861a 0x229c2a789728d13 0x26842a788b09a33)) (q (w 0x23e244808e9a37 0x132c5c288490d05 0x1c0c15a88629a3b 0x1c043e986f890c7) (w 0x1dec035828c9a3f 0x162c3e386f908b2 0xfb463285cd14c2 0x19942f2863b13be))) (q (q (w 0x10244f487011a0a 0x16ec68f84a10946 0x7c2035c4b10e02 0x20643b2875b000e) (w 0x17941048607102e 0x19445e0806a800f 0x2b6c332406b8962 0x276c4ee88350b0a)) (q (w 0x1a9c68548178962 0x1ac40b893693bf 0x24d2035c651014e 0x1134358893318a6) (w 0x29c407806b1256 0x249c2c28c79090a 0x309438080f9034e 0x24c415e82bf0112)))) (q (q (q (w 0x241c1f083e7053e 0x30b4495406b878e 0x24c42c28c790b9e 0x15241e18921097e) (w 0x173e49689e70ac6 0x2ec0a7807f0345 0x20344f58733035a 0x22142e784bf13ee)) (q (w 0xf9c14f806b163a 0x158c2a483e1078e 0x157c49489310ac2 0x249a035c92d13ce) (w 0x173e483807f814e 0x24dc40bc6410dcd 0x8d42c285991266 0x1dec400828d0ba2))) (q (q (w 0x15240d687531382 0x1fc4f4c15516ea 0x24b403588bb0e02 0xa7c498856113ce) (w 0x24841e3890707c2 0xf1c2e7406b8786 0x24b438089e8985b 0xf1c48383e1053e)) (q (w 0x27a661683c31242 0x24dc49586fd1235 0x24c42c28c0918f2 0x1bf464685d49237) (w 0x8d44998817126e 0x27043bd8801051a 0x31965ba85490ea6 0x24ac2c0847f0345))))) (q (q (q (q (w 0x31940d689fb029e 0x27a445d892d1236 0xf9c14f83f9185a 0x24841e3890707c2) (w 0x24d248dc5490786 0x2f14358864b14ee 0x69c37e814f04de 0x306428789370342)) (q (w 0x2dd41f083e7080a 0x24c449684ef1252 0x241c11a89330456 0x143e1e18921078e) (w 0x11044f4c4350bfd 0x1dec146850f18cb 0x6bc54e875303d2 0x2dd41e38907053e))) (q (q (w 0x246c27789290212 0x1fc035889f1262 0x1742287c3c7120e 0x27044008d1f8e02) (w 0x15242c28c2d035e 0x24dc3808c509a43 0x348e2a486b90dca 0x1b0c2ff850d15e9)) (q (w 0x241c54e81e91a46 0x20046908b75078e 0xf0c4908b551382 0x13bc4948109125a) (w 0x143c45d807f1262 0x24a449681091a42 0xa7c498891b09de 0xf1c48383e107ca)))) (q (q (q (w 0x1ae4f3806b113e 0x2102287c1551175 0x22ec682815513da 0x2c7444281a7097e) (w 0x145461282bd04de 0x241c14f85110d5a 0x68c45d491b8e02 0x27ac0d6814f02aa)) (q (w 0x12fc1378d051082 0xa7c58e88850586 0x341258ec701120e 0x2c7425f85850cea) (w 0x345a33ac2bd110a 0xf1c1f089311236 0x180c36283c31242 0x279c1f286c90442))) (q (q (w 0x246e1f3806b125a 0x24ac45d8c790341 0x6b44fd814f02aa 0xfe41f08c2d1262) (w 0xf9c4f383171236 0x24841f2806b0d8a 0x3234333491b8786 0x246c38087531546)) (q (w 0x24b43288603053e 0x241c1f2806b0d92 0x19d4612491b878e 0x279c49687011236) (w 0x1ac36486030442 0xf841f283e7053e 0xf0c49083c7120e 0xaf415f8c2480d7))))))) (q (q (q (q (q (q (w 0xf9e07c814c87c3 0xf9a33ac65513f9 0x1b9a48dc56106c2 0x122624480890782) (w 0x15e229cc5391695 0xf14035457981de 0x7e103801e80d7 0x2e02103c6ff194d)) (q (w 0x1bec57649fd8b86 0x2c763278b5095db 0x2ba242ec01710b9 0x171c6154ae98df6) (w 0x2d462df8b849697 0x2d3241ec5eb1079 0x172459d4b4d8b82 0x27ee2e189fa9677))) (q (q (w 0x10a296c6b10a59 0x171c45c4b8193ce 0x2e162de8c4a9173 0x10ca232c64f08c9) (w 0x71466544338b76 0x30b63808c889857 0xf6242ac64f10a9 0xfbc5704c4b8e0a)) (q (w 0x213e2f4884e95c3 0x283a19dc7010675 0x1c0c5f54a0f8c9e 0x2c2e0f18b0a97d7) (w 0x2d3a48dc1e51235 0x1bec3844b4f8b82 0x277638089dc8e13 0x1232472c5c911c9)))) (q (q (q (w 0x179c5f2448d8df6 0x288e2db8a2297cb 0x2fe23fac7010fe9 0x1c0466e4bf98dfe) (w 0x2f9e3268be69913 0x12224f7c65513dd 0x1bec163408b8116 0x12263598ab0858f)) (q (w 0x2ca010c5bb0041 0x14b2058c0b1001a 0x16ec23240b38b7e 0x14b62dd8c2c88cb) (w 0xcea558c6551a21 0x16dc606433b8ca6 0x2ffe37f8bfe981b 0x2ed2507c5bb141d))) (q (q (w 0x194c5a74bb58e06 0x27762dd89dc969f 0x31fa472c64f11c9 0x1c145114c2d8dfa) (w 0x31fe3288c889447 0x337a630c6ff18c1 0x168c1be4c898dfe 0x27be37d89ee86fb)) (q (w 0x2a2045c4870115 0x3392054c70d0e5a 0x16142bf472d928e 0x273c2ee87ec994f) (w 0x332e50f85d08fdb 0x21fe43f84b31185 0x2ba266ec5ef1759 0x33964018cdf94ba))))) (q (q (q (q (w 0x942688c24304f1 0x3486314862700f6 0x306c03d826704a1 0x30ec3034d2394ee) (w 0x224425a89769877 0x18a4649864a9a4b 0x26445a889849a4f 0x111402b4d299346)) (q (w 0x2096412861e9a57 0x732696c4cb0cf5 0x17ac0088015002e 0x71e00b81c69a5f) (w 0x25fa357c5070d5d 0x249a698c897096a 0x1d643ce4d338136 0x34de22385729a6b))) (q (q (w 0x2e3a69cc4e10d19 0x5443894d3b89c2 0x33942964d3d82a6 0x34fe082871299cb) (w 0x337a6a0c1770b01 0x341266fc8030b32 0x14b26a1c8071546 0x22743dd4d45858e)) (q (w 0x151c21a8af09a8f 0x211433e4d498a82 0x349c13886289a97 0x329e2638ca69a9b) (w 0x2eee2b88bbb0dad 0x27cc4ed8ba110ca 0x1b0c5e686c89a9f 0x35461b2860b179b)))) (q (q (q (w 0xcca6a9c3650d85 0xd7c6974d5585aa 0x34ba6a9c6c31aa6 0x2baa6abc35506b2) (w 0x1b126acc07700f6 0x5c44d4d5b86d6 0x22bc00888af002a 0x357629581ae915f)) (q (w 0x72259acb350dc9 0x23a26afc0170022 0x25ec00b80150022 0x358e0aa88c69ac3) (w 0x1d426b2c1ad13f6 0x1b0a6b3c67d108e 0x11344c84d698d3e 0x59c6b14d6b92ee))) (q (q (w 0x35b622688329ac7 0x35be08a81071151 0x35c649082351265 0x5400b801111e9) (w 0x33ee3298cfa9ae7 0x35d64508109127d 0x35bc44f81091251 0xa344fa89fa9adf)) (q (w 0x35ce4cf8d729aef 0x1282671c01719c5 0x2c6a6bcc28d144a 0x29c4ec4d7b89c2) (w 0x23e26bec52d13b3 0x1bec37c48f98b92 0x360608a83349aff 0xa3c14580631965)))))) (q (q (q (q (w 0x36160aa85269b07 0xf626c3c2ab07b5 0xb4c19b4d89869a 0x19c11e4d8b81a6) (w 0x181a6c6c37306ea 0xc040eb4d8f8412 0x24526c8c5e9040a 0xd5409249158c16)) (q (w 0x364e009800d06c2 0x2a726cac0a712ed 0x6ba6cbc657014e 0x366e4f38d99814e) (w 0x1c426cec6fb1349 0x1f946944d9f813e 0x330e2658cc29a53 0x1b926d0c64d1341))) (q (q (w 0x263c4c188c50b4e 0x1acc35a898c9b47 0x6040aa8b869b4b 0x17c42f686c09b4f) (w 0x195c32a897c9b53 0x36b610e82c09b57 0xbaa6d7c6331561 0x2e442b94db18026)) (q (w 0x35bc3598b6a9723 0x19344c54b6b9252 0x1eb46254db39906 0x36de2c887b89b6b) (w 0x318a480c39d1201 0x22744284c63896e 0x36ee031823e9b73 0x213a617cc2f10e1)))) (q (q (q (w 0xf642ca85910602 0x36f63198ae90daa 0x36fe2ca85910f75 0x36e61808db90d35) (w 0x349a6e0c4b112e5 0x11843174dc38456 0xa2c6dd828e9b8b 0x371e32789729b77)) (q (w 0x276a6dbc5951b6d 0x79a6e4c7a31b8e 0x227440a4dcb9026 0x373e1088c3a9b9b) (w 0xa2c146802503e1 0x19ac25d87b09ba3 0x1b5457685950b22 0x1ea452e8aa315d2))) (q (w 0x1752335c3db0f4a 0x1bcc25d8661085a 0x18cc33547b18dea 0x374e01481ee8cd7) (w 0x198c25b825b1371 0x6eac6511a0a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,3874194599633979097127),(5,14794586003383372562438),(8,1026919682631073927),(10,1026919682631073931),(11,1026919682631073939),(12,1053922586415644778),(15,1188999232510689289),(16,32156760615999101144808458652089682566458604920846),(23,127242025229758921382625287),(24,515043509127709532471063355532),(29,15167774855),(33,11677712430),(34,9003105606939157643476),(36,9335115476167445512380),(53,12953460790),(63,100059182391311),(69,76472122120488911333630093),(70,9334975834338937225364),(71,1067447679351627914),(84,1582191371073917348503010435743750),(88,11678122127),(89,12618090910408166268998),(111,127242468005662085500534803),(122,133606435119305),(141,819738705199775883),(145,118761685704839),(150,5801442614438789629821725043728398),(153,12765570287955625001019),(191,119859250954395),(192,1753183),(227,68915413320611904489603206),(228,94018043199622),(229,98416425255046),(230,124804368777350),(235,14905419600110310195234),(236,95117554827398),(243,23757471843),(247,1324083581899038726),(248,1324087979945549830),(255,819750800968704134),(259,1441220604597854256),(268,109962371203209),(269,1017922379652120710),(274,16376332457),(285,10994520702001000833034),(286,10994736874783114616842),(287,10994736881380184383498),(296,837765199746654346),(297,1053937981860438154),(306,18112759891526742782501742838389424141),(329,1099011915513610422),(330,100067437764751),(354,105564995960976),(355,106695673137441301003468880),(365,282280554095039643588122443794),(366,11289920815357093109778),(368,133605830910133),(370,9335147001365508333783),(373,837769598330101906),(374,1089973376620331187),(375,1089971177462849682),(376,134704335896755),(377,1089973376620322962),(383,25942769225122153660684405521167855167062856146970),(413,13577366647034503503951),(414,837771247530205330),(415,127558517194926),(427,15570763893),(446,1139539913039519931),(447,1139544312159944886),(450,11437512798288466075698),(461,16617053857906804222948496783695994914),(496,7121262966551994310710),(499,65288783476248604570755208),(506,118761551495349),(507,14794739153262386675778),(517,133604757168309),(518,921139219441961295988103217234),(519,1468216364308684806),(520,1468220762355195910),(523,1139544861915447469),(525,13577366648684039438416),(530,13614273640482575417424),(537,486445940870938703),(539,133605159788725),(542,9298249009618260467913),(551,1044959372860899502),(552,9335106468968929001672),(554,12175256455500821782538),(555,12175328513094859710474),(556,12175328519691929477130),(562,1504255607157899278),(563,1053962723422060682),(580,574469464465868172328974991382),(582,37782990615071723885125680),(587,6775131977774200404179329579827272),(609,1712272),(610,914332989407846546),(615,1139539913509396685),(617,12470404365078758055954),(618,12470512451469814947858),(619,12470512453668838203410),(622,2332724719933924086383570313297926),(629,73148646153823890047664332),(631,125358889951436),(647,819740898048262171),(659,1288081174165667865),(662,193520556802127),(668,119861331779735),(673,9335115476168116633800),(683,134155989614649),(684,118211795427475),(686,1026940026482163865),(688,125358889861273),(694,127557845295161),(700,133055739748507),(711,138553096110173),(717,2028478672963555933725056765018140),(728,138553297944732),(729,3023201),(732,316948316947800696835816341526),(743,100067235512335),(748,23757406307),(749,16242262243),(751,11806479192865622130736),(770,1094498968963268755),(771,197919140020264),(777,1139539913106481325),(790,9664061455),(795,133606435135689),(799,2515288693821595292415957181939756),(804,130307833036972),(805,138554371571884),(821,174245343464826324833516155396709480366128),(822,16376332489),(826,11142315338119512449038),(832,8560307182478703509678),(836,9298212923638247186507),(845,1675403390463148084),(846,1675407238955171892),(855,1135041812513841332),(859,1751965683640090678),(870,71032730754029767500349595),(888,28714386562823242708623382),(892,1909596618669015134),(899,14351864145614343323654),(900,37783212003037601944272976),(901,14499438098204019736582),(902,14647012050793696149510),(903,14315123789751604543522),(904,14942159955973048975366),(905,15089733908562725388294),(906,15089887040847405711394),(907,3449143),(908,3023169),(909,3514655),(910,3547451),(911,2596457946619469236292359765483580),(912,14499591230488700059682),(915,3350793),(917,3219725),(918,837768498281513018),(919,3481873),(920,3514641),(921,3547409),(922,14647165183078376472610),(923,130306826453197),(925,8412701700842472407194),(926,3449113),(927,3514649),(928,3547417),(930,3350811),(931,3416349),(932,3514653),(933,3547421),(934,3023135),(938,134154848501913),(939,4722897968105122873358),(940,14794739135668052885538),(941,14499591248083033849922),(942,1801505279541166134),(943,1765476482522202166),(944,1819519678050648118),(945,990912324880752787),(946,3186983),(948,163421989308510949497330810886),(949,3350823),(950,11031603344631304355874),(951,3219755),(954,3350827),(955,15237506027234533883918),(957,3481903),(959,316945899354379834369690091534),(960,157236001693722),(961,11326598117525976858630),(962,3383607),(964,10589007612394208985168),(966,3547447),(968,3383611),(969,3416379),(973,864759853166862395),(975,3350845),(976,80273610948675),(982,3547457),(983,3187043),(984,111234162488899956091134025),(985,1837534076560130102),(986,14647165200672710262850),(987,1945625415687979102),(988,14942313105852063088706),(989,15052993570294320398402),(990,3187015),(992,3318087),(994,3219811),(995,3187019),(996,3219787),(999,3023183),(1001,3481935),(1002,3514703),(1004,3187027),(1007,3383639),(1009,2596433184796368979650289248952342),(1010,3514711),(1013,3318105),(1014,1094503917638303944),(1015,127558517178568),(1018,33249444973023070374985745),(1021,2515266406971510306941989988876316),(1023,80273610948709),(1026,8412701696994047139994),(1028,139104530301148),(1029,1089951383434608754),(1031,3579082729849184927758),(1032,120410617757789),(1035,1139539913106628796),(1039,2974017),(1040,3416427),(1042,12802535841943888937002),(1049,414381198463688726),(1053,1139536064883155144),(1054,1090000867430719627),(1057,3383667),(1058,3416435),(1059,3449203),(1060,3039575),(1063,35365286459720864111280180),(1065,4612217503663067455576),(1066,13577380156182440050705),(1067,4612217503663067455568),(1068,38689980154717170404024342),(1069,1292566082363998234),(1070,1026919683100868776),(1071,11806492703664504242205),(1072,38689980154717169464606776),(1073,35667370448768218926948369),(1075,14056995498251604688984),(1076,896301837887633367096686501915),(1080,38689980154718820678467664),(1081,38689684997797094275645488),(1082,316950433342874386968435474492),(1083,1891582220159533150),(1084,15975411823378518392854),(1085,133605831188693),(1086,133605831123122),(1087,702640713217220636),(1089,6937391257021265415811213686325320),(1101,684627416971264024),(1102,15089887047994768236578),(1111,810742502202212376),(1116,157236001693710),(1130,1026942225639629000),(1131,129758143275051),(1133,819735405792378934),(1135,837749804301860922),(1137,864771402066083904),(1138,43435675566097),(1140,80273610948686),(1142,963869287847886934),(1144,981864992377716826),(1146,80273610948704),(1148,4058639521273291685902),(1150,1139544861848600780),(1152,123617277192009961460531234),(1154,1135006073687965820),(1156,517250467903342506548398626695164291776578),(1162,14497095849),(1163,133605831139541),(1164,1094495119531794579),(1165,7527086821577518686344),(1167,851282596369686674),(1244,13429788191944845393964),(1245,105564794388529),(1246,1504255607157899334),(1247,60154260276816101888095061556719091722),(1248,3383583),(1249,2629919),(1250,176477924704278),(1251,3121515),(1252,1292603466162077744),(1253,38689094508318756312367118),(1254,102261024579611),(1255,133606435258566),(1256,3383599),(1257,4722803380417380696086),(1258,1585337444088873040),(1259,2892063),(1260,1589822350810275862),(1261,1860057022767939678),(1262,531478088518402127),(1263,1139544311152943261),(1264,38689980154718820678434896),(1265,11843305117671976419342),(1266,1026940026280878283),(1267,95),(1268,127557913092262),(1269,3547423),(1270,238050575859726),(1271,37782879826509344557883406),(1272,1441222253865271343),(1273,1927611017178497118),(1274,2482463),(1275,1585320401457315857),(1276,8412683683694915035271),(1277,157236270161934),(1278,1558296054712582203),(1279,1094477525801844870),(1280,116560246309013),(1281,166582320054286),(1282,1288082823433101326),(1283,837771247731761298),(1284,139104596893867),(1285,2629947),(1286,37782510824073876493189162),(1287,436897547668766734),(1288,76472675527300427052957836),(1289,127558516924591),(1290,127557778735257),(1291,139104530088114),(1292,38689094508320955335622670),(1293,3121505),(1294,963850593868234838),(1295,3514721),(1296,2892097),(1297,37782510941179012280967216),(1298,2744623),(1299,3121473),(1300,707150362641645626),(1301,3383643),(1302,2892123),(1303,2842939),(1304,2580767),(1305,16913006721),(1306,119859653386330),(1307,3121499),(1308,1134987379708313724),(1309,2028448957264014187371642338213922),(1310,1094495120471548102),(1311,316945897915425710229288173582),(1312,2629943),(1313,1414228693312036890),(1314,2810167),(1315,16980418780),(1316,3449175),(1317,2810143),(1318,35666780062882018712018970),(1319,2547999),(1320,2028448957264014187361744988487686),(1321,963875885588340800),(1322,3547439),(1323,1135007169977966679),(1324,9335079442422691348680),(1325,2892119),(1326,3416445),(1327,247605237042488134778759692312),(1328,14315123807345938333762),(1329,16980418748),(1330,12885811264),(1331,139104530137272),(1332,16309330098),(1333,1589841041568530480),(1334,986407080079573139),(1335,1062978718233223343),(1336,1089988770453708864),(1337,139104530219186),(1338,1414180314733232170),(1339,133606502391978),(1340,316945897915443724627797655566),(1341,3383631),(1342,2892111),(1343,3416411),(1344,2842967),(1345,139104530268376),(1346,2744607),(1347,4058644027621698125841),(1348,14631485535),(1349,127556637876399),(1350,1134992872366907451),(1351,38689980154717169464606768),(1352,8929061886975671803965),(1353,8560307182478703534254),(1354,105564794118208),(1355,66499000473371151367766155),(1356,95667175825457),(1357,16309330130),(1358,33248928243486782887477262),(1359,157236270161942),(1360,1876152),(1361,3481969),(1362,15704899695),(1363,16617114724944771795730637837180223498),(1364,129206173802669),(1365,3383659),(1366,3039547),(1367,11843341183856954589234),(1368,13355929156955920621615),(1369,1445688469694595098),(1370,38688024574646132826062874),(1371,16616688732438838669006218255830958086),(1372,2028404384168011861222355525255174),(1373,2170465435547780508135207559380998),(1374,292188912363311089628955951126),(1375,91277958146518317667762190),(1376,316945897915443724627797688334),(1377,14020628948305098670140),(1378,38688024574646132289126426),(1379,3121467),(1380,129207784136843),(1381,15168364745),(1382,316948315767082957734638985238),(1383,12507342870528068485154),(1384,990912328639144083),(1385,3481963),(1386,139104060407989),(1387,11585073225236054728730),(1388,109411845445267745006903343),(1389,139102986403949),(1390,139102985756733),(1391,316948317427443049505212481578),(1392,282280555275775397087943393298),(1393,2028463814962558657141726528421898),(1394,139102986608828),(1395,7416487435123968778406),(1396,1711436585058926652),(1397,1094495120404332698),(1398,1657393389530382384),(1399,7084252354570109820987),(1400,1026942225639637192),(1401,14497022057),(1402,1026940026280837319),(1403,7084387452663326171179),(1404,9298249011818089087188),(1405,7084401006900636123292),(1406,316945899501953786959366537230),(1407,58337054090517623562469515),(1408,1135040162575352020),(1409,16376070249),(1410,139104060407869),(1411,139104060383445),(1412,8043744272225300602907),(1413,9335151509361906786461),(1414,119311374540934),(1415,29319919527920163474604080),(1416,1094495120471548054),(1417,1139539913039519898),(1418,1094495670428213395),(1419,1094498968963555482),(1420,134154848641193),(1421,8412701704141543784598),(1422,1657384043480358991),(1423,8154384215269987958920),(1424,1089990971155439762),(1425,120410617782426),(1426,157236001456153),(1427,2842911),(1428,37782400143609433833029646),(1429,38689980154718820678467672),(1430,316948317427443067099546271770),(1431,13651694061332678197298),(1432,2028466290842674116885172300431366),(1433,1292566082363932698),(1434,139104597278893),(1435,1053963273782313164),(1436,35666779918749237107695630),(1437,157235464585233),(1438,316950432568012044583385366557),(1439,73752592532275843088703636),(1440,15680308983885810237488),(1441,1630371791766306890),(1442,62871485144761566481203340),(1443,316945899096161463729109155910),(1444,12765709902292852490266),(1445,1540279456911474743),(1446,12765628834750780792861),(1447,32342381650910976496230442),(1448,12618090910408166268950),(1449,4722803380417313587217),(1450,1288081174434127894),(1451,134705342521527),(1452,68916704768357243251392650),(1453,14496899225),(1454,12802616901239355179096),(1455,38689205310399632647012378),(1456,262466865186225991416331493382),(1457,139102986395829),(1458,1099011914909311159),(1459,133597307232307),(1460,10588962553855329320982),(1461,4340886311299181669023284824834074),(1462,133604757135541),(1463,1873567821650051166),(1464,316950433342847358222973206557),(1465,133605831123154),(1466,12214722614),(1467,16376062121),(1468,13023977837271366369328),(1469,15200693646216236204092),(1470,7160225445171308266888208558186510),(1471,316950432973831394361021521968),(1472,1425454),(1473,316945899354456420854874374161),(1474,1927605519083380801),(1475,316948317427443049505212481562),(1476,316948317427443048954852622362),(1477,194070110748694),(1478,316948317427443047305920790550),(1479,118761685926023),(1480,232760536037143348928926007322),(1481,12359895050618091143248),(1482,292187098310480871580942860313),(1483,15975411822828426936342),(1484,38689205319407381120237582),(1485,139102717935797),(1486,111225898266484092867043376),(1487,139102986404021),(1488,3514715),(1489,3394610777814538313753),(1490,986403780672577675),(1491,15168372905),(1492,134156727967929),(1493,15168102569),(1494,1062978719844090060),(1495,133605830877365),(1496,139104060145845),(1497,129758144512075),(1498,1441187618577834009),(1499,134154915684535),(1500,1585320401054597185),(1501,517286691759710441107412338424200550645786),(1502,134156726722611),(1503,145657470096019569166547312004427082432546),(1504,316950433342847363720531279920),(1505,118211594076295),(1506,4722897968105122906134),(1507,1950091627960025114),(1508,1950129011758170168),(1509,1860057022767808591),(1510,1135040162575089844),(1511,3468402267056395993110),(1512,114855922685562322693095484),(1513,1135036313882042570),(1514,118761685827607),(1515,104575551798932480008347677),(1516,972895730300936330),(1517,8929215044004330766538),(1518,37782510954694209209499677),(1519,139103791669429),(1520,97023639323662969098330126),(1521,1765436345381347334),(1522,309517956149306867213540851746),(1523,4612217502014269800528),(1524,133606435012778),(1525,4612167947572344217617),(1526,193140409413007300944476585990),(1527,8043600130098720235574),(1528,120960977616923),(1529,120960977551387),(1530,120960976511003),(1531,15089733922307694616582),(1532,14020966716625669070901),(1533,118761685434451),(1534,117269494144196338226946082),(1535,4611978784841981575194),(1536,38689684979782695766130736),(1537,1765458337761648646),(1538,14942272563556993163270),(1539,129662016957052695708631120),(1540,1139536064882999453),(1541,9335115476166841434269),(1542,29319808829428677921341469),(1543,11806492703664504217625),(1544,118761684885575),(1545,8929206035155875692742),(1546,111838699140645920445382706),(1547,127557845917849),(1548,139102516641949),(1549,133606502392010),(1550,1139544311555875029),(1551,127556637876393),(1552,100949364644907249755070534),(1553,556757449782777159774275282973507859963922),(1554,819754099772031030),(1555,38689205305894383349112858),(1556,130307833028746),(1557,29922832695026112912244742),(1558,37782916796577929243353117),(1559,63140926257733448568489397960093171761),(1560,68915893012521213693763723),(1561,55501962291568291390370549320192196678),(1562,118211594346631),(1563,133606435135701),(1564,1468220762355195915),(1565,31737992437986521172475938),(1566,120960977551507),(1567,316950433269001833483577524284),(1568,11843386209406458495064),(1569,702630267789516861),(1570,851282595832750218),(1571,1139539913106604205),(1572,1135041812513849533),(1573,1441205211435073592),(1574,15168250022),(1575,7121294492848293650486),(1576,106390195055573523063570461),(1577,1094504467595501786),(1578,118761685434503),(1579,38689205319407381120237590),(1580,1855553419583356976),(1581,70427603630808318149271692),(1582,7047241799),(1583,15168225385),(1584,37783285790006197583568944),(1585,111225898334039187259138125),(1586,14564270246),(1587,1089990971088363721),(1588,118761684885527),(1589,13651540938945414979634),(1590,916142128071627731536331038770),(1591,120960977158219),(1592,534854176828936409132123234440),(1593,127558517203158),(1594,9298249011818089087177),(1595,1441253594174595132),(1596,1026942225773822109),(1597,2150183021712667094620374800023562),(1598,14497013929),(1599,13577668388759293141039),(1600,1044959370579132584),(1601,1139539913106366621),(1602,1139531665762648237),(1603,14430052502),(1604,309520677191730770604596805674),(1605,139102986313901),(1606,100062068351030),(1607,38689980154718820678434895),(1608,11806492736650255753272),(1609,129207784546474),(1610,9298249011818089128152),(1611,222108395831336),(1612,601707171482019217629267410998),(1613,157236269916174),(1614,8006855301971831169081),(1615,1044953875235782839),(1616,1044953875235807415),(1617,9335079442422691332250),(1618,111829992268435379385229367),(1619,120406858768467),(1620,1026938926769209543),(1621,8966135548799832473746),(1622,114852675792886373519163437),(1623,1094498968963571890),(1624,1094498968963571893),(1625,16616688737389691836617105506075492358),(1626,73450582456316567458594962),(1627,91277958146518317734944806),(1628,1053944573828915243),(1629,11806492703664504176669),(1630,124259243704455),(1631,138554371711148),(1632,9335151499467107565724),(1633,916111296663022624077387358263),(1634,15570215001),(1635,15385116046009188368434),(1636,93696104969681552993083430),(1637,15827882929327721644120),(1638,309513724207903388367862308886),(1639,13577853047339534352432),(1640,118761685852310),(1641,11585118260682304167978),(1642,102265051004955),(1643,316941062212147255560947048462),(1644,981902378725728346),(1645,105558351159343),(1646,1058471821681836236),(1647,13023964324822746890269),(1648,105557411618831),(1649,8929251051358054056050),(1650,4612167956920005156924),(1651,864790096045736000),(1652,5903647236803349512281),(1653,133606434980006),(1654,133606435258534),(1655,1139544861848338604),(1656,1139539913509036205),(1657,7969961829223346929810),(1658,837755298839748666),(1659,124825649582289029129912334),(1660,34458075653716626754568226),(1661,100949253964441708053258310),(1662,139104530301116),(1663,139104060137653),(1664,990912328102027403),(1665,1058466873409249419),(1666,13577380156182507159599),(1667,104576031423286146071388186),(1668,990912328639144093),(1669,1139544860908757149),(1670,1139544861982810317),(1671,124825538748690652589318155),(1672,71335294173751263511289996),(1673,15167987878),(1674,139104060145757),(1675,128108407193804),(1676,963853889651286094),(1677,1053925882802675799),(1678,2393609089062083725809225067544598),(1679,1585320401457348696),(1680,8707921672960638042284),(1681,8966180598540001484974),(1682,9664462929),(1683,1135036313881641130),(1684,129666223359703027364331542),(1685,1049431082355728518),(1686,111829992268435379385491543),(1687,124806650757288),(1688,133050571571281),(1689,100059182145551),(1690,11695686131284848214050),(1691,12766061181414587195418),(1692,1099011914909573335),(1693,1094495120471548039),(1694,15089733908563463725062),(1695,123615100178949695544115210),(1696,990912328102273181),(1697,13023977833971220611119),(1698,534827879961917374226477219919),(1699,2028448957264014187378789700739106),(1700,8412710711340798935190),(1701,15385116046009188499506),(1702,1135036313881682090),(1703,330784038566516350809177773181468255158298),(1704,1135040159957811369),(1705,1099005867662516396),(1706,93696104969681552993083414),(1707,124806986391724),(1708,1094495120404078731),(1709,73752444854723418277609624),(1710,10552073590200406171662),(1711,8412526040113959207050),(1712,98967590600782),(1713,119857236893723),(1714,10552519480648845975566),(1715,10588962586844705079346),(1716,139104530268344),(1717,119853948862539),(1718,3948017612972643278870),(1719,117659959230487),(1720,8633913996085943459883),(1721,98967590600800),(1722,963872585039691799),(1723,33248817612562486891200526),(1724,2231297813310500709274872139038734),(1725,8966144560948835467414),(1726,3579091739247462703126),(1727,1909594969401573470),(1728,11437512798288466075686),(1729,27587070081730625902063692719007721929571882385414),(1730,10551960980966120595481),(1731,1441222253865304111),(1732,11806492703664571342873),(1733,93696104717477773628891155),(1734,777516413555760094553181634604),(1735,197919140020263),(1736,14905496164052754554914),(1737,101716973510795),(1738,6442835983),(1739,3468343696619391467542),(1740,1288081175776452630),(1741,157235464757270),(1742,16912490592),(1743,122406174417886808991981574),(1744,15704383584),(1745,73752371049700833052246044),(1746,133055269232695),(1747,529877026794297456134189367325),(1748,1876184),(1749,15704383535),(1750,864792845160399020),(1751,13356005718149585920047),(1752,837769598330101899),(1753,76472675621883166052966486),(1754,1950111969327939640),(1755,122408351372412926619615298),(1756,289712427268365154106437148706),(1757,6126025545815589565057008316809254),(1758,517282369436115809834814614050127867289660),(1759,123315045737123898500644930),(1760,117654254436433),(1761,1135036313881641003),(1762,1058470171944239243),(1763,14362206294),(1764,11843773536018453217366),(1765,27112915043),(1766,13097638688034136662050),(1767,31737992437989270488449058),(1768,747804643834638278270824824872),(1769,1324083581899038743),(1770,61151870920151990030253016768162684971)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568132,get4 s2568132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16542c884b115c5 0x2ba457687b10b16 0x1eac52e8aa3143e 0x18cc1ed87a50f52) (w 0x375e053897295c7 0x10a43034dd99582 0x37426edc6630cca 0x276a6e8c70f0eca)) (q (w 0x17746d24ddd93ce 0x37860b981cc9bbf 0x29da31fc4770c7d 0x2b4c30d4de38486) (w 0x379e2c585d29bcb 0x10425e0c64d1781 0x134a6f4c7130f86 0x2fd430f4acf959e))) (q (q (w 0x2fd63c88aab06ee 0x1a3a6f5c1630e0d 0x25ca6f6c98b0bba 0x19745dc4def8866) (w 0xf6c36285491be3 0x1e443d18799143e 0x254c1c886ff06e6 0x37ce4a985bd1912)) (q (w 0x1774689c1f31a25 0x37b435188ed1beb 0x1b526f6c98b0486 0x37cc1ed86950cb6) (w 0x1e441a387a310ca 0xb541b98a0d1912 0x16f46f6898d1b4a 0x254c1c886ff1252)))) (q (q (q (w 0x35fa6f6c9850456 0x379632686331bca 0x1eda6f9c22b0b7a 0x37cc4c24df7978e) (w 0x1ec46de4df38bae 0x1eb450f883510ca 0x186c41488271556 0x259437986ff0c66)) (q (w 0x175c6f989850456 0x37b44a983910d1e 0x21d26dec669127e 0xe4437f85bd0c9a) (w 0x37b44c2869512a6 0x177a43acdbd127e 0x186c18f81e71b9a 0x1c74555837319a6))) (q (q (w 0x1b5443788650f5a 0x1a5443a86f30c66 0x24a447589871b7a 0x8ac4a983910dfe) (w 0x21d6334893f1bda 0x32226dec5bd10c1 0x8ac3268dcd93ce 0x26346d282d5127e)) (q (w 0x254c4948ded10ea 0x6045e54875927e 0x1a5436a886512e6 0x29dc2ee86310526) (w 0x262c4a983910dfe 0x1b243d68c769797 0x1b5431b860910de 0x21f434a8631080a))))) (q (q (q (q (w 0x377c1498c930c52 0x1bfc49489891796 0x2f2e4c589530722 0xe4437f8dbd1309) (w 0x31de4948da512a6 0x95c39a87711b19 0x1edc644871d18c2 0x1bfc475898713ce)) (q (w 0xd2c1a48d8d8722 0x36944a98dc718ee 0x2f2c494898d05aa 0x33145dc4bcb84f6) (w 0xcec25886d50c06 0x25cc662c6ff0c66 0x29745518a1f1bdb 0xf643d287a90f56))) (q (q (w 0x37ce1c886ff130a 0x287c41a88651bd9 0xe4437f8b8513b6 0x37ba6f6c98513ce) (w 0x37e636286030a92 0x11545a14dfb8d86 0x1f3458e8c6303ce 0x22740308c3b102a)) (q (w 0x6bc0d587b10562 0x2a8c50f83db153e 0x21b43d689eb1556 0x1b54437886510d6) (w 0xc943198dfb0d2a 0x261c4f389851bda 0x19a41c886ff11d6 0x37cc1a4834b068e)))) (q (q (q (w 0x2f2c4a989290c9a 0x1a5c3ed84d29be7 0x59c33e86830eb2 0x2e1c422823102be) (w 0xe4437f8b6f1912 0xcdc01287568d2f 0x8c40af8c2b0222 0x2e1c34b878d0472)) (q (w 0x261c4f387b71912 0xb541c886ff11d6 0x31dc1a583490473 0x37cc4c68da50c9a) (w 0x254c49488751796 0x59c5c34697927e 0x215243ac9831512 0x21f42744855856a))) (q (q (w 0x109c427487d8d26 0x1744166846b09e2 0x2d242b886d70ba6 0x29fc52e880106ea) (w 0x1bf43a789c10f26 0x29fc5dd4bcb8b16 0x20042964bbb94ba 0x109c280884e9913)) (q (w 0x174c0c386d708e6 0x11ce2cc85d10db2 0x6c234bc3c70d2d 0x37ee1bb8df39462) (w 0x37f6351835f0d89 0x379e37d84bf1bcd 0x37fe3188a771315 0x24a44548d6f1599)))))) (q (q (q (q (q (w 0xf9c0198126959b 0xb8c1858307028e 0x21945fc8472860f 0x1e443a48a1f0f46) (w 0x5542cc83750f32 0xabc55c4e01918a 0xf6c086834b0692 0x1c6c3d181ab07b2)) (q (w 0x1e643c88097012a 0xe4437f83751652 0x262c6ef8d4c812b 0x1edc4b986cb198a) (w 0x24a44f38985055f 0x2a8c3d28a5d0f5a 0xf6c3d58a1f0f52 0xdcc11586ff053e))) (q (q (w 0xa7c1ed87a30f22 0xe4437f86970596 0x2ca649f8dc712a6 0x273a6a6c1110e0d) (w 0x262c1ed860317c2 0x12cc5f582b5091a 0xe4437f89730136 0x6cc4f3888d130a)) (q (w 0x8ac14e4be1927e 0xdcc04981e91c07 0x1e143c881af065e 0x3334702c7a31382) (w 0x22a46b7834d1b12 0x33361c886ff1252 0xd244c285bd08e5 0x287c3d1886507b2)))) (q (q (q (w 0xdd43cc87910e92 0x33345f088c502aa 0xb2c49489651652 0x254c1c886ff0d2e) (w 0x11ce49f86691b8e 0x1eb449485bd055d 0x1ea455187a514ba 0xdcc11587ab143e)) (q (w 0xa7c1ed87a30f22 0x1a5c16583910dfe 0x37fa157c985127e 0xdcc66286650456) (w 0x1e4452e8aa3143e 0x1e8c3d287a90f56 0x12c41c886ff07b6 0x2f8605287069653))) (q (q (w 0xd2c1a48ded1b19 0x1bfc13d89291b7a 0xf62662c9530722 0x37b654f87a3064a) (w 0x59c1ba8bcb0f22 0x2f2e2de83910dfe 0xb2c15a8b2912e5 0x31e2594c93f0d2e)) (q (w 0x38c58a814500a2 0x262418382eb01d2 0x67c18982ea9bff 0x31e40448b150346) (w 0x22346ff85630ac2 0x2f2c4c189891652 0x24a434b82cb0cd2 0x302189c965127e))))) (q (q (q (q (w 0x2b402585610112 0xbac50e888d060e 0x53c0768175012a 0x23ac4c4898712ca) (w 0x1a5c1658929127e 0x33145e589830626 0xb2c49489650b7a 0x11cc15786690d2e)) (q (w 0x2564a98dc7127e 0x1e643c8871b1bd9 0x260c43a816706ea 0x16f404a8e00860f) (w 0x1bfc34b82cb12ca 0x24fc33489530722 0xabc6664095930a 0x1a5c165893f012a))) (q (q (w 0x363204acdc712a6 0x31dc1a583490472 0x371c04a898d1b4a 0x1a5c165827b1252) (w 0x294204ac93f12a6 0x14040678023084e 0x174c36b847500b6 0x61c0d681ab0ba2)) (q (w 0x1c6c50f88650312 0xdd43cc87910e92 0x16f41cc81550b32 0x162c62b40cf8dfa) (w 0x8e637e85bd02ce 0x23b204ac3c70129 0x1b92157c3bd077e 0x190c6f143138d3e)))) (q (q (q (w 0x35a2239c64d1316 0x14061578221043a 0x18c468a4697931e 0x2a8c50f86650ba6) (w 0x158250ec7a90f56 0x1b1467e86e5090a 0x28741ee83470d3e 0x262414f8697097e)) (q (w 0x254c3828095131e 0x14448d88ec9653 0x2ca444682b90576 0x30242d58a89130a) (w 0x262428083130b4e 0x2b82280c095131e 0x313248dc4f108d6 0x263a5e5c1f30bba))) (q (q (w 0x12dc6a34c778626 0x15246f88984998b 0x17745394ccd8d8a 0xc4a68ac64d1316) (w 0x2a7c4c185a70d2e 0x1c141ee87a31382 0xa7c1a6898f130a 0x60429346979252)) (q (w 0x5541ea87a31382 0xa7c34b88c5071e 0x2e32293c929069a 0x270c6254d8d86de) (w 0xd344f389851b0a 0x2ca44464de3871e 0x14040d989e7130a 0x140604a898f1a2a))))))) (q (q (q (q (q (q (w 0x1a3c23e86210c91 0x260c2c0869f0dc2 0x380a594c14f02ce 0x1bdc0d683770126) (w 0x260a6f6c7911382 0x37b40b38b290b4e 0x1bbc4a983d90f46 0x2ca615781f3077e)) (q (w 0xd1c6f8c60b1ad1 0x2ca61578b291bff 0x15c44fe810d1235 0x260c20e8167153e) (w 0x169c60485d10ba6 0x28ac50f83130b0a 0xf643d187ab1382 0x1bbc3348989130e))) (q (q (w 0x158c604491b8dee 0xd1c34f86c50dca 0x24a44c48b291236 0x205c202491b92a6) (w 0x23b4326898b1796 0x262437286a50d4e 0x6cc02880c88d4b 0x2e404984a7111a)) (q (w 0x20041ee81ad0ba6 0x1fdc51587ad13d6 0x262a028c6f70dde 0x1a9c476864d1796) (w 0x1441a386c48173 0x131c5af85710a92 0x260c0b380b90d22 0x1a942c285a71812)))) (q (q (q (w 0x262448d838908e6 0x261437b86ef12a6 0x188430c898a80a3 0x2e631885d7088e) (w 0x53c0b385811305 0x276c19583749237 0x2e448d81ab0f22 0xf643d189c11556)) (q (w 0xe244f389850e0a 0x24a434f868f0dc2 0xabc6ff805112a6 0x3ac6748b5e80a3) (w 0x59c26384e90e0a 0x260c0298691130a 0x302436f81950332 0x1442c285a70b52))) (q (q (w 0x1464a98989055e 0x27ac5b7832b153d 0x285a029c7f714fe 0x14c274c571098e) (w 0x59c5448929060e 0x14e4a987051306 0x131c5af85490cd9 0x1b6c67e43078d22)) (q (w 0x26140b38705060e 0x16142d38c091306 0x262428080510626 0x2544c78953127e) (w 0x58c012876880a3 0x1e146f68a05066a 0x7cc3d182d31382 0xabc6c48acd0402))))) (q (q (q (q (w 0x24fc47589650712 0x35bc04a898f04f6 0x1bbc49488a9069a 0x11cc35243078de6) (w 0x11cc183898488e7 0x1b82183c095131e 0x246c34f868f0172 0x1e8c4e08aab0356)) (q (w 0xe2418940b993ce 0x261438280b91b12 0xc1c49488a91ade 0x22a46b78697131e) (w 0x13a205cc93f012a 0x59c54f874f14fe 0x16142d389831512 0x24fc0288d6f0172))) (q (q (w 0x14604a898f12a6 0x35a205cc58d17ad 0x9d41e0830f1bf2 0xc4c4c286e10c62) (w 0x263c34f8095131e 0x2942183c051012a 0x44402d84fb08ea 0x61c2e985d1021a)) (q (w 0x287c5aa81ad0312 0x1e943d589c10e8e 0x1b12239c1550f46 0x11cc1ec83470ac6) (w 0x1c14029883b083a 0x261c4b289e7130a 0xe3c49488eb1312 0x345434f858512a6)))) (q (q (q (w 0x231404a898f060e 0x22a2029c93f00a2 0x14446280531bc6 0x1464a98929127e) (w 0x26143828dc907b5 0x24a46d2895313ce 0x13d434e4053853e 0xe24372898e860f)) (q (w 0x11d63b2870e88e7 0x17ec1108db311d9 0x6b2274c5d703d2 0x30ac0b1837900c6) (w 0xd2c27dc10d0222 0x1aac2748cc9066e 0x210c23986950cfa 0x1e8c4e087850f22))) (q (q (w 0x263416a8da5131e 0x279c1c5838d1252 0x13ec19b447392a6 0x1e44421867d09d2) (w 0xb546d289c10f0a 0x15244fb44e9931a 0x88415d86c9111a 0x36cc476898513ce)) (q (w 0x1a5435584e91002 0xf741a3834b0dca 0xa7c4c7892908e6 0x279c1c5838d0712) (w 0x11ce4a989850e0a 0x43408880630e0d 0x59c54f89fb1712 0x223425f886289d3)))))) (q (q (q (q (q (w 0x18c413888ed0576 0x13a46d186ab0dce 0x1eb41ee834b0e1e 0x11cc5c287b70e36) (w 0x25944f389850e0a 0x36944c788eb130e 0x614494898d05aa 0xe2c1c68389053e)) (q (w 0x1582029c05312a6 0xd1c48d86c508fa 0x254c4c48861170e 0x24a44c682d51b4a) (w 0x11ce4a986e10e06 0x2e1c422814f18d9 0x1c0c27dc87516de 0x36944a984730d2a))) (q (q (w 0x24fc494898d05aa 0x11ce04a898f13ce 0xd2c14e81e90661 0x2e2438780930456) (w 0x1c6c0b384e913f6 0x13a63db878d13e6 0x30ac0f4834b1991 0x8ac0498063053a)) (q (w 0x2e240d6810d0222 0x260c2bf814f178a 0x19f433f84c709d2 0x1edc422871b0f1a) (w 0x261c4b28b6f13e6 0x263416a8da511d6 0xe2c37286950e06 0x371c2398389071a)))) (q (q (q (w 0x24a449f89e700a6 0x1444a98095131e 0x227440a85d880a7 0x333434a867d0c9a) (w 0xf641ed83470692 0x369447589870dde 0x1e8c3ca8847143e 0xb541ba87990f22)) (q (w 0xe3c0aa8929131a 0x13a649f8953118a 0x263416a8da51b4d 0x14064a9838f1252) (w 0x14c46284e90e06 0x14e49f805112a6 0x1b9415783691be1 0x371c4c784730d3e))) (q (q (w 0x9d457d4473812a 0x140434f88090dca 0x371c4c78473118a 0x1c0c49f809500a6) (w 0x6cc047447392a6 0xc340d081a50dd6 0x4c07680e303c2 0x23a179c2f305da)) (q (w 0x6840d281b304ee 0x32ac00980ed01c6 0x1b94373868705e2 0xe241c788c505e6) (w 0x263c49f805308e6 0x2632029c953012a 0x24fc16582d500a2 0x149c6d240519252))))) (q (q (q (q (w 0xf543d187850666 0x22a41a68d6f053e 0x38146c4408f9252 0x24a46b786f1069a) (w 0x23e04787031152 0x31da071c69518d5 0x14c4a9808f0712 0xbce49f809500a2)) (q (w 0x260c37b8bf116d5 0x131c3c5871b153e 0x1e1c42286950cfe 0x24fc4948d6f1aaa) (w 0xf560fd829c861b 0xc340c087031719 0xbcc4c68da50dca 0x35bc1a6808f0712))) (q (q (w 0x24a449f80531152 0x1444a98095131e 0x13c42358a5080a7 0x4340888065011f) (w 0x27f42b885d10ba6 0x2e8450f8a9f13f6 0x1c141ba87990e36 0x260c20e898502ce)) (q (w 0x25944f385a71812 0x16144758989130e 0xbce0aa8ab28303 0x434088805b0e0d) (w 0x1c3c0aa8b55035a 0x1d2438d818904be 0xd2c1a483750f32 0x261c4b283db07b2)))) (q (q (q (w 0x16144a9892911d6 0x2314179870302aa 0x279c4a989290302 0x444031808e80b7) (w 0x15c42e885d3021a 0x6ac0d6837913fa 0x27043c88a2b143e 0x23e0b387a30f56)) (q (w 0x1941bc8a2f13f9 0x434088870700c6 0x6060b381ab035a 0x15c42e884c90aa9) (w 0x1d3c4e08a7f1002 0x1fac533898d0302 0xd2c2b1870f03ae 0x23ac4c38965068e))) (q (q (w 0x59c20e81291252 0x1c3a0c4c9530e0a 0x261c4b281810566 0x11ac6a3418191d6) (w 0x15c42e885d309e2 0x270453f880113fa 0x6241ee81810e9e 0x26140b38705011e)) (q (w 0x169c6048983083a 0xe341c7838b118a 0x26244c3896500b6 0x16144a9892911d6) (w 0x13c41cd405b93ce 0x15c419785d1071a 0x362460783dd08d6 0x315c53f87171002)))))))) (q (q (q (q (q (q (q (w 0x1d3c3a889c1011e 0x59c54f88330e0a 0x30244c1841d130a 0x26244c389650b4e) (w 0x23e1a6858511d6 0xe3c0aa885b1b09 0x22a46b7808f118a 0x14402989e700b6)) (q (w 0x2544c78929127e 0xc7c1ba405192a6 0x1e4456b405387b2 0x30e422c405b8f46) (w 0x1461e38050811f 0x36ba04ac3b911d9 0xaac1c886ff0cd6 0x62632889108303))) (q (q (w 0x97e145832906e5 0x18c453b822b1bb1 0x377c14986950daa 0x2aac52e81811316) (w 0x31843d187a51b4a 0x261432882ab040e 0x24a44c3896513ce 0x254c1c886ff1222)) (q (w 0x18c45614181931e 0x24fa179ca770526 0x2e1a0c0c0510302 0x1edc3c682d31b16) (w 0x27443c8825e861b 0xe6e34a8ca484bf 0x19f2179c5dd05e5 0x20540eb85d90d32)))) (q (q (q (w 0x7ac06987130e22 0xb546648d5503da 0x626028818888e7 0x13a60af82d31711) (w 0x140614881a9066d 0x7ac38382a30e1d 0x375c146829103da 0x23ac4c3896502c6)) (q (w 0xa4419381b08a4f 0x149c5c48973014e 0x1c6c27480511222 0x1c746698a5513e6) (w 0x263c49486fd0f6e 0xcac0d744e9927e 0x1df43c9871b06e6 0x6dc0d145278ef2))) (q (q (w 0x22341db808718f2 0xab44768983118a 0x182c0a7816702aa 0xcb462685fb1bf6) (w 0x149c146829103d2 0x1a8c6eb8ddf1312 0x244449f8ddf0526 0x24a4274818100a2)) (q (w 0x1a5e0f38dae8cd7 0x2fdc3cb881515a6 0xcb41948dfb06e6 0x2594293829103da) (w 0x375c334898f11d6 0x144488866b1316 0x149e49484e9127e 0xab41f481b71119))))) (q (q (q (q (w 0xa7c0f485fb0d76 0x2452335c28d0522 0x9c4476822118e6 0xd9c0da83e91a46) (w 0x1df438d8a051152 0x14448889290cd6 0x375c14986a30302 0x24a402889111bbe)) (q (w 0x1a760af8dea8cd7 0x1c3c34e8df306f1 0x7b4196832903d6 0x1bc619581b08d4b) (w 0x205434b46f786de 0x2444475896517ee 0x44454e46978cd2 0xa7c37b83790d2e))) (q (q (w 0x22a41b381b507d2 0x1e4c410871b140a 0x1a9414887790efa 0x2444475898712ca) (w 0xe541cb83891252 0x262c6eb8399118a 0xe241cc88c50cd6 0x14448884e90a4e)) (q (w 0x6060c0893f131e 0x8d44c5822b05e5 0x1bf44f389db10ca 0x375c0d642f3930a) (w 0x1c6c17984e986e2 0x6044c786fd13e6 0x244449f89e7130a 0x18dc22742f380a2)))) (q (q (q (w 0x1a8464984050c12 0x262c1798ddf0526 0x26240c0822b046a 0x1444888929127e) (w 0x1c3a0c0c98513ce 0x7b40f582f38d3a 0xdcc6698501072e 0x1c743c68a551712)) (q (w 0x161427d444f8f6e 0x1a7438783010dae 0xcdc147820b0222 0x21943c68a551992) (w 0xb54227822d13b6 0x2b5c4b2898711d6 0x305227dc7b70e3a 0x2fdc38888151b22))) (q (q (w 0x375c27d81ed08e6 0x1c743c68ad702be 0x8cc43b88470f6e 0xb542278235045a) (w 0x25944c388eb0dfa 0x27cc38d844f09d2 0x6044c68da505aa 0x279c4c286fd0312)) (q (w 0x24a4475898712ca 0x24fc4c780511222 0x11ce0868d4c8303 0x13a632a823515bd) (w 0xdfc539898b0596 0x1c140c48dbc89f7 0x9f41eb4501930a 0x19ae155828a8a4f)))))) (q (q (q (q (q (w 0x13ec2ee898b046a 0xf5a27dc7b714aa 0x8d4155825f0f46 0x29cc6ef825f9316) (w 0xdfa1ebc2cb063e 0x19aa34bc9291bbe 0x8d41b987970ef6 0x13ec1eb86971316)) (q (w 0x190453b43d79252 0x13a411585611316 0xc6c1b98a671152 0x14043c98347069a) (w 0xf5c494898916de 0x279c4c287050312 0x24fc02889110302 0x1a5c191825e89f7))) (q (q (w 0x24fc0c483d709f6 0x60402889111252 0x6264c2870513ce 0x97e33e83070d05) (w 0x1ebc183c8510bb2 0xd241ebc70f0e2a 0x149c19844fb8696 0x1e341b9822d09f6)) (q (w 0x1edc3c988450f5a 0xb54274865116de 0x261c0c4898d1b4a 0x2444494893f11d6) (w 0x279c0c086cb00a2 0xdfa0c4c9850e0a 0x6244a9437f8bba 0x2ac466588268313)))) (q (q (q (w 0x175c2ee85491316 0x169c30480450d82 0x18c42c285a91812 0x262434f8cfd0626) (w 0x14064c2870513ce 0xcc41e98cb709f5 0x2b6a27dc2d5071a 0x1a44c1861d0b4e)) (q (w 0x2cbc6d1416b82d6 0x5ac388816901b6 0x97c2ec82351712 0x1c3c38a87af10a2) (w 0x13ec0f681eb03ae 0x20844228a550f1a 0xb543288b6f0f6e 0x2594280898d1b4a))) (q (q (w 0x279c36588eb130e 0xe341c489850e0a 0x6241c788c50716 0x2444494893f12a6) (w 0x2520b4c18100a2 0x11944b94095876a 0x182c6a94189888e 0x2561dc809509f7)) (q (w 0x1b0450f85490ba1 0x10145588609104e 0x161424285050c62 0x175c04a86e519fa) (w 0x1c044c48a730d22 0x33f2293c98b0d3e 0x175c04a8ab10c62 0x21ec22845a98d3e))))) (q (q (q (q (w 0x1b92352c3fb07fe 0xed430486f79076 0x11450382eb1ad2 0x16a434686a501e2) (w 0xb2c1b9879715a6 0x262c11a869f1312 0x244449f818106fe 0x5a41bf852700a2)) (q (w 0x24440c089e7130a 0x2b3a352c93f00a2 0x19f4341830109ea 0x159c0c4862f0bae) (w 0x6a414782a710ea 0x261c664830d066e 0x27cc3ea8b8711d6 0x1edc3c68a55108a))) (q (q (w 0x8b411584e91316 0x1c045b7879306e6 0x354a186c2d50ca2 0x20bc3218dd50c06) (w 0x36c04a87110dc6 0x175c33e86830d2a 0x1c0436588eb12ca 0x18c466740959316)) (q (w 0x9f404a86290bf6 0x8cc18681e903da 0x20d44c583730456 0x13a45c38793108a) (w 0x369416a8b6f13b6 0x24a449f86a5131a 0x144488865113ce 0x26140b481810e02)))) (q (q (q (w 0x9f60518d9e812b 0xa2c15182a703ae 0x23ac4c389650522 0x8b4145430d8ca2) (w 0x6a414846a584ba 0x3c417547479712 0x29cc34681e10f2b 0x29543a347978c92)) (q (w 0x5ac46247478f6e 0x5641d2416b82b6 0x16a44c547af8f3a 0xb544c6837f14e6) (w 0x1e5a3f5c9290596 0xc4c4c584850b52 0x24fc1bf869f19fa 0x2541c480511222))) (q (q (w 0xc1a2d4c1690302 0x11cc4154307902a 0x1c5410582111baa 0x1d1c11a8233060e) (w 0x1a94198833705fa 0x2114475898712ca 0x1edc3c68a5516de 0x1a9638089db106a)) (q (w 0x35bc1b381b907d1 0xa3414f82ad111a 0x25945fb47478352 0x98c6ed479791d6) (w 0x1ebc615482b84ba 0x97c0b5882b0eb2 0x1e5c40e8851060e 0x2e243a38d8d05fa))))))) (q (q (q (q (q (q (w 0x1b2c49488eb130e 0x2954422838907a2 0x1fac4ed88350f6e 0x5ae3288b6f1042) (w 0x1c4c17e80d71aa9 0x19f433f85d9102a 0x8cc11683d7060a 0x7b40f5816b046a)) (q (w 0x1fac2d4898d0d4a 0x1edc41088450f1a 0x23ac4c3896516de 0x279c3658929127e) (w 0x1444888651012a 0x26140b481810e02 0x3694165852682d7 0xbf4066830c8467))) (q (q (w 0x1e34293832f05d6 0xc4c242864903c2 0x8cc1bc874719fa 0x8d438e89e7130a) (w 0x20a452a86971316 0x24a40b58da50b52 0x2541c481810ca2 0x24fc028891102d2)) (q (w 0x56c0ac871084bf 0x75c3ac879d074a 0xe4c0b38da282b3 0x97c0f681eb02b2) (w 0x1c7412a823306f2 0x121441482350c92 0x33f418985a91316 0x5ac6d286970d3e)))) (q (q (q (w 0x24fc475898712ca 0x1b2c02889111252 0xf444c289e70302 0x14604a838902d2) (w 0x2eea04ac9f50519 0x59c521858b02ce 0x5a61e6805082b3 0x5ae1aa835911d9)) (q (w 0x15520c0c3f70eb9 0x18aa119c75b0fd2 0x187212fc26704e2 0x8d43198d0f15c6) (w 0xaac1ed87a31556 0x246a186c7050722 0x6b40c4852d0b0a 0x1eac4e08a7b143e))) (q (q (w 0x29c15583db0f46 0xe440b4891112e6 0x279c4c28705131e 0x8d41b94169927e) (w 0x1441e68910865f 0xfde3018a12874b 0x254a0c4cdd70311 0xc3c371416982d2)) (q (w 0x110460445278622 0x15565338d690626 0x15ca2d4c54915e5 0x1e44515837711ae) (w 0x23141c783db0f46 0x20ec60489831612 0x68a2ecc5851312 0x19a43d946498366))))) (q (q (q (q (w 0x3642fd87130bb6 0xddc1b981e9004a 0x27443c88d0f0516 0xf6c5478ac10f46) (w 0x37042ea4697846a 0x9ec1608c7d0a92 0xe241ed87ab143e 0x26141d282ab0e0a)) (q (w 0xb06028895313ce 0x27dc2b2804f1119 0x8a42a48b0715ce 0x182c0fa8c7d0bfe) (w 0x1b82114c98513ce 0x2f7c35586090bb2 0x287c160822911da 0x1c141c483db0f56))) (q (q (w 0x26140b483a50556 0x5ac49f895313ce 0x2c0c331422980a2 0x5ac11486310dba) (w 0x1ea4551865100a2 0x5a4155838907b6 0x254c4c28705074a 0x8a40c48aa88453)) (q (w 0xe241ed87a314f6 0x254c15589850e0a 0x152463e4189874a 0x1aac2c288ed0ba2) (w 0x2872114c6e30dce 0x26144f382c19b82 0x7d44f48c7c8bab 0x1aac2ec88ed0c12)))) (q (q (q (w 0x24fc02886e30dce 0x7d44f485648d4b 0x1b2447686a90ac2 0x5ac4c48bdf0d86) (w 0x10146048ae48e8f 0x19043a386090f2f 0xf6c1c788c50d4a 0x14449f89890baa)) (q (w 0x17564c2870513ce 0x194438282c107b5 0xb041ee46a58556 0xaac3288705068e) (w 0xdc469b862a8583 0x2954515828b0456 0x17fc406880103d2 0x1b242a484350ba2))) (q (q (w 0x23142d389830582 0x176430486a5071e 0x175432186e70b0a 0x1c144f3893f0312) (w 0x5a41558651130a 0x11520c4c3a512a6 0x18d425888c502ba 0x198c33382af0c3e)) (q (w 0x1d84301860b0cee 0x1c4438687cb0d2e 0xddc1b9802501b2 0x2aac6878aa30516) (w 0x1e8c3d489d10f22 0xe241ed8a8f1582 0x1c1418c88eb12ca 0x8d4155865100a2)))))) (q (q (q (q (q (w 0x8a2157c93f1316 0x2a8c50f86630c62 0x1a5c3d487ab0c06 0xc64475896507b6) (w 0x262c15586510e0a 0x8a602882af127e 0x152437586311bdd 0x180c30486c51812)) (q (w 0x2eac4768bdf0d56 0xe3c46285010bb6 0xabc4c4816b0452 0x24fc4f3898500a2) (w 0x187c0b3845482d7 0x1c343b087cb0cee 0x36431a84b10e22 0xdcc3318667004a))) (q (q (w 0x343c551828b06ee 0x180c4e887911556 0x2b0434b87a30f52 0x194438283db151e) (w 0x1b22114c2350556 0x1e8c1ee834718e6 0x17ec0f4828b13a2 0xaac32889850e0a)) (q (w 0xb043048c0a8583 0x1ec46e742c19312 0x20d437c83dd0cc6 0x27443bd8a1f0f46) (w 0x1e5a2eac7050efa 0x175414581e9189a 0x176c16086310c8e 0xe3c1c588c50a02)))) (q (q (q (w 0xabc0b582550452 0xaac0c4898b046a 0x261c4b283a50ca2 0xc6449f88eb1312) (w 0x254c4c289e700a2 0xa434e416982d2 0x19441558c6082d7 0x8a605389fa8313)) (q (w 0xabe32b844d15b1 0x5b2160c78305b9 0xa4216ec70d0e86 0x1f721d2c1af13ea) (w 0x36c26b816d0e8a 0x70c06c82c082db 0x4545b487808583 0x17442948b8a89af))) (q (q (w 0x14945e7450196be 0xe8a280c5010a3a 0x162c36b45299a6a 0x1766322862a8bab) (w 0x1c3a31ac3a11185 0x29416e46978692 0x12b42dc46a58142 0x1762204c4090a9a)) (q (w 0x33843ab46eb848e 0x2162386c043152a 0x193c4c047438cae 0x111622280548e8b) (w 0x1d1e25f84b11115 0x30123b0c60b0bfd 0x194c3ab47838146 0x11042b247978136))))) (q (q (q (q (w 0x159636286c30a16 0x2a3a3cec1091b31 0x546af47af8556 0x1aac1b086c48fbb) (w 0x1fae34f80448fd3 0x210e5d0851f0ae1 0x21661d783ab1ae5 0x2f1242dc2151901)) (q (w 0x140459589f31086 0x1f942b485308a03 0x15a64f98b2b178a 0x1b0a421ca9b1359) (w 0x26b467148618c16 0x1c04381895690c7 0x22365a0875290eb 0x1ee03d86231851))) (q (q (w 0x18aa311c2ab1739 0x16cc29648a988c2 0x2de429648c58c46 0x11345a448ed8962) (w 0x22642c5888e9237 0x280628a8a0093eb 0x28762968a2113e1 0x165e2cb85930f75)) (q (w 0x2f12280c1670a01 0xa041ed4a2f82ce 0x27043c987a306ee 0x1e3c1a942818e9e) (w 0x1e3e1658b8686a7 0x27ec142828917fd 0xa061c881670502 0x37dc38d827f13f5)))) (q (q (q (w 0xe4414089f318c2 0x1c94010428182ce 0x260c08a892a8043 0x29fc2358572850b) (w 0xa262c48b6f10e2 0x36fa392c0870345 0x166446849839202 0x2aa61c482789513)) (q (w 0x67a559c1671241 0xefc3924ac38112 0x115e03484568e4b 0x2b3619183251b2d) (w 0x1dde3d1832d0eed 0x45a567c4190bfd 0x1e8c02941178e72 0x14e3a789c10f26))) (q (q (w 0x1ce632183bf19f9 0xa0256cc429109d 0x1c0c3d742818dfe 0x1acc16a8b868f5f) (w 0x15cc26e857095b7 0xd8435186c489bb 0x2b8e319897c95bf 0x263a572ca210a59)) (q (w 0xda4430498f94ae 0xefc1de872c94af 0xb54265868295cf 0x23bc4b38a3a95e7) (w 0x162c4cb4a3b9326 0x157c5ad4afb936a 0x101c62f8b1c960f 0x2ca635186c29613))))))))) (q (q (q (q (q (q (q (q (w 0x29d2597c6870d85 0x16345a64a75846a 0x8d441289fc9693 0x114c2ba48258caa) (w 0x10e40a5445382ca 0x2da651b86d28873 0x202a5b5c2670fb9 0x4400a80170d66)) (q (w 0x55c4724b79984a 0xed469748e5889a 0x1e2464d4b8b8772 0x182c5c547898b1a) (w 0x7841da8cee973b 0x21f642e887c9797 0x2f3e49e867512f9 0x24f25ffc9fb1299))) (q (q (w 0x17bc6904c0b814e 0x8ac3188afc982b 0x153c084856895fb 0x5c697887c8ad3) (w 0x5400888f090fb 0x4b2614c995002e 0x2e6a096c9eb0e66 0x9ac60d4c2b86aa)) (q (w 0x16644c04be997d2 0x2b8c4c04c399186 0x31ae2c589dc98bf 0x31b64c08ae30db1) (w 0x6740d1851301f9 0x6dc15e83e88a27 0x326e1d9886298ef 0x2f12652c85d14e5)))) (q (q (q (w 0x2a7a65bc74319aa 0x27ba525cb511496 0x332e04c84bf055a 0x31da5ffcbff1335) (w 0x14f43004c77876e 0x15442a98ae0999b 0x29d42b885d101ba 0x11ac3c98a7f1002)) (q (w 0x20cc11c874f1382 0x2b860b3858b153e 0x333e4a681671335 0x2644478167110d) (w 0x30c2671c1af0356 0x12cc44b4c31876e 0x29c5074ce992fe 0x343e0ee8d50941f))) (q (q (w 0x33de40084b319ed 0x71e00a8011038d 0x29c605816712e9 0x105a68ac1af0356) (w 0x33d44a044178772 0x10429d8b0c9a47 0x2c3625888a68a77 0x22f469ac1571281)) (q (w 0x2e0e1568b829a6f 0x351e5aa8a9f118d 0x2f6a501ca030519 0x35361ff845b17a6) (w 0x24fa68dcd1b1315 0x15a49fc8a10a9e 0x10fe06080c7087e 0x26ea695c2271a55))))) (q (q (q (q (w 0xec457349bb84f6 0x33263598cc895cf 0x215267dc5c119f5 0x16dc05c48558e06) (w 0x35462de8b548173 0x3602229c5c308a5 0x1acc6aa45c38d6a 0x357e2e48d969aab)) (q (w 0x35724f8c70313e1 0x1bec6314d5d8dea 0x36062db8de698c7 0x10f21c2c6b50709) (w 0x179461d43fd87fa 0x1ec638087b0887b 0x23b231fc5e70c7d 0x195c31148ed8c9e))) (q (q (w 0x17162e2879c8c47 0x2b322e3c5c71499 0x16f462b46f58dea 0x1e763588d1c8b7b) (w 0x35f2526c6571af1 0x1c146de45bb8b76 0x20ae0e9882a959b 0x231255bc1c3156d)) (q (w 0x1c1450e48c58c9e 0x2cf637e8b3c943b 0x1f8a2e4c5c90e85 0x16dc3c447438b6e) (w 0xc3632a830c8f13 0x17520acc5b702b1 0x170468345b78dfa 0xff621d83fc8bab)))) (q (q (q (w 0x23b23f1c6b51985 0x1ad426b48ed8e02 0x188e381862289af 0x2bca2e3c6b50b8d) (w 0x16fc3ce4af38d6a 0x1e7637d8bc08b7f 0x1372462c7031189 0x1bf40ac44dd8b82)) (q (w 0x170625984a082b3 0x309a135c26b0fb9 0x18cc4d04bc182ba 0x30ee1d983e8984f) (w 0xdda5eac40717a9 0x2ef45eb4c578456 0x330e3c88a2b06ea 0xdd2683c4e10af5))) (q (q (w 0x35e61cc8d1d82aa 0x7c25fdc54917f5 0x1c8416d87670006 0x179c55840038386) (w 0xbe410180030bc6 0x29d41bb829104ba 0x20843bd82350cea 0x19543a787530f26)) (q (w 0xb2c53a400382ce 0x362e11583729afb 0x16342968a2d0ba9 0xc1144d8d82ba) (w 0xafc1f44003814e 0x365e0e48d269b23 0x1922090c12114d9 0x25b45f246498106)))))) (q (q (q (q (q (w 0x12c467d4a6d91f6 0x366631886e897cb 0x367e49e8a2f12e9 0x1c92212c4251a09) (w 0x9346e247258366 0x369e2d3857e9b47 0x31841c8858b185d 0x692617c9db10ca)) (q (w 0xb9c30241a58616 0x2cac5fd85708c0b 0x2cc25fdc9f31742 0x4045fd4b31814a) (w 0x7143414bfb978a 0x166445f4db38386 0xc3c1e04dbd92c2 0x3b407786929b83))) (q (q (w 0x371e43d85ac9b8b 0x30562f581e31829 0xb9e17384e50d25 0x2f6a6e4c45d0af5) (w 0x16026e7c3ff08fa 0x2b426eac45d02f6 0x372459b4ad189c6 0x230c6bc893c9b93)) (q (w 0x2cdc230857a9bb3 0x2b5c55686829bb7 0x2b5e0808bc2955b 0x187a43cc8791051) (w 0x18cc5364ddf846a 0x7340ec8d9694db 0x32413780909b2f 0xe8457440918186)))) (q (q (q (w 0x379e6548a3c9bc7 0x7940ef836b1541 0x249c42a88849bd7 0x37be0a783749bdb) (w 0x248207ec0e501f9 0x266a6f9c937091a 0x37e64da89810baa 0x265a231c47b08c5)) (q (w 0x37e42b88dfb95d2 0x37fe4f38a5d14fe 0x17a43ed820b0eb1 0x13541038bf904ae) (w 0x13561ec86d709ea 0xf601e80390a89 0x223a06ec0dd09a9 0x279c51787570136))) (q (q (w 0x4ca6cfc9e71b3e 0x2a7c593813393ce 0x2fee0b38bfa9c03 0x26844568d6b1745) (w 0x8e44d04ba3925a 0x35416d4d6d9ada 0x82c15882f7064a 0x81c1ec8a9f06ea)) (q (w 0x21bc3d689eb0e3a 0x30bc0b3839118da 0x25f44ba89510c9a 0x279c519897712f2) (w 0x27f451b8ae885b7 0x26444d08d6b0722 0x18cc1634c2f92ae 0x28ac2ea4e058a5a))))) (q (q (q (q (w 0x2ba431988689c0f 0x2aac51585d5089a 0x17444018a5d1002 0xe446fd4e0993ce) (w 0x301c4364dfb92aa 0x21b64f38dfb0962 0x135216dc2db1301 0x4cc1c8837701ae)) (q (w 0x23ec4ae8167153e 0x1c745158a5d1c12 0x200440187ad13d6 0x21b44f385d1101a) (w 0x113443485d489ab 0x1742434caab1456 0x1e3c6a7486d94fa 0x41c4e2478f93ce))) (q (q (w 0x33724e2c9e71b12 0x290c5dd4c078bd6 0xfe41fd85ac9487 0x187c5b3856e9777) (w 0x1e442268235065e 0x187e4f38aab1456 0x12cc04e8cf70ba5 0x194c4ae4b6793ce)) (q (w 0x12146e34cdd92a2 0x290a67bcc530bba 0x290e3d187a50f22 0x353e3d189c10451) (w 0x31b26e3c3c70085 0x2572704c9510722 0x29fc3c785d50722 0x1c7a705c9e716de)))) (q (q (q (w 0x382c3cd471f93ce 0x193c4be478f8f1e 0x101c67d479b8c9a 0x131c432853f14f6) (w 0x1c7e258871f15d2 0xbaa521c9e71485 0x59c3c74e0b89ca 0x1e3e67b85850f36)) (q (w 0xdd2706c42d0879 0x1c746ff837701ba 0x286c296880d1006 0x83c70640dd8a5a) (w 0x20d457685cd0676 0x18cc43484b11002 0x23844a8895d12ae 0x279c1c88395072e))) (q (q (w 0x59c52180dc841f 0x37633488fb12ba 0x33ec30c8c5d0675 0x21ac53d8aab1546) (w 0x2ba431984b110ca 0x1c7c06e4869889a 0x33dc1078c2f05b6 0x1bcc33485850a32)) (q (w 0x3a419e40dd8f1e 0x18cc5b485d4841f 0xcf6058807c85b7 0x1c7e5748a370ba9) (w 0x21ba06ec6fb01b9 0x31b40b38235178e 0x1e4c0ac478f92fa 0x8a45d1874f02b3))))))) (q (q (q (q (q (q (w 0x12042438c5a90d7 0x1b141b3886a946f 0xf141e380430b0a 0x1bc41ba486b93ce) (w 0x187c4998167014e 0x21944f5871d13b6 0x21ac34a86d710de 0x10c3c7879b078a)) (q (w 0x187e4f38585078e 0x1bc636085f30d19 0x17546b684b11341 0x1bc434a86d315c6) (w 0x131c2a0853f0202 0x1d3c53f8a5d0266 0x6dc316816713f6 0x1e3e4f383c70086))) (q (q (w 0x229c493810715c1 0x279c4bb897912fa 0x1c746be868e90d7 0x175441287f70bae) (w 0x35b2412c167089a 0x22c449984b1020e 0xd9c43588251342 0x222a412c6690d8a)) (q (w 0x21ac665836718ee 0x21ae4bb897d1ac2 0x16ea16dc16705b5 0xa7c47649db820e) (w 0x305c1f486031487 0x24cc4ed88b106ce 0x1a8c43582db1342 0x1e3c1e288250d2a)))) (q (q (q (w 0xf1c021861f0712 0x245433485850a32 0x37467b89e70b62 0x1a3c1af8e0a81bb) (w 0xb6e5db86c50d1a 0x14fa06ec6fb01b9 0x287c296461f8de2 0x33dc70289968f1f)) (q (w 0x2644258864f0b0a 0x322206ec0dd12ea 0x26046fc88259456 0x266c4d2816719ee) (w 0x30ba06ec58501ba 0x219c70444d589aa 0x219e4f38a3312ee 0x33dc433879b09a9))) (q (q (w 0x152433485850a32 0xaba26aca3301ba 0x26841e38043184e 0x27f43f98ad313ce) (w 0x25dc4d0844d0b0a 0x18cc15748679322 0x1cae3958818855f 0x6ac08383c5124d)) (q (w 0x59c2e8880d13d6 0x1bf42a48585114e 0x276c499486b93ce 0x2aac1578ae19162) (w 0x10c25885cd1002 0xf144f386fd078e 0x219c2a4858510d6 0x276c6e342af8abe))))) (q (q (q (q (w 0x25d445583c51256 0x1614433855f055e 0xabe4f384d501ba 0x2caa26ac4b112e9) (w 0x33dc157486793ce 0x21ae2268b42855f 0x27f2595c2291321 0x2da64f38b5d96ba)) (q (w 0x26d4226858516b9 0x1c044f389811336 0xabc4d28cf70a92 0x10544fc40dd81ba) (w 0x32ac0748692855f 0x30742d744158a82 0x27e662985dd090a 0xf625aec9e717f5))) (q (q (w 0x330c3d18bb78e06 0x255c464815d071e 0x2f1e4f3869f1322 0xf3451b833d03b1) (w 0x121c0dd836b0246 0x28d46b185bc867b 0x4f406587471c02 0x17cc2a28101027e)) (q (w 0xcf41ad8a0714e6 0xc3c1e0826d1412 0x16bc6608481090e 0x187c26384e50a0a) (w 0xd1c5e38463044a 0x161434f86c114ce 0xcf61b680dd02fe 0x36a419e86091811)))) (q (q (q (w 0xcf606e869f0d82 0x299c19e869f1751 0x1c6463f433d81ba 0x28c41bc4a0793e2) (w 0x28de3018b1c9413 0x14fa5d4c16706e9 0x18242f984050a0a 0xb6c5c58cfd090a)) (q (w 0x1a7c6d486c1044a 0xb6e06e836d067a 0x8d402183cd1745 0x23246b5815d1722) (w 0xcf64f3855f1342 0x15c25c5c9e71a3d 0x1c740b38ba9177a 0x279c4008a2b101a))) (q (q (w 0xe2419e85491716 0xb6c34f850b1982 0x174219ec58501ba 0xf340214b9193ce) (w 0x312c1a6892b0556 0x2c3c2e8880d0f5a 0x15242c28955146a 0x1a7c2858cc10712)) (q (w 0x26442af88ab01ba 0x28d64f382db067a 0xee461483651be1 0x330419e8a351796) (w 0x37434f82db0a16 0x256c6da87f6867b 0x11341c483bb0ade 0x26a453184c7068e)))))) (q (q (q (q (q (w 0x26544bd8a9b1542 0x161419e8c09133e 0x279c16d855b01ba 0xcf44fc80dc867b) (w 0x16ac6038c0892b7 0xb6c2ad833d12b6 0x18d44c040dd81ba 0xcf65138d8685b7)) (q (w 0x18d657186fb0da5 0x3152369c44d16cd 0x1b4c444495b823a 0x1b4e6d5895112ba) (w 0x28d64bb86fd1301 0x209a54dc16f0399 0x381c41a478f8f1e 0x227411d8aed00ce))) (q (q (w 0x18740f388150eea 0xe7c1ce878f1686 0x113443486330962 0x25144a689391286) (w 0x1e6c46e893d1292 0x271c574423b84f6 0x18764d289a110d6 0x26044be8ae30c35)) (q (w 0x7cc3b047758f36 0x1a4c5c789fe83e7 0x10640fd86008ec3 0x16141e5823a90d3) (w 0x21aa11dc0dd0cd2 0x25244a689430f1e 0x94c1c3478f927a 0x2d6c679801302de)))) (q (q (q (w 0x37840ce49c79a5e 0xdac09e813b0232 0x16b424389c703b6 0x187c36485110d0e) (w 0x2e3c29f83c90be6 0x175c3c7840b0a82 0x161406e85b10476 0x229c6208bb48d0f)) (q (w 0x279c4bb8951124e 0x207e40f89f0938f 0x26844ab8c9d10d6 0x5cc54d4aa1934a) (w 0x279c25884a29537 0x200453d80a716cf 0x151c2038aa10ba2 0x15244e3879b024a))) (q (q (w 0xa325d1c9e71466 0x18b45508b67144a 0x17fc58f84071376 0x99c0ed81ff00ae) (w 0xe1c35c822b04a6 0x4c17480b50d22 0x10c4e38a9b1746 0x28cc3cd85850792)) (q (w 0x13bc2af85490bae 0x174205ac9e70bd6 0x10c4e38aa113b2 0x10641e485470202) (w 0x1a1c2a4855f016a 0x175c3c78a331776 0x161406e85b10476 0x364c2a240b593ce))))) (q (q (q (q (w 0x89436285f31a5e 0x2b844d046878d82 0x157c4e389d9969e 0x8ac12286870a92) (w 0x2a6c0e683870086 0x1a1e4f385d70792 0x30c3fb862d13d9 0x16140a7818d0ae2)) (q (w 0x7841b5418d93ce 0xe1c12982250d8a 0xf408e8033031a 0x279c021800d18aa) (w 0x279c2e889a08067 0x63661389a4807b 0xf422686190ba2 0x1fcc5158ad31002))) (q (q (w 0x279c519814f0ae2 0xe1c11589d8807b 0x15242af89c7007a 0x1a1c1e480430066) (w 0x1a142d68481090e 0x131c27285050d16 0x1e3c519879b016a 0x3742d8823b0bae)) (q (w 0x2b82019c9e70b0a 0xcf4636403d8baa 0x2d65198951121e 0x26ec31689cb0da5) (w 0x150424081010196 0xd1c6d682230b5a 0x89436485110d0a 0x16142eb861d1466)))) (q (q (q (w 0x2d430589e70086 0x361c4b042538b0a 0x14dc10b85fe8d0f 0x30fc34a86910d86) (w 0x174440687ad0d0e 0x1524305838906f6 0x157c4e3861d13ce 0xe2451982530a92)) (q (w 0xf2402181950336 0xcc1d683a91a5e 0x3742d885d70f1e 0xce4f3823b0b0a) (w 0x66e20c81f70bfd 0x250c02186331189 0x24f44a4894d1272 0x5bc47441f793ce))) (q (q (w 0x1a5431a421782e6 0xd1c41b86c514ba 0xcfc3018a0718fe 0x94e4878ae312a2) (w 0x25da19ec33d15d1 0x94e2c2898104a6 0x101c33187cf0949 0x29c19f821b0c06)) (q (w 0x255c0c6844d0556 0x10c519879b1342 0xaac47643a993ce 0x5be0b9816f11c6) (w 0x27fc27281c9070d 0x290c13c461d8ec2 0x5bc30e8015048a 0xea419f8ba70c06)))))))) (q (q (q (q (q (q (w 0x94c1708487090a 0x10c200858503ee 0x2f64300416f93ce 0xf240b7800d0832) (w 0x1b4a0b7c58503ee 0x9164f385d314d6 0x1aec0a389db1135 0x35cc00a8017184a)) (q (w 0x2e9c349868f0a7a 0x10c19f837b0436 0xf244f383ad05c2 0x2f6430585fc84f3) (w 0x9e400684190022 0x5bc0cc83ad032a 0x7dc170840104a6 0x29c66b40118b0a))) (q (q (w 0x24b464e88ad0556 0x37420b7c9e712ae 0x179417e82630646 0x23b450e88c51b0e) (w 0x2d9a0cac1bf0556 0x1f4049816f10da 0x1a4c1c1838113fe 0x271c10d84070a6e)) (q (w 0x28cc3cd83c90086 0x6664f3855f0a92 0x5bc2e88a2d0079 0x279c2a489c7029e) (w 0x109414f8b1e807b 0x180401d8603006a 0x5bc0de84b10bf2 0x10c4e3803d0a26)))) (q (q (q (w 0x66400784190792 0xb842438a330b0a 0x3e4f3855f0a92 0x1a1c6c38ae912b9) (w 0x203440187ad14ba 0x28cc021816f0ba2 0x279c05a855f0a92 0x4400783890792)) (q (w 0xcc43d85ad03ee 0x16c406e85850476 0x2314489400f88c6 0x265c31989910796) (w 0x25d44cd894112aa 0x3e06e8585001e 0x152460b8835146d 0x119440788a114f6))) (q (q (w 0x248449e8c0b13b6 0x18cc1e38b81078a 0x25244a68943089a 0x462c283c3127a) (w 0x3c00883c31281 0x11ec537400f81ba 0xd3450e4011890a 0xd63808d9c8067)) (q (w 0x144420582251ab5 0x302c146403b8a0a 0x33dc007403d8556 0x22f44128b48801f) (w 0x2d64a189410b0a 0x30240b7c4ef0cd9 0x3c34f80b50b56 0x3744a4893d128e))))) (q (q (q (q (w 0x14b40808b7c816b 0x279c25886570b76 0x3c1bf80b48333 0x26c15a89ca837b) (w 0x27e400741f793ce 0x94e4f588288477 0x224213cc9e71659 0x264446489a111ca)) (q (w 0xe061e581bc86f7 0x271a01dc50b0075 0x25521c1c9770e02 0x1c043a38b0f048a) (w 0x32c1bd89e71376 0x15246d682230706 0x1a7c30582251ad2 0x9164f381bb0086))) (q (q (w 0x30946b08033115d 0xebc1d58ce710b2 0xebc2408487048a 0xec66085af0712) (w 0x3c34f81bd0b0a 0xce4f383810086 0xebc01dcd2f1949 0xd8430f85051982)) (q (w 0x157c6d48a67044a 0x3c34f81bd0066 0xce0de83c30476 0x5ba021c1730339) (w 0x298c604869f0b56 0x3c0de80330762 0x5be30184328067 0x6f600789f90169)))) (q (q (q (w 0x13bc58c84370e59 0x1a7c2d587391812 0x37405a81bd128e 0xcc1e4800f0066) (w 0x126c2478b98801f 0x12542e9403393ce 0x28ac4f58801035a 0x279c01985730fee)) (q (w 0x24c0f4829c8067 0xf740d78335053e 0x279c3d689eb0f1a 0x3764f381aa816b) (w 0x6b20d5c9e7035d 0x279c0d841ad93ce 0x6c64f38572835f 0x15ba0dec9e70ae1))) (q (q (w 0x279c2e9423b93ce 0xcd64f385cc848b 0x14d21bdc9e70a65 0x279c298438193ce) (w 0xea64f385748707 0x12821d6c9e70a5d 0x279c251440193ce 0x118e4f3849e8817)) (q (w 0x2862247c9e70949 0x279c3ab449b93ce 0x12864f38a9c893f 0x2c3a251c9e71395) (w 0x279c4fb44a593ce 0x14be4f38b548a27 0x1eda298c9e71719 0x279c43b453393ce)))))) (q (q (q (q (w 0x15be4f38b6e8a6b 0x1be22b8c9e713e5 0x279c619457393ce 0x125e4f384968aeb) (w 0x2e222d6c9e71845 0x279c5e245af93ce 0x17364f38c208b63 0x1fd22e8c9e71859)) (q (w 0x279c44145d393ce 0x18764f38c608bfb 0x2f7230fc9e713c1 0x279c5eb463593ce) (w 0x1a1e4f38be68cdb 0x21c2345c9e71729 0x279c52646d393ce 0x1ce64f38d648df3))) (q (q (w 0x36123abc9e7170d 0x279c6bf476193ce 0x1ede4f38de48f1f 0x1e72274c9e709d1) (w 0x279c0c4479d93ce 0x1fd64f38a8e8313 0x1402227c9e7089d 0x279c59e450193ce)) (q (w 0x1c364f3870c901f 0x37da144c9e70511 0x279c3cb482593ce 0x4b64f3812c8f2f) (w 0x15a2140c9e70501 0x279c59c456993ce 0x1ebe4f387ae906f 0x280a42cc9e715b5)))) (q (q (q (w 0x279c5c1486d93ce 0xe964f383a490e3 0x351a2e0c9e70b81 0x279c671487793ce) (w 0x226e4f38c509107 0x3452457c9e7196d 0x279c5b848e593ce 0x10964f38424921f)) (q (w 0x323a489c9e7187d 0x279c51749c793ce 0x27665d085709397 0xdea1fac35f07e9) (w 0x29fc0de49e18fca 0x26c0d549e78e9e 0x1994131843c93db 0xf1c5c049f38cce))) (q (q (w 0x22cc4bf89db13ef 0x17fa4fcc1b91346 0x128a4ffc60303d2 0x1bb415589f10eee) (w 0x29c15586f50de6 0x21044f58d9a8eef 0x280e3bf8667065a 0x1bb444b8d31055a)) (w 0x281e4bf80a70de6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,34458333872119706083049519),(3,3874194599633979097127),(5,14794586003383372562438),(7,133605495619799),(8,1058467422225785007),(10,1026919682631073931),(11,1026919682631073939),(12,1053922586415644778),(15,1188999232510689289),(16,35810715500424501440314468410134650400990786887694),(23,127242025229758921382625287),(24,515043509127709532471063355532),(25,38689721841752244608426010),(26,2064513),(29,9335147001362890719400),(30,91280762065131619674873898),(33,56826413324833400558813323),(34,9003105606939157643476),(36,9335115476167445512380),(40,117660227911766),(41,710616272566653802433648975898),(45,11843327642267988451354),(53,12953460790),(61,15906463915),(63,100059182391311),(69,76472122120488911333630093),(70,9334975834338937225364),(71,6694002338150520328914122431856711),(72,515044717463179285298995609736),(74,10588926520659726909454),(84,1582191371073917348503010435743750),(88,11678122127),(89,12618090910408166268998),(90,8782716688778993408230477986717718),(92,12765583798204147130397),(103,309515236545801054768156917789),(110,19193348118),(111,127242468005662085500534803),(113,13651694112460170485810),(122,133606435119305),(126,954879131560116373),(139,118477903405421912725274630),(141,819738705199775883),(144,986407080079843475),(145,118761685704839),(150,130869503854043088608698382),(153,1558296054712647739),(172,126039482375448200147861563),(180,117660630597718),(181,117570471193474237674512407),(182,282277532887434866873424109578),(183,1049398093315506255),(191,119859250954395),(192,2413889023389824555842962287247414),(196,563014828969910319),(198,138554169466976),(202,29233400333387382849431107042155913298255368486951),(204,65289926796041417233129486),(205,127557778612359),(210,66497856869826268782346380),(213,19193315342),(214,19193348110),(215,157231907782670),(216,1558296054712582170),(222,1558296054712647706),(227,1026919682631073959),(228,94018043199622),(229,98416425255046),(230,124804368777350),(235,14905419600110310195234),(236,95117554827398),(243,23757471843),(247,1324083581899038726),(248,1324087979945549830),(249,13288988841),(251,4722722302978093662225),(255,819750800968704134),(259,1441220604597854256),(263,102266997989527),(267,842259452384034894),(268,109962371203209),(269,1017922379652120710),(274,16376332457),(276,1288079526509109295),(281,247614909629780805311978291224),(284,4612122917624391098390),(285,1558296054712647754),(286,10994736874783114616842),(287,10994736881380184383498),(290,1585337444088905808),(296,837765199746654346),(297,2973983),(303,129206173704365),(306,18112759891526742782501742838389424141),(309,1067478468093370536),(316,38689980154716071697989658),(318,14942159963120948363279),(320,4612217493215559245871),(322,981902378725490711),(324,38689980154718820477018138),(329,1099011915513610422),(330,100067437764751),(343,8412683683695116361863),(352,282270278373146871828672757766),(354,105564995960976),(355,106695673137441301003468880),(365,1134992873239355453),(366,1825580289944514897476308764278790),(368,133605830910133),(370,9335147001365508333783),(371,1094498968694874259),(373,837769598330101906),(374,1089973376620331187),(375,1089971177462849682),(376,134704335896755),(377,2028404386283927211470834052063238),(383,25942769225122153660684405521167855167062856146970),(387,1010270902270508675781376770098),(390,2535595862528264183890356837244975),(393,139104530170044),(407,11585037196439035723823),(410,12987084341976316444752),(413,13577366647034503503951),(414,38690238395622303004590127),(415,127558517194926),(425,14462504088657352523800),(427,15570763893),(445,12618104419557713690646),(446,1139539913039519931),(447,139104530292918),(448,12618104419007622332438),(449,12618104419557713788950),(450,1396163716999209010),(461,111834677750437300866080823),(466,4058495388490882269198),(468,1558295504352788506),(470,12617969311018801217558),(490,792729753094307975),(491,503638508470532683601980978314540155732002),(496,7121262966551994310710),(499,65288783476248604570755208),(506,118761551569077),(507,124257096294505),(510,138554707157193),(512,12322920481182758551566),(516,38689980096166526957723670),(517,12322920481182758518798),(518,921139219441961295988103217234),(519,1468216364308684806),(520,1468220762355195910),(522,73450582442805770187129014),(523,1139544861915488429),(525,13577366648684039438416),(530,38689463587333012912996399),(537,486445940870938703),(539,133605159788725),(540,65289410746625098329038998),(542,3874140543242431954978),(543,435805674616520401644369838214),(546,1049431081818857606),(551,1427417853497764600781885775894221886650138658),(552,9335106468968929001672),(553,1558304301049856011),(554,12175256455500821782538),(555,12175328513094859710491),(556,12175328519691929477130),(561,12322920481182758551622),(562,1504255607157899278),(563,1053962723422060682),(569,14351864157160289263626),(570,10884029392041627942946),(580,574469464465868172328974991382),(582,37782990615071723885125680),(583,12322920480632667160590),(587,827042477755603665680176070728),(589,4722659249833994534926),(591,576525630871617550),(592,4058499894839288709134),(593,4722659247634971279374),(594,3579082729848245289008),(609,1712272),(610,914332989407846546),(615,1139539913509396685),(617,12470404365078758055954),(618,119853277724753),(619,391843957598208026),(622,57491443542417847953778846112267059206),(628,38689980141187678482087983),(629,73148646153823890047664332),(631,125358889951436),(637,1099003116601573545),(640,38689684948264097189388347),(647,819740898048262171),(649,193520556769297),(659,139104060121269),(660,2515266397298923014271456770277404),(662,193520556802127),(663,157234122432534),(664,38689980154696278072508438),(665,237503102500974),(666,230906032734318),(668,119861331779735),(669,14564253847),(673,9335115476168116633800),(682,9335147001363427688605),(683,134155989614649),(684,118211795427475),(686,1026940026482163865),(688,125358889861273),(690,1098999819476074648),(692,38689980154718820477100057),(694,127557845295161),(695,228707009478766),(696,235304079245422),(697,233105055989870),(698,6775141881294957427093696311558214),(700,133055739748507),(711,138553096110173),(715,123314123386407213708361757),(717,2028478672963555933725056765018140),(724,12348891225),(726,67963555881682433734205539306254295058),(727,38689980154697927004340250),(728,576525630871650326),(729,3023201),(731,14020088509750865256508),(732,316948316947800696835816341526),(733,436899746691801110),(734,4722803382616403951638),(735,34760233285634986286137366),(736,100949364658410351719751694),(737,1396163716999208998),(738,1288077327485755417),(739,396364600662482970),(740,576525628791447574),(742,12322920488329584156742),(743,100067235512335),(744,4612172460518827057181),(745,4058770138308077289489),(746,12765628834750780792858),(748,1058458625931321514),(749,16242262243),(751,11806479192865622130736),(766,846849518679326666305661681736),(770,1094498968963309715),(771,197919140020264),(777,1139539913106481325),(782,4612217503660919709744),(783,4722897968105324740688),(785,13577290080341602082863),(790,9664061455),(794,4612122915974116933661),(795,133606435135689),(799,307042076882487431396084695084),(804,66497856761726133561598091),(805,138554371571884),(821,11142328852216862294054),(822,12765561280206010277917),(826,11142315338119512449038),(832,8560307182478703509678),(835,563014831788851280),(836,9298212923638247186507),(837,35667370399212678429409305),(843,960671696029278924051612762146),(845,1675403390463148084),(846,14351864159359312551942),(850,1825612478804273427330400673480719),(855,1135041812513841332),(859,1751965683640090678),(870,71032730754029767500349595),(873,4722897968105324773456),(885,1058458625931436205),(888,1099011914238410951),(890,4390680905253208326191),(891,9335151504965135564988),(892,24181431311148993462222862),(899,14351864145614343323654),(900,37783212003037601944272976),(901,14499438098204019736582),(902,7084333421016293834774),(903,14315123789751604543522),(904,14942159955973048975366),(905,15089733908562725388294),(906,15089887040847405711394),(907,3449143),(908,3023169),(909,3514655),(910,3547451),(911,37782879880570134352855066),(912,14499591230488700059682),(914,76472675437226785036771473),(915,3350793),(917,2957581),(918,837768498281513018),(919,3481873),(920,3514641),(921,3547409),(922,14647165183078376472610),(923,130306826453197),(924,1288149350664855566),(925,8412701700842472407194),(926,3449113),(927,3514649),(928,3547417),(929,316947410253454002462005059606),(930,16912449647),(931,9664471121),(932,3514653),(933,3547421),(934,3023135),(938,134154848501913),(939,38689980154698477364199450),(940,14794739135668052885538),(941,14499591248083033849922),(942,1801505279541166134),(943,1765476482522202166),(944,1288061932712206361),(945,990912324880752787),(946,3186983),(948,163421989308510949497330810886),(949,3350823),(950,11031603344631304355874),(951,3219755),(954,13356577745121250492458),(955,535971790728912943),(957,3481903),(959,316945899354379834369690091534),(960,157236001693722),(961,122407096840666035289022479),(962,3383607),(964,4722803382066648162318),(966,3547447),(967,233104854663278),(968,3383611),(969,3416379),(970,950361788171845811),(971,4722897966454848798737),(973,1917039),(974,563014831788654640),(975,3350845),(976,80273610948675),(982,3547457),(983,531485233531813935),(984,13578388970747254808649),(985,1837534076560130102),(986,14647165200672710262850),(987,563014831788802090),(988,14942313105852063088706),(989,15052993570294320398402),(990,3187015),(992,3318087),(994,3219811),(995,3187019),(996,3219787),(999,3023183),(1001,3481935),(1002,3514703),(1004,3187027),(1006,1026919682631098536),(1007,3383639),(1009,111829918476942290041921591),(1010,3514711),(1012,139102717911193),(1013,9335147000265929572564),(1014,1094503917638303944),(1015,127558517178568),(1018,4722897968103177027632),(1021,2515266406971510306941989988876316),(1023,80273610948709),(1026,8412701696994047139994),(1028,139104530301148),(1029,1089951383434608754),(1031,4612122915974116999197),(1032,120410617757789),(1035,1139539913106628796),(1039,199565722976303),(1040,3416427),(1042,38689980154698477364133914),(1045,13578425004492210020397),(1049,414381198463688726),(1051,4353683833214512341006),(1053,1139536064883155144),(1054,1090000867430719627),(1057,15369650290),(1058,3416435),(1059,3449203),(1060,3039575),(1063,35365286459720864111280180),(1065,4612217503663067455576),(1066,1657381842779119633),(1067,4612217503663067455568),(1068,38689869474234035106930714),(1069,8560307163784455504039),(1070,1026919683100868776),(1071,11806492703664504242205),(1072,16376070313),(1073,1089970077414260850),(1075,4722897968105324773464),(1076,124259243778183),(1077,13356005718149586182223),(1078,4058499894839557177358),(1080,38689684979792043158396945),(1081,38689684997797094275645488),(1082,1572993),(1083,1288149350664855574),(1084,13392867653059181166614),(1085,133605831188693),(1086,73450656238788712510881960),(1087,702640713217220636),(1089,10552519497144875737110),(1094,10589007619541973991472),(1101,12987084357369814777885),(1102,15089887047994768236578),(1108,1062978719373934731),(1111,56220806572756884875763734),(1116,157236001693710),(1122,3984933619667955097647),(1130,1026942225639629000),(1131,129758143275051),(1133,819735405792378934),(1135,837749804301860922),(1137,864771402066083904),(1138,1288149352678023190),(1140,80273610948686),(1142,468427693735141424),(1144,981864992377716826),(1146,80273610948704),(1148,4058639521273291685902),(1150,1139544861848600780),(1152,123617277192009961460531234),(1154,1135006073687965820),(1156,517250467903342506548398626695164291776578),(1159,38690238445171796658028573),(1161,38690238436157450242162748),(1162,14497095849),(1163,133605831139541),(1164,1094495119531794579),(1165,104576695564622343550132250),(1167,851282596369686674),(1183,7896044216647773003834),(1197,118761685459079),(1217,20771215915288153484462613428554760226),(1223,1135024766056366199),(1244,13429788191944845393964),(1245,105562780344367),(1246,1504255607157899334),(1247,60154260276816101888095061556719091722),(1248,3383583),(1249,2629919),(1250,4722659249834464329753),(1251,4722897968105324740687),(1252,1292603466162077744),(1253,4722897968104921849878),(1254,102261024579611),(1255,133606435258566),(1256,3383599),(1257,4722803380417380696086),(1258,1585337444088873040),(1259,2892063),(1260,190773858320494),(1261,3579082724899771768857),(1262,531478088518402127),(1263,1139544311152943261),(1264,15827837888383175671830),(1265,11843305117671976419342),(1266,1026940026280878283),(1267,1292583676697788442),(1268,127557913092262),(1269,3547423),(1270,157235464552465),(1271,37782879826509344557883406),(1272,175926222979119),(1273,61147084226906387383171237864330821666),(1274,9298140877039728304144),(1275,1581102),(1276,73147133255056779207475255),(1277,157236270161934),(1278,1558296054712582203),(1279,13288415271),(1280,134702188167317),(1281,21270061811679732181169869927620141070),(1282,1288082823433101326),(1283,73145325284969328220233775),(1284,1292565532004139034),(1285,2629947),(1286,37782510824073876493189162),(1287,436897547668766767),(1288,76472675527300427052957836),(1289,127558516924591),(1290,127557778735257),(1291,139104530088114),(1293,3121505),(1294,3579082724900442931247),(1295,3514721),(1296,2892097),(1297,37782510941179012280967216),(1298,2744623),(1299,3121473),(1300,707150362641645626),(1301,3383643),(1302,2892123),(1304,2580767),(1306,16912490574),(1308,1134987379708313724),(1309,539769061058762446553242501160),(1310,1094495120471548102),(1311,316945897915425710229288173582),(1312,2629943),(1314,2810167),(1315,16980418780),(1316,3449175),(1317,4243161012903638163478),(1319,2547999),(1320,2028448957264014187361744988487686),(1321,963875885588340800),(1322,3547439),(1323,16375947417),(1324,9335079442422691348680),(1325,2892119),(1326,3416445),(1327,247605237042488134778759692312),(1328,14315123807345938333762),(1329,16980418748),(1330,12885811264),(1331,139104530137272),(1332,16309330098),(1334,70726772624412777812230184),(1336,1089988770453708864),(1337,139104530219186),(1338,11585037213481465954351),(1339,133606502391978),(1340,316945897915443724627797655566),(1341,3383631),(1342,2892111),(1343,3416411),(1344,2842967),(1345,139104530268376),(1346,2744607),(1347,4058644027621698125841),(1348,8928926761944420720733),(1349,127556637876399),(1350,1134992872366907451),(1352,8929061886975671803965),(1353,8560307182478703534254),(1354,105564794118208),(1355,66499000473371151367766155),(1356,95667175825457),(1359,157236270161942),(1361,3481969),(1362,15704899695),(1363,16617114724944771795730637837180223498),(1364,8707655931444491026493),(1365,3383659),(1366,2393609089061640864323922523734042),(1367,11843341183856954589234),(1368,13355929156955920621615),(1369,837769592356388891),(1370,38688024574646132826062874),(1371,2028404386284037923462673126735878),(1372,2028404384168011861222355525255174),(1373,2170465435547780508135207559380998),(1374,292188912363311089628955951126),(1375,91277958146518317667762190),(1376,316945897915443724627797688334),(1377,66498483964537087903039633),(1378,38688024574646132289126426),(1379,3121467),(1380,129207784136843),(1381,15168364745),(1382,4353927050685141450808),(1383,127557778587783),(1384,990912328974688403),(1385,3481963),(1386,139104060407989),(1387,118211593953303),(1388,289712427452832603640900894772),(1390,139102985756733),(1391,133605159772313),(1393,128651249950798),(1394,176478126571599),(1395,1139514620849135674),(1396,1711436585058926652),(1397,1094495120404332698),(1398,1657393389530382384),(1399,7084252354570109820987),(1400,1026942225639637192),(1401,111829881506892948957519927),(1402,1026940026280837319),(1403,7084387452663326171179),(1404,9298249011818089087188),(1405,9298212975316300472413),(1406,586835264922920698511746261006),(1407,58337054090517623562469515),(1408,1135040162575352020),(1409,16376070249),(1410,139104060407869),(1411,14429790361),(1412,13577821511146153828423),(1413,9335151509361906786461),(1414,83569393934360),(1416,1094495120471548054),(1417,1139539913039519898),(1418,1094495670428213395),(1419,1094498968963555482),(1421,8412701704141543784598),(1422,1657384043480358991),(1423,8154384215269987958920),(1424,1089990971155439762),(1425,120410617782426),(1426,157236001456153),(1427,2842911),(1428,133606233538741),(1429,10552519447662490509359),(1431,1094502268035072179),(1432,2028466290842674116885172300431375),(1433,1292566082363932698),(1434,139104597278893),(1435,1053963273782313164),(1437,157235464585233),(1439,73752592532275843088703636),(1440,15680308983885810237488),(1441,1630371791766306890),(1442,62871485144761566481203340),(1443,316945899096161463729109155910),(1445,1540279456911474743),(1446,12765628834750780792861),(1448,12618090910408166268950),(1449,4722803380417313587217),(1451,134705342521527),(1452,68916704768357243251392650),(1453,14496899225),(1454,532352906872868237027167658043),(1455,38689205310399632647012378),(1456,262466865186225991416331493382),(1457,139102986395829),(1458,1099011914909311159),(1459,12322920490528607354894),(1460,38689205310399632646946875),(1461,1026919682966642856),(1462,133604757135541),(1465,133605831123154),(1466,12214722614),(1467,16376062121),(1468,73148424621736776397291639),(1469,15200693646216236204092),(1471,316950432973831394361021521968),(1472,1425454),(1474,1927605519083380801),(1477,193520556802136),(1479,118761685926023),(1480,1585337444088905816),(1481,12359895050618091143248),(1483,15975411822828426936342),(1485,139102717935797),(1486,1139538814064664765),(1487,139102986404021),(1488,3514715),(1490,986403780672577675),(1491,15168372905),(1493,15168102569),(1494,1062978719844090060),(1495,133605830877365),(1496,139104060145845),(1497,129758144512075),(1498,1441187618577834009),(1499,175926223011896),(1500,1585320401054597185),(1503,145657470096019569166547312004427082432546),(1504,38689205305894383349358621),(1505,118211594076295),(1508,1950129011758170168),(1509,1139544861848379573),(1510,1135040162575089844),(1511,91282533294843413626478606),(1512,114855922685562322693095484),(1513,1135036313882042570),(1514,118761684787223),(1516,972895730300936330),(1517,8929215044004330766538),(1519,139103791669429),(1520,117570950840342601661538314),(1521,1765436345381347334),(1522,12322906979730530623558),(1524,133606435012781),(1525,4612167947572344217617),(1526,193140409413007300944476585990),(1527,8043600130098720235574),(1528,120960977616923),(1529,120960977551387),(1530,8377179926118172841947374037721130),(1531,15089733922307694616582),(1532,14020966716625669070901),(1534,117269494144196338226946082),(1535,10552672637127211581454),(1536,38689684979782695766130736),(1537,1765458337761648646),(1538,14942272563556993163270),(1540,1139536064882999453),(1541,102258474082319),(1542,29319808829428677921341469),(1543,11806492703664504217625),(1544,118761684885575),(1545,8929206035155875692742),(1546,129207985717422),(1547,127557845917849),(1548,139102516641949),(1549,133606502392010),(1550,1139544311555875029),(1551,127556637876393),(1554,819754099772031030),(1555,128651249950816),(1556,981883686357368922),(1557,139102717927605),(1560,8412584596254762442891),(1562,118211594346631),(1563,133606435135701),(1564,1134992874514653262),(1565,7121271974300937879709),(1566,120960977551507),(1569,702630267789516861),(1570,851282595832750218),(1571,1139539913106604205),(1572,1135041812513849533),(1573,1441205211435073592),(1574,15168250022),(1575,7121294492848293650486),(1577,1094504467595501786),(1578,118761685434503),(1579,1414224295265525786),(1580,1855553419583356976),(1581,70427603630808318149271692),(1583,138554169466958),(1585,13577366648683770945613),(1586,14564270246),(1587,1089990971088363721),(1588,118761684885527),(1589,4612217496515839197263),(1590,114857251076315608934629436),(1591,120960977158219),(1592,534854176828936409132123234440),(1593,127558517203158),(1594,9298249011818089087177),(1595,869295894763380881),(1596,1026942225773822109),(1597,2150183021712667094620374800023562),(1598,14497013929),(1600,1044959370579132584),(1601,1139539913106366621),(1602,1139531665762648237),(1603,14430052502),(1605,139102986313901),(1606,100062068351030),(1608,11806492736650255753272),(1609,129207784546474),(1610,9298249011818089128152),(1611,222108395831336),(1612,601707171482019217629267410998),(1613,73147133381172415805235314),(1614,8006855301971831169081),(1615,1044953875235782839),(1616,1044953875235807415),(1617,9335079442422691332250),(1619,120406858768467),(1620,1026938926769209543),(1621,8966135548799832473746),(1622,114852675792886373519163437),(1623,1094498968963571890),(1624,1094498968963571893),(1625,16616688737389691836617105506075492358),(1626,73450582456316567458594962),(1628,1053944573828915243),(1629,11806492703664504176669),(1630,124259243704455),(1631,138554371711148),(1632,9335151499467107565724),(1634,16617317549041412627748213487919570978),(1635,15385116046009188368434),(1636,11437499272096421175334),(1638,1017931727447048343),(1639,1135026965348057115),(1640,118761685852310),(1641,11585118260682304167978),(1642,102265051004955),(1644,981902378725728346),(1645,105558351159343),(1646,128655746261056),(1647,13023964324822746890269),(1648,105557411618831),(1650,4612167956920005156924),(1651,864790096045736000),(1652,1089950282312065105),(1653,133606434980006),(1654,133606435258534),(1655,1139544861848338604),(1656,1139539913509036205),(1658,837755298839748666),(1660,34458075653716626754568226),(1661,12322906976431257542726),(1662,139104530301116),(1663,139104060137653),(1664,990912328102027403),(1665,1058466873409249419),(1666,13577380156182507159599),(1667,1094495670428688586),(1668,990912328639144093),(1669,1139544860908757149),(1670,1139544861982810317),(1671,138554707026089),(1672,71335294173751263511289996),(1673,15168037033),(1675,128108407193804),(1676,963853889651286094),(1677,1053959970750283865),(1678,1414163272303001629),(1680,8707921672960638042284),(1681,981886983817895994),(1682,9664462929),(1683,1135036313881641130),(1684,129666223359703027364331542),(1685,128103306305670),(1686,111829992268435379385491543),(1687,124806650757288),(1688,133050571571281),(1689,100059182145551),(1690,981886977240703003),(1691,981886983817609243),(1692,1099011914909573335),(1693,1094495120471548039),(1694,15089733908563463725062),(1695,123615100178949695544115210),(1696,990912328102273181),(1697,13023977833971220611119),(1698,534827879961917374226477219919),(1700,8412710711340798935190),(1701,15385116046009188499506),(1702,76171255918323485374070989),(1703,1445705513467076655),(1704,1288082823701569558),(1705,1099005867662516396),(1706,11437499272096421175318),(1707,124806986391724),(1708,1094495120404078731),(1710,1288094920208867342),(1711,355810761995763734),(1712,98967590600782),(1713,119857236893723),(1715,10588962586844705079346),(1716,139104530268344),(1717,119853948862539),(1719,117659959230487),(1720,8633913996085943459883),(1721,98967590600800),(1722,963872585039691799),(1723,33248817612562486891200526),(1724,1414199006430904349),(1725,8966144560948835467414),(1728,1585335794821455889),(1729,27587070081730625902063692719007721929571882385414),(1731,1441222253865304111),(1732,11806492703664571342873),(1733,1414224295265525810),(1734,3948040130970780131357),(1735,197919140020263),(1736,7121289990348245041297),(1738,6442835983),(1739,1135036308512653446),(1740,1139544860908814445),(1741,157235464757270),(1743,539798077492276698971864784918),(1744,15704383584),(1745,1058470171944280203),(1746,133055269232695),(1747,1139531116342124698),(1748,1876184),(1749,15704383535),(1751,13356005718149585920047),(1752,837769598330101899),(1753,1666396741031313443),(1755,122408351372412926619615298),(1756,289712427268365154106437148706),(1757,6126025545815589565057008316809254),(1758,9298023790046486437952),(1759,123315045737123898500644930),(1760,7084401006901038776476),(1761,1135036313881641003),(1762,133605830647955),(1764,1053963273782313099),(1765,27112915043),(1766,37783285789990254262239274),(1767,8929291605748087439565),(1768,411079378153810380064225570703699037454370),(1769,1324083581899038743),(1770,990912328303599755),(1771,117653515919375),(1772,11585393033590585540658),(1773,990912328639283339),(1774,227057742037102),(1775,109411845440759197577207855),(1777,14020088504802727174173),(1779,73450656243293413999018188),(1780,212947450041573385342862573574),(1781,125906967773336),(1782,13577623372554228473910),(1783,1414215499172503602),(1785,5111627788825018652877159422935088),(1786,133606434791593),(1789,940905160060981640721525850171),(1790,133605159870645),(1793,792729752825872427)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568132 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x280a50cc4b11345 0x280e05386f30dda 0x23444db85990331 0x2de463b83b91346) (w 0x280c14f83e9062a 0x29c50381b91432 0x1b1448a897f135a 0x157c1b38c170c06)) (q (w 0x6664fb83191b4a 0x210419289eb13d9 0x34c415a88551802 0x5445f04a2f912e) (w 0x3740d5870f02a6 0x14a0a9c3250692 0xc9455a40538dda 0x554029852f0656))) (q (q (w 0x252c37688d11522 0x28cc0d98a2e9467 0x1bb436486030796 0x36942af897f0de6) (w 0x26da517c19912be 0x1f5c04687ad1922 0x104c26c840b080a 0x26642a28541080e)) (q (w 0x1bcc37689ad13f6 0x257c6d2855f12fe 0xf2c4a54a378332 0x2cec0a78a371487) (w 0x8ca51bc97f0136 0x914210846d09ee 0x200420584011772 0x28dc3a989c10fa6)))) (q (q (q (w 0x268c44b8ce90136 0x1bb44b789ab0366 0x4a44bf86b50de6 0x28ca51bc19912be) (w 0x6644af8a4d8796 0x5045bc8a3714d7 0x28bc1a38361027a 0x157c18c8b5b135a)) (q (w 0x1ddc48e413d9b4a 0x257c4bf813d0283 0x2f54205413d8332 0x54c4eb8244945f) (w 0x54e1a586ed0b32 0x1f4c40087210041 0x1d4c4e0839f0e5e 0x26c15a89ed0936))) (q (q (w 0x290a010c6f30dda 0x1bb440687ad1922 0x101422e8d00946f 0x266427184d91016) (w 0x16142cc858b11a2 0x26b41a38a37048a 0x2e0425884130dda 0x6644af8da50eee)) (q (w 0x315435786c512fe 0x157c36585410a8a 0xc5c36246af9b4a 0x157c3578361028e) (w 0xf62357c13d1b4a 0x28de4bf86ed15ca 0x23444cc8085152d 0x29be2c285990b16))))) (q (q (q (q (w 0x23444a580850085 0x28dc1c483a10722 0xda409d8b7914de 0xc644d6834706c2) (w 0x202c09e819912be 0x3694357811d0232 0x29be1c88a428087 0x28dc44b834b0041)) (q (w 0x6840ce85850106 0x4f409488ff1356 0x1ddc5c08a6f0202 0x47408c880b12fe) (w 0x36940cc895f0d5e 0x31e4041819e8043 0xc54363860900aa 0x252c11c89990042))) (q (q (w 0x202c08089ad0796 0x12c4357811d0232 0x6644af87771702 0x3e417a81dd12fe) (w 0x157c021813d07ce 0x162c4cc40219b4a 0x840a781750b7a 0x46440581010dda)) (q (w 0x369425886af023a 0xac45a0402192fe 0x14b40a988070c7a 0x25bc4d58599146e) (w 0x12c437986ed11fe 0x29745e8415392fe 0x29bc376852d1006 0x10c4bf87771702)))) (q (q (q (w 0x36942af819912be 0xae415d8b788087 0x2ac0cf81390182 0xad424d41398106) (w 0x5d409c88970136 0x10c2c2858b1332 0x29bc0a988d10042 0x47440587771702)) (q (w 0x26b435781010232 0x257c6d2897f0dda 0x268c18c813d0332 0x169c52681fe8043) (w 0x6644af8c67055e 0x157c01089b716b6 0x26b420986090bfe 0x10e18c83f91b4a))) (q (q (w 0x26dc0218c0914d5 0x25fc0a089ad0042 0x28ca021c19912be 0xc545bc83bf075e) (w 0xc644d686e70dc2 0x10c0cc895f0273 0x157c01089b716b6 0x190c228413d9b4a)) (q (w 0x2de4021813d0c8e 0x844db8b5b0fd2 0x26b46d2855f0632 0x176c3218138827b) (w 0x6644af813d1596 0x2d6c3f48b790086 0x157c18c8021136e 0x25fa010c9ad1b4a)))))) (q (q (q (q (q (w 0x3cc09840438eee 0x1c9c44e8713008e 0x2942a885530f76 0x287c5028bb90142) (w 0x1e9c3d589c10e7a 0x12c41a681070f46 0x154c3dd41398566 0x34455c413d8aa2)) (q (w 0x4d405080a50606 0x20344f58741140a 0x41c37689d313aa 0x54e1c58a428283) (w 0x50409e8199913a 0xac415981391b12 0x1bb447f896f1356 0x2e0401088b3069a))) (q (q (w 0x25fc4d184b10086 0x5843fd419f88d2 0x2be469e87130d96 0x15242a88553027a) (w 0x287c06e852d1772 0x1e8c3d586031382 0xf7460080a1014a 0xffc234819f0946)) (q (w 0x23fc4b789ab135a 0xd3408386f30dda 0x268c25880211166 0x80464b419f92fe) (w 0x15442a9836b0f72 0x14b45dc831108ee 0x287c36486c10cca 0x1ea43d586031546)))) (q (q (q (w 0x1bcc37683dd1802 0x3622157c4b107a2 0x23fc09c813d0332 0xabc0218b810dda) (w 0x36944d6819f09de 0x84459834d1346 0x26ac4b7831912fe 0x125c2378b1c8273)) (q (w 0x20044038a7b1546 0x2e4c24b41998962 0x664296846d08ee 0x1bb43e1881d0c0e) (w 0x36220ccc4b10de6 0x10c5c086ed02a6 0x1ad41598199113a 0x26b427782af11fe))) (q (q (w 0x22cc1a689a31b4a 0x25bc18c897f0042 0x34409840439356 0x2840528713008e) (w 0x270439e8a0501ba 0x1c9c02187a30f4e 0x23fc2a981390332 0xabc15981070d6a)) (q (w 0x36944d6819f09de 0x84459834d1346 0x26ac4b7831912fe 0x20343d68d888087) (w 0xacc02189d50282 0x67c27782af0562 0x26ac4d680b70962 0x369437688ff12de))))) (q (q (q (q (w 0x84459834d12fe 0xdaa021c3191346 0x7dc44b40478622 0x25fc376834d0086) (w 0x10e01088b3020e 0xff457c83ff0981 0x257c05389f68263 0x1f2c3df808e8273)) (q (w 0x162c2a987b50eb6 0x100429689d50b22 0x1f4c400833b0816 0x6ac3a989c11546) (w 0x27e2047c6f30dda 0x23a0a0c1b71512 0x130423489a30272 0x129c1fe81310c06))) (q (q (w 0x1ad44b789ab135a 0x84459810712fe 0x31d2047c9b70086 0x257a018c03118b6) (w 0x16644ed4131878e 0x54e04388d11346 0xfd43628c4907d1 0xc40a98b7906be)) (q (w 0x84459897f135a 0xc64db8319122a 0xd7c36486031405 0xc414f82bd16f2) (w 0x286418c8915135a 0x4c45c0403192fe 0xc64af88970062 0x23c01881411345)))) (q (q (q (w 0x225c021895f136e 0x2c7430a89b88063 0xe9415382a30c0e 0xb44fb86f31abe) (w 0x206c41787bf0822 0x15442a987b90eb6 0x100429689d508da 0x2a8c3e988010816)) (q (w 0x268c50287531382 0xc43658a190272 0x1bcc376896f1356 0x22cc083897f0d6a) (w 0xb6021895f0042 0x20344f58d9b13ed 0x15244d184b113aa 0x41c4bf86ed005a))) (q (q (w 0x10c4af80211166 0xc60218130805b 0xab450389ff1abd 0x102c2038031123a) (w 0x12d40d587530fa6 0x1bcc01680b70136 0x84459810712fe 0xa7c036843e8043)) (q (w 0xc61e68b80805b 0xbf452f40439b0e 0xf6c1ee8263040a 0x1dec3d18663051e) (w 0xaac3a989c11546 0x4c64e181ac811f 0x28fa09cc1551976 0x6aa0a0c6f30dda))))))) (q (q (q (q (q (q (w 0x270453d8153945e 0x11f420241998de6 0x266458d880509b2 0x6ac4fd814f0202) (w 0x257a0cfc9ad035a 0x8449a83c50556 0x31404381ba83ef 0xabe0538030810f)) (q (w 0xc56010893512fe 0xf9e01083cd1269 0x1c17e84b713e5 0x128404789f10412) (w 0x10c1f3891d03ee 0x1d4c4e08aa30f46 0x1bcc47f89ab0356 0x24d44d183c512be))) (q (q (w 0x153418a86ed0042 0x14944d1854b0a9e 0x91423b8664811f 0x82625b8801106a) (w 0x102a1fec0a712fd 0xf24178443f814e 0x912178c6c5068a 0x2f2237c4a90b12)) (q (w 0xf144af4497897e 0x119224dc021126a 0x5540d646af950a 0x1f0e08187128e4f) (w 0x10046df80690e25 0x2540d5480b848a 0x20be258897e812b 0x225e4e0880113a9)))) (q (q (q (w 0x25fc4fccd9b0962 0xf9c48e8101011e 0x29424ffc6ed1346 0xa2a279c4f301b6) (w 0x27fc4c6428b840a 0x13fc0688a5093ff 0x154c2a8818089ff 0x10044ea824508da)) (q (w 0x25fc25886f30dda 0x14644d1896f1356 0x24d44ff811f1166 0x20043a987d30042) (w 0x40418a81ab1382 0xa41028cb28303 0xa3c14680d300ce 0x27ac52a81ab035a))) (q (q (w 0x19c389431585fa 0xa3c14680d30052 0x27044e88d9b035a 0x21c06449ff814e) (w 0xf6c18a87d6810f 0x101c3d1843f07ba 0x25bc4d585450332 0x126c37986ed11fe)) (q (w 0x23c4c685490302 0x23e1f3891d014e 0x26e20c0ca7d0489 0x252a0ccc235040e) (w 0xfcc41881990792 0x98c6e889f30e2a 0xf6c33282fd0422 0x1eb452a8aa307ba))))) (q (q (q (q (w 0x10944ea880d100e 0x1bcc37688ff1356 0x126c4d18021126a 0x861f3891d03ee) (w 0x37421f9c2110879 0x20bc010428b8516 0x12c404740219346 0xf9c48e81f71346)) (q (w 0xf6a010c97f0042 0x23e3d683dd062a 0x40c09a80d101b9 0x7de1ae886281a3) (w 0x7da18acc6b12fd 0xd9c63b41f786c6 0x1cec18a899887cf 0x152421d89e5136e))) (q (q (w 0xfa40a580cb0776 0x3e443182bf009e 0x7dc01089ad01f6 0x13c64d431587ce) (w 0x7dc18a8143033a 0x3644431431587ce 0x65e0fb80f9032e 0x13c05f8c3b10c5)) (q (w 0x7dc18a81970286 0x27ac299404f87ce 0x18aa0a1c1af017f 0x29742b741978906) (w 0xf9e32084ee862b 0x16ba21dc44300ad 0x29f42054443846a 0x20be25889d50937)))) (q (q (q (w 0xf6c31183891b31 0x203440387ad1546 0x12c4155870313aa 0x27961d08d8690c7) (w 0x1eba2bbc57717a5 0xef45cf47af8ca2 0x5e40758466877b 0x1f3e3e7840082f3)) (q (w 0x27ce16a815509ad 0x1b92501c4cb0751 0x1aac3628a07861e 0x212642483809467) (w 0x6b251bcb270751 0x1f7251fc7d713d6 0x135a521c36906c2 0xdda526c2d502ce))) (q (q (w 0x8ea52fc26304b6 0x352c3f04a6b8b0a 0x29be16a83368fc3 0x2cea544ca131701) (w 0x1002547c401150a 0x28dc4fd4a3f947e 0x377462c4a9782ce 0x1aee35d86e29537)) (q (w 0x255c4a1885f1191 0x16141224a9d90ea 0x19441558c009543 0x2b6e5518572956b) (w 0x15ba570c7e50701 0x12641c04ae5998e 0x14ca0d7c3a9035e 0xf2c5c043819792)))))) (q (q (q (q (q (w 0x5a41e280508933 0x2be62c58b9082d3 0x3240c780390289 0x275201cc04b0196) (w 0xd1c50e404b8962 0x262c35a89328193 0x63e2f986c0828b 0x254c5c0877712e5)) (q (w 0x24a402883c30796 0x28761af8b289253 0x2c3e3058c73174d 0x11e36080470d91) (w 0x18cc37d8ddd16f5 0x2cb66898b809633 0x2ce653385610ac9 0xaac4f880a713c5))) (q (q (w 0x10c427b826493c7 0x199412280bb0426 0x82424b85130efe 0x287c3988701097e) (w 0xa3c4e888350efa 0x14b2109c651055a 0xf0c02842658b16 0x261c04785328e63)) (q (w 0x1944494896511d6 0x1cc44a982ab10ea 0x1cc64888dd71222 0x912475c0f105dd) (w 0x16340d84911897e 0x1441e587309253 0x7843558cee80a3 0x2cf63ea85708e63)))) (q (q (q (w 0xea25a0cded1245 0xc5436c4b49889a 0x13c40328a50862b 0xa2433689fd01ae) (w 0x1c6c0d680231742 0x109c0aa85b10ae2 0x115206bc6d310ce 0x8c455c445588d6)) (q (w 0x6b41bb80630046 0x1e4c2b8871b0b62 0x9c388446b8ade 0x13c64de846500c2) (w 0x27f62a5854d0f75 0x1b4a528c09b151d 0x24a2547c6fd0b32 0x27842b8492982ba))) (q (q (w 0x271e32789c693c3 0x7412e83031571 0xf740688135041a 0xc52106c1ab026e) (w 0x1cbc403425d8722 0x2982181c0bb13aa 0x15fa18ac4b9097a 0xf6225cc57b098a)) (q (w 0x21d42b7420d841a 0x13163268570897b 0x2ae6059828506f5 0x16ba5a7cb970a65) (w 0x35e22d7c6b305aa 0x29146aa4b559462 0x29046484a4586f6 0x12741bd4b6f9aaa))))) (q (q (q (q (w 0x1b5427e869a96e3 0x3774432839104ba 0x1c6638c86228d37 0x18a25bdc52d1345) (w 0x26325bec6e704d2 0x2d760108b5d0a02 0x2d745c1c64f12fd 0x26dc2d389a31332)) (q (w 0x21d44a58a910722 0x1fd2548c58507a2 0x21d40108a911706 0x28643324a9187a2) (w 0x20d41c486e70c62 0x18746ee87f5136e 0x252c010897f0c9e 0x286654883d110ea))) (q (q (w 0xd240eb84f11345 0x13c647f89ab12de 0xdbc38784730a61 0x111c27883d90716) (w 0x53c0b1815f0b02 0x1e8c47f89ab12de 0x21d42b887d51bba 0x75a278c02107a2)) (q (w 0x2adc38883750716 0x6b408681110142 0x14cc38e89eb0b62 0x2dea548c3d110ea) (w 0x59c4cc84f10b0a 0x3774400897f1522 0x8447f89ab12de 0xf3449a83d110ea)))) (q (q (q (w 0xaac158891d1706 0x13c64a58a190566 0xd2c1c682f30359 0x1fd44f581110692) (w 0x21d4299849f1536 0xe2c38742f387a2 0x28660d4847306ea 0x16c4298869d0d2d)) (q (w 0x14cc38e8ab71432 0x29434bc3d110ea 0xbcc1c6834b0142 0x37743d183db07ba) (w 0x1b9a179c3d110ea 0xe244db8c79033e 0x3134197844f11a2 0x7a4193899902aa))) (q (q (w 0x26341488229035a 0x45452a89eb0e3a 0x26ac4b785c90a66 0x195c4d6802111fe) (w 0x183c2ed8235014e 0x67c38089a2833f 0xf1c5c083c5126a 0x10140fb8438833f)) (q (w 0x169c64181b50a8a 0x2c6c468855d09b2 0x26640a781551626 0x22cc4c68229035a) (w 0x404083811513d6 0x268c38085c90a66 0xf1449a89ad0042 0xf1c5c080a70cae)))))))) (q (q (q (q (q (q (q (w 0x202a0cfc19f1366 0x33a421f89d50842 0x55446881b5009e 0x1f5445981ad029e) (w 0x434088880113d6 0x14cc2b88101020e 0x25bc37e85c91bba 0x24d401088ff1356)) (q (w 0x2e040538657078a 0x268c0cf89b7078e 0x252c278895f12fe 0x4c609883da809f) (w 0x26425f888d0359 0x7de3e78664833f 0x272a21cc0e70ec5 0x1c646c344f1820e))) (q (q (w 0x1d8e0f98b808e33 0x1be23e7ca211771 0x41c25146f98456 0xd3441b480b869a) (w 0x22364eb80dc906f 0x1b0c3548af50d91 0x2346053848e9167 0x24d64d284651301)) (q (w 0x252e15a89c91675 0xe0a4bfc4b10f39 0x14d45248867194e 0x26661558aec931b) (w 0x65a4d1c6b10041 0x21d42b8419788f2 0x141e28384ec9367 0x1b124dbc22718e1)))) (q (q (q (w 0x18aa4e4cb210a0e 0x2a1446849d788be 0x310c4ab4a199b36 0x2ade3a38d249523) (w 0x102a125c24b0c51 0x113451f4af58a42 0x27ea590c9a11637 0xf2449c4b5d817e)) (q (w 0x2e0e2c5850096f7 0x2dec379887512ae 0x115a5bdc6b51246 0x8ec0de86330f96) (w 0x152c28e89090f6a 0x2e4429684b70976 0x1fdc406886f048a 0x1ad449789250d62))) (q (q (w 0x12d420544578b16 0x147621483f2896b 0x8fc31989990cc6 0x1d9c3b881f10002) (w 0xe7410287210e6a 0x27c46c380950942 0x1e8c3a98aa30556 0x249a000c1ab1382)) (q (w 0x6ac6ae8525105e 0x1bcc496845713d6 0x34cc44244578d6a 0x115c1e585ce8ee3) (w 0x115e43a83c90d6a 0x7d42fa8b291a5d 0x14e421b45cf9aae 0xb7e16f8b6d068a))))) (q (q (q (q (w 0x10de305853b0bfd 0x31f21a2cb2f0689 0x21f43058345086e 0x173c6ab894705be) (w 0x2e04605800085bf 0x1ad449086f3079a 0x40412a894511ba 0x2104605808e886f)) (q (w 0x180c29cc2ab0cc6 0x10dc1e683451702 0x1ad449086f30c66 0x25244a2893b11ba) (w 0x186a1a2c9a30bba 0x2aac0d5820d00c6 0x20043d689eb0e82 0x162c49f8b91101a))) (q (q (w 0x251449d88dd0de6 0xd1c31989431142 0xb7c1a2835b1aea 0x25242b386b51242) (w 0x115c2eb89a30bba 0xb7e43a851916f6 0x302c435808f1051 0x251449d88dd127a)) (q (w 0x25242eb86f30556 0x7e45c089a30bba 0x24845bd887505be 0x250a0fcc4570d6a) (w 0x302c047880d04ca 0x251449d88dd127a 0x1bcc5098b810556 0x14e216fc6b51242)))) (q (q (q (w 0xd164a2893b11ba 0x2524468844717d1 0x431987d70a56 0xaac6058345011e) (w 0x95449e83cd1702 0xb7c301860b0e5a 0x24ec4a281f9175e 0x21d422b892111ba)) (q (w 0x2dec4d186b50de6 0x107c21186608003 0xb7e07681c883f3 0x14ba1a2c9a313c1) (w 0x1aac5e5443796aa 0x14e633985b688af 0x16de2c0847d0dcd 0x1bda0fdc1fb1899))) (q (q (w 0x328a2e7c3fb0d52 0x9aa339c3fb09b2 0xf0c027426b8bde 0x21f634f868c9053) (w 0x324244dc6fd1135 0x1c0c6c349a38dfe 0x10fe32b843e93c3 0x2be2488c7011221)) (q (w 0x195c4684af98dfa 0x12d632784b491a3 0x12a2e7c4030b9d 0x12146e7404b8e02) (w 0x279638189e49653 0x5e2104c7010411 0x100c33941798026 0x2cbe6d48c948ce7)))))) (q (q (q (q (q (w 0x21c2024ca630091 0x133c6a648718e02 0x1096380842496ab 0x2da2489c6fd1225) (w 0x193c5b34b698e0a 0xcf637d833c96cf 0x31ea37dc64f105d 0x1ac4522482f8382)) (q (w 0xe60d98038948b 0x7da382c7050e31 0x1bfc5b741f78c9e 0x28d651a8c6c8e33) (w 0x3002487c6fd121d 0x19443bf4b6d8e06 0x27e638089f88eff 0x13ca021c7030085))) (q (q (w 0x146455c44f387de 0x278e32789e29573 0xca186c30d0311 0x194401e40338dde) (w 0x66612d8198807b 0x27fa12dc7031569 0xab40cf47038cae 0x6560ca866a833f)) (q (w 0x27fe1e8887507b5 0x2ad60d589c10f46 0x21c2335c6510cd5 0x1c0437d48718ca2) (w 0x97637f825c8df7 0x271a37fc64d1631 0x1ac455c49c78e02 0x1c3643a870c9573)))) (q (q (q (w 0x4c20cfc701033d 0x34ea098c0990552 0x13bc6f342a98abe 0x1a9e3538bca9633) (w 0x2dbe1d783ab1a5d 0x2dee372848519f9 0x1b92357c6af0355 0xe5c6564b6f96de)) (q (w 0x2e260ae88c8970f 0x17bc4d6800f0dc1 0x358c69a49ad8be2 0x2e4e38d81ac971b) (w 0x12c42e8c6330ba1 0x35ac0b38a50972b 0x28a445e4a519322 0x159c2c285990b02))) (q (q (w 0x29465288890972f 0x1a425cccb2b12ed 0x1a84378420f841e 0x4ae09581868de3) (w 0x61e0de8b270359 0x2eb20dec4c70379 0x41c4954b278c96 0x1b40d34b9f9156)) (q (w 0x1520bfc18302fe 0x1560a481470372 0x223a0a4c1071b35 0x221c44488991446) (w 0x25d40b3893c8307 0x2e8e0b38b489133 0x1ce66b18b330e71 0x14b2128cdb104a1))))) (q (q (q (q (w 0xba43494a7d94fa 0x274433a42e989ca 0x268452889429753 0x1a244cd4a5192ee) (w 0x24d64c089350d13 0x2172160c2f70581 0x29cc189880904ea 0x35e2c680d690bb)) (q (w 0x2c864c88b2112ed 0x21b24f1c9e312ed 0x20225d6c62d1376 0x227213ac31304ea) (w 0x29746fd4bbb8692 0x2ef643a82451006 0x60a5e2c3251345 0x27120c1c8910e8e))) (q (q (w 0x16345b447478722 0x225e44b81ac96d3 0x26025e3c2b50fe9 0x1d1c4ab4bc98b16) (w 0xe844a6474790ea 0x682546ca8d117a 0x2f244ba417f82fe 0x198c2588c5e8343)) (q (w 0xe445bf4bc98cce 0x189c135862e96ff 0x110e32a844284d7 0x1dc5ed83e70c55) (w 0x11842bd85810a06 0x1b9c622862a80ef 0x168c03b845b0c82 0xf9e46a825e80ef)))) (q (q (q (w 0x25422bbc5770d19 0x2e9c1354bcb8962 0x2ebc1494bd18bba 0x7343494bd78d46) (w 0x15042bf81cb01ce 0x341c2708b8f08c2 0x2f862ee8dc497bb 0x27825f3cbd704d5)) (q (w 0x36fa5f4c80d0f5a 0x2fee5c889d5095a 0x1b645fc82610e1d 0x9861ed83d90416) (w 0x20ba1edc42d1b7d 0xdd41b9806704ae 0xbfe21382fe9803 0x15142a085f705e1))) (q (q (w 0x1752603c11f06b6 0x113420049d993b2 0x106e319841a9843 0x372611cd631a6d) (w 0x1a7c11249e793ce 0x230c1c78950985b 0x249c59d8884985f 0x15c408a871b1867)) (q (w 0x101c21f4c3b8b62 0x22ac1a68954987f 0x2ace559892a9883 0xb12621c2ab0cc9) (w 0x281a137c26f0186 0x12445dc43118622 0x1d4452486f306f6 0x19b2248c9c11002))))))) (q (q (q (q (q (q (w 0x19b62658b511502 0x2df2503caeb001d 0xca44964a818c86 0x1dec1e28d79051e) (w 0x1d3c3a989570f26 0xab404c87270272 0x2bae01a89a51192 0x2640aa84bf112d)) (q (w 0x6ac0b5872896fb 0x27ac02e8081051e 0x18ec181889714aa 0x174c04c880d0c7a) (w 0x230445b8513055a 0x2bac5be887f11a6 0x1c8a0b5c035016e 0x6b445d805d08e6))) (q (q (w 0x125c05d828f003e 0x1dec096871b078a 0x15c429988bf0e5e 0x1e3c30f8099093e) (w 0x230445b8189055a 0x17605b887f11a6 0x2fe04c80bf0e4d 0x2fc464405d80ba)) (q (w 0x244202ec03500ba 0x1c9c4e088010b32 0x10b431f40bf8132 0x199c33a8a5f0b26) (w 0x12fc156819f1222 0x1dec40080bf12e2 0x1d4c4e087931546 0x2640aa87270e9e)))) (q (q (q (w 0xa434e8722817f 0x6ac0d68497003e 0x27ac399812d051e 0x7e04c82ad14aa) (w 0x363c10981d50c0d 0x199c2168db71036 0x7c40688411222 0x232c45b82ad0132)) (q (w 0x2fc43f88d31182 0x2dc02e8aeb02d6 0x4e44a1401f806a 0xea014c8c912ae) (w 0x299c6168da9061e 0x10ac27f405d8626 0x17613a805c816f 0x18ba05fc69f1671))) (q (q (w 0x1112096c62715fa 0x18dc2024139844e 0x26c205416b986e 0x7560b383a8833f) (w 0x2b6c68242138996 0x34b44c343038ca2 0x17a42f189931356 0x15c430f8d28861f)) (q (w 0x111634f8b7a8857 0x125e4a181891349 0xf741ec829f1551 0x13fe155842487b3) (w 0x9722c9c64f1185 0x18be30e86d30cbe 0x18de15586511535 0x197e27382e30d25))))) (q (q (q (q (w 0x197436c8a1b0489 0x372a32dc6fd0cb6 0x33e232ec67504fa 0x36bc32e82a3054e) (w 0x1bf65ce8d528cbb 0xab46828d8f051d 0x2572391c6f30dda 0x14a394c895056a)) (q (w 0x83c36240538722 0x1cbe26d86a10a82 0x21f434784e5123d 0x247c0d2487f8d3e) (w 0x21fc18941a585d6 0x6418688e290ff 0x1ffe51c87ff0f42 0x14fa11dca2d0475))) (q (q (w 0x83c363418f831e 0x12e627084b8841f 0x13bc20286f10a7d 0x14fc2f98414912b) (w 0x17cc0748546916f 0xba2465c68d0d22 0x1ae429f88b70be6 0x36844ec48b79196)) (q (w 0x912465c9a112ee 0x214434d49879a86 0x186c6e6889d0ce2 0x1e3c569863319a6) (w 0x1bfc32685330e3a 0x2b64331469b8722 0x186c6e6869b0ce2 0x1e3c5698aa319a6)))) (q (q (q (w 0x1bfc27e85330e3a 0x18cc12e84710722 0x10a45df46718c9a 0x198c1a584710ce2) (w 0x1e3c55185df0f3a 0x1bfc27e85330f5a 0x1934319825d0722 0x37404b869c84bb)) (q (w 0xf2c02740978356 0x10a62d38d40809f 0x187c2c384ad0f75 0x287c237813d10ce) (w 0xff404745df8ae2 0x23fc32882ab0a66 0x247401089ab12de 0x86414895f10ea))) (q (q (w 0x111c2c281810801 0x15ea0c0c5830afe 0x270422388011542 0x6040a781ad147e) (w 0xe043a482fe8303 0x16642b8890f151e 0x1ee03d86e685ff 0xff66bc8a310e4d)) (q (w 0x19c632784b1151d 0x6be266810f035d 0x12c4266c5230815 0x1f0c09e469b938e) (w 0x8602780208e93 0x240437f83010701 0xdbc298404f913a 0xf4443a85b10702)))))) (q (q (q (q (q (w 0xf141e6890a8603 0x1e3e31985d286df 0x33ea3cec64f114d 0x27b23e1c653167a) (w 0x82414c09b145e 0x1624530485199d6 0x1cbc20248ff8b0e 0x169c508472f89de)) (q (w 0x195411a844e9217 0xb34169865c889f 0x113c52a8ad305aa 0xb3632a85330ae6) (w 0xb4e2d285a11631 0x82227ccaf0041 0x1c04496415982b2 0x197638088ac8b43))) (q (q (w 0x32e248ec7011321 0x1c044d0495f8e02 0x21d41e1895e92df 0x186c6b7887892bf) (w 0x2fc2eb834706ce 0x3c43188d490d1a 0xc4c2228cfd01d2 0x1cc417682eb0d3e)) (q (w 0xf1437786ed0b42 0x298c43a83c30596 0x21e601a895f12de 0x1a7c43e84fb1a5d) (w 0xee448f82ed01e2 0x21d41e28035074e 0x82078c8790612 0x1c044a142ed8d26)))) (q (q (q (w 0x1a4e38088c88613 0x224243cc7011ae5 0x21e204cc0990e02 0x1c0643a82bd057e) (w 0x21e242dc85b0bf5 0x182c6048405190a 0xe940f485fb189a 0x1bbc60c81b70132)) (q (w 0x21d4531845712be 0x1d840aa8a08923f 0x257c083891f0d26 0xc2401082d50bb6) (w 0x1c9a48fc8750786 0x1a4c04c81551412 0x247c32e81b50372 0xc2401082d512be))) (q (q (w 0x1a4a48fc8750786 0x322c0aa891d0b4e 0x1e4c43c837914ea 0xa3442d87790c16) (w 0x1bbc14f87010132 0x115c4af827b078a 0xc2401082d50bb6 0x1b9a380c8750786)) (q (w 0x24742d3890b04ee 0xde453a8693029e 0x1e1c38d87930ec2 0x19740838d550f16) (w 0xd1c1b2836710f2 0xb5448f870107d2 0xc2422b895f0042 0x14213bc8750786))))) (q (q (q (q (w 0x29242a4855b1696 0x186c30488230d82 0x18c42638505080a 0x285c18984450bae) (w 0x9dc5398cfd0d3e 0x3c44af83c50dde 0x16844b78a6310ea 0x168213bc875078a)) (q (w 0xea22bc875078a 0x13ee539869f09f6 0x182c2b1855f0fdd 0x1c6c3b0865d174e) (w 0x176c16a83730f32 0x1a4c0ef84fb0042 0x3c44af830910f2 0xe9c1da83b90712))) (q (q (w 0x115c43a82770776 0xb441ba40f1806a 0x314c01042778726 0x115e1e18d208727) (w 0x189c31484470df1 0x1bbe08a805089f7 0x2dac315847b1a2d 0x1b6c36f83e90442)) (q (w 0xf0c60a80350d56 0x1444078827b10ea 0x8841f446df8d8a 0x21d432186dd10f2) (w 0x21e237cc03501e2 0x1b9c1dc83bb136e 0xd435586a90df2 0xd9c60b86c50dbe)))) (q (q (q (w 0x16fc48e46df90ea 0x35a4010807705aa 0x21e422b85d70c16 0x454184854906ce) (w 0xf142af80510b42 0xf0c60a85610c82 0xd4078827b10ea 0x1b9c1f383e88df3)) (q (w 0xed45d843e78772 0x158432083e70df2 0x9ec1e18c15006a 0x158c43a836701e2) (w 0x19b448e43e78dbe 0x11142c2883b0042 0x1a4c2b08115102e 0x1442d080350612))) (q (q (w 0xf142a485630abe 0x3c413d83c3182a 0x21d41f381b507c6 0x1014306887887c7) (w 0x175c3148c930c86 0x21141bc867d0456 0x843a782d50f26 0x299c35481550e4e)) (q (w 0xc2404c86931736 0xf1437685a1006a 0x3c413d83c3182a 0x305c1f381b50372) (w 0xd9c1f186c50d2a 0x175c55e409990ea 0x1b246408695068e 0x24541e286ed0d82))))))))) (q (q (q (q (q (q (q (q (w 0xf7c35d43e390ea 0x175c6b343df90ea 0x20ec23d862710ee 0x21e41dc88171812) (w 0xf7c3628b9b0d2a 0x305437683f90c82 0xc2416a83e3122a 0x3c41bf80210786)) (q (w 0x26432e8107006a 0x9ec43a83c50b42 0xfd420b887887bf 0xf7c30484050d52) (w 0x245401082d507c6 0x3c413d8c1506fe 0x41c1e18309006a 0x197443a83c50b42))) (q (q (w 0x169c44143df8132 0x27ac3b0869318ee 0x32042eb867d1096 0x1a7c373802105aa) (w 0x190c34a86bd0d72 0x1bb443c83b9082e 0xd41ef80f104f6 0x168408383c30612)) (q (w 0x26432e8875078a 0x11043208af08773 0x1aac36186e30dca 0xed643a835f076a) (w 0x1a4c0f489e91811 0x27ac3c68761066e 0xb542eb867d1096 0x1a7c36d802108ae)))) (q (q (q (w 0x1bb443086950d72 0xf142d081070612 0xd940ed80990cba 0xf7c01a83b50772) (w 0x3c413d83c3182a 0x27ac29743e390ea 0x19f4349884b07cf 0x115c37385d70776)) (q (w 0xd4078827b0dda 0xf0c18482d5020e 0xfd643a83c50b42 0x18842df8bdb1239) (w 0x14401080f10bae 0x22cc2fc8875078a 0xb541fa864109de 0x143435c869f0042))) (q (q (w 0x41c18485490d2a 0x26432e83c50b42 0xed41dc836503b6 0xf0c60a83df006a) (w 0xf8c43a80f104f6 0xc2650b80208133 0xee41b2809910c1 0xf0c60a8035076a)) (q (w 0xf7c078827b10ea 0x2660078808806b 0x27da078c37f0041 0x15c201ac875006a) (w 0x10242cb437f9726 0xd405281a91a7a 0x1f7c5b888b8876b 0x454406880113d6))))) (q (q (q (q (w 0x195c053837e8773 0x2b6c333437f806a 0x2aca1efc0350c9e 0x15c438d8c3b1172) (w 0xe441ba43e3806a 0x5840d743f582ce 0xb541a48c00835f 0xa1c5a744178416)) (q (w 0xd42d786b305aa 0xaf615e862c8883 0x2602222ca770041 0x222c4bb897d0f1e) (w 0xafc2a48ced1ad2 0x24541108215043a 0xc2c3484215853e 0x6dc04483b3034e))) (q (q (w 0x25d4461858509c2 0xd457c889b1722 0x8762ee8bd6834f 0x260441f8a1f034d) (w 0x25dc10e86a71792 0x180c2a484ef0586 0x35843518a1d1bfa 0x249c35a8051042a)) (q (w 0xa7c1e2827b12f6 0x29c01a86f3057a 0x84359807e834f 0x27720d3c3c5034e) (w 0x22ec49b892d0b32 0x157c0a34215924e 0x41c02888a701f2 0xdca0a3c101022a)))) (q (q (q (w 0xa1c40e870f1056 0xcdc5fb869d040a 0x239c0a384411aaa 0x29c051896312f2) (w 0x1fc16a835f05ea 0x1c5c6058ddd106a 0xf0c299871d0a6a 0x51e01a83c50ca2)) (q (w 0x454355875500a1 0x1d842208981114e 0xb544618cd51bb2 0x51c053807f1816) (w 0x15c4299871b0e3a 0xf14328835f0786 0xf0c4574147806a 0x6e405388a7020e))) (q (q (w 0x194403f8147036e 0xd401081a7078a 0x138401041478c5a 0x6e61718020834f) (w 0x8210ec6a30041 0x1a3401042bd8d1e 0xb8e34880208587 0x176a185c5dd0041)) (q (w 0x1a14010435f8cd2 0xf7601a83dc8767 0x13b2177c66905dd 0xd44ea44418cd2) (w 0x13b634f802089c3 0x8226dc4db0041 0x139c01044df89be 0x1396272802089cf)))))) (q (q (q (q (q (w 0x19822b1c0350cc9 0xd436c4597806a 0x16fe01a86628b43 0x9122edc0350da9) (w 0xd419a4245806a 0x177601a86d6866b 0x199a306c6a10041 0xd424f465d806a)) (q (w 0x19863348a70893f 0x20f2251c0350945 0xd42dc46638cd2 0x19963348b008b73) (w 0x82333c03510cd 0xd45a3466d962e 0x1a3601a8b528d0b 0x82298c0350a61))) (q (q (w 0xd44e9468f9012 0x1a4e01a8b5e8d23 0x8234fc6691825 0x273c01046a1983a) (w 0x1a9e01a8ddc8d47 0x14d2299c0350a65 0xd42b74535806a 0x15c601a85708adf)) (q (w 0x822b9c0350ae5 0xd42d846bb90f6 0x1af648b80208b63 0x8207ac0f50041) (w 0x19a463346d59836 0x1b6601a89088daf 0x13aa36dca3d0041 0xb9401044eb8cd2)))) (q (q (q (w 0x1b7e3348bda85cb 0x82022c0450041 0xd460746ed9232 0x1c0658a80208df3) (w 0x823b0c0351581 0x32c40104779996a 0xa4e14980208f1f 0x8230fc0350c3d)) (q (w 0x326401042e185c2 0x1f7e3348b2e8f33 0x34122bcc6690af1 0x1fb40104809806a) (w 0x207669d80208fdb 0x1b4a411cd390041 0xd42de46d3806a 0x20f65b280208b7b))) (q (q (w 0x343a41fccfd0041 0x35a4010485b8cd2 0x219e655802090c3 0x1d5a43acd590041) (w 0xd46c44757806a 0x21e66bd802090ef 0x1fd2274c03509d1 0xc4c01047f5806a)) (q (w 0x21ee53380208627 0x822aac5550041 0xd44154883975e 0x24266fa80209057) (w 0x1722280c0350a01 0xd414445c9806a 0x209601a88248513 0x10223a1c0350e85))))) (q (q (q (q (w 0xd43cb4409806a 0x242e01a8a788f2f 0x2de22b4c0350ad1 0xd43c449178cd2) (w 0x216601a88588f13 0x22ba48cc0351781 0x19a45aa48af806a 0xb9e1738020923b)) (q (w 0x272a302c6050041 0x19a4594491f806a 0x25be6e2802092bf 0x824d5c0351389) (w 0x1054010400f801e 0x26de6838020882b 0x8205ac0350169 0xd40ca49c59bce))) (q (q (w 0x9e601a8278832b 0x1dfa4e5c0351b3d 0xd4237477f806a 0x23e01a808e88df) (w 0x824e7c0351535 0x21f401047eb8fd6 0x274e541802090fb 0x217a4eacdfd0041)) (q (w 0xd42d7485f806a 0x11ae01a846a8b5f 0x202a278c03509e1 0xd4106480b806a) (w 0x27666768020841b 0x35a0fbc03503ed 0xd44c640d7806a 0x50e01a8142931b)))) (q (q (q (w 0xd1633480350689 0x2f324eec0351705 0x19a44e449e98cd2 0x7e601a81f89393) (w 0x2b92154c2a90041 0xd44a54a09806a 0x4c601a81309297 0x141a508ca690041)) (q (w 0xd45c345078cd2 0x1bc63788020942f 0x225a50dcb730041 0x9d40104897806a) (w 0x287601a8c3a84eb 0x8201dc03b0041 0x281c0104a2f97ba 0x28f65e88020940f))) (q (q (w 0x824efc9df0041 0xd45e3485d90ba 0xe0601a838094bf 0x2dfa439c03510e5) (w 0xd42214a67806a 0x29a601a8b5c8887 0xa2538c03517f5 0xba40104029806a)) (q (w 0x15de2bb802085d3 0x2f2203bc66900ed 0xd41304a73806a 0x29de5f3802084c3) (w 0x8243fc87f0041 0x2fc01044b98972 0x197e32f8020817f 0x8253ccbe10041))))))) (q (q (q (q (q (q (w 0xd4465416b82d6 0x18de01a86369197 0x18ba4c3c035130d 0x2254010462f806a) (w 0x97601a825c912b 0x177a187c669061d 0xd418145df806a 0x83e10780208607)) (q (w 0x8202ec05d0041 0xd40964a839622 0x2a3e01a8c42825b 0x23aa1ecc03507b1) (w 0xd417f48eb8cd2 0x131601a84c485ff 0x10ae01a86690855 0x60245bc8b70041))) (q (q (w 0xd45624181806a 0x13e01a804e9537 0x823e1c0350f85 0xd4166472f8e5e) (w 0xb361698020806b 0x8204cc0990041 0x19a40a3402195be 0xb4e24b8956828f)) (q (w 0x157c24bcc071429 0x69c233466986b6 0x2aa62a486c69543 0x176a55ec4b11259) (w 0x19bc2ed4ac1958e 0x2b1e32a8b80958b 0x16fa569c4c71745 0x331228ec5630a3a)))) (q (q (q (w 0x191c5854ad98976 0x1a16258868495b7 0x248449e86b3138d 0xb542984adf9286) (w 0x24cc5f2892695cb 0x110e16a844295d7 0xde4578c22b0c55 0x2e42ea86791266)) (q (w 0x16142d1892b02ba 0x18aa05cc47b090a 0x244c499866f1b16 0x2e449b83990ba2) (w 0x1c7451589270962 0x199c5c5880d1002 0x13bc242847b125a 0x2dd42a485851242))) (q (q (w 0x248a05cc8bb1262 0x2e044f28afd8786 0x2bf2580c01113cb 0x24dc58089331bc6) (w 0x20343d6893109de 0x22ec5c5880314ba 0x2c0649685490b0a 0x20045158b4d1265)) (q (w 0x2c2e49385491716 0x8ac100819515f9 0x1bac3158b81122e 0x199c4938b0b0022) (w 0x2c042d18cff1256 0x2e2c40687ad14aa 0x13bc242847b125a 0x24c45ba85490b0a))))) (q (q (q (q (w 0x18c42ed40119176 0x2c064e38926832b 0x1cdc35c85370bf1 0xdf41af86e70dca) (w 0x249a588c93109de 0x66a58ac6dd10c6 0x309458a86e10d72 0xf0c4918b11075e)) (q (w 0x15245688dd511b6 0x13bc5b1892d1702 0x27844914ad19262 0x20343d68389074e) (w 0x190458543a79716 0x24ac2c683a70dce 0x2e04008854915a2 0x24b449884ef0796))) (q (q (w 0x1eb44f240119176 0x4449b889b101a 0xf2c45d8549125a 0xe9e02589268023) (w 0x15244f087ab143e 0x4449088bb071e 0x2e24f2c92d1702 0x2da449540b98022)) (q (w 0xf04623844708b6 0x152405c8ad50dce 0x19041e880111242 0x221205cc8bb125a) (w 0xa6c49380c10d1a 0x9b413986b90bf6 0x2b5437386e1184a 0x17e2139cd130a92)))) (q (q (q (w 0x1cdc29b892702de 0x15c0aa82730c62 0x24ac4348d130376 0x24842a485850b1a) (w 0x2e41af83f907a2 0x2e6008855f1176 0x2edc0aa812b1aa1 0x20343d689eb0e96)) (q (w 0x157c44f80b91716 0x248445d838f0a92 0x24dc4f2892d0022 0x4ae49884ee8173) (w 0xac4574815b105d 0x29741b983750556 0x200c34c866f0e3a 0x226c489820b101a))) (q (q (w 0x16644078635121e 0xe3c5ba8549125e 0x2e400889211176 0x2c0205cc92d0256) (w 0x2ac2095c92d0a92 0x56e5558bf515ba 0xde41c4814f0b6d 0x1c740ad867706e6)) (q (w 0x249c025880d1002 0x20ec1e38b811ae2 0x24845ba85491262 0x337c44d415b9266) (w 0x15240ad89370732 0x2e449180111242 0x24c427788bb125a 0x56e499812b0ab6)))))) (q (q (q (q (q (w 0x56c4958d8d124d 0x24b400889211266 0x235c494415b9176 0x200438e8a2b06f2) (w 0x163433c8b8b101a 0x24aa0aec15d1232 0x19041e3815d00ee 0x248c00889210a92)) (q (w 0x13bc45d892d0172 0x1de0ad812b1262 0x244c38e866f1af1 0xe6444d8599101a) (w 0x15240958077126e 0x24b400889211176 0x1443588b008023 0x1b7a008c0110a92))) (q (q (w 0x1de1ff845b0b46 0x24b2026c04d0181 0x1ac1f440118022 0x2d44524853480d7) (w 0x19450140b98d62 0x270440084e080cb 0x7da0adc5c50a9e 0xb8a0aec633089a)) (q (w 0x18243ef416f8596 0x270453d882883ef 0xa6e3018b4084e7 0x1e941e8ca5d0bb5) (w 0x171610889828b6f 0x230c49e838f0701 0x2e244c8463592a2 0x1eac50f82448d1b)))) (q (q (q (w 0x1f7e40082448e97 0x20be1998dd30661 0xd761ae83630029 0x243e0068ca90435) (w 0x280407f80e505d9 0x16fa07fc515062e 0x278415587a91546 0x3a443c43178ca2)) (q (w 0x3a63bc844f12de 0x226a28ac1a710f9 0x53c28a8937111a 0x404684857f1176) (w 0x24b42a481a70a8e 0x145649880e90db6 0x69c59184ef1389 0xf840dd47799262))) (q (q (w 0xdc3b880c3018a 0x6b408080930a8e 0x2e2c40089c101ba 0x121c40e82a90a92) (w 0x5ec2da87990902 0x69c3bc814f02ee 0x161449880e90f1e 0x69c496887d0d76)) (q (w 0x249c342892c8553 0x1e6440e854916ea 0x1454223817b080e 0x3a415489b70afe) (w 0x2f0a154c1a71262 0x20041d343e1834e 0x40406e89c1125a 0x53c40e854907c2))))) (q (q (q (q (w 0x8521d3c1a70afe 0x2c28c868f0eba 0x249c47c80a1014a 0x2dd428684050e6e) (w 0xb8c20384350a92 0x1c0407685471506 0xe9c46d80cd01ce 0x15fc223814f00f2)) (q (w 0x24c449288d9136e 0x1a540b740ed834e 0x24841cc891306ea 0x2b5c2de416f926e) (w 0x5bc376817b039a 0x235445d8a07029e 0xaa40d38c791076 0x203438e84b10b0a))) (q (q (w 0x24c4076892d0096 0x5be2ad8549124e 0xaa20bdca5d0bb9 0xf9c43742158616) (w 0x2a0c08085850bba 0x24dc63c88bb0732 0x5bc36d84131076 0x83a076c0ed1262)) (q (w 0x69c49080ed0d2a 0x1b6c15485f31506 0xf2c48340ed82de 0x236c5d284471432) (w 0x24cc32980ed02f2 0x101c40e81a7042a 0x5bc54181010db6 0xd1c4d140ed924e)))) (q (q (q (w 0x1ac4277805082df 0x323430f42159262 0x85610a812a8553 0x17f2171cabd124d) (w 0x271c49643998996 0x84417e8528874f 0x27c44f084ff04c6 0x20343d684b10c46)) (q (w 0x84602588071546 0x1ac409543e195fa 0x53c44b43e780a2 0x1206498880500fe) (w 0xeec0258be91245 0x16ac23e86e70712 0x11f4258848088fb 0x24b40088549124e))) (q (q (w 0x24dc483821507f2 0x27ac114892688fb 0x24ac17184e1101a 0x24b42a4892108fa) (w 0x24bc1f042e3920e 0x241c493836d11b2 0xb8c2a48185125a 0x6dc03542e38022)) (q (w 0x182c27f8923189e 0xf862a486030d7e 0x7a4148822b032d 0x2954483807f0bfe) (w 0x102a0cbc04b101a 0xf840cb840700fe 0x8540088b750986 0x200453d84b1120e)))))))) (q (q (q (q (q (q (q (w 0x65e2a4892d0096 0x2d1406182190bfd 0xa5410c80ca88fb 0x24c37d84070bfe) (w 0xaac04740cb88fa 0x32c0db892300fe 0x2364497808907c2 0x12c41fc8b75124a)) (q (w 0x32e2a4804b101a 0x17c040872b0e45 0x2f42e084310c7a 0xab42e9809d0176) (w 0x65c065888510e2 0x29543998a7b1546 0x12c4068801100e 0x6145ba85490962))) (q (q (w 0x854234892d0022 0x1442af82e3120e 0x320202fc12b0d62 0x2664301892310b6) (w 0x24cc1af8aa30676 0x12c4025805f100e 0x241c4968549124e 0xf2c02fc2e30d96)) (q (w 0x5c40ba88da8103 0x29a40508926813b 0x177c18a80a88177 0x40c05d87130e0e) (w 0x29a448f8587020a 0x236449786670c3e 0x2b741ba40bb924a 0xea4342867903f2)))) (q (q (q (w 0x2004515880d0e3a 0x2f602588071546 0x1b9c315838918ad 0x111c22689330c82) (w 0x162c47f8937017a 0x2484492892f0b0a 0x2f6025880d0e3a 0xdd41bc82590479)) (q (w 0x2f409985d50cf2 0x28ac38387110ee6 0x203440081030e3a 0x284258804b0d22) (w 0x249446c8927014a 0x157c44f80bb02ce 0x9ec040892107ce 0x15245ba892d042a))) (q (q (w 0x323444b40bb80be 0x24b42a481670176 0x248a05dc0811242 0x17a05ec207078e) (w 0xd5c2ed40cb878e 0x2a8c19d86330c06 0x4ae4018a5d100e 0x116c33781950915)) (q (w 0x4ac49789331802 0xad41a388850112 0x1be41c889a30566 0x24dc05e80cb1246) (w 0x16942af889f04f6 0x200c52e871d0022 0x138440687ad124e 0x85402f83e7191a))))) (q (q (q (q (w 0x2ec495892d0a92 0x1a7205ec0811242 0x24c44b81ab020a 0x22143878089018a) (w 0xd4414f82b50562 0x23644978c4b13fe 0x1eb437c89eb124a 0x245a044c4e1101a)) (q (w 0xe2437387310c8e 0x21a4689843b0112 0x157c44f893106be 0x85464680110b4a) (w 0x204490892d0a92 0xf9c05e83c71246 0x22602f80bb1256 0x190440b81930915))) (q (q (w 0x2f40448b1308b6 0x24ac10a80110b4a 0x7cc61240898176 0x29640248537077e) (w 0xf52024c93115aa 0x236c14f80930456 0x81c1c8889706ee 0x30f4491814f02ea)) (q (w 0x1eb449883c70e76 0x24dc270880d0e3a 0x22424184790092 0xfe44968549191a) (w 0x1694040892100be 0x2ec49582150022 0x2dd42a482a907ce 0x193c68c4011925a)))) (q (q (q (w 0x17e1d389268093 0x2064c887e31259 0x912044c38d07ad 0x24fc56f40bb945a) (w 0x34644bb40bd9286 0x227c2a7805e818b 0x132c50440cb925a 0x2a345778960832b)) (q (w 0x2ba452e856e832f 0x1f4c2b942158c9a 0xa56327897a8433 0x92c5c080a709f5) (w 0xf02154c5ef0bd6 0x28841ee42e38b4e 0x28443ca8842862b 0x1fd4673435783ca))) (q (q (w 0xe9e0f181e503be 0x17b42f586511511 0x169c4d6804487ab 0x7943708a630782) (w 0x100c0f185f10bd6 0x17ac50940458bde 0xb8c52343c18bda 0xb8e0f181e514c6)) (q (w 0x37aa1f0cad90da5 0xc641f3cda90abe 0x10c62c2852c8807 0x100c21dca131261) (w 0x100e2f685eb1312 0x15242c281150e85 0x24c44cf8da9148e 0xb8c4ca80450782)))))) (q (q (q (q (q (w 0x289467d40458806 0x7a420384b10cd6 0x26542fd85f912f6 0x77c67385ed0bd6) (w 0x8d44cf81e303ca 0x34844d482e31702 0x78c2f785eb008a 0x14b44bd4045928e)) (q (w 0x1acc21d42e3933e 0x24140c48b808783 0x7940ef8ce7008a 0x3732201c94703c6) (w 0x24144a38ce71b86 0x7940f181df008a 0x24c416a82950bd6 0x17b42f584031426))) (q (q (w 0x2aa42704295928e 0x9741988ad9068e 0x17ec49881e905aa 0x17842f885eb1426) (w 0x287c4b588f70bda 0x1bfc34c8591098a 0x85432685330f1a 0x339c1c882951352)) (q (w 0x114482899f128e 0xcc60f281e303be 0xcc45c082ab074d 0xe4414a89a90c9a) (w 0x77c6738045120a 0xa564a381e303ca 0x284416584e91511 0xe442f685eb06ae)))) (q (q (q (w 0x77c6738045120a 0xa544a381e303ca 0x373411584448663 0xd5c50883d50596) (w 0x17bc14a83311352 0x77c6738045120a 0xa564a381e303ca 0xcc62f685eb0781)) (q (w 0xe9e1988a1306ad 0xa542f685eb182a 0x17b42f583a68783 0xc345c04295852a) (w 0x24141e089a9052a 0x25ac2f08947008a 0x78c0f281df19ce 0x298c4d84045933e))) (q (q (w 0x2a8c4f089990712 0x12c40688070f5a 0xaa44d48da90a92 0x1144cf897b0962) (w 0x7940ef8ce70556 0x262214acb8103c6 0x20f449886b507ce 0x17c42f582950662)) (q (w 0x13c1ed4295808a 0x271c296833b0566 0x25ac47b85e112fe 0x78c0f281df19ce) (w 0x19343538835133e 0x2e1450f897b052a 0x78c0f281df19ce 0x92c4d4864d133e))))) (q (q (q (q (w 0xa5402285ef0bd6 0x16142a48666809f 0x13c4d88a471b52 0x26a43268295133e) (w 0x1142f785eb0496 0x1a9c40082e2808b 0xa540228b810ca2 0x16fc25d85c4809f)) (q (w 0x23dc2f086d1151e 0x1ebc155899f12d6 0x7940ef8ce70c6e 0x1944353883503c6) (w 0x13c14a80451702 0x92c37489b08497 0x1ebc1c4804f0b0a 0x17bc2f880451702))) (q (q (w 0x78c0f281df19ce 0x55442c4045852a 0x251c1e2893106ae 0xeec46683890786) (w 0x2a92027c04514c6 0x17ac02783c708ae 0x13e02281e30bde 0x1524226823b0669)) (q (w 0x36a44d484b10b16 0x208c149897b132a 0x1ad44218989098e 0x24c42f885eb0d66) (w 0x13c4828045078a 0x271c0f281e303be 0x267c4bd8da90a92 0x255c3c488be808b)))) (q (q (q (w 0x59c51b404f92aa 0x2b842b841df953e 0x79622381de83c7 0x65e0cb8a8d1271) (w 0x264c4a0809714c1 0x162c2ca896711de 0x13dc4fa871b199e 0x1b4c2b885b10c3e)) (q (w 0x266c0ef894c812f 0x221c099888e8477 0x24e42e889608497 0xa5645f895712ba) (w 0xaa62708a5b0759 0xb8e57685b31b01 0xb8a163c2c70489 0x8e449b42e3897e))) (q (q (w 0xcc6496892b1242 0x34092855f024d 0x49460b8335878a 0xd5e11383c5001a) (w 0x305a1d3c0451861 0xe9c0ce80830272 0x3409281b506ae 0xd72041c335078a)) (q (w 0x6d4041814d15fe 0xcd41e2800d024a 0x1b5c0074083808a 0x1141af890e833b) (w 0x10140ce8461138a 0x2c40d1807d08f6 0xadc042826718ee 0x1140da83e9078a))))))) (q (q (w 0x2161108c1680fb 0x49c1f4807d002a 0x3e409d8335036a 0x34092808301f6) (w 0xe9a03ec045078a 0x1f603e8335122a 0xd740a68227182d 0x6d41db83a70322)) (w 0x83808a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7084112739684938604602),(1,34458333872119706083049519),(3,3874194599633979097127),(5,14794586003383372562438),(7,121510666362994),(8,119309226369078),(10,1026919682631073931),(11,1026919682631073939),(12,1053922586415644778),(15,9297861635168583147537),(16,118759403757682),(20,7084387479603508543502),(22,3407841001077535926276414782881841),(23,127242025229758921382625287),(24,1499182),(25,4095614084111017828378),(26,2535593386648185473514369628626978),(28,534852967607865303783185719431),(29,9335079420979664191602),(30,11142671125789280690218),(33,175934141898812),(34,229),(35,8560262133286075433112),(36,963853890590875737),(37,193520556769359),(38,53198971783196262018416775),(39,8043645193033095839758),(40,14362787926),(41,86745039779332164417937434),(42,4381495708741934918596408827347078),(45,11843327642267988451354),(46,139102986633330),(47,100063477694518),(50,104576326557677773400432651),(53,869298094524858422),(59,9335110967620351402099),(61,1139531665628430507),(62,7121150362265914065035),(63,100059182391311),(64,916141522243487724330786938939),(65,65289115553669078959988875),(66,972883634263761049),(67,515041091276092816812334497928),(68,33798608170111825871400375533712234211316724989986),(69,76472122120488911333630093),(70,9334975834338937225364),(71,8782555735415396830573463855185934),(72,515044717463179285298995609736),(74,4058499894839557144590),(75,41875103893075666358216982498523021334),(76,1139540462728306802),(78,8080493645739030790198),(84,1582191371073917348503010435743750),(89,12618090910408166268998),(90,1072108970798171903644198690838),(91,136128400686889749762659555718424179056646),(92,4243246582945892982806),(93,190771777732688),(94,7896044233144138620986),(95,76472970801336085940469874),(98,117657945448526),(100,6825732207019226046511),(101,819738702984699958),(103,309515236545801054768156917789),(104,10552798666439797186579),(107,2393596710266264462266136413880349),(110,19193348118),(111,127242468005662085500534803),(113,13651694112460170485810),(116,68917110632761708053446770),(118,986406528108871734),(120,139103992987762),(122,129207046316146),(126,954879131560116373),(127,1103506163989913714),(139,118477903405421912725274630),(141,819738705199775883),(144,986407080079843475),(145,118761685704839),(149,106694492545818933586419772),(150,581900130225917001472315613198),(152,292766964282245137),(153,1558296054712647739),(156,128102769434758),(158,123314123386405014953541657),(160,35967941462492770755461134),(161,531485230914256910),(162,1053959972763656298),(163,7121258461298937946127),(164,1288072927828631577),(169,827030392408698243859526311950),(172,126035128894307208792604731),(173,3579060207453001343001),(174,37782879876060487411433486),(180,14362820694),(181,1058471271321927794),(182,282277532887434866873424109578),(183,1441253593973268539),(188,1053962721878532243),(189,1878069771875614780),(191,544759510679549847462585991314),(192,66196436751861196020899854),(193,76170370280931168071581712),(195,414381199000289294),(196,563014828969910319),(198,138554169466976),(199,1099003118145429714),(202,35667591841231097664561202),(203,1135012671697158205),(204,7383589410300383460056998363914283),(205,127557778612359),(207,12322920481182758518801),(208,1135026959375114318),(210,544749839051600474697813344396),(211,120410953375858),(213,19193315342),(214,19193348110),(215,856757880895129285976142766099),(216,1558296054712582170),(220,99517816004722),(222,1558361475721682970),(227,1026919682631073959),(228,94018043199622),(229,98416425255046),(230,124804368777350),(234,1558295504352788539),(235,14905419600110310195234),(236,95117554827398),(239,409872651033993238),(241,4353927045188724244502),(242,914280757638684694),(243,23757471843),(247,1324083581899038726),(248,1324087979945549830),(249,13288988841),(251,1135028616629395571),(252,1657385143260225607),(253,124258304254087),(255,819750800968704134),(259,1441220604597854256),(260,1855543526126362672),(262,3568508561317665567577734331429801237109981194),(263,73753035258635561605455986),(264,20605062415813528101325028842627416092),(265,12765664862997775466555),(266,563014831788752956),(267,842259452384034894),(268,22482436206),(269,1017922379652120710),(270,16443154546),(274,16376332457),(276,1288079526509109295),(281,247614909629780805311978291224),(284,4612122917624391098390),(285,76170370253875481286361110),(286,10994736874783114616842),(287,10994736881380184383498),(290,193520556802128),(293,104580127014830262679388176),(296,56221766037669437796352171),(297,2973983),(301,468418346074177583),(302,170160791743872494789072812400940652298274),(303,129206173704365),(304,7870515857365382719099762832277538),(306,1585335794821455951),(309,1058470170803470504),(311,515041091312990820105259696264),(313,124829560836984703208251409),(314,139102986281074),(315,11585073224685896048666),(316,4353927047938107392026),(318,14942159963120948363279),(320,4612217493215559245871),(322,981902378725490711),(324,4353927050686886420506),(325,411079378153817808309071771250501725012002),(329,1099007516862759026),(330,76170960576741527582801984),(333,13577853082528738574390),(340,29319698144469983294963734),(343,12281569295),(350,134155586650226),(352,282270278373169389826809610246),(353,134155586912370),(354,105564995960976),(355,65286606440663741971005520),(358,8412710713540157350002),(361,9298023806540570165295),(365,1134992873239355453),(366,1825580289944514897476308764278790),(367,806238351946498182),(368,124257364779122),(369,4612167956919937794065),(370,9335079442423161217138),(371,1017931725567844466),(372,1017931725836279922),(373,837769598330101906),(374,124258908258418),(375,819754100241612915),(376,7969943800531253510294),(377,19608344250495797386354216387526131746),(383,1393957206464264052484012820059359404716433434),(384,35667370255094191885836310),(385,531481936003465263),(387,1010270902270508675781376770098),(388,139102315233394),(389,15772442738),(390,309517352276805460249215983663),(391,13651572516919498924133),(392,139102986379445),(393,139102986403954),(394,194068164837424),(395,486445938723225647),(407,11585037196439035723823),(408,76170370253907366989185046),(410,977387232146112651),(413,13577366647034503503951),(414,4612167954169413992495),(415,127558517194926),(418,4243246581296558293014),(425,14462504088657352523800),(431,15705333875),(439,12281446446),(445,12618104419557713690646),(446,1139539913039519931),(447,64876488024090),(448,531485233531813944),(449,12618104419557713788950),(450,1396163716999209010),(457,1062978719508545650),(460,6937391257022040192573658460962888),(461,111834677750437300866080823),(466,4058495388490882269198),(468,1558295504352788506),(473,134705409843314),(474,160629894504254280901694683588162421481487),(476,106692057512540363110866999),(478,139102986346653),(488,1878069771875745852),(491,503638508470532683601980978314540155732002),(492,96722773211589328304087096),(494,175926222979120),(495,531481936003719216),(496,160631556100106145889146849637096256577570),(497,539798078894301306167828865038),(505,3874140545991747928098),(506,11585118278275161350194),(507,124257096294505),(510,562982392370012174),(512,12322920481182758551566),(516,4353868498393367126038),(517,12322920481182758518798),(518,921139219441961295988103217234),(519,1468216364308684806),(520,1468220762355195910),(522,68312278770055771986509938),(523,427413762655321143917864083924467887513646),(525,13577366648683972329552),(530,3837359664879322398767),(532,1139531115805499549),(533,539806539013724758348512493590),(536,193528878342223),(537,486445940870938703),(539,562982392370012182),(540,120960977133715),(542,3874140543242431954978),(543,1504246261309030447),(544,981901281160478835),(545,35667554911686113263738906),(546,129758144053362),(551,1017933926738837618),(552,9335106468968929001672),(553,1558304301049856011),(554,12175256457150223441930),(556,12175328519691929477130),(561,12322920481182758551622),(562,1504255607157899278),(563,1053962723422060682),(565,1315893708735204826284367479958763058413912082),(567,1585320401255915597),(569,14351864157160289263626),(570,10884029392041627942946),(580,574469464465868172328974991382),(582,37782990615071723885125680),(583,12322920480632667160590),(584,710611133820367298652614959126),(587,972895729361543321),(588,1531950),(589,13023896755983721480206),(591,64878568194062),(592,4058499894839288709134),(593,292764765326065678),(594,3579082729848245289008),(602,1504245710948802574),(604,66499000721085074328666226),(606,228711304446062),(609,1712272),(614,826977194986585728208567721998),(615,1139539913509396685),(617,12470404365078758055954),(618,119853277724753),(619,391843957598208026),(621,118211795902578),(622,57491443542417847953778846112267059206),(623,120410819158130),(624,193520556769360),(626,118211661160562),(627,120410684416114),(629,70730278001254219290083443),(630,16980549746),(631,125358889951436),(632,4353927047386203873305),(633,2028471242300489109506482273075206),(639,3837359664879322538031),(640,4058720595963598790715),(643,1103501769634365555),(647,819740898048262171),(649,193520556769297),(654,911157118358832738318607024162),(659,139104060121269),(660,2515266397298923014271456770277404),(662,193520556802127),(663,157234122432534),(664,4353927028144481910806),(665,28991996014),(666,28186689646),(668,940872213031940002235445379123),(669,14564253847),(673,9335115476168116633800),(682,9335079425378515918962),(683,134155989614649),(684,118211795427475),(686,1026940026482163865),(688,125358889861273),(689,1657385143260282928),(690,1098999819476074648),(692,4353927050686886502425),(694,127557845295161),(695,27918254190),(696,28723560558),(697,28455125102),(698,6775141881294957427093696311558214),(699,76171329705299780346536050),(700,121510196109427),(711,138553096110173),(713,10469892124),(715,1657385143260479568),(717,2028478672963555933725056765018140),(720,1711436585126035516),(724,12348891225),(726,67963555881682433734205539306254295058),(727,4243246565351491977242),(728,64878568226838),(729,3023201),(731,1445724207648178236),(732,35666890743346461640540182),(733,436899746691801110),(734,436899746758737942),(735,1657385143260479536),(737,1396163716999208998),(739,396364600662482970),(740,64876488024086),(742,12322920488329584156742),(743,139102919499964),(744,4612167956919199686685),(746,12765628834750780792858),(748,1058458625931321514),(749,1711436585663037500),(750,1711436585662906428),(751,8275515305388302707831595868897305),(770,1017933924591100018),(771,197919140020264),(774,16443416690),(777,1139539913106481325),(782,4612217503660919709744),(783,531485235679526992),(785,13577290080341602082863),(790,9664061455),(791,37783285790007848662999099),(794,58035302232924040777547832),(795,64875548573743),(799,307042076882487431396084695084),(804,66497856761726133561598091),(805,138554371571884),(813,4612185971318514483249),(814,1657385142991847472),(815,1017933924456882290),(816,963875881360449600),(817,1062974317032202355),(818,1135034663943438451),(819,531485235679559768),(820,14429905049),(821,1360122824748253222),(822,1017933926604423282),(824,563014831117557789),(825,1139531116678127770),(826,11142315338119512449038),(832,8560307182478703509678),(834,4058720593763770122310),(835,563014831788851280),(836,9298212975317508284491),(837,35667370399212678429409305),(838,981870487116668955),(839,139104060407922),(840,436897547735482390),(841,3579082731499056414746),(843,10779801252425242423868288833436648082124751060998),(845,826979613613033248407282704398),(846,14351864159359312551942),(847,8043753311868605218931),(848,1139534964968824946),(849,129208187142258),(850,1825612478804273427330400673480719),(851,27716927598),(855,436892599530471438),(859,1751965683640090678),(861,124259646742642),(862,124259244089458),(870,71032730754029767500349595),(873,531485235679559760),(874,129758144315506),(875,981903480452620403),(876,63140865383266934065693321275441217602),(877,986407080079966322),(879,8117553798412569755763),(885,1058458625931436205),(887,117659958435863),(888,972894631594877042),(890,4390680905253208326191),(891,9335151504965135564988),(893,436897547668733966),(894,9335151504413634830508),(895,563014832392855612),(897,124836680667683414369230882),(898,3984933612520189952047),(899,14351864145614343323654),(900,37783212003037601944272976),(901,14499438098204019736582),(902,864786793886122006),(903,14315123789751604543522),(904,14942159955973048975366),(905,15089733908562725388294),(906,15089887040847405711394),(907,3449143),(908,37783174906860530037088278),(909,3514655),(910,3547451),(911,37782879880570134352855066),(912,14499591230488700059682),(914,76472675437226785036771473),(915,157234122432526),(916,1053947875585507377),(918,837768498281513018),(919,8412683683695049523314),(920,139103925928117),(922,14647165183078376472610),(923,130306826453197),(924,8043483010668542902286),(925,8412701700842472407194),(926,3449113),(927,3514649),(928,3547417),(930,16912449647),(931,58033051459898631285587993),(932,16617317561419301641822431885672923142),(933,176478126571600),(934,3023135),(938,134154848501913),(939,4353927030343773601818),(940,14794739135668052885538),(941,14499591248083033849922),(942,1801505279541166134),(943,1765476482522202166),(944,33247858386374253621886990),(945,13288939566),(946,3186983),(948,163421989308510949497330810886),(949,3350823),(950,11031603344631304355874),(951,3219755),(952,100065222246415),(954,13356577745121250492458),(955,535971790728912943),(957,3481903),(959,3837283081693209870350),(960,157236001693722),(961,122407096840666035289022479),(962,3383607),(964,436899197002948622),(966,3547447),(968,3383611),(969,3416379),(971,531483585203585041),(973,1917039),(974,10201456664),(975,3350845),(976,80273610948675),(982,3547457),(983,64875548606511),(984,13578388970747254808649),(985,1837534076560130102),(986,14647165200672710262850),(987,563014831788802090),(988,14942313105852063088706),(989,15052993570294320398402),(990,3187015),(992,3318087),(993,4353913536588731244614),(994,3219811),(995,3187019),(996,3219787),(999,1445708812606111809),(1001,3481935),(1002,3514703),(1004,3187027),(1006,1026919682631098536),(1007,226505905635408),(1008,12654997923100174860338),(1010,3514711),(1012,139102717911193),(1013,9335070434673949311090),(1014,1058473470143823986),(1015,127558517178568),(1018,531485233531813936),(1021,2515266406971510306941989988876316),(1023,5111746634092432917145506055413807),(1026,8412701696994047139994),(1028,1657381842846089263),(1029,292764215570276366),(1031,4612122915974116999197),(1032,120410617757789),(1035,1139539913106628796),(1038,986407080079450226),(1039,199565722976303),(1040,3416427),(1042,4353927030343773536282),(1044,827030392408698243859526311953),(1045,1657522582347817005),(1047,767611684758361278896310435880),(1049,414381198463688726),(1051,4353724365611158675470),(1053,1139536064883155144),(1055,139104060145778),(1058,3416435),(1059,3449203),(1060,13688015575282776326166),(1063,35365286459720864111280180),(1064,129205905178738),(1065,4612217503663067455576),(1066,1657381842779119633),(1067,4612217503663067455568),(1068,4243246565901516333082),(1070,76472970823857381001461874),(1071,1441187618846343197),(1072,139103791677554),(1073,626471412470403201458485338159),(1075,8338874179505261527154),(1076,124259243778183),(1077,13356005718149586182223),(1078,4058499894839557177358),(1081,4058770128960685047856),(1082,986406527370879090),(1083,1441187618913443865),(1084,8412701704137785655410),(1085,139102717935730),(1087,76472897009856740022730866),(1089,124257096343666),(1098,8412683686993852956786),(1099,436897547735482382),(1100,119859250315291),(1102,15089887047994768236578),(1108,1062978719373934731),(1111,6862891421840391397398),(1113,9335097461768600477880),(1115,8597151127729471643762),(1116,157236001693710),(1122,3984933619667955097647),(1125,8633607704034832769050),(1128,1504245711217672239),(1131,129758143275051),(1133,819735405792378934),(1135,837749804301860922),(1137,864771402066083904),(1138,1288149352678023190),(1140,80273610948686),(1141,950359589014364275),(1142,468427693735141424),(1144,981864992377716826),(1146,80273610948704),(1148,4058639521273291685902),(1150,1139544861848600780),(1151,117269494288334069109948482),(1152,123617277192009961460531234),(1156,129204361699442),(1157,33247858386374253621854222),(1160,193520556802065),(1162,14497095849),(1163,68915487143619195436982387),(1165,104576695564622343550132250),(1166,8670987648570161209459),(1167,531485235276636182),(1178,12323560077001569042446),(1183,7896044216647773003834),(1189,355820108716916753),(1197,118761685459079),(1199,1067473522573025395),(1219,3837359667078345654319),(1222,542264285204978774315727773718),(1223,1135024766056366199),(1228,13577366647032892629039),(1233,1441220604597854264),(1237,292766964819116057),(1241,235308374212718),(1243,990912328974811250),(1244,13429788191944845393964),(1245,105562780344367),(1246,1504255607157899334),(1247,60154260276816101888095061556719091722),(1248,3383583),(1249,2629919),(1250,68916852364833878982623346),(1251,64877696319567),(1252,981900729592725619),(1253,65893320006375934884536342),(1254,102261024579611),(1255,531485233531781168),(1256,3383599),(1257,139103791939698),(1258,118760209293426),(1259,1062978718434410635),(1260,129208186880114),(1261,3579082724899771768857),(1262,4612181467718820225083),(1263,1139531664151781490),(1264,175926223011887),(1265,432381302113951786),(1267,414381199000289302),(1268,1135034661795692659),(1269,3547423),(1270,157235464552465),(1271,37782879826509344557883406),(1272,175926222979119),(1273,4243142982560129671197),(1274,9298140877039728304144),(1275,1581102),(1276,436897547668545558),(1277,157236270161934),(1278,123314123386405015691821122),(1279,175926223011888),(1281,12765664862997775466522),(1282,1288082823433101326),(1283,995413728706117746),(1284,4353954082181530402866),(1285,2629947),(1286,37782510824073876493189162),(1287,436897547668766767),(1289,127558516924591),(1290,127557778735257),(1291,14020088509751536082989),(1292,4058639521273291857942),(1293,124259109847154),(1294,6715263426055186866202),(1295,3514721),(1297,37782510941179012280967216),(1299,3121473),(1300,707150362641645626),(1301,3383643),(1302,2892123),(1303,8670960626972531286130),(1304,2580767),(1305,139102986633397),(1306,14020660531774391697468),(1308,1134987379708313724),(1309,539769061058762446553242501160),(1310,1058464673245331570),(1311,4058644027621966561294),(1312,2629943),(1313,1026922431410167961),(1314,284752808613717738307371589654),(1316,3449175),(1317,4243161012903638163478),(1318,4243161012352003276855),(1319,2547999),(1320,70730204065620646995689552),(1321,963875885588340800),(1322,3547439),(1323,16375947417),(1324,9335079442422691348680),(1326,3416445),(1327,531485233531813905),(1328,14315123807345938333762),(1330,12885811264),(1331,4612172457769041354800),(1332,531485235276636174),(1333,1558366973212639306),(1334,70726772624412777812230184),(1335,93696104969681552925835286),(1336,1010265462141132823407404638274),(1337,111230473617461826611322928),(1338,11585037213481465954351),(1339,1058470170803372146),(1340,129203019341938),(1341,3383631),(1342,184174707966031),(1343,3416411),(1344,1139539913509404845),(1345,986407080079573106),(1346,2744607),(1347,4058644027621698125841),(1349,127556637876399),(1351,13577299093588237885487),(1352,864776898751496253),(1353,8560307182478703534254),(1354,105564794118208),(1355,409872651033993230),(1356,95667175825457),(1357,2398346977998698528794),(1358,11806781000567619321912),(1359,157236270161942),(1360,8634062633022300176498),(1361,3481969),(1363,16617114724944771795730637837180223498),(1365,3383659),(1366,2393609089061640864323922523734042),(1367,11843341183856954589234),(1368,13355929156955920621615),(1369,981886985562406939),(1370,292766964349321230),(1371,1179729),(1372,103371201177185291808202822),(1373,2170465435547780508135207559380998),(1374,100060994592822),(1375,91277958146518317667762190),(1376,1418702609883955260),(1377,66498483964537087903039633),(1378,114852565085399783808925747),(1379,11677851755),(1380,129207784136843),(1381,15168364745),(1382,4353927050685141450808),(1383,127557778587783),(1385,12766097217358364532795),(1386,139104060407989),(1388,2028481146123219287888522199310370),(1389,9335151492319476555933),(1391,837769593967280186),(1393,128651249950798),(1394,35667554925196912213024790),(1395,1139514620849135674),(1396,1711436585058926652),(1397,100953939833756496760979510),(1398,1657393389530382384),(1400,129758144315435),(1401,111829881506892948957519927),(1402,826979915844452123267624984590),(1403,7084387452663326171179),(1404,1585335794821455960),(1405,9298212975316300472413),(1409,16376070249),(1410,139104060407869),(1411,14429790361),(1412,13577821511146153828423),(1414,83569393934360),(1415,15168356521),(1417,1139539913039519898),(1421,33249408052505628006105102),(1422,1657384043480358991),(1423,8154384215269987958920),(1424,70730203723320685022625806),(1425,120410617782426),(1426,157236001456153),(1427,9298217483321491423404),(1429,10552519447662490509359),(1430,15167987758),(1432,2028466290842674116885172300431375),(1433,1292566082363932698),(1434,139104597278893),(1435,1053963273782313164),(1437,157235464585233),(1439,73752592532275843088703636),(1441,1630371791766306890),(1444,12765628834200420999194),(1448,12618090910408166268950),(1451,134705342521527),(1452,68916704768357243251392650),(1453,14496899225),(1456,262466865186225991416331493382),(1457,139102986395829),(1459,1504255607157866510),(1462,4058752114562175533104),(1463,9335151504415446753448),(1466,12214722614),(1467,16376062121),(1472,1425454),(1474,1927605519083380801),(1477,193520556802136),(1478,981886983817371675),(1479,118761685926023),(1482,4612167956919132577821),(1483,542278794823679445675146977338),(1484,1288149346638323759),(1485,139102717935797),(1487,981884784526180375),(1488,3514715),(1489,12765628834200420999227),(1492,15237492522483032907790),(1493,15168102569),(1494,7084198303127103160346),(1497,129758144512075),(1498,1441187618577834009),(1499,175926223011896),(1500,1585320401054597185),(1501,123616354697175890575892514),(1502,4746623647144670769423888023158843),(1506,96718677791152855109263383),(1509,105559626489920),(1511,91282533294843413626478606),(1513,1135036313882042570),(1514,118761684787223),(1516,972895730300936330),(1519,139103791669429),(1521,1765436345381347334),(1525,4612167947572344217617),(1526,193140409413007300944476585990),(1527,8043600130098720235574),(1528,120960977616923),(1529,120960977551387),(1530,8377179926118172841947374037721130),(1531,15089733922307694616582),(1532,14020966716625669070901),(1534,117269494144196338226946082),(1535,10552672637127211581454),(1537,1765458337761648646),(1538,14942272563556993163270),(1540,1139536064882999453),(1541,102258474082319),(1542,29319808829428677921341469),(1544,118761684885575),(1547,127557845917849),(1551,127556637876393),(1552,100949364703452945466384398),(1553,119859250954267),(1554,819754099772031030),(1555,128651249950816),(1556,981883686357368922),(1557,139102717927605),(1559,864776895597092923),(1561,1288129558650208282),(1562,118211594346631),(1564,1134992874514653262),(1566,120960977551507),(1567,1504311682318065711),(1568,8043645190834743615543),(1571,1139539913106604205),(1574,15168250022),(1578,118761685434503),(1583,138554169466958),(1585,13577366648683770945613),(1586,14564270246),(1588,118761684885527),(1591,120960977158219),(1595,869295894763380881),(1596,1026942225773822109),(1598,14497013929),(1600,1044959370579132584),(1601,1139539913106366621),(1603,14430052502),(1605,139102986313901),(1606,100062068351030),(1609,129207784546474),(1614,8006855301971831169081),(1615,1044953875235782839),(1616,1044953875235807415),(1617,9335079442422691332250),(1630,124259243704455),(1631,138554371711148),(1632,9335151499467107565724),(1636,11437499272096421175334),(1638,1017931727447048343),(1639,1135026965348057115),(1640,118761685852310),(1641,11585118260682304167978),(1642,102265051004955),(1644,981902378725728346),(1645,105558351159343),(1646,128655746261056),(1648,105557411618831),(1650,4612167956920005156924),(1651,864790096045736000),(1656,1139539913509036205),(1658,837755298839748666),(1661,12322906976431257542726),(1665,1058466873409249419),(1669,1139544860908757149),(1670,1139544861982810317),(1672,71335294173751263511289996),(1673,15168037033),(1677,1053959970750283865),(1678,1414163272303001629),(1680,8707921672960638042284),(1681,981886983817895994),(1683,1135036313881641130),(1685,128103306305670),(1687,124806650757288),(1695,123615100178949695544115210),(1696,990912328102273181),(1698,534827879961917374226477219919),(1700,8412710711340798935190),(1703,1445705513467076655),(1704,1288082823701569558),(1706,11437499272096421175318),(1707,124806986391724),(1711,355810761995763734),(1712,98967590600782),(1717,119853948862539),(1719,117659959230487),(1721,98967590600800),(1723,33248817612562486891200526),(1724,1414199006430904349),(1729,27587070081730625902063692719007721929571882385414),(1738,6442835983),(1739,1135036308512653446),(1741,157235464757270),(1744,15704383584),(1745,1058470171944280203),(1747,1139531116342124698),(1749,15704383535),(1753,1666396741031313443),(1755,122408351372412926619615298),(1756,289712427268365154106437148706),(1757,6126025545815589565057008316809254),(1758,9298023790046486437952),(1759,123315045737123898500644930),(1760,7084401006901038776476),(1764,1053963273782313099),(1766,37783285789990254262239274),(1770,990912328303599755),(1772,11585393033590585540658),(1773,990912328639283339),(1775,109411845440759197577207855),(1780,212947450041573385342862573574),(1783,1414215499172503602),(1785,5111627788825018652877159422935088),(1793,792729752825872427)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568132 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6d41b1808507d1 0x2c60808142810b 0x2c407dc65113ed 0xf1c0a78b810c5a) (w 0xf9406040b180fa 0x51c0a140c1827e 0x5fc00789f70ca2 0xfa463b801501f2)) (q (w 0x53c0da80b10182 0x20c042806d00e2 0xcd403e817502e6 0xf140068127024a) (w 0x1cba058c0450202 0x130c60b848b0c12 0x3e400a827118ee 0x1ac359800f02fe))) (q (q (w 0x1ae02281b507d2 0xf1400683670249 0x20c04280b100d6 0x1e40ba817300da) (w 0x494093833500fa 0x1b7a035c3c5001a 0x1012036c3ff08b6 0x1142ae4079808a)) (q (w 0x20e022883a80fb 0x5a042c04516b1 0x11400a4017808a 0x2c60228542802b) (w 0x1142060c04509dd 0x11417240f9808a 0x4ee0228c78824f 0x302209fc0450ac1)))) (q (q (q (w 0x11439d4143808a 0x5ce0228a58829b 0x35220cec0451945 0x11443c41a3808a) (w 0x89e02285548443 0x245a133c0450fb9 0x11440242b7808a 0xcd602289c485cb)) (q (w 0x1bda1abc0451485 0x1140e3435d808a 0xd8e02288b2838f 0x217201dc0450075) (w 0x11405f43a7808a 0x5ae022816a817f 0x1cba1d6c0451129 0x11416643b7808a))) (q (q (w 0x11602280e8859b 0xe043fa84fd1b71 0x3a632686ff042a 0xb2c1c184c70611) (w 0x42c2b885310fca 0x207c558410b8d6a 0xf1454589571702 0x175c21a810b125a)) (q (w 0x26143f58079115a 0x1524060850b027e 0x13b443086c1068e 0x20fc24286311342) (w 0x1ad4465410b8626 0x14141848339125a 0x1e44c280bf0d1a 0x42c30483b70286))))) (q (q (q (q (w 0x12142c289431322 0x42e6d08313107e 0x11c409a80b7026d 0x4d60d38050816f) (w 0x17210ac901176d 0x273a19cc5490b0a 0x258a1e0c32d0642 0x1df43ea83d591a2)) (q (w 0x24921edc3ed07d6 0x253c1e083e58792 0xc8c1f243e78786 0x253c1f3849f0946) (w 0x19d449d828f0786 0xf6e13d8ac707b6 0x86632b821911a1 0x7561f783ed03a9))) (q (q (w 0x8661f683eb0431 0xf521f3c9bd12c5 0x1ea41f683eb0fa6 0xf52201c2ab07ba) (w 0xf5653d83ed07d6 0x19744b484b112c5 0x258a202ca150c06 0x10144b281151432)) (q (w 0x100c5da8347114a 0xaac32883ed07d6 0x24341ea88350f46 0x25b21eac3c3129e) (w 0x259c022830b1bbe 0x1f4453f882103aa 0xfc41f683eb11a2 0x19441ea86b31276)))) (q (q (q (w 0x24321eac319121a 0xf561ea84038432 0xf544b286b50805 0x29f44de43d592c6) (w 0xfb41f5858512d2 0x10164de89688807 0x193c4b144358fa6 0x10144b1443b8ae2)) (q (w 0x10ec3ea83ed07d6 0x1fcc3e983e6880b 0xfac1e5893b03aa 0x25c21f3c3d507da) (w 0x1b6c5a185f313a6 0x1a143e885491042 0xc2c4b68963137a 0xfb41f583cb008a))) (q (q (w 0x1bcc1ea831907e2 0x1ad44b283e712ce 0x1121eac4050d66 0x25a21e5c30b0796) (w 0xf961f283d587aa 0x1a3a1f3c59f01f1 0x18644b886310806 0x1f4441083f11686)) (q (w 0xfac1f68969137a 0x100e26f8a1a87e3 0x1e840fe8c4d00f2 0x220c135845b08c2) (w 0x25b418586051756 0x1014379896307e2 0x1fca1f8c3d5124a 0xfb41f581d5086a)))))) (q (q (q (q (q (w 0xf9449d83f112ce 0xe3c68e41d592c6 0x116c042857e87cb 0xb9409d846107e3) (w 0x259c4608405990e 0x2a5c4b2814f02aa 0x29c358810111f2 0x258c32b82191432)) (q (w 0xfbc1f683eb1276 0xf5449283c903aa 0x253c15583da83ab 0x29c1ea8925078a) (w 0x7560ea896d12c6 0x24341ea83cd1249 0x42425141d583aa 0x8661a3835b115a))) (q (q (w 0xf5605081650359 0xf6e0ea81031a7d 0x3046158c7d19cd 0x27a21f5c6430c82) (w 0x7d44ec860b06b2 0x3d41db41f58c16 0x162c5e58d4486b3 0xfac4b0863112ae)) (q (w 0x3041b789510ca2 0x7dc09d43b78c8a 0x2b141bf41f79a06 0xff40d6874f14ba) (w 0x7dc45f819702aa 0xedc4aa812111c6 0xfac4b0863119c2 0x3044a881231272)))) (q (q (q (w 0xdbc1e4864506b2 0x7d61f581f519ce 0x2554681812111c5 0x2f2c384858b1b7a) (w 0x180c34a848512ae 0x1b243628a950c96 0x258413d86310246 0xd540f0836f07d6)) (q (w 0x7e421f41f783ea 0x158c15182a7087a 0x20044038a7b1546 0x25445e5843309c2) (w 0x7dc2a489570ca2 0x18c447081f505ea 0x1a46f441f586de 0x225c069802b0846))) (q (q (w 0x29c50789f90df6 0x16c2015c1d50962 0x2eda0fbc8ad020e 0x25ca0fcc0dd1386) (w 0x273a1aac8a7164a 0x270c1ee4359856a 0x1ab403c43b7835a 0xfb6304807887d7)) (q (w 0xb941f7c45b00f1 0x30d40fe8c6509b2 0x136403c43fd8246 0x160461e817c886b) (w 0x10f622d80c08877 0x25da048c1bb0121 0x2ccc06e44518c9e 0x187c2a6809688af))))) (q (q (q (q (w 0x11f62798382812f 0xcdc2e180610581 0x27ac3c687811172 0xc5448842c183aa) (w 0x16340ea83e0862b 0xf8615882b30a52 0xc2c54184cf02d5 0x1e40b58cd08903)) (q (w 0x120c32080988907 0x120618586a10902 0x7f4245c6b90525 0x315420c86a310a2) (w 0x136c2a044c38616 0x52241c16b0906 0x13161858bab1106 0x61e39c81871281))) (q (q (w 0x308c0c3831719c1 0x180c0d2858f032e 0x275410e8c81057a 0x14dc2638a3d03ba) (w 0x18c4262821b10ce 0x93c50386271702 0x1bc22f824d0492 0x8ac26180131592)) (q (w 0x120418584831926 0x7fc0ed8250830f 0xbb44ec81b9052e 0x139417482e7116e) (w 0x324c26181870392 0x113a0c3c30b0906 0x61c43a822105be 0xc2c26184831926)))) (q (q (q (w 0xf04497808e830f 0x1724053828f037e 0x7542b9877b0a66 0x28c14182c0832f) (w 0x45424f8533139e 0x6ac3c180dc834b 0xc140ca41b983aa 0x2fb20cac6b105f2)) (q (w 0x15340308161004e 0x2e424f85b103c6 0x76e0ea84cb0d62 0x18c436e8b031639) (w 0x7fe31982c683bb 0x8762c2805d15f5 0x94620585210ae1 0x1f5c2998af509c1))) (q (q (w 0x1ad41dc861e858f 0x11cc47f42df89c2 0x199c38d84ad07aa 0xb9e0ea85710c3e) (w 0x172c47f84210f85 0x12b460142f983aa 0x444200848f0e16 0x7542b8849f0faa)) (q (w 0x113e0ea8aa6860b 0xcce1998a4f01b9 0x1a3a240c41910a1 0xfc24044838c82) (w 0x1f544d9403f8986 0x66a240c657087e 0x157c541419b8c16 0x12b62ad8334891f))))))) (q (q (q (q (q (q (w 0x1c62261c3470d85 0x1da2262c34d020e 0x16c424f8163014a 0x136e10281d50b92) (w 0x13a66a88a3107c9 0x268a277c37f13ed 0x150227dc58b0e96 0x75455d450b8232)) (q (w 0x2e0ea800a8a1b 0x1c4a28ac1d50e21 0x7543fd452183aa 0x150e0ea87b48a53) (w 0x29822aac1d50f71 0x7543dd455d83aa 0x167e0ea875a8ac3 0x1c2a2dac1d50e0d))) (q (q (w 0x7542d645c183aa 0x170e0ea86d88b5b 0x166a2e2c1d5109d 0x754602459b83aa) (w 0x17860ea8bf68ba7 0x360a2f5c1d51b6d 0x7546df45ed83aa 0xc360ea830c8bdf)) (q (w 0x9f2067c1d5019d 0x754239427d83aa 0x17c60ea869c88e7 0xb722fdc1d50c7d) (w 0x75435242dd83aa 0x23e0ea808e8bfb 0x1c0a09ec1d50279 0x754235463f83aa)))) (q (q (q (w 0x19160ea869688d7 0xbca106c1d50419 0x75411942f383aa 0x19e60ea89fc8467) (w 0x2a206bc1d501ad 0x75456c40a983aa 0x1a360ea8a708d0b 0x177a12ec1d504b9)) (q (w 0x75417f45df83aa 0xd60ea803485ff 0x1d2234bc1d511fd 0x7541da469d83aa) (w 0x2de0ea80b6876b 0x2e320eac7590eb9 0x4c03546a1830a 0x1ae3298c208027))) (q (q (w 0x110a20dc64d0835 0xdb44e544438d66 0x1a8e6d08b208ca7 0x148234dc64f0d35) (w 0xdc414646a58146 0x4c4448428d93fe 0x554412413192ae 0x24dc2e8892c86e3)) (q (w 0x174649989211176 0xdea35fc9c10fbd 0x4040d544938926 0x1b660d3857e8da3) (w 0x22d426381070475 0x315420c855f0a8e 0x151c0d38689126e 0x1b764c083cd0832))))) (q (q (q (q (w 0x131c0d386890475 0x53c2338cce8dc3 0x15244d284b10d22 0x1044c086e10a7e) (w 0xfc00686dd0202 0x107c23884f2801b 0xdcc03383748083 0x1d5c18e85b080cf)) (q (w 0x16e02d89fe863b 0x2da233c84507ad 0x2e2c270801d02ca 0x287c09b80dd140a) (w 0x76083873f0e36 0x1c3a05bcaf712b9 0x132c42441378b6a 0x13ce2eb830b15e6))) (q (q (w 0x9aa36ec30b10cd 0x12c40c046e19a5e 0x162c35f89fa8dd3 0xe8417f87f48d7f) (w 0x1bb612688a885ff 0x47608e855f18a9 0x12c17e842d07e5 0x1e8c40089ff07ba)) (q (w 0x59c019895087e7 0x193c49e40338722 0x1be632789748def 0x682380c1070665) (w 0x14842ef47038c9e 0x41408188d9125e 0x1c6c1ea85c90292 0x11b436945df8ae2)))) (q (q (q (w 0x15c43ea84a90802 0x1e7c0e883a28e0f 0x162c2c4813d0d3a 0x1ef42ae41d1820a) (w 0x102c20084110892 0x744122880114f6 0x4bc1ee8bb70562 0xf544fd81ab020a)) (q (w 0x154c2a887ad13d6 0x2c720e8c4b10f12 0xacc15886070bf6 0x158c13183f28893) (w 0x11244ff87098cba 0x10444e080050f46 0x15ac3de8819035a 0x9142ae859f0b16))) (q (q (w 0x102c200806b08de 0x7443eb880d1082 0x1625885530aa2 0x210467d85fb0ac5) (w 0x2a7c1d141d18fae 0x27fc1ee834f025e 0x7460e887ad13d6 0x58432e874d01b9)) (q (w 0x74c1ed85210c0e 0x206420881d1039e 0x4f42cf87bd0f3e 0x162c2c685890d2e) (w 0x28425885530aa2 0x13720e7c005014a 0x1d420e8c245145a 0x37206fc0f301be)))))) (q (q (q (q (q (w 0x17ea079c3d507b6 0x91431185510aa6 0x23c40688410096 0x74e25880a70556) (w 0xe8e4aa81671271 0x1084224c5b50d2d 0x15ac2318401004e 0x45a26ec3d502c2)) (q (w 0x320c49941178b82 0x15ae1558b808ac7 0x1722385c1fd1979 0x2b92388c6b3020e) (w 0xd941f447138d66 0xc2c64042bf857e 0x1c662af87e886cb 0x4e2391c41300f1))) (q (q (w 0xde0a58545006e 0xb9209cc9f50495 0x5c42be414b88ba 0x87c02b417189c6) (w 0x1e2061c0c3018e 0x2a1421f40c78a0a 0x1f4453f8ba2843f 0x157c02e424b99f6)) (q (w 0x1e40778ac28afb 0x46407b85590a82 0x125e1ad849681ef 0x229a177c2ef070d) (w 0x36543514559938e 0xaac04785328d47 0x69c0c0472b8ca2 0x2e0405386bf132e)))) (q (q (q (w 0x12c41e18949078e 0x21ec4da897d0e5f 0x1acc0a2855f06ce 0x1cce1e289330de6) (w 0x26d44be879b0e5d 0x1cbe2af836710f6 0x9e62d88c6904f1 0x14bc00c8013119d)) (q (w 0x15045c781010232 0x252416a8a09098e 0x1e6c2b8871b0786 0xd9c3aa86950e5e) (w 0x1ccc1e289330abe 0x6605381808027 0x25f4397c5c913ed 0x24cc009898b022a))) (q (q (w 0x2f8a009c733078a 0x107c27047338b82 0x16542f7867906f6 0x22e4012833686f7) (w 0x1ce608a89c10f0a 0x372239dc0a50bc1 0x346c4e347438b0a 0x25f400983c5028a)) (q (w 0x15c438d81488e93 0x4c45883c51266 0xf1c5c08dab12fa 0x6625880188e97) (w 0x1d243a586b3034e 0x36ac4be83c51266 0x8723a4c3c71702 0x2e044ed89f90a92))))) (q (q (q (q (w 0x41c3a4897d078e 0x4c45883c51266 0x177c1e289330d66 0x25f46d58749132e) (w 0x2e0400988b1078a 0x5842d84013878e 0x43c29185ac843b 0x177e30480828b5b)) (q (w 0x355419b815f09b5 0x177c4e944db8f02 0xe344ff474980ba 0x1d362d388c88e97) (w 0x15c424f87e50925 0x125427044938c3e 0xee624883b90356 0x9c030847108f9))) (q (q (w 0x127c33387e5083e 0x26442b883450b62 0x2e447789930856 0x25e447380408173) (w 0x9c24986670c3e 0xe0c2d8849f00c2 0x1061a285710fca 0xd3459281650419)) (q (w 0x25143d689eb0e82 0x1f9c490893911ba 0xd160848b511496 0x1cfc38d87a30419) (w 0xccc3c5878502c6 0x25041a682d51aaa 0x23bc4c989551256 0x1a5a106c109068a)))) (q (q (q (w 0x2cc20f83990f7a 0x15c4333861f0fca 0x4e00989a0868b 0x22d21c1c64f1ac1) (w 0x27344c8439990a6 0x280c5b081ac8857 0x15c45d0871b0512 0xf4c20b44718d62)) (q (w 0x16e220bcd5507a7 0x12440d58495093a 0x1ce42f0447d8de6 0x2274103805b0f46) (w 0x81a248c39105aa 0x1eb43c6871d082e 0x125608a8a6e840f 0x24b408a841705e5))) (q (q (w 0x23cc4ce89771286 0x1e342b7879312ae 0x45452544178a66 0x43c0898520893b) (w 0xd140ed82890cf2 0xa245d084528513 0xf4c4d144538ae2 0x1e4c35387a30c3a)) (q (w 0x1ce60c485b98ade 0x1cfe0e081bf0521 0x29a23a0ccf513cd 0x2484559828900ca) (w 0x36cc2b88ba1125a 0x1ac4265856f108a 0x1e040ed842a80cb 0xc3c6d98065022a)))))))) (q (q (q (q (q (q (q (w 0x15c42b7871b108a 0x19602884cb0d62 0x14020edcc230e81 0x24b449088bb0b1a) (w 0x5a435a86f319b2 0x248406b88ba8513 0xa1449788d9125a 0x308c0b485b1022a)) (q (w 0xe440ac874e8e83 0xe4435a80e88ea3 0x267449689a51342 0x3a23adc95711e6) (w 0x4542d840e98722 0x2e54499475d8d6a 0x1da649389211176 0x27044f58801058d))) (q (q (w 0x12cc4f6809b0ef3 0x126e24d84e08f07 0x221223ac475105d 0x1e3e37986b50f06) (w 0x126e292852b0935 0x1f543cac5ad0cf1 0x2e14383861f0f33 0x22143b884b30936)) (q (w 0x1e7e08a88d9125e 0x444998ad30a81 0x250c48d89488f43 0x4540c381688f6b) (w 0xa0401847b98202 0x1eee1bf80308503 0x5fa3dec4730e1d 0x1b5c07b84410a12)))) (q (q (q (w 0xe2407bc1b30a82 0x14742c385fa82ff 0x12ec40688411716 0x6ce1558897011e) (w 0xfce25883f30cb9 0xfcc44e86790f65 0x1e8c021838d0716 0x1d4c4e085891546)) (q (w 0x1bcc54f85bd0d22 0x110625881670632 0x142618c80030061 0x15560eb85870aa9) (w 0x147411586310889 0x27c41c6838b0516 0x2a8c3bd87a30086 0xaac18c87531382))) (q (q (w 0x12a42ca82448fa3 0x1a3609e868c8953 0x1f76254834f0e2a 0x8f611e85150ee5) (w 0x27ac3ea85491051 0x1dce29985710c3e 0x138c09d8d0311b5 0x151462a85410826)) (q (w 0x340c1f882e48fbf 0x193c41a83f287e3 0x111c3eb84648fc7 0x302c155812d011e) (w 0x193c25888dd128a 0x17842548678825b 0x1a9c2d880a51002 0x1912249c49f0926))))) (q (q (q (q (w 0xac415980a1014a 0x1fae32782f3093e 0x1d2e3d1874b0fc5 0x1b7216bc2d70bf9) (w 0xc2c33684df14f2 0x1b7608a84928cdb 0x5d42bf814b0869 0x5d625987728297)) (q (w 0x173221acd950e55 0x2c72259c4771612 0x240a3f9c5e50bce 0x217a0e1c1c31b9a) (w 0x1e8c0aa838f063a 0x53c22b431d8d4e 0x14c06e47fb8456 0x207e6058030900b))) (q (q (w 0x2e0405382ab011d 0x209608881aa9047 0x1a5430d85d70579 0x8c61188a170c72) (w 0xaf62d8814f1319 0x16c230dc1bf0cd5 0x148231cc49f0e76 0x18e631c8111021a)) (q (w 0x221c04d84cd0f2d 0x15c43ea893d1292 0x1336053872a8137 0x251446e8c0b0e55) (w 0x29c0c489808e77 0x237416b893c8f2f 0x1c4c298849f0b62 0x35ac50142d7830a)))) (q (q (q (w 0x36cc22447139322 0x2cc265809f083e 0x211c2b887e514d2 0x2ce30f86670a6a) (w 0x6c21b8c38f06e1 0x6c64a08c231a46 0x59c2f889930e1d 0x107e2c48560871f)) (q (w 0x10d218ac2b50629 0x4ca21ac99d11e6 0x28ac52e83f50a72 0xe443d187a50f22) (w 0x8c16c823c8893 0x70413f825700c6 0xdc4297872707ca 0x14cc38e85710e36))) (q (q (w 0xdc62db8bb684ff 0x14be0a785810745 0x1d5c06a82d108d5 0x137429640d58b62) (w 0x369c464446b8962 0x16de1a38bb68a73 0x12fe25f82b516d9 0x28415982b10c89)) (q (w 0x2d24493475785e6 0x5ca41dc92b1266 0x270c4f0417388b6 0xf461e8874e907b) (w 0x162c429854904f1 0x127c06c85fc9087 0x50c40b40d98a62 0x212635480788bfb)))))) (q (q (q (q (q (w 0x9c412f86e308f6 0x182c1648c8b04da 0x2acc619425f8c12 0x273c3d186b31382) (w 0x97c364834707ba 0x97e14f82c5079a 0x16c42de86b31259 0x190428281a30202)) (q (w 0x308c6e086e31982 0xe020d1c5850286 0x1b941888389056e 0x2ba0d1c3470346) (w 0xa74315811d00ea 0x90c321836b0bea 0xf340d181e119e2 0x1d63058609156e))) (q (q (w 0xd1c03a825b1701 0x180c12f8ab70d8a 0x11ec540826680eb 0x19042f986270c52) (w 0x1aac35480790d3e 0x1d6305860900ea 0x1974158854b0bf5 0x187c1228409163a)) (q (w 0x287420b88990352 0x2adc13d83cd07c6 0x1ac435388351002 0x2e0454c8302815f) (w 0x1d40b486b1015e 0x183c3658ab70c06 0x221418a892c80eb 0x1acc36981f68347)))) (q (q (q (w 0x18ac61183570346 0xd1c2c2847b0b56 0x29ec25a41a38c82 0x1e8c44289270ee2) (w 0x7861c08bb70d66 0x205c2438d110345 0x2adc1e681e10712 0x2320d1c641068e)) (q (w 0x15040a78c2301fa 0x355c3348341076e 0x2a6419f83cf0c5a 0x1e420381a31702) (w 0xd1c12f86d70d3e 0x1b0435486ab0d92 0x2374235408d80ea 0x22640d482d70602))) (q (q (w 0xf8c50e861f0ee2 0xc3c1e684170e82 0x1f544238a991376 0x14d44e788010e36) (w 0x5a435886a70ae2 0x1d43648347011a 0x20d203acab70c1e 0xa6c442892704e6)) (q (w 0x223c3e1888a811b 0x20d432e82b50e52 0x10fc5e740fd8d4e 0x210441a8a5514f6) (w 0x2e0454c862d1012 0x3f4359808d079a 0x68e301869f080e 0x3f404d85230ca5))))) (q (q (q (q (w 0x68a07ec6b10c3e 0x19120d1c6c50d52 0x2941e6808d0d66 0x11340b38a3f0142) (w 0x223c44588931102 0xacc1588729110e 0xd1c5b684bf1532 0x180c07e81690346)) (q (w 0x249c5598a86811b 0x33ec44541a3910a 0xd643ea8729111e 0x68c3598571139e) (w 0xd7c34f840716ae 0x16b42b041a3868e 0x222c440846f153e 0x152c2a6809b111e))) (q (q (w 0x1794400871b0faa 0x1a9c2b8861f06b2 0x68c0b486b101fa 0x1b2436083470d52) (w 0x2adc03a8a51011a 0x23c420885480eb 0x23cc4ce89771122 0x2e0454c862d084a)) (q (w 0x10ac0fb408d956e 0x157c07ec61f0137 0x2bc00881690d66 0x1b2c55b860f079a) (w 0x1d42a48603011a 0x1acc1e68010815f 0x2340578a510c3e 0x1d42a48ab70c06)))) (q (q (q (w 0x295439f808e815f 0xa41c485fc8347 0x20345dc842b0262 0x23431685e50346) (w 0xa655b8b811532 0x3f600886b301f9 0x157c0608029079a 0x1d42a48ab70ab6)) (q (w 0x10ac59d88908053 0x15c430f871b12ee 0x18b42f281a28263 0x2e0454c808d101a) (w 0xd7c5288a131772 0x1ac400881690052 0x152405781310d66 0x682014cab700ea))) (q (q (w 0x19744c3883504e6 0x2adc5c08a990306 0x26941c8894a80eb 0x250c4bb842b1122) (w 0x27d4291819e815f 0x1b4c04b87d50342 0x25e35885710c3e 0x1dc449586bf1241)) (q (w 0x20a44fa4183926e 0x1b4c38d87d50342 0x4bc250419f8ae2 0x13dc00382330282) (w 0x2ee41228477085a 0x68c4068841151e 0x2a6403a862d0bca 0x2bc0b4819f1702))))))) (q (q (q (q (q (q (w 0x1acc0c183cd156e 0x2bc04b8169033e 0x23203acab70052 0x4c43598011079a) (w 0x23603a8ab70a92 0x2e0454c862d0345 0x4404685e5079a 0x4c45dc86b3101a)) (q (w 0xa405780750a92 0x16140bf4029956e 0x1d608088c3114e 0xc74278827910b2) (w 0x12c449e8899123e 0x6ca046c4d50d66 0xd441a78715027a 0x6ea04bc2ab076e))) (q (q (w 0x21c645826f0286 0x229c12a80970126 0x25e447388991ac2 0x129c36584b1096e) (w 0x2e0426a860b0c12 0x322a04bc0290c1e 0x24c61780870286 0x25f411a886d1536)) (q (w 0xaac49e88991ac2 0x2e0430484a70962 0xf340918d2b012e 0x323461584970c16) (w 0x662043c029011a 0x16fc04bc735105a 0x21041a8834f0f46 0x21b404783b71382)))) (q (q (q (w 0x2e046ca8b2b0556 0x35cc4568255079a 0x182c3018c2b092e 0x25dc4ce88f31286) (w 0x8c3ab40af8856 0x1acc3f5813194d2 0x12ac057817f925a 0x23cc4ce89771322)) (q (w 0xd12043c0871286 0x1cec28082290b96 0x2be35885710e36 0x2e041e684b100c9) (w 0x211c18784d5015e 0x2be0b486b10a6a 0x1c4c11487bb082d 0x250c4bb89910856))) (q (q (w 0x15c438d8ba1015e 0x21e04381690d62 0x50c56d8d0b1ac1 0xaac0608c0d1186) (w 0x182426a84b1127a 0x2e0435c85490c16 0x25c28e4183879a 0x1e8c1168351069e)) (q (w 0x270443683b71546 0x27ec25582ab0ea6 0x25dc4c8842b115a 0x36544a188f3133a) (w 0xf345c08183012f 0x2c320c1c0870abe 0x26c35984d509e2 0x26e0088adf0d66))))) (q (q (q (q (w 0x21c2a4855f0306 0x1ac405984d48307 0x2e0439d84350167 0x43c1878011079a) (w 0x2e442381150226 0x60c0b486b10a6a 0x2e2a043c0870a92 0x40c34e85b50d2e)) (q (w 0x28c4e08a1f153e 0xedc3d187ab013e 0x24f44738899114e 0x12ec15589f112f2) (w 0xf345c081038962 0xeda0c1c49709aa 0xf345c08d950556 0x1b241a381830856))) (q (q (w 0x1aa436b807908d2 0x32320c1c0870d82 0x2943ab408d811a 0x25dc0bf8990833f) (w 0x5fe4a188f3133a 0x2360148183011a 0x2a6c252822d0aa9 0x13242c386928307)) (q (w 0x60c1c687150ac2 0x229c0818351069e 0x25e449e88e71132 0x12c425b84bb0556) (w 0x2e0404b854909aa 0x26c046855f079a 0x23604685490abe 0x1b24057835b1159)))) (q (q (q (w 0xf345c088e50212 0x5a435885710e36 0x15240598b98812f 0x2394089810f012e) (w 0x1c6c1e68b810e76 0x14d4423830f0ae2 0x250a04bc1690d62 0x1b0405786950102)) (q (w 0x5a43588535108e 0x45405c4081812e 0x25c04085490022 0x21c04681690d62) (w 0x228400282108103 0x21e053894511ba 0x151435483410d89 0x1f4c20584070d3e))) (q (q (w 0x1e2404382290ea6 0x29c24b85190d96 0x4bc11a8094810f 0x13fc12d82ab03a6) (w 0x264c61488ab04aa 0x29c043894111de 0x125c6158c7d0d96 0x261c38a841e810f)) (q (w 0x154c2a88351069e 0x13fc12d82ab04aa 0x25e447388a71ac2 0x30ac63e808712ea) (w 0x1eb44f84087892e 0x2ee2046c43f0fae 0x270450f88e50d3a 0x1e8c3d5809f0146)))))) (q (q (q (q (q (w 0x229c15589f1076e 0x11a404688e71132 0x1aa434f8079080e 0x180c36486c1068e) (w 0x125c36b80870bca 0x111c5788d76810f 0x1a8c51f82ab0c86 0x25dc4c8842b1ae6)) (q (w 0x2e040438d951286 0x21e63e8c2b079a 0xf6c14588310331 0x29c04f88e7114e) (w 0xbf413181a31816 0x27c44f08a8f0bca 0x30423482ab09fe 0x29544f58aa311ca))) (q (q (w 0x2ee440688070f5a 0x235a046c55f0a92 0x28fc1558d770c82 0x10ac6ca80c10d46) (w 0x2344a189771322 0xc6404383cd1702 0x22642298470810f 0x147c21f8db312ea)) (q (w 0xc3c3ea861f0a46 0x43c0898535108e 0x1ac42b8871b11ca 0x5a4358843502d2) (w 0x2282043c0870062 0x2b9c080810701ee 0x161467a84dd01ba 0x15c4369871b0faa)))) (q (q (q (w 0x25044908adf0d66 0x167204bc94511ba 0x6a404dc7fd0e0e 0x1b4c3f5863909ee) (w 0x1acc47789930c3e 0x1a84559816302ce 0x134416c80de815f 0x1a742da80f3113a)) (q (w 0x73c2c486970ac2 0x154405080a503a2 0x158a002c553000a 0x28fc45d844d0286) (w 0x320c57540b38f12 0x1f4c11988bb0842 0x16142c385890b1a 0x37e54f85bd0ea6))) (q (q (w 0x17dc46d82410539 0x40408b8545019a 0x24c05080a501be 0x47415b82b90166) (w 0x2364002889f0e32 0x3ce30585190d66 0x24cc56a824304cd 0x36cc5d1829d0eae)) (q (w 0x151431884c70bee 0x40414f85970a82 0x211c2c28093014a 0x247c1ef88351742) (w 0x15c429a86d314d2 0x182c30180f30d4e 0x20d435986a681e7 0xea2084c7f3125e))))) (q (q (q (q (w 0x1e8426385f31766 0x18c451585410a8a 0x10cc35988010202 0x3cc30f8bb90d22) (w 0x2e7a079c1090c06 0xe242c2810101ee 0x216436987eb118e 0x23bc49586b3063a)) (q (w 0x25c057810901e6 0x1b5c04386cb0c16 0x16141c4881681e7 0x344c369838106be) (w 0x21c49080970d66 0x15040668506812f 0x44e28c8101022e 0x29408980df0d21))) (q (q (w 0xadc09480b30142 0x1b043558519008e 0x37e35988d91256 0x1eb458f8b05176d) (w 0x2ee444b880d0126 0x227c1af80050c82 0xda468982bb0446 0x1acc49588d901be)) (q (w 0x1e436483470a32 0x42436b86c10d52 0x1d5c34e8112800b 0x28405284c71b66) (w 0x211c08081ad0a82 0x14d430f85b10e36 0x2bc08480050ae2 0x1aa403c8469012e)))) (q (q (q (w 0x3cc36486c1068e 0x20404386d70d96 0x1d42d840058052 0xc7427888590da6) (w 0x24f444c89270d66 0x204043800512ea 0x21c0bf83cf0052 0x157c07e40058102)) (q (w 0x20404380050a92 0x24842358780800b 0x29a2014c8dd1282 0x23640d782131662) (w 0x2e843f2871b1256 0x1e0203ac6b10ae2 0x20040148075015e 0x15c43ea871b0d4e))) (q (q (w 0x1ac430f854d0a96 0x19603289748053 0xc3c032802902fd 0x5a43588535108e) (w 0x1b2c0408087000a 0xe442248042800b 0xa649e89810342 0x2e02032c4d50962)) (q (w 0xe441e680431a9e 0x250c4bb8991134a 0x20615983dc80eb 0x91440683cd1045) (w 0x23744a0894d0b16 0xabc35f4087928a 0x2704481874a812f 0x2e0415582291446))))))))) (q (q (q (q (q (q (q (q (w 0x108c2f740af879a 0xaac31f843f091a 0x287c12283cd1702 0x10c3d187ab14f6) (w 0x23bc4c9899b0722 0x25d2043c087015e 0x1d403280870052 0x260416a83f48053)) (q (w 0x14cc258871d127a 0x19664684d50d66 0x253449086b310ad 0x4c42d840879282) (w 0x240c49b8ccf0d66 0x28ac0de40af9336 0x40400888010a82 0x8e442c8169048a))) (q (q (w 0x37e0b389dd0b16 0x444079c349071d 0x1fac1c082b30562 0x24ac359885905e6) (w 0x2bc1c880df11de 0x37a057c0870212 0x2bc4ba89810722 0xa40bf8065010e)) (q (w 0x12c449e4029800a 0x40c30184c280cb 0x2e042af8389062e 0xf3402e83130c62) (w 0x12dc276800f0132 0x230c4ef803a815f 0x14042c2858d04ea 0x12c4057816901bf)))) (q (q (q (w 0x13b45bb84d500ca 0xe2441e8228815f 0x3c1e683131702 0xc3e889a081fb) (w 0x26744bb89910452 0x40e18c894311e6 0x2b9c12285850625 0x1e240d188bd101a)) (q (w 0x25144a08c0b0556 0x5a43e982508227 0x3f43a9871b112e 0xf345c08229014e) (w 0x23402e40fd82ce 0x3f406f408d801e 0x366a06fc4ed16ee 0x29c4e086a70936))) (q (q (w 0x37c47789750e96 0x44c155808d02d2 0xf345c08103015e 0x236276831916ee) (w 0x157c1c489ab114d 0x2be007805d0626 0x2bc06fc75d02d1 0x135403281670962)) (q (w 0x3c2be40af991a 0x26ac45680df01fb 0x10ac496810b0712 0x7441340df81e2) (w 0x15242eb8619069a 0x17443f86311142 0x2514007809901fa 0x24f4226892111ba))))) (q (q (q (q (w 0x2942da40999282 0x87436982f90142 0x45416f86b5093e 0x24844a4809902d2) (w 0x251446e8941127a 0xbdc49781d48133 0x82c19281c104ae 0x27fc5db837706ea)) (q (w 0x1a4440687ad0e3a 0x15241c4861f1772 0x1464007805d0626 0x14ac53d8aea8207) (w 0x2ee434886b51002 0x161402e85490c3e 0x59c08181690a02 0x1f3c43b41038132))) (q (q (w 0xc4c45585490712 0x42e00780fd00ba 0x44e66c82850fd5 0x264c4ba892b0216) (w 0x2bc04c810311de 0x23604680f101be 0xe4402181590f49 0x135403284b11302)) (q (w 0x23b41fb8b808133 0x252444e803d0616 0x21ac5fc839f047e 0x2aac52e804307aa) (w 0x79c3d68a5513d6 0x1dbc40688011006 0x1d7c3d982450f8a 0x24f442b858b0002)))) (q (q (q (w 0xc644a288dd129a 0x26bc2a98696807b 0x8e434885bd116a 0x2be0b38101023e) (w 0x61c28480971369 0xc643dd86b7015e 0x288a04bc51902ce 0x126a057c3cd0ad6)) (q (w 0x25c2208169055e 0x26044d789030f76 0xf601e8167015e 0x1084216841b0ae9) (w 0x37204bc7c90b3e 0x1494052855d0be2 0x25c3af82c70a9a 0x2ee412284a90b22))) (q (q (w 0x29ec3538aa3143e 0x1ea43d587ad1382 0x266c1c880430f46 0x2504477899312ea) (w 0xc6403a8099007a 0x268a01ec029011a 0x1ee41928a35144e 0xe440b38053153e)) (q (w 0x26040d0862f1302 0x323426a80650962 0x2061a5808080eb 0x206c0eb882b04c1) (w 0x5845fc85d30b6a 0x2be05288248133 0x2643da87b90b79 0x29741ea8081015e)))))) (q (q (q (q (q (w 0x1eb44f58a2b1546 0x203440088071006 0x24f4490858b048a 0x2664a288dd129a) (w 0x1c7c0b481871265 0x4041c889dd0b16 0x59c1988937124e 0x13ec192823881bf)) (q (w 0x93451c410390ae 0x105403c84e51926 0x42e18580f50d7a 0x1a2411d8c1108c5) (w 0x1f4c5c0800d0216 0x247c3a985490eee 0x40c0b38a9f0d22 0x131c203824a8217))) (q (q (w 0x22d42af85410a8a 0x4043dc8107136a 0x1faa085c1030216 0x42c0b4898f022a) (w 0x26040818903135e 0x1d404c80df0206 0x13941764099811a 0x324c12688f10396)) (q (w 0x61c01f86bd00f2 0x20e206fc30b01ea 0x10bc3d880a5005e 0xc8c119838f0842) (w 0xe444d188770692 0x1ec42f08560805f 0x1ea44e08aa3015e 0xbe5dc802f0f46)))) (q (q (q (w 0x27ac4d180af01e5 0x2014017880d0f5a 0xac45de85950b22 0x265c31988730566) (w 0x1fac3bb8b8101be 0x25041c8899311de 0x17dc360402f8a32 0x1a5411580ab053a)) (q (w 0xa7c1b88a0d11e2 0x223c192832b09ca 0x15042a288731702 0xc345f580e918aa) (w 0x2e7c4cb855f0c66 0x23bc01781010f72 0x25041c8892b1326 0x25d44cd892b0226))) (q (q (w 0x2644a088ef1326 0xf4014808d00ea 0x2a7c029891e805f 0x268c50583f480a7) (w 0x268407483250656 0x269449680530f72 0x23cc4ce89910856 0x23401e802f1286)) (q (w 0x180c2b6402f8052 0xe4434386ff1346 0x20344f58152807b 0x172029c80114f6) (w 0x2b3a03ac4830182 0x355c2d4408d83fa 0x210412a8bb90cba 0x228404781d3101a))))) (q (q (q (q (w 0x19a4605812d0556 0x251436583cd1702 0x183c032893d11ba 0x15240918b968133) (w 0x10045dc8245088e 0xaac04787d7101a 0x23744a283cd1702 0x24f404c894d103e)) (q (w 0x1a0204cc02f00ca 0x197420385490c06 0x2034420843f1772 0x302c155808f0fae) (w 0x23744a283cd1702 0x23c42040df927a 0x37a079c2ab1332 0x266032809906be))) (q (q (w 0x5a4358873b0061 0x4b401840998132 0x68a06fc93d0616 0x2e044068c0b0556) (w 0x1d242a483cd0096 0x3ca081c93d128a 0x25341e68b811816 0x26406f89490206)) (q (w 0xbc4a288dd00ca 0x101c2a48c9e8133 0x1f5c406843f1772 0x3ce2308c4681bf) (w 0x30435c86411a19 0x7340798d2e8207 0x40c09181211856 0x3ce304860b0106)))) (q (q (q (w 0x27ac0d682ab0519 0x12c406f87ad14aa 0xf345c080a70132 0x5404286e881bf) (w 0x30ac2678a8104d6 0x182c08180f30106 0x2e0405380df0c12 0xbc200ac02f079a)) (q (w 0x15241a381e9199a 0xaac27f825b0efe 0x12c40c083cd1702 0xf345c080a70c06) (w 0x21600a835f005e 0xcfa06fc55b1525 0x12c40c085f90a6e 0x29c00a835f010a))) (q (q (w 0x5601783cd1702 0x2102042cbd30b01 0x123432e89af0346 0xc4085c0a70556) (w 0x1572089c6030962 0x11b422c84f70f8e 0x10045dc82450842 0x1f5c4068059087e)) (q (w 0x179427181a31b2e 0x29c155810b0dd2 0x23425883cd1702 0x5404c85670226) (w 0x1b4208ec02f0c1e 0x15243eb854113d6 0x47e25886fb0816 0x44e00a81130131))))))) (q (q (q (q (q (q (w 0x12c20385490d01 0x68c3eb880d087e 0x12c4155810b0bca 0xd7c5098b81014e) (w 0x26400a811d0226 0x29c34d85c8802b 0x15c43ea83cd1702 0x5600a81690d62)) (q (w 0x20c5408c2b1ac1 0x182430580f30206 0x19041b18c1e8207 0x311c3318d611aae) (w 0x44e5ef84610b02 0x476090843d1879 0x11840898bab04d5 0x2345ef811d11d2))) (q (q (w 0x156c65041138206 0x40e08181130106 0x44e2ee866f1bb1 0x3352096c5850276) (w 0x13fa097c14f07e2 0x17745c085ef0976 0xf3429081170d3a 0x18c011866f05b2)) (q (w 0x6b41bb80dd06ea 0x1824631812d025e 0x239c4bc83190c06 0x1a9c3c889c10a32) (w 0x2a8c3d28a5d0f46 0x26041c880430f52 0xd0c36341178206 0x104c64386950bfe)))) (q (q (q (w 0x161409685dd0ab6 0x44a096c1031302 0x4746cb8d031872 0x297408b808d025a) (w 0x1e8c3d287910d4e 0x40c4c083910086 0x1b9c3238d608207 0x19dc3d741138e62)) (q (w 0x1e8c3c88bf5065e 0x3e408983890086 0x8d41af8bab0106 0x182406f411792fa) (w 0xd7c1e68b81022e 0x164434c8684822f 0x28d42ed841b14e6 0x284c52e8aa30c06))) (q (q (w 0x10c5c087a50f52 0x26041c8830d0c66 0x40c1af897d022e 0x3582081c8e712f2) (w 0x13ac64186211756 0x1b9c36f86ab12be 0x26042d385cf0dca 0x10c1c48391185e)) (q (w 0x5a435886a70f46 0x26401780150206 0x40e0938748802b 0x45e1fc83fb0959) (w 0x4760d382af0dd1 0x313403c84df0de1 0x1d246cb81fd10a2 0x9ac22d846102d6))))) (q (q (q (q (w 0xc2c5d586051106 0x13b40418862824f 0xf345c087490a92 0x21842c280c8825b) (w 0x4b41fc860911fa 0x49c27683cd1702 0x68c40682c68193 0x12c4155810b0bca)) (q (w 0x5a41e68b81014e 0x26400a811d0192 0x30bc25240c9805e 0xc5a08ec5850b4e) (w 0xe243188bdf0c06 0x9d4189868f1ac2 0x15245c082ab023a 0x13b43a48b77079a))) (q (q (w 0x79c03389be823b 0x171440987cb05f6 0x16542c885eb0a86 0x287c51a85db0f62) (w 0x1e445558a5d1546 0x1e8c3d287a90f56 0xe4457180e90086 0x25e4473811d1302)) (q (w 0x5409380c912fa 0x5601785670132 0x15c43ea869b093d 0x126c3bc81aa8133) (w 0x53c56083748193 0xb0c2bf82cb0d2a 0x19e4154411d85da 0x57c0d485e1089e)))) (q (q (q (w 0xdd2096c0a1014a 0x1d3c44e879305ee 0x1a4406e81f90cf2 0x138c68188f4825f) (w 0x55429c88c90e9a 0x11a44dc4131829e 0x1c5428e80c11062 0xd1c1a783510d92)) (q (w 0x4c443683b7045a 0x210436588f3011a 0x2e044ce82ab0346 0x2c2098c60f079a) (w 0x3cc2df84cf0c62 0x210409886030c12 0x2e044ce82ab0346 0x41409b4131879a))) (q (q (w 0xd441c6816302be 0x1d844368095069e 0x4c44d0823513c6 0x19a46ca82ab115a) (w 0x267447983cd1702 0x232420289a08263 0x1c9c33a8101029e 0x36541558d9b035a)) (q (w 0x27044e883cd1702 0x26941c880430f46 0x25dc4a1802f0262 0x13340184131802a) (w 0x23cc09881690d62 0x4c600a8977133a 0x2ba42238585136d 0x2aac52e81e71686)))))) (q (q (q (q (q (w 0x1d7c3d187a50f8a 0x26941c880e90086 0x250c18c85190206 0x49c4d0899d11e6) (w 0xe24304835c826f 0x8d410c876110c2 0xf345c08d950556 0x54e09389a109da)) (q (w 0x17142cd82fb1af1 0x56627e84af0956 0x5641e689991701 0x29745518ae90bb6) (w 0x1e8c3d287a90f22 0x26940c683910086 0x268409b816902a6 0x26744a18567024e))) (q (q (w 0xbc00a813112ee 0x10e06c85b0802b 0x1c6c16a811509b5 0x36629a87170ae2) (w 0x4c64d385b91369 0x1a9c41a87090fe9 0x7a42638488826f 0x321c2ff853f0202)) (q (w 0x37020a9c6090826 0x190c362822515ce 0x1e405886a90b9e 0xa64026826682b3) (w 0x5f40c9818b11be 0x2b543158c3d188e 0x116c58988170dda 0xd7c0a981590c82)))) (q (q (q (w 0x133c0ac404d8bae 0x138c22e88de82b3 0x20ba0b0c19d0b02 0x1c3c3b382cf0692) (w 0x28408684730b82 0x5840a781ad0b62 0x21a4565815901f2 0x4dc14f82b1009a)) (q (w 0x1c5c5c08081015e 0x161444387a30e36 0x1a9c2b885350e76 0x1acc2a486d30ee6) (w 0x24f44908adf00ca 0xbc00a894511ba 0xad4139874a809b 0x1b140c88dc082b3))) (q (q (w 0x19cc26c85170c86 0x1e405886a90b9e 0x66c15b41618106 0x2b5461e8c47039a) (w 0x584320845b0dda 0xd7c35980110106 0x71c32186ec82d7 0x17fc0f986ab17b2)) (q (w 0x5ac30484130d82 0x1acc008835f079e 0x133c565816082d7 0x3745ea89bc82fb) (w 0x2a6c4e08a7b0c2a 0xd4a0bfc74b10e6 0xb4444e8721027a 0x55427481f90d22))))) (q (q (q (q (w 0xb6428a41838566 0x9dc1f280a503ae 0x1e8c4e08791035a 0x17dc364834707b2) (w 0x236c02c80ab053a 0x4042a0854509c6 0x5540bf82b30306 0xe241df82691176)) (q (w 0x95415c86470dce 0x11a451982b70116 0x21a4565808301f2 0x564442892f1a26) (w 0x5ac0be893311b2 0x1d2a045c6b30022 0x2e0415580a71752 0x5ac0be89330116))) (q (q (w 0x249c46c8011191a 0x66c697408b8d66 0x340c6418439039a 0x183c13f88bb0fbe) (w 0x2ae0088a3306be 0xe241df850f01a9 0x309407c86470dce 0x5f46898acb1266)) (q (w 0x2e042c28a330156 0x1d2c266852d0566 0x249c49788d90022 0x2ae04586a71002) (w 0x63c2ad81730181 0x19f43418695098e 0x5f206ac5d706be 0x6b20b5c4cf0182)))) (q (q (q (w 0x1c6c05787570bc2 0x134c6d941738ae2 0x1ff40b987d90012 0x14b427b859d0ff2) (w 0x3e42348109138e 0x1b2c2b38acb0106 0xc7435388010a32 0x14d442382d501aa)) (q (w 0x3e41df81128013 0x44e6898acb1ac2 0x58c051838d0c89 0x204221872b0f5e) (w 0x44a0bec6a70f46 0x169c0be8b81077a 0x25e447388c312fa 0xb5406a816b0012))) (q (q (w 0x14d442380ab063a 0xbc00a804d0116 0x19ec2eb84b28013 0x148c28d85b1025a) (w 0x1aa436f8447137a 0x16146128b350d2a 0x2642968b5b0fd2 0x17c64680cb0a96)) (q (w 0x24bc49088d90022 0x1a9c41a8801124e 0x14d442385710faa 0x22f2026c1690d62) (w 0x16141da872d0e4a 0x14b45ad87e9110e 0x237449e80bd0f06 0x53c3538801128a)))))))) (q (q (q (q (q (w 0x5a435880410a92 0x25e40be81ee8117 0x148406c8767060e 0x81401283490b82) (w 0x1254180815f037e 0x1e04030808b05aa 0x211c02681151172 0x15c429a871b0e2e)) (q (w 0xbc00481690d62 0x26a004c6cb002a 0x14b43ab817309ee 0x1a9c4008109138e) (w 0x15c438d80af063a 0x10e46ed81cc809b 0x63c2a08b8f0a22 0xfb4332408b89b2))) (q (q (w 0x380c22b408b8116 0xb940e6814f015a 0x60c45d813b0296 0xa7c158810101d6) (w 0x17cc6f985450a7e 0x116c33286030bea 0x22c1fc83ff08d2 0xe4400888d9125e)) (q (w 0x22141af8921126e 0x23640088c8d02b2 0x1a04dc921124e 0x18ec296842d0b22) (w 0x1c14029802b1216 0x1464053810b0556 0x130404840078722 0x15fc59180570276)))) (q (q (q (w 0x150404980e70232 0x368c6cb84e30dd2 0x15fc27188da80af 0x174409d809d0296) (w 0x2b2c689886900ae 0x22140038b810136 0x4449b8c8d02b2 0xbc493892111b2)) (q (w 0x3152003c0150012 0x53c51485b10202 0x22f42c2815307e2 0x2b7c33885490a5a) (w 0x1a9c4008567129a 0x246359835f0bae 0x4042f985570601 0x2042049c5410a7e))) (q (q (w 0x15240608b8b08b6 0x1a0c34a84c70126 0x1a9c40082d50cfa 0x175c3598535108e) (w 0x24449e409386be 0x10b430340918126 0x206402b89490d0e 0x344c43480971596)) (q (w 0x2042968b810b22 0x1cec44384a90a92 0x25144a68adf00ca 0x20d440087a30ace) (w 0x2442b887d50d4e 0x5d401780150012 0x13202bc0070d66 0x183c08487391206))))) (q (q (q (q (w 0x4c2048c6b30ace 0x1e8c266804d007a 0x42425886b30d4e 0x23ec3db8902809b) (w 0x132049c1c1038a 0x2444e380930a92 0x1c359856700ae 0x13601780150012)) (q (w 0xd242af86850079 0x18744d18591114e 0x260426287390c5e 0x1344bc893d11ce) (w 0x1c35986a70f46 0x12a43ca40078012 0x24dc02f8c8d0926 0x249c497892111b2))) (q (q (w 0x15c43ea86a71002 0x10c5dd8678807b 0x19433884a9026e 0x20044a288dd129a) (w 0x362021c1150d4e 0x1c5c0218495037e 0x1ac408a80410a6a 0x297c01280a88083)) (q (w 0x12543cb815f0722 0x10449e88e71302 0xf445c878100c2 0x15c429a871b0e2e) (w 0x159c00381690d62 0x1e0048015005e 0x39c2de85850971 0xcd4591814f1452)))) (q (w 0x4042f9820f0c1a 0x159c541881d0db6 0x1a42026c045034e 0x15e5918107029e) (w 0x15242af80c11142 0x3b40d38065009a 0x9b 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,7084112739684938604602),(1,34458333872119706083049519),(2,76472601735834823419609153),(3,7084387457064460099649),(4,76471642478082359760265281),(5,1805962143481282566),(6,76170259573439080132739186),(7,121510666362994),(8,119309226369078),(9,15705055338),(10,864793395318341697),(11,98967590600851),(12,8080619720686181146671),(14,8701401337294232517352080477011993),(15,9297861635168583147537),(16,118759403757682),(20,8043645209528119443521),(21,31737881829598366999633954),(22,3407841001077535926276414782881841),(23,981890284366184513),(24,1499182),(25,475406758113063066833990950971),(26,309520677081077324461300375586),(27,576945348234175100076168495248),(28,534852967607865303783185719431),(29,1139509673315336306),(30,623978001565590066871738753078),(31,129207045775474),(32,41874454680170587281919364216847343671),(33,2810147084704191937121799798356815331893657655),(34,8338914727845095194738),(35,8560262133286075433112),(36,963853890590875737),(37,193520556769359),(38,66196621561622236322603066),(39,8043645193033095839758),(40,14362787926),(41,106695673542765265587658766),(42,4381495708741934918596408827347078),(43,542281213376128296206140366873),(45,34759015660898587941142554),(46,139102986633330),(50,102261091606586),(51,1414163272303001611),(53,12322906976431257542670),(54,8670960626972396986483),(58,1139539913106710642),(59,9335110967620351402099),(60,14228750536),(61,1139531665628430507),(62,119311441690777),(63,100059182391311),(64,175926222970921),(65,139103053766856),(66,9298217483321558515866),(67,5111707018199115117532087040213050),(68,33798608170111825871400375533712234211316724989986),(69,76170702443938182222938227),(70,127557778727047),(71,1072089323170820295474068865038),(73,138554169540643),(74,4058499894839557144590),(76,4353927050686618001422),(78,8080493645739030790198),(84,193132550029904561722414415878),(87,157235464822791),(88,1139540462795325640),(89,2821316523751106611519435360297984695881383950),(90,1072108970798171903644198690838),(91,8633941019883402027051),(92,539806539013724758348512550934),(93,190771777732688),(94,7896044233144138620986),(95,9335047914476117885042),(96,14564384972),(97,515043508537341656271311437958),(98,117657945448526),(99,121510196510920),(100,35969601854128432028966926),(103,37782621648653506423570461),(104,10552798666439797186579),(106,916152102005080244708602437682),(107,292187098421174861116001763357),(110,19193348118),(111,1044959372793946286),(113,13651694112460170485810),(116,309520677339363289231285248034),(118,986406528108871734),(120,139103992987762),(121,76473229109803461235105975),(122,129207046316146),(123,299484708734843832237336226205416935268467),(124,1139539363350806728),(125,1581167),(126,1139530566921822322),(127,1103506163989913714),(129,139102919516274),(132,6715132817267342712911),(139,120410953293938),(141,819738705199775883),(142,4584369330238999902557572564484155),(143,64987510932246566779011086),(144,986407080079843475),(145,118761685704839),(147,129207314604146),(149,106694492545818933586419772),(150,1115169303941954860814624435247142273636589583),(151,1115169303941873716316395184264486834250399766),(152,41875428243260714434773905035288305710),(153,1558296054712647739),(154,986404329085616214),(155,292187098310417828883412156450),(156,856730677555737036707603300368),(157,121510733349021),(158,15052993577442018426905),(159,14564294809),(160,35967941462492770755461134),(161,139103053611165),(162,1053959972763656298),(163,7121258461298937946127),(164,1288072927828631577),(165,8117553798961519894667),(166,986403230916870298),(169,7969961824271047868471),(173,3579060207453001343001),(174,37782879876060487411433486),(176,5132031527738995331714730499244218),(180,14362820694),(181,76473229078273865528377530),(182,282277532887434866873424109578),(183,1441253593973268539),(184,8117553798961654112403),(186,7932631436930786648081),(188,1053962721878532243),(189,1878069771875614780),(190,19608445687311080165529841038237491234),(192,66196436751861196020899854),(195,129207045898354),(196,563014828969910319),(198,138554169466976),(199,1099003118145429714),(202,4243246582945825660981),(203,55010478719506416985833519),(207,2393596710265600262382043999256591),(208,1135026959375114318),(209,130870278707375524349861902),(210,2393606616808524242365445793308719),(211,120410953375858),(213,19193315342),(214,19193348110),(216,12766128785990827458618),(220,14943150779229098229782),(225,76166680562754730559094819),(228,94018043199622),(230,124804368777350),(235,14905419600110310195234),(236,95117554827398),(237,65893320060404285126950934),(238,111230510524504208990543951),(239,409872651033993238),(241,4353927045188724244502),(242,914280757638684694),(243,23757471843),(248,1324087979945549830),(250,8744815155061145919552),(253,124258304254087),(255,65286606440663192215191632),(259,71947000857817277339220382600986476566),(260,1855543526126362672),(262,4422040718792915496857132799287321),(263,73753035258635561605455986),(266,1012731670813146649329471389730),(267,842259452384034894),(269,1017922379652120710),(270,531485235276333075),(271,1292577078822617135),(272,986406526230118514),(275,1139514072167063666),(276,1288079526509109295),(280,7708211971777888548759245957849133),(281,30226429398166602210934808),(284,4612122917624391098390),(286,262457192598933338477446643718),(290,193520556802128),(297,2973983),(302,20771581023421935362136227850628759586),(306,1585335794821455951),(307,98967590625448),(314,139102986281074),(318,1823983689890152463),(320,6752071345808410681403),(324,8043744288724418265207),(329,1099007516862759026),(330,76170960576741527582801984),(350,66193042550951634000338966),(351,869298093518225553),(352,8782575546688040497038810448838662),(358,995415928601813106),(361,9298023806540570165295),(365,1134992873239355453),(366,222846737750257574251306500102),(368,124257364779122),(369,4612167956919937794065),(370,986399382491603098),(371,19608344250501238474983279690835574807),(372,1017931725836279922),(373,837769598330101906),(375,465521978768795551508016021619),(383,2535593387554879977840227083591706),(384,35667370255094191885836310),(386,160631556039231678467949661813547099865098),(388,139102315233394),(389,15772442738),(393,139102986403954),(398,4353927033092552712221),(407,11585037196439035723823),(408,76170370253907366989185046),(409,4353683833214512349206),(410,8080646800016024371314),(412,139095872086105),(413,13577366647034503503951),(414,4612167954169413992495),(426,1288147151373320218),(431,15705333875),(433,1139538262765396152),(434,8671014649824275660914),(439,12281446446),(440,4612208495362153349176),(445,67797768039999965063028469390207803414),(446,1139539913039519931),(447,64876488024090),(448,531485233531813944),(449,98967590600815),(450,1396163716999209010),(455,539759690702924679678257225734),(457,1062978719508545650),(460,623967723334904065144683954200),(461,111834677750437300866080823),(465,981890284365807643),(466,4058495388490882269198),(467,9335070435771178877042),(470,968389382297419890),(473,134705409843314),(476,2393599185239316608915136278093846),(478,139102986346653),(480,4058576460431671746583),(485,8670956121171598631026),(488,1292601820317581372),(489,52174531574135881825906638357912756270),(491,503638508470532683601980978314540155732002),(492,96722773211589328304087096),(493,1841990940970115082),(496,11327953583022069685623205464427938235070370160674),(499,9335106464020656914632),(501,134703866249397),(502,15638102220),(503,1058466323184050376),(505,8357263913822441318121303154458658),(510,71032472544638284533547143),(512,12322920481182758551566),(513,124259512524914),(517,12322920481182758518798),(518,921139219441961295988103217234),(519,1468216364308684806),(520,1468220762355195910),(522,68312278770055771986509938),(523,31905244877670102015193866452169580590),(532,1139531115805499549),(533,119859250462747),(536,193528878342223),(537,486445940870938703),(538,64877629022255),(539,562982392370012182),(541,8117553791813754781834),(543,1504246261309030447),(546,129758144053362),(552,909408),(554,12175256457150223441930),(556,12175328519691929477130),(562,1504255607157899278),(563,567611593451669114733095404511712579485730),(565,479173073694546900473870274710616701943835),(570,421969743123281148477925555645135582461986),(574,33551270559020860517654550),(576,7084081193046264823855),(581,8671019177616044638322),(583,986406526163009650),(584,556722723863698555202883243833662017798178),(585,20771581030849576778566244201610362902),(586,93696104969696946357198886),(588,1531950),(590,4243161012903638163511),(591,64878568194062),(593,292764765326065678),(596,1585335794821357645),(601,911224822558401474470127198285),(606,228711304446062),(610,4612203968122623287321),(614,4353882004793262989346),(615,1139539913509396685),(617,12470404365078758055954),(618,119853277724753),(619,391843957598208026),(624,193520556769360),(626,118211661160562),(627,120410684416114),(628,3578961116714380795926),(630,16980549746),(631,106110791573530),(633,4766928317302647490177038494916630),(645,972895731106128019),(646,264949393471234821048244518918),(649,193520556769297),(654,911157118358832738318607024162),(656,1841990940500246534),(659,139104060121269),(660,307039356319764441765379637276),(662,193520556802127),(663,8117477225122530590747),(664,4353927028144481910806),(665,28991996014),(666,28186689646),(669,14564253847),(684,684612021056634904),(688,1837523629186318408),(690,1098999819476074648),(692,4353927050686886502425),(695,27918254190),(696,28723560558),(697,28455125102),(698,6775141881294957427093696311558214),(699,76171329705299780346536050),(700,121510196109427),(711,138553096110173),(713,10469892124),(719,1769969634775760968),(720,1711436585126035516),(726,8296332505088519789122634343792663),(727,4243246565351491977242),(728,64878568226838),(729,3023201),(731,175934276116540),(732,20771581043231999818069015948884893742),(733,436899746691801110),(734,436899746758737942),(735,1657385143260479536),(737,7707625168855826912316079257256008),(739,396364600662482970),(740,64876488024086),(742,12322920488329584156742),(746,12765628834750780792858),(748,1058458625931321514),(749,1711436585663037500),(751,139103859089627),(752,1842004685469474822),(758,3367562265836156610353361436879653547649679366),(759,15053106169082507141192),(774,16443416690),(777,1139539913106481325),(781,1360122824748253219),(782,4612217503660919709744),(783,531485235679526992),(785,13577290080341602082863),(790,9664061455),(791,37783285790007848662999099),(794,58035302232924040777547832),(795,64875548573743),(796,1012670619505759209454085357578),(804,66497856761726133561598091),(805,138554371571884),(813,4612185971318514483249),(815,1017933924456882290),(816,963875881360449600),(817,1062974317032202355),(819,531485235679559768),(820,14429905049),(821,1360122824748253222),(822,8670956120072355496050),(828,15052993577442018517068),(837,35667370399212678429409305),(838,1010265462141132823406800633881),(839,139104060407922),(840,436897547735482390),(847,8043753311868605218931),(850,15089648340169805389834),(851,27716927598),(855,436892599530471438),(861,124259646742642),(863,4612122917624391098382),(870,71032730754029767500349595),(873,531485235679559760),(874,129758144315506),(875,981903480452620403),(876,990912328974418034),(877,986407080079966322),(878,20771581030849576778566244201610534946),(880,1058456975187476648),(884,8080619720686181146638),(885,1058458625931436205),(886,1062978719373975691),(887,117659958435863),(890,4390680905253208326191),(891,12483158074),(892,14630641754),(894,9335151504413634830508),(896,4353683833214512349209),(897,1135026960314671197),(898,3984933612520189952047),(899,4353927050686081114126),(901,124259243843719),(902,864786793886122006),(904,517957391548276761),(906,15089887040847405711394),(907,3449143),(908,139102650802329),(909,3514655),(910,3547451),(913,118211728736455),(915,157234122432526),(917,4353881997095473528846),(918,837768498281513018),(919,106110791573526),(920,139103925928117),(921,13904122840753210646413318),(923,130306826453197),(924,2535593389066406227791627923447863),(926,3449113),(927,1360147563759820814),(929,1053962723421937757),(930,16912449647),(931,58033051459898631285587993),(932,139102919524466),(933,124522938444477213297737762),(936,86745039756831760614694971),(938,134154848501913),(939,19608344250495797349433704441909993478),(940,14794739135668052885538),(941,623992509044648556471134117947),(945,13288939566),(946,3186983),(948,70729023455992129151311926),(949,3350823),(950,11031603344631304355874),(952,100065222246415),(954,13356577745121250492458),(955,535971790728912943),(957,3481903),(960,157236001693722),(962,3383607),(966,3547447),(967,55011437990740543610150934),(969,3416379),(972,583942820549753593531001240093779262980119),(973,1917039),(974,10201456664),(975,450653699688105139927584874519),(982,3547457),(983,64875548606511),(984,13578388970747254808649),(988,1058448174664310807),(990,247604632505755320172889169930),(992,3318087),(993,4353913536588731244614),(1001,3481935),(1002,3514703),(1006,479138343840596640478417246265181223534617),(1008,12654997923100174860338),(1009,124522938444477212559507490),(1010,3514711),(1012,139102717911193),(1013,292184075331718440666733494294),(1014,1058473470143823986),(1015,127558517178568),(1017,202316918300751),(1018,531485233531813936),(1021,770200752458522646),(1023,5111746634092432917145506055413807),(1029,292764215570276366),(1031,4612122915974116999197),(1038,986407080079450226),(1040,3416427),(1045,1657522582347817005),(1049,414381198463688726),(1051,4353724365611158675470),(1053,104580717454776699510505498),(1055,139104060145778),(1057,64984375021789981207912474),(1058,3416435),(1059,3449203),(1060,139104664256712),(1065,4612217503663067455576),(1067,4612217503663067455568),(1068,4243246565901516333082),(1071,1441187618846343197),(1075,8338874179505261527154),(1076,124259243778183),(1078,4058499894839557177358),(1081,4058770128960685047856),(1087,76472897009856740022730866),(1099,436897547735482382),(1100,119859250315291),(1111,6862891421840391397398),(1116,157236001693710),(1122,3984933619667955097647),(1128,1504245711217672239),(1133,819735405792378934),(1137,864771402066083904),(1138,1288149352678023190),(1140,80273610948686),(1141,950359589014364275),(1146,80273610948704),(1152,123617277192009961460531234),(1156,129204361699442),(1162,14497095849),(1166,8670987648570161209459),(1178,12323560077001569042446),(1183,7896044216647773003834),(1197,118761685459079),(1222,542264285204978774315727773718),(1223,1135024766056366199),(1228,13577366647032892629039),(1233,1441220604597854264),(1237,292766964819116057),(1241,235308374212718),(1246,1504255607157899334),(1248,3383583),(1251,64877696319567),(1252,981900729592725619),(1255,531485233531781168),(1256,3383599),(1257,139103791939698),(1258,118760209293426),(1259,1062978718434410635),(1262,4612181467718820225083),(1264,175926223011887),(1269,3547423),(1271,37782879826509344557883406),(1272,175926222979119),(1273,4243142982560129671197),(1275,1581102),(1276,436897547668545558),(1284,4353954082181530402866),(1286,37782510824073876493189162),(1290,127557778735257),(1295,3514721),(1302,2892123),(1303,8670960626972531286130),(1305,139102986633397),(1309,539769061058762446553242501160),(1311,4058644027621966561294),(1312,2629943),(1314,284752808613717738307371589654),(1316,3449175),(1318,4243161012352003276855),(1321,963875885588340800),(1322,3547439),(1323,16375947417),(1326,3416445),(1330,12885811264),(1331,4612172457769041354800),(1332,531485235276636174),(1333,1558366973212639306),(1334,70726772624412777812230184),(1338,11585037213481465954351),(1339,1058470170803372146),(1340,129203019341938),(1345,986407080079573106),(1352,864776898751496253),(1358,11806781000567619321912),(1359,157236270161942),(1360,8634062633022300176498),(1361,3481969),(1366,2393609089061640864323922523734042),(1367,11843341183856954589234),(1368,13355929156955920621615),(1369,981886985562406939),(1370,292766964349321230),(1372,103371201177185291808202822),(1374,100060994592822),(1375,91277958146518317667762190),(1380,129207784136843),(1381,15168364745),(1382,4353927050685141450808),(1386,139104060407989),(1393,128651249950798),(1398,1657393389530382384),(1404,1585335794821455960),(1411,14429790361),(1415,15168356521),(1417,1139539913039519898),(1421,33249408052505628006105102),(1422,1657384043480358991),(1425,120410617782426),(1427,9298217483321491423404),(1429,10552519447662490509359),(1430,15167987758),(1434,139104597278893),(1435,1053963273782313164),(1439,73752592532275843088703636),(1441,1630371791766306890),(1448,12618090910408166268950),(1453,14496899225),(1457,139102986395829),(1459,1504255607157866510),(1463,9335151504415446753448),(1466,12214722614),(1472,1425454),(1477,193520556802136),(1485,139102717935797),(1487,981884784526180375),(1488,3514715),(1489,12765628834200420999227),(1493,15168102569),(1494,7084198303127103160346),(1498,1441187618577834009),(1499,175926223011896),(1500,1585320401054597185),(1501,123616354697175890575892514),(1506,96718677791152855109263383),(1509,105559626489920),(1513,1135036313882042570),(1519,139103791669429),(1527,8043600130098720235574),(1528,120960977616923),(1529,120960977551387),(1534,117269494144196338226946082),(1535,10552672637127211581454),(1547,127557845917849),(1553,119859250954267),(1554,819754099772031030),(1555,128651249950816),(1556,981883686357368922),(1557,139102717927605),(1564,1134992874514653262),(1566,120960977551507),(1567,1504311682318065711),(1568,8043645190834743615543),(1571,1139539913106604205),(1574,15168250022),(1578,118761685434503),(1583,138554169466958),(1591,120960977158219),(1595,869295894763380881),(1598,14497013929),(1601,1139539913106366621),(1603,14430052502),(1606,100062068351030),(1609,129207784546474),(1614,8006855301971831169081),(1631,138554371711148),(1636,11437499272096421175334),(1639,1135026965348057115),(1641,11585118260682304167978),(1642,102265051004955),(1644,981902378725728346),(1645,105558351159343),(1646,128655746261056),(1648,105557411618831),(1650,4612167956920005156924),(1651,864790096045736000),(1656,1139539913509036205),(1669,1139544860908757149),(1673,15168037033),(1680,8707921672960638042284),(1683,1135036313881641130),(1687,124806650757288),(1696,990912328102273181),(1706,11437499272096421175318),(1711,355810761995763734),(1712,98967590600782),(1717,119853948862539),(1719,117659959230487),(1721,98967590600800),(1738,6442835983),(1739,1135036308512653446),(1741,157235464757270),(1745,1058470171944280203),(1747,1139531116342124698),(1749,15704383535),(1757,6126025545815589565057008316809254),(1758,9298023790046486437952),(1770,990912328303599755),(1783,1414215499172503602)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568132 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e591814f1355 0x39c2de87430399 0x183419a8b23029e 0x1b6c08085f3041e) (w 0x24618581a71506 0x157c06080571169 0x69c00680910a92 0x2074048400d8206)) (q (w 0x1eb45e2869080af 0x12c591880d029e 0x3402b85490182 0x69c25887771702) (w 0x24c3f98756801b 0x20d438d80af0dd2 0x69c00686a70ae2 0x37ba006c30b0206))) (q (q (w 0x21bc18f8b230e3a 0x18342ed8371066a 0x1b6c2f9820f0d2a 0x2461c881a71506) (w 0x157c060805f114d 0xe4457180e90122 0x25e4473898112fa 0x40c185804d001a)) (q (w 0xbc0d380ed008a 0x1e3a006c007002a 0x1e7c3b8849f0f3e 0xd1c42f404d924e) (w 0x169c2d180bf1176 0xe242db81dc80bf 0x2a8c02f83130d1e 0x12c40688070f5a)))) (q (q (q (w 0x35ba02fc7490a92 0x27423c812f0072 0x15fc2bd8b37029e 0xe614f88d9125e) (w 0x180c3d6816f0d8d 0x14940258433101a 0x131c1d9812d025e 0x16142c885950072)) (q (w 0x1da43198ce510e6 0x2364497830b028a 0x17c49b8391009a 0x32340b480c91242) (w 0x5ec4014039924e 0x16142bb852d0d2a 0x219c53c857e809b 0x1e422d8a76812f))) (q (q (w 0x25c2738d9703f6 0xe446d1866d009a 0x1366898921126e 0x17bc301841d0fdd) (w 0x43c29285210866 0x474263812d025e 0x21cc2c285910b2a 0x1340a2863319ca)) (q (w 0x24dc1c888d9125e 0x284052892100be 0x5a4064807f1702 0x4aa026c927191a) (w 0x20343d689a3068e 0xe40a285490096 0x24dc1c8804d0616 0xf4490892700be))))) (q (q (q (q (w 0x5a4493892100be 0x1d5c0e081c28073 0x127c05280430fe6 0x1ad43538835022a) (w 0x18bc5dd837a807b 0x239c4c083010c3a 0x1d2401e8979127a 0x15c42a488010fca)) (q (w 0x45435a82bd0d4e 0x159c00681690072 0x360038015005e 0xe610281bf0e65) (w 0x91427b84211475 0x1ac225823109c2 0x14fc27282eb1ad6 0xf62058401080e))) (q (q (w 0xde453a84d50855 0x334c19481eb007a 0x24d40098235157e 0x29743bd87d31002) (w 0x1d4c4e087931042 0x2e046cd80a70e9e 0xf64ea83c5078e 0x10541e3853d0435)) (q (w 0xf40c3803f0616 0xe5c1c7403d878a 0x24d41bc832f19a6 0x6fc19481ed03d6) (w 0x1d4c1d287930fa6 0x366c05382350e9e 0x138457c84d48087 0x4c02189f6809b)))) (q (q (q (w 0x122c29d85f88087 0xf402181870616 0x1b54571403d878a 0x20045c585c30c62) (w 0x1d3c4e0844714ba 0x162c41984b70976 0x25dc4c08a9f0472 0xf601e897512f2)) (q (w 0x21fc18982750df9 0x2caa021c3c509da 0x1df438d87d516ce 0x101c4fb80a7157e) (w 0x17e00981010a8a 0x162c2ea8a2d0095 0x2e7c45688b502ce 0xf1402f85490abe))) (q (q (w 0x31dc01b405f8026 0x230c60b8d61036a 0x157c0108b5b06ce 0x239c4c088a7019e) (w 0xcac02f897912ee 0x4043dc8107065a 0x860078043007a 0x27da01ec06503fd)) (q (w 0x16ec5c0405f91ca 0x25042c5893d078e 0x250c0078043129a 0x22842af803c8137) (w 0x26c3dc81070026 0x250c4a0894d0b16 0x17a01ec00f0086 0x3fa02fc5710e36)))))) (q (q (q (q (q (w 0x1543aa8c770be6 0x5d409c8367182e 0x2e8c4c88b9f1852 0x150462a8545098e) (w 0x2e841e289d5122a 0x26e0808c870ae2 0x157c5cf83991159 0x162c099409d8a92)) (q (w 0x131c4ba89771302 0x4c04e85410136 0x17c08087b9020e 0xf401085711742) (w 0x861e2800f0086 0x5a408a86b500bd 0x323419840218042 0xc5c0403d925a))) (q (q (w 0x3c4001c3c71266 0x24844958927007a 0x61c001403d878a 0xf1449089271256) (w 0x24dc1dd82268007 0xa246b789dd06ce 0x24ac496800302d2 0xf408083c51242)) (q (w 0x249c55984ef0042 0x210a001c3c50042 0x2e7c45688b502ce 0x19fc34a86c506ce) (w 0xf1404e8541098e 0x860808535108e 0x15c438d822913ed 0x30fc5c0403d8d66)))) (q (q (q (w 0x13542af83c70a8a 0xf1401e8991173e 0x1acc08085710faa 0x6d407b8036807b) (w 0x285446183890286 0x35c42c83670abe 0x25dc4738899114e 0x8401e897512f2)) (q (w 0x4540838169190e 0x1acc16a805f0202 0x3944e440218006 0x24542a08c5500aa) (w 0x22842a48c8706ce 0x45408382e702d2 0x250449e872f0202 0x844a288dd1286))) (q (q (w 0x249a010c0030d66 0xde1e28ab309de 0xf1c5c0821f0451 0x24ac2a28407191a) (w 0xf61e28011124e 0x3092021c3c51919 0x2e0405380b3077a 0x16142c688bb078e)) (q (w 0x40402183310b7a 0x1ac40b486d7007a 0x24840088915006e 0x24b449589271566) (w 0xe1e280030042 0x271c29684f70b39 0xc1422c8109006a 0x17840b187cd0ffa))))) (q (q (q (q (w 0x1cfc1bf87070e4e 0x20c6374021814e 0xd6203841311a2 0x15042a284d90e45) (w 0x1d540718540806f 0xb5401ec3670abe 0x1563598943115a 0xf141e380211701)) (q (w 0x295435388010ace 0x15c438d80af0a66 0x19461f40218d66 0x157c1e385451702) (w 0x5a402a80211142 0x40408a810d020e 0x211c2b887d50006 0xcda010c6b30a6a))) (q (q (w 0xb546aa815f0072 0x8439740398d66 0xf445340218d66 0x40408a810702d2) (w 0xf649e82d50d66 0xfa415f81471ac1 0x31dc0db83730712 0x9401c862d050e)) (q (w 0xcdc0308cd5068e 0xf424f85b11aaa 0x1c74010893d05aa 0x14d42998717108e) (w 0x47c45640218d66 0x2a0c2a3855f080e 0x4540838169034e 0xf1c5c080a70202)))) (q (q (q (w 0x2ac201ec0210006 0x1ba44a189a5184e 0x40c2eb830b0026 0x5a441081a7008a) (w 0x127c0d586b50e9e 0x2e041e280a7007a 0xf60108003078e 0x41c0b4848f114d)) (q (w 0x1dd202ac101022a 0x53c11a80dd04a6 0x175c1858b230026 0x1140818117075a) (w 0xf1c5c083c5034e 0x31dc6b04013927a 0x18b44ea8b5b06ce 0x127c4578549018a))) (q (q (w 0x4c0b486b5057a 0x2e0401e897700aa 0x4e0018021078e 0x27ac2c28bf30359) (w 0x10fc02987d7048a 0x11741e38b8100fe 0x150420384e311b6 0x249c62a80370a8a)) (q (w 0x1582010c043078a 0x153429185ad0b9a 0x1b4c30f87d50a96 0x840b486b10ae2) (w 0x24bc49380030202 0x24b4021801111b2 0x49201ec013078a 0x1efc09484110036))))))) (q (q (q (q (q (q (w 0x14fc2cf823309c6 0x1004203842108da 0x13843e984f7087e 0x366c0298753048a) (w 0x841e38b8100fe 0x24bc49380030a32 0xf1449680430022 0x1cba00dc03d0026)) (q (w 0xf400d81690d62 0x6e1e28013124e 0x187c2e487070f31 0x2e0403f80c90ae2) (w 0x3b40b48043078e 0x249c49788d90036 0xf140018013125a 0x1e2c50f85128007))) (q (q (w 0x57c0b180390152 0x6e03e80368027 0x134a001c0fb0005 0x86341867d09ea) (w 0x70403182590479 0x8c42c85af021a 0x6b403484648047 0xab4171403d8142)) (q (w 0x15603280868087 0x1b4a02fc4e30a15 0x2e02031c9c70672 0x9ec1e740658486) (w 0x1f614b8b8080d3 0x3482043c27b0d99 0x24245c0409b84f6 0x28613d870c813b)))) (q (q (q (w 0x2e02052cda31701 0x21a45c040a9816a 0x2b66788b808157 0x2e02057c1fb1701) (w 0x1bb45c040b38796 0x2fe13d8364816b 0x1b12065c27b01bd 0x1752067c6091092)) (q (w 0x2420b40bb8176 0x178c33e40d78006 0x196c02d40d98bd2 0x333c01185b080b7) (w 0x211c06c85b917fe 0xb54299853513d6 0x2f2c42b895481bf 0xd3438040e392c2))) (q (q (w 0x254436e896081cb 0x2542073c8e112ae 0x211c06c89810b72 0xe12075c2d50a6a) (w 0x10da07bcbb71482 0x6fc23a40fb822a 0x33241c6838b0406 0x14cc3c68381139e)) (q (w 0xb5429a884701b2 0x22fc2d38d0a81ff 0xc640b5805113e6 0x42635580031272) (w 0x14408387191145 0x4241d184d70666 0x24e416a86b30632 0x271c4a841098006))))) (q (q (q (q (w 0xd1c5cd810b8a92 0x2cb40568ce70212 0x15ba084c6b30006 0x43e001884514ca) (w 0x135c45f814f1b4d 0x354263805113e6 0x1acc18c810f0d06 0x175c001893905aa)) (q (w 0x193c0118a6881ab 0x25541d1833312a2 0xb54359860f01aa 0x1b12011c0031272) (w 0x43c33e86950216 0xc49c82d50d66 0x17cc34f40d58bae 0x157c3aa8a150d52))) (q (q (w 0x8c1a380d48217 0xc6400180690212 0x183c18c80d68047 0x4fc3f440d58d66) (w 0x28cc2ef804681af 0x20dc01380128213 0x229c16a8a4501ca 0x11f405e801391ce)) (q (w 0xe0c06b81090a92 0x8c359811501aa 0x133c03480ad165a 0xc64001816b00a2) (w 0xb54072879c804f 0x1be437b871902ce 0x1acc00180090706 0x6542a583e0817b)))) (q (q (q (w 0x2e446e89451282 0x1acc07f8acd139e 0x2e618c8051022a 0x43e3968a4d1851) (w 0x152437c849d0ded 0x83445041138fd2 0x45e0288003127e 0x264c477808107ad)) (q (w 0xe340b388450f46 0x3dc26b87870f0a 0x44c08b82d51aaa 0x45405c810f05ea) (w 0x183c18c80bd00a2 0x2b459686cb0d66 0xc0348023004e 0x11f445340278632))) (q (q (w 0xe0c5cd80d70a92 0x144087c11501aa 0x2b4596816b099e 0x46618c800300d2) (w 0x792014c0030051 0x1cb461486e10996 0x310424e8116823b 0x4745cd81130a92)) (q (w 0x2f402881150052 0x2cb435983190006 0xd3408c8347015a 0xc0348027068e) (w 0x1a013c0230632 0x54c0b040ad8006 0x1d8a05ec0030182 0x311c0e68d2f0832)))))) (q (q (q (q (q (w 0x2d456a843b02e2 0x2f432085a308b6 0x175c18c800300d2 0x1b041cd86f6817b) (w 0x2c405486091096 0x4fc1c1864300ca 0x1bda089c6b301ae 0x1acc2a483b90026)) (q (w 0x4e18c8051022a 0xe0c30486430161 0x44c0098109008e 0x35408a80770bae) (w 0x8c01380bd00a2 0x4e18c800300d2 0xda437b80491489 0x182c3b1840706c6))) (q (q (w 0x35408a80770026 0x8c01380bd00a2 0x4e18c800300d2 0x152409f83b9114d) (w 0x190c05886090d92 0xd8c3b14047822a 0xd34023810f0c16 0x1acc06a8013068e)) (q (w 0x144011800300d2 0x9c05e80770632 0x28cc063818e8027 0x11e35580c10dae) (w 0x308c2a489ab0ab1 0x1b8c0a18b9b0712 0xfe43208ad50a4e 0x1acc3558719008e)))) (q (q (q (w 0x2cd4282818e808f 0x30436b80790d52 0xb5434a8aae8093 0x11fc37b8b3507b2) (w 0x194315804908f6 0x1262eb86b30c86 0xb540728b070f39 0x1acc37c86f702ce)) (q (w 0xd34085879c80ef 0x1dc6978049068e 0x135a023c029008e 0x16ac68540499132) (w 0x45c26580d703b6 0x1de35580511282 0x342a024c64f0091 0x182424e88c70286))) (q (q (w 0xd1c5cd86c30a92 0x1dc16a84e90092 0x45435986ab0052 0x9c009804700a2) (w 0xc6400180690046 0x132c5358c8280ef 0x122058c9410362 0x2a43fb80b105aa)) (q (w 0x111c02881150d66 0x19401486430c56 0x8c0098027008e 0x12618c800300d2) (w 0x10345a884f90cf5 0x1fc44268a49108e 0x250405887590996 0x95436588dd128a))))) (q (q (q (q (w 0x4fc06786c88153 0x11ec64188c28163 0x310426581de818f 0xb5427480c70162) (w 0xd2c1a4864f0152 0x111c0148049068e 0x1acc32180650c56 0x11c02881150bae)) (q (w 0x1a401180270026 0x119a024c3190006 0x264c477838d0716 0x355427980f70f0e) (w 0x183c05c86f705aa 0x14408a86cb0d66 0x101c1008319008e 0xb543f040a98ec6))) (q (q (w 0x1a542a486f71572 0xd1c36186c90052 0x182c3b184070152 0x14403b80491a5e) (w 0xc03486b3008e 0x9c2eb80230632 0x1fac4bb40138026 0x5ac011c051022a)) (q (w 0xc4ab89430632 0x8a013c99d11e6 0xc643598027017a 0x23cc00189571286) (w 0xa2011c013133a 0x8c001895708a2 0xaac2df40138026 0x250c020893c8047)))) (q (q (q (w 0x9e00980031272 0x3fc481834b07ad 0xdcc07385b9071a 0xc01382d501b2) (w 0x14cc38e80130c1e 0xa63598535108e 0x4ec54e89bd0c69 0x365c0708b3f068e)) (q (w 0x30405580370d8a 0xc64001802900a2 0x101c05280130ace 0x1f5435387a300f2) (w 0x22fa014c6b30ae2 0xd1c21b813b141a 0x365c08080e1167e 0x30405580370d8a))) (q (q (w 0x1e7201bc079014a 0xd1c1b08a450a9e 0x171c2b28bf0808f 0x1b142a4813f0a06) (w 0xdc0288115008e 0x11443a286f705aa 0x101c03c86ad0052 0x99c3008c4d05ea)) (q (w 0x189c596807d088e 0x349c325822b0136 0xa600983190006 0x2b2404380ab0391) (w 0x24740428bd3187a 0x4c014845b1926 0x24e405689428053 0x131c2c140378006)))))))) (q (q (q (q (q (q (q (w 0xb542d78683029e 0x11e3598535108e 0x175c1158625006e 0x17c4ad81cc8093) (w 0x1f6155813680ef 0x39c2dc80411349 0x4c307800301d6 0x211c01382d501b2)) (q (w 0x159c013c6b30a6a 0x21e060808a8083 0xa4043804100a1 0xc03483190026) (w 0x18241f540418632 0x2d6c36486c51a5e 0x3dc3ce8347027e 0x299416a8391098a))) (q (q (w 0x14400187450dee 0xc640098029010e 0x157c03b40418082 0x1bdc53284c50f3a) (w 0x4c00180490e8a 0xb5407d859280d3 0x169401387450dee 0x18ac034805100da)) (q (w 0x159c0098319016a 0x9e020845b0052 0x211c34182d5006d 0x2ab2034c6b30a6a) (w 0x1bdc53282d50722 0x16040a780690e8a 0x9c39b8485098e 0x175c00986b30006)))) (q (q (q (w 0x9e020845b0052 0xa431586510091 0x126013804108b6 0xb5449c86231279) (w 0x14d441a88470d06 0x131c16986510d4e 0x9c02486310e6e 0x175c00986b30006)) (q (w 0x152013c0410052 0x255a014c9430dee 0x183c00180df01c6 0xc6400980290d66) (w 0xcc0b3805a8083 0x11443a28a650e06 0xa400180410df2 0x9c019c3190026))) (q (q (w 0x240c3a589a48083 0x211c06c85b907a6 0x14d407580ff0e3a 0xb5435986a70a66) (w 0x255c53280e28093 0x2041a4808880ab 0x36448186370f5e 0x1540c486b305aa)) (q (w 0x183c18c80030052 0x211c35387a30026 0xa635986510a6a 0xda013c0270082) (w 0xda020c93d0cae 0x10842ba405b8dee 0x18e2034c7cd0ac2 0x1f5429989eb007a))))) (q (q (q (q (w 0x1654034806d8ae2 0x15c436984f70faa 0x25445e58a65138e 0x23844ac895712c2) (w 0x1a62b386b30c1e 0x2604258807d0091 0x1de35989030e8a 0x29423085d9010d)) (q (w 0x157c02f895b03b2 0x19402484c50f3a 0x3203ec0690c1e 0x183c03b807d0ca2) (w 0x4c013805b00d2 0x114439c40278006 0x1f6359899d134a 0xdec12286590b41))) (q (q (w 0x12443f3880d10de 0x193c4bc88e7040e 0x3dc1a481150d66 0x12430782d50722) (w 0x1dc18c802700a2 0x16c034860f00fa 0x1dc0c480030026 0xc02d806900fa)) (q (w 0x4e00986b30c1e 0x4e00980290065 0x32013c6310a39 0xc49c89430dee) (w 0x14452984928053 0x299411c89550166 0x255c4b089511796 0x25da019c8e112b2)))) (q (q (q (w 0x127c479899d033e 0xa43dc8003001a 0x1fec04240498026 0x299a02dc45b1926) (w 0x161422286310cb6 0x197c00b809700ca 0x1e40578d9709ce 0x11443a2839100b6)) (q (w 0x29402886b50092 0x274185866d0166 0x3c43dc80290066 0x5e00183190026) (w 0x1be43a28751153d 0xcc00b802f08a2 0x1ee418c80f10006 0x255200bc0130052))) (q (q (w 0x28411c8a53008a 0xc4ab89611796 0x1243bb89768067 0x5c3288033001a) (w 0x3c400187b90052 0x4e009830b0632 0x17a00bc3fb07cd 0x9401c40338abe)) (q (w 0x45445c878102c6 0x2552012c6b3092a 0x111c30a8611008e 0x108458e89bd0f86) (w 0x1f543538835085a 0xe6359864d0ae2 0x12cc01c806d0ac1 0x2f2c025852d09ee)))))) (q (q (q (q (q (w 0x2564470895712a2 0x1f5435388351002 0xd7c359864d0ae2 0x4c001895d1272) (w 0x152420385448073 0x52c0ec8d72808f 0x22b44648a3300be 0x1c18e8083193a)) (q (w 0x1acc18c8003000a 0x3fc56580ab069a 0x4c1af8b2d0d66 0x142002c039006e) (w 0x27ac18c8005004a 0xdc35985330f1a 0x17ba002c0130f36 0x14b401e8639085a))) (q (q (w 0x255c4a88b1d0096 0x27ac35388351002 0x23842b887d50a66 0xc4b0895d0c66) (w 0xdc16a80d9000a 0x1acc0098535108e 0xac403387bc804b 0x25dc12e83910fd6)) (q (w 0xc00688f3134a 0xb5406c85330e3a 0xd243598535108e 0x1400981310696) (w 0xdc01286b301fe 0x104002c0130f36 0xc0048434804b 0x4c00280391b56)))) (q (q (q (w 0x5f44da403d8d66 0xb5406c80930312 0x943598535108e 0x4c0028dab007a) (w 0xe7c28e40058072 0x10c434740258c66 0x1c143d58631143e 0x18c4462403993c2)) (q (w 0xe24189883f0b0a 0x20d428e40398072 0x1ebc3538349073e 0x18a01ec2ab0c6e) (w 0x255c66e89511796 0x41c2a486908093 0x3f400788a300ba 0x294c08183a31796))) (q (q (w 0xc6400189570092 0x32024c013000a 0x12e00980030f36 0x1bbc3f5405b8092) (w 0x193401789770206 0x16c479899d1342 0x4c01483190006 0xba02dc049000a)) (q (w 0x1bcc35a80510206 0xc64001804900b6 0x10b42b04049800a 0xcec254806d0b22) (w 0xa44a889c70a5a 0x25844ae895911c2 0x1a9c41a880112ae 0xc0098cdd0092))))) (q (q (q (q (w 0x228c083869080b7 0x1b642a4855f029e 0xc6402282cd00ae 0x162c05d40578006) (w 0xa5402b89550746 0x16c52989511796 0x4c4ae80050632 0xc4ab804912c2)) (q (w 0x1d1a025c04b00af 0x3044568b23029e 0x1140d380910abe 0x3a43268051005e) (w 0x26840c689a50eb6 0xc02588f3133a 0x12401480050632 0x5a002c0570026))) (q (q (w 0xc05b401387fe 0x8242e18b8a802f 0x92014c80110ca 0x1ffc47a402585fa) (w 0x24b45ba8008805f 0x1400180311246 0x2401880f08013 0x24b45ba80068013)) (q (w 0x1e00280031246 0x2dd400640318062 0x140018923125a 0x12006c36f000b) (w 0x1160068003002a 0x1bdc14081270df1 0x3402286f30e8a 0x260048031000a)))) (q (q (q (w 0x55421084f70a51 0x271c24086d30e0e 0x31f4133400d86fe 0x18ac58982490182) (w 0x2f7c47184610cc6 0x138c0b580f3011a 0x604006866103ea 0x1b2c4a889590ace)) (q (w 0x50c641400d8006 0x31f461586d70dc2 0x225c33084470a92 0xe8c027837f147e) (w 0xc4ab8951001a 0x101c2a28168801b 0x120404c81010a92 0x33844a880a1138e))) (q (q (w 0x30c44440318006 0xb940a6801f0376 0x198c039806f07f2 0x7d4313862b010e) (w 0x7e6cb84610cd2 0x53c0aa83fd117d 0x7c0918549112e 0x604018866109c6)) (q (w 0x344b086bf12aa 0x25444ab8bcb19c2 0x10400386510006 0xc00380150012) (w 0xe4a006c0090ca2 0xc03a81f5024e 0x1060d386e8803f 0x7c4b086bf12aa))))))) (q (q (q (q (q (q (w 0x338401880c902d2 0x24e44a889571796 0x1400486510006 0x19440028015001a) (w 0x32a004c0030012 0x1c4016400d8c12 0x14bc2c0886d175a 0x238c0a5845d0376)) (q (w 0x1e6c37484e3002e 0x20c4a8895719c2 0xc004801300f2 0x343348bab0e16) (w 0xdbc5e580310cc2 0xc003879b12ae 0x2552009c00906be 0xc4a883a31636))) (q (q (w 0x1a641ca83d0802f 0x7e1ed87150356 0x152409e80530951 0xae0158432805b) (w 0x228c02c801f0059 0x4843348123005e 0xa9c151802b0a92 0x4c4b0863313de)) (q (w 0xc40648661002e 0x25745e5836f19c2 0x23844ac895112ae 0x1e6c01b80070006) (w 0xc00380150012 0xdba003c0090f36 0x243cd8003002a 0x1040b44013800a)))) (q (q (q (w 0x338401880c9002e 0x25444ab895d1796 0x243cd8003002a 0xe0098007000a) (w 0xa002c4a90d19 0xf0c001400786da 0x4e1d580028013 0xa00ac2470005)) (q (w 0x5dc0014017849e 0xae1c38002803f 0xa016c3b10005 0xebc001402f8792) (w 0xde1be80028063 0xa020c6130005 0xb84001404596c6 0x12e0038dba8093))) (q (q (w 0xb72027c6eb0005 0x1c0b64057800e 0x16e6ea800280b3 0xa02fc2170005) (w 0x5e400140639a82 0x6003800080cb 0xa033c4990005 0xba4001406996de)) (q (w 0x1be214800280db 0x692038c0070581 0xbbc0014007800e 0x1bc2d3807a8007) (w 0x1614031402d805a 0xbfc45d406f888e 0x236449789371246 0x1ce29989eb0f02))))) (q (q (q (q (w 0x1444c7800119b1 0x9643b6804a8003 0xaac040866b13c2 0x70430d88e08097) (w 0xf041a485ec80eb 0x336c4f887af0102 0x16c4086897912a2 0x1a9c3d180a70146)) (q (w 0x1de2998a5500ea 0x1ee40d882b03ad 0x25d4001802d1185 0x9f40dc80cd02a2) (w 0xd241c4873100f6 0x25444f887af0102 0x20d43d180a712f2 0x295403a89eb0d4e))) (q (q (w 0x6a40a786b30a66 0x36ac359806700ee 0x82001c00900ce 0x271c23582cf0c2e) (w 0xa9c4ab850d08ca 0x1f54353880112b2 0x45429a88470ae2 0x2c3ed89eb035a)) (q (w 0x295439f810d046e 0x127c08880670a66 0xa3c66d82ab0d66 0x1acc2998a550522) (w 0xc4015400b80ce 0x15045ad88eb19ce 0x16044aa40218abe 0x271c23584470b0a)))) (q (q (q (w 0x25444ab84650a5a 0x15c43ea86a71002 0x53c0338a550e7e 0x36429989eb035a) (w 0x211c24f800b064e 0xc844f886b30a6a 0x127c35387a30016 0x2e35980671b56)) (q (w 0x2c4d3872b12b9 0x1acc2998a550e7e 0x2e00480671b56 0x2a015c3c1051d) (w 0x2fbc46840038006 0x19c2a28407006a 0xb600489228017 0x19c49788d90e56))) (q (q (w 0x236c02d80f8806b 0x3bc2bc814f1076 0x31542a0800b098e 0x3449389330022) (w 0x1fdc3eb806706be 0x8bc3f1892c8017 0x4040d580951382 0x2364155808f0016)) (q (w 0x1440338655125e 0x24cc49380350d62 0xc03f8003005a 0xaac015400380ce) (w 0x14cc24f8a550017 0x19c32886b3001b 0x14408a849e8057 0x8400a8ce6805b)))))) (q (q (q (q (q (w 0x228c2af871916b6 0xdfc3888101029e 0x863598009093e 0x19a01ac00912ad) (w 0x2d6c37040218042 0x111c45180450082 0x1abc0ad85850a92 0xd45e585bb13f2)) (q (w 0x25440108051022a 0x194400180090056 0xdc4ba402180ce 0x1ec45381b90162) (w 0xd1c1a5834d0692 0x1ebc41a89eb0352 0x1a9c29980770c6e 0x25e432886b30012))) (q (q (w 0x338403380a711ce 0xc00480670042 0x9641f9892c8007 0x366c55a80951382) (w 0x2364155808f1082 0x860338657125e 0x15142038abd087d 0x1f5c00880210202)) (q (w 0x2449182ab011e 0x19c32b892f11b2 0x144358872a8023 0x248c49788d90022) (w 0x1fc03389270012 0x275a001c00300ce 0x238c2c08cbf002e 0x6c019845b009e)))) (q (q (q (w 0x228c0a7855f12b6 0x2544080810706fe 0x19443598009093e 0x1944359802d00ce) (w 0x2402a401180ce 0x1acc00686b30022 0x3600180670ca2 0x9f418d80db1411)) (q (w 0xd2436781d70096 0x1eb452a863d0696 0x1dc01e86370f5e 0x25e435986510a66) (w 0x24053895111ce 0x19c05389810c1e 0x255a006c003001a 0x151420384810962))) (q (q (w 0x2403388a30abe 0x1c6c45c80510016 0x127c08081070ae2 0x346d5853314aa) (w 0x2542005c0670d66 0x2c4bc872b0012 0x36ac2998a550e7e 0x2e00686b300ce)) (q (w 0x317c01e800919c1 0x2c05388e71302 0x1acc0338dab0006 0x1434148400b801a) (w 0x161403188ba801b 0x11942968599088e 0x24dc496880d0fae 0x248c49782ab0346))))) (q (q (q (q (w 0x99449640118cae 0x68c40680111256 0x24dc49789230556 0x19c49380090cae) (w 0xc005806700fe 0x120408080468007 0x2e25885c9138e 0x254a001c02f0005)) (q (w 0x254467089570132 0x20d401240118ca2 0x5e35386370f5e 0x852009c0130e61) (w 0x1415082a50fba 0xa4200dc7a31002 0x1dac1ed81f1046e 0x7c40064021820a))) (q (q (w 0x361528bfd0eca 0x341a7839d176d 0x84002880d0f5a 0x366c0698105054a) (w 0x29c00d89c1035a 0x8a002c01b13a2 0x234a006c5e50bce 0xcf200dc99b02ae)) (q (w 0x3c2010c5990742 0x492011c003005e 0xfc185818700da 0x228c5e5815a8057) (w 0x15a016c95712a2 0x15a41aa80d1101e 0x239c45380c51302 0x36544e0873d0d6a)))) (q (q (q (w 0x1fc04f80a3014e 0x27c425187a30f4e 0x19446b780510556 0x2a8c01384448067) (w 0x6fc115825905fa 0x357c04a8ab50ea6 0xaac00180a71b36 0xd34493402780ce)) (q (w 0xcc0138035914e 0x8c0338651005a 0xc0158d6f00a2 0x29dc30483ee8047) (w 0x8a013cb0f017e 0x1b6c4aa4023805e 0x138403584070a92 0x25740018bcb087e))) (q (q (w 0x1d4c3e98ce10046 0x248c0a489c11002 0xae03388a312a2 0x255c015802d00a1) (w 0x202c496402b80ce 0xc1558039115a 0x18da016c067014e 0xce033802d006a)) (q (w 0xaa01bc069074d 0xc08140338066 0x1742a4801c8083 0x1eac020800f12ea) (w 0x229c4938035176a 0xb44bc88e712ee 0x32200ec00300ce 0x1fc493892d191a))))))))) (q (q (q (q (q (q (w 0xcc00e80510d6a 0xac03380231b56 0xb60cb8066803b 0x25dc453868b124d) (w 0xaac0338dab005a 0x574495402d80ce 0x24dc49680ed191a 0xc15587771266)) (q (w 0x128a019c067014e 0x29c37a81410782 0xce019802c8083 0x88455080650235) (w 0x6842e1804c808b 0x1ec40a784b7008a 0x2a8c50f80dd15da 0x1ea43d589c114ba))) (q (q (w 0x317c5da87a30f4a 0xac001806719b6 0x25f44c0897712f2 0x249c45381070046) (w 0xac011802d0066 0xd4003402d803a 0x36ac00185c9124e 0x8bc3ee403380ce)) (q (w 0x128c04a880106a2 0x24b40d580051382 0x24bc03f8927113e 0x263c0a286b511b2) (w 0xb40288d6f0066 0x19c0118dab003a 0x1fb2002c02f0056 0x2c9c13383f90c16)))) (q (q (q (w 0x561858049002a 0x26844d286b5002d 0x7615588f3125a 0x8e4cc85b31771) (w 0x2f4a002c0090009 0x157c517833508f6 0xc1858403000a 0x19c0788403004e)) (q (w 0x9e001830b005e 0xae4a88dbd0b75 0x1e46cb845f14ed 0x3d401f806d16b6) (w 0xc18580050abe 0x324c1f680be805b 0xb40338015161e 0x3c418582930c1a))) (q (q (w 0x260200ac0270006 0x9e4d78903099a 0x12dc33c81650d49 0x214c2d8821d093e) (w 0x255408a865110ae 0x2564491895712c2 0xbc00a402d91c2 0x14272850a802b)) (q (w 0x168c01b40338006 0x1d24276813f14ae 0xd600280030026 0x254408a81350301) (w 0xc0158bcb19c2 0x19c00a895d0caa 0x1b62015c015006a 0xde00f8003059a))))) (q (q (q (q (w 0x294c01b801100cd 0x464ab802b006e 0x40408a822100a1 0x6600c80668057) (w 0xb6c61c833d1301 0xc0d3801912fa 0x6601a80671b56 0x1c414182db0fe9)) (q (w 0x1724299849f0146 0x6402886b5022a 0xd40338dab0006 0xaac02089768033) (w 0x23cc0c689a5007a 0x36ac01a8019007b 0x1bc357401980ce 0x1fd201fc0a70b76))) (q (q (w 0x103c14187c100f6 0x78c006807500e2 0x16441a877b0146 0x152c1a5834900c2) (w 0x15cc299849f0a9a 0x263400385b10d4e 0x6142b380030b92 0x19c6d586b5003e)) (q (w 0x19c6d58035003a 0x144001801f0056 0x540088019006e 0x22ec01f89268023) (w 0x8a00cc0670042 0x5c00c8525191a 0x236401a82ab126e 0x14403389330caa)))) (q (q (q (w 0x24b4491800301da 0x14c2008c0150022 0x14416586b5022a 0x1aec282818f0612) (w 0x274c1a3860900f2 0x20fc242813f0162 0x295c01d82750062 0xc002801309da)) (q (w 0x912009c0671b56 0x2f2c670895100a6 0x19c6d580050abe 0x40164017802a) (w 0x25842c5801700a2 0x44033895712aa 0x9c0208980802f 0x2c16d40198556))) (q (q (w 0x844be401d8f5e 0x6400e80411186 0x760338dab0556 0x3453682ab0051) (w 0x20d4213854b0036 0x199c039834b0692 0x400386a70da6 0x36ac001801d00a2)) (q (w 0x6e00a801300ce 0x2694548833d1341 0x5c033858f0036 0x6e00a80110026) (w 0x20d44be88e70049 0x1a9c31b800b0f5e 0xe24324400b8556 0x23a4021833d1116)))))) (q (q (q (w 0x68402f897512fa 0xaac00c800b0082 0x157c019895b001e 0x19c6d58003000a) (w 0x4542e48980800b 0x265c22a8b428017 0xdec0dc81e70da6 0x24040eb88150f9a)) (q (w 0xa0c3fa800b073e 0x27c006807500e2 0x29243bd871b0146 0xd244108801106a) (w 0x14cc2e4849f0696 0x1a9c29a85731366 0x408a8007097a 0x36ac001800500a2))) (q (q (w 0xf400a801300ce 0x36ac00980170036 0x6008801500ce 0x19c0018039124d) (w 0x18cc46289268007 0x248c00189370b16 0x19c00a89331256 0xbc0088001125a)) (w 0x12 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h16 h31 h56 h61 h79 h95 h97 h103 h112 h115 h120 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2568132 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3758,(R u1 Z8 1),(R u1 Z8 1)⟩,Z970,(R u98 Z1740 98),(R (R (R u115 Z2646 115) u119 119) u123 123)⟩,⟨⟨(R Z272 u2 2),Z3898,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1133,(R u98 Z1942 98),(R Z2937 u61 61)⟩,⟨⟨Z512,Z4012,Z512,Z512⟩,(R u18 Z1303 18),(R u34 Z2137 34),(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨(R Z668 u79 79),(R Z4113 u103 103),(R Z668 u79 79),(R Z668 u79 79)⟩,(R u95 Z1484 95),(R (R Z2326 u111 111) u125 125),Z3553⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3803,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1009 82),(R u34 Z1801 34),Z2732⟩,⟨⟨(R u15 Z315 15),Z3924,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1184,Z1982,(R u124 Z2994 124)⟩,⟨⟨Z554,Z4034,Z554,Z554⟩,Z1349,Z2178,Z3343⟩,⟨⟨Z720,(R Z4136 u112 112),Z720,Z720⟩,Z1516,Z2362,Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1052,(R u98 Z1839 98),Z2787⟩,⟨⟨Z400,Z3947,Z400,Z400⟩,(R Z1230 u120 120),(R (R (R Z2058 u103 103) u112 112) u120 120),(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨⟨Z603,Z4055,Z603,Z603⟩,(R u95 Z1373 95),(R (R Z2219 u111 111) u123 123),Z3439⟩,⟨(R u18 (R u1 Z836 1) 18),Z1547,(R u63 Z2396 63),Z3649⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3866,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1089 18),Z1898,(R u56 Z2880 56)⟩,⟨⟨(R u65 Z434 65),Z3987,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1268,Z2102,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u15 Z631 15),Z4078,(R u15 Z631 15),(R u15 Z631 15)⟩,(R u124 Z1436 124),(R u124 Z2265 124),Z3495⟩,⟨(R u82 Z910 82),(R u95 Z1634 95),Z2541,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u18 Z974 18),Z1751,(R u124 (R u115 Z2681 115) 124)⟩,⟨⟨Z288,Z3903,Z288,Z288⟩,Z1145,(R u98 Z1950 98),Z2948⟩,⟨⟨(R u15 Z519 15),Z4018,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u82 Z1319 82),(R u98 Z2152 98),Z3318⟩,⟨⟨(R Z695 u16 16),Z4117,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1500,Z2331,Z3575⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3809,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1021,(R u34 Z1811 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z323,Z3929,Z323,Z323⟩,Z1190,Z2013,(R u124 Z3003 124)⟩,⟨⟨Z565,Z4039,Z565,Z565⟩,Z1356,Z2186,Z3372⟩,⟨⟨(R u15 Z735 15),Z4144,(R u15 Z735 15),(R u15 Z735 15)⟩,Z1532,Z2374,Z3617⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3840,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1059,Z1854,(R Z2802 u120 120)⟩,⟨⟨Z404,(R Z3952 u112 112),Z404,Z404⟩,(R Z1234 u120 120),Z2070,(R (R u124 (R Z3122 u123 123) 124) u128 128)⟩,⟨⟨Z615,Z4060,Z615,Z615⟩,Z1395,Z2223,Z3456⟩,⟨(R u82 (R u65 Z862 65) 82),(R u127 (R u95 Z1592 95) 127),(R u63 (R u15 Z2402 15) 63),Z3663⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3875,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1107 82),Z1905,Z2912⟩,⟨⟨(R u65 Z446 65),(R Z3994 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1280,(R Z2112 u97 97),(R Z3228 u125 125)⟩,⟨⟨Z637,(R Z4085 u112 112),Z637,Z637⟩,(R u124 Z1440 124),Z2283,Z3505⟩,⟨Z917,(R Z1658 u128 128),(R u34 (R u18 Z2561 18) 34),Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z985 18),(R Z1770 u51 51),Z2706⟩,⟨⟨(R Z298 u66 66),(R Z3909 u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1155 u31 31),Z1964,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u15 Z529 15),Z4023,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u82 Z1329 82),(R u98 Z2160 98),Z3325⟩,⟨⟨Z703,(R Z4124 u112 112),Z703,Z703⟩,Z1504,Z2341,Z3589⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1032,(R u34 Z1815 34),Z2753⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3935,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R u56 Z1197 56),(R u56 Z2019 56),(R u63 Z3030 63)⟩,⟨⟨(R Z586 u16 16),Z4043,(R Z586 u16 16),(R Z586 u16 16)⟩,(R Z1363 u31 31),Z2193,Z3397⟩,⟨⟨(R (R u15 Z750 15) u31 31),Z4152,(R (R u15 Z750 15) u31 31),(R (R u15 Z750 15) u31 31)⟩,Z1536,(R Z2378 u112 112),Z3632⟩⟩,⟨⟨⟨Z185,Z3849,Z185,Z185⟩,Z1070,Z1868,(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u1 Z411 1),Z3958,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1242,Z2083,Z3197⟩,⟨⟨(R u15 Z619 15),(R Z4067 u103 103),(R u15 Z619 15),(R u15 Z619 15)⟩,Z1411,Z2236,Z3463⟩,⟨(R u18 Z887 18),Z1606,(R Z2458 u16 16),Z3682⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3880,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1115 82),(R u34 Z1916 34),Z2921⟩,⟨⟨(R u65 Z452 65),Z3998,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1286,(R u34 Z2119 34),(R u63 Z3235 63)⟩,⟨⟨Z651,Z4101,Z651,Z651⟩,Z1455,(R Z2299 u61 61),Z3521⟩,⟨(R Z941 u51 51),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2587 82) 98),Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3794,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z999 82),(R u115 Z1792 115),(R Z2721 u61 61)⟩,⟨⟨(R u15 Z308 15),Z3917,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u95 Z1169 95),Z1971,Z2972⟩,⟨⟨Z542,Z4027,Z542,Z542⟩,Z1341,Z2170,Z3335⟩,⟨⟨Z716,Z4130,Z716,Z716⟩,Z1510,Z2345,Z3595⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3828,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1043,(R u98 Z1829 98),Z2762⟩,⟨⟨Z363,Z3943,Z363,Z363⟩,Z1211,Z2026,(R u124 Z3111 124)⟩,⟨⟨Z593,Z4050,Z593,Z593⟩,(R u95 Z1368 95),Z2200,Z3424⟩,⟨Z820,Z1541,(R u63 Z2388 63),Z3639⟩⟩,⟨⟨⟨Z194,Z3855,Z194,Z194⟩,(R u18 Z1081 18),Z1877,(R u56 Z2862 56)⟩,⟨⟨(R u1 Z423 1),Z3983,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1254,Z2091,(R Z3201 u61 61)⟩,⟨⟨Z624,Z4071,Z624,Z624⟩,(R u124 Z1429 124),Z2253,Z3488⟩,⟨(R u82 Z902 82),(R (R Z1629 u16 16) u31 31),(R Z2511 u51 51),Z3697⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3884,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1126,(R u98 Z1932 98),Z2928⟩,⟨⟨Z497,Z4003,Z497,Z497⟩,(R u18 Z1293 18),(R u34 Z2131 34),(R u63 (R (R Z3247 u31 31) u61 61) 63)⟩,⟨⟨Z663,(R Z4106 u103 103),Z663,Z663⟩,(R (R Z1473 u31 31) u61 61),Z2309,Z3538⟩,⟨(R u115 Z961 115),(R u98 Z1735 98),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z971 18),(R u98 Z1742 98),Z2647⟩,⟨⟨Z275,Z3900,Z275,Z275⟩,Z1135,(R u98 Z1943 98),(R Z2938 u61 61)⟩,⟨⟨(R u15 Z513 15),Z4015,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u18 Z1305 18),(R u98 Z2145 98),(R u63 (R u56 Z3273 56) 63)⟩,⟨⟨(R Z670 u79 79),Z4114,(R Z670 u79 79),(R Z670 u79 79)⟩,(R u95 Z1485 95),(R (R Z2328 u111 111) u125 125),Z3560⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3805,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1010 82),(R u34 Z1802 34),Z2736⟩,⟨⟨(R u15 Z317 15),Z3925,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u56 Z1186 56),Z1983,(R u124 Z2995 124)⟩,⟨⟨Z558,Z4035,Z558,Z558⟩,Z1350,Z2179,Z3351⟩,⟨⟨Z721,(R Z4138 u112 112),Z721,Z721⟩,Z1525,Z2363,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3833,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,(R u98 Z1840 98),Z2788⟩,⟨⟨Z401,(R Z3949 u103 103),Z401,Z401⟩,(R Z1231 u120 120),(R (R (R Z2061 u103 103) u112 112) u120 120),(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨⟨Z612,(R Z4056 u112 112),Z612,Z612⟩,Z1375,(R Z2220 u123 123),Z3445⟩,⟨(R u18 (R u1 Z838 1) 18),(R u127 (R u95 Z1583 95) 127),(R u63 (R u15 Z2398 15) 63),Z3651⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3868,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1094 18),(R (R Z1899 u97 97) u103 103),(R u56 Z2881 56)⟩,⟨⟨(R u65 Z440 65),Z3988,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1271,Z2103,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u15 Z632 15),(R Z4079 u103 103),(R u15 Z632 15),(R u15 Z632 15)⟩,Z1437,(R u124 Z2269 124),Z3496⟩,⟨(R u82 Z912 82),(R u95 Z1635 95),(R u34 (R u18 Z2551 18) 34),Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3763,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z981 18),Z1753,(R u124 (R u115 Z2682 115) 124)⟩,⟨⟨Z289,(R Z3906 u103 103),Z289,Z289⟩,(R Z1151 u31 31),Z1955,Z2958⟩,⟨⟨Z522,Z4019,Z522,Z522⟩,(R u82 Z1322 82),(R u98 Z2154 98),Z3319⟩,⟨⟨Z700,Z4119,Z700,Z700⟩,Z1501,Z2332,Z3578⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3810,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,(R u34 Z1812 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z329,Z3930,Z329,Z329⟩,(R u56 Z1191 56),(R u56 Z2014 56),(R u124 Z3004 124)⟩,⟨⟨Z568,Z4040,Z568,Z568⟩,Z1357,Z2190,Z3373⟩,⟨⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z4147,(R (R (R u15 Z747 15) u16 16) u31 31),(R (R (R u15 Z747 15) u16 16) u31 31)⟩,Z1533,Z2375,Z3618⟩⟩,⟨⟨⟨Z172,Z3841,Z172,Z172⟩,Z1064,Z1855,(R Z2805 u120 120)⟩,⟨⟨Z405,Z3953,Z405,Z405⟩,Z1235,Z2076,Z3177⟩,⟨⟨Z616,Z4062,Z616,Z616⟩,Z1399,Z2224,Z3458⟩,⟨(R u82 (R u65 Z864 65) 82),(R u127 (R u95 Z1594 95) 127),Z2446,Z3665⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3877,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1109 82),(R u34 Z1906 34),Z2914⟩,⟨⟨(R u65 Z447 65),Z3995,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1282,(R Z2114 u97 97),(R Z3229 u128 128)⟩,⟨⟨Z638,Z4088,Z638,Z638⟩,Z1441,Z2285,Z3506⟩,⟨Z922,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2577 82) 98),Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z986 18),(R u115 Z1780 115),Z2707⟩,⟨⟨Z300,Z3910,Z300,Z300⟩,(R u95 Z1157 95),Z1965,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u15 Z530 15),Z4024,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u82 Z1331 82),(R u98 Z2161 98),Z3327⟩,⟨⟨Z705,Z4125,Z705,Z705⟩,Z1506,Z2342,Z3591⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,Z1824,(R u56 Z2755 56)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3937,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R u56 Z1200 56),Z2020,(R u63 Z3031 63)⟩,⟨⟨(R Z587 u16 16),Z4045,(R Z587 u16 16),(R Z587 u16 16)⟩,(R Z1364 u31 31),Z2195,Z3399⟩,⟨⟨Z814,Z4159,Z814,Z814⟩,Z1538,(R Z2379 u112 112),Z3633⟩⟩,⟨⟨⟨Z187,Z3850,Z187,Z187⟩,Z1072,Z1872,(R u63 Z2820 63)⟩,⟨⟨(R u1 Z417 1),Z3960,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1247,Z2086,(R Z3198 u61 61)⟩,⟨⟨(R u15 Z620 15),Z4068,(R u15 Z620 15),(R u15 Z620 15)⟩,(R Z1418 u60 60),Z2241,Z3464⟩,⟨(R u18 Z890 18),Z1617,(R Z2459 u16 16),Z3684⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1119 82),(R u34 Z1917 34),Z2922⟩,⟨⟨Z462,(R Z3999 u112 112),Z462,Z462⟩,Z1287,(R u34 Z2122 34),(R u63 Z3241 63)⟩,⟨⟨Z652,(R Z4103 u103 103),Z652,Z652⟩,(R (R Z1469 u31 31) u61 61),(R Z2300 u61 61),Z3524⟩,⟨(R u115 Z950 115),(R u34 Z1719 34),(R u115 Z2623 115),Z3738⟩⟩⟩,⟨⟨⟨⟨Z88,Z3799,Z88,Z88⟩,(R u82 Z1000 82),(R (R Z1794 u97 97) u103 103),(R Z2722 u61 61)⟩,⟨⟨(R u15 Z309 15),Z3921,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u95 Z1172 95),Z1974,(R Z2989 u60 60)⟩,⟨⟨Z546,Z4029,Z546,Z546⟩,Z1343,Z2172,Z3337⟩,⟨⟨Z717,Z4132,Z717,Z717⟩,Z1512,Z2351,Z3596⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1044,(R u98 Z1836 98),(R u56 Z2767 56)⟩,⟨⟨(R Z377 u16 16),Z3944,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1214,(R u56 Z2028 56),(R u124 Z3112 124)⟩,⟨⟨Z594,Z4051,Z594,Z594⟩,Z1369,Z2205,Z3427⟩,⟨(R (R Z826 u79 79) u112 112),Z1542,(R u63 Z2390 63),Z3641⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3856,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1083 18),Z1886,(R u56 Z2863 56)⟩,⟨⟨(R u1 Z424 1),Z3984,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1259,Z2093,Z3220⟩,⟨⟨Z626,Z4072,Z626,Z626⟩,(R u124 Z1430 124),(R u124 Z2257 124),Z3489⟩,⟨(R u82 Z906 82),(R (R Z1630 u16 16) u31 31),(R Z2512 u51 51),Z3703⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3885,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1129,(R u98 Z1936 98),(R Z2933 u61 61)⟩,⟨⟨Z498,Z4007,Z498,Z498⟩,(R u18 Z1297 18),(R u34 Z2132 34),(R u63 (R u56 Z3266 56) 63)⟩,⟨⟨Z664,(R Z4107 u103 103),Z664,Z664⟩,(R u95 Z1474 95),(R (R Z2323 u111 111) u125 125),Z3540⟩,⟨(R u115 Z962 115),(R u98 Z1736 98),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3760,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z972 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u56 Z2666 56)⟩,⟨⟨Z281,Z3901,Z281,Z281⟩,Z1139,(R u98 Z1948 98),Z2946⟩,⟨⟨(R u15 Z517 15),Z4016,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u18 Z1306 18),(R u98 Z2148 98),(R u63 Z3274 63)⟩,⟨⟨Z671,(R Z4115 u112 112),Z671,Z671⟩,Z1490,Z2329,Z3572⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3806,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1011 82),(R u34 Z1803 34),Z2745⟩,⟨⟨(R u15 Z318 15),Z3926,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1187,Z1984,Z2997⟩,⟨⟨(R Z559 u79 79),Z4036,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1351,Z2180,Z3352⟩,⟨⟨Z722,(R Z4140 u112 112),Z722,Z722⟩,Z1526,Z2364,Z3615⟩⟩,⟨⟨⟨Z150,Z3835,Z150,Z150⟩,Z1057,(R u98 Z1841 98),Z2789⟩,⟨⟨Z402,Z3950,Z402,Z402⟩,(R Z1232 u120 120),(R (R (R Z2062 u103 103) u112 112) u120 120),(R (R u124 (R Z3120 u123 123) 124) u128 128)⟩,⟨⟨Z613,Z4057,Z613,Z613⟩,(R Z1391 u123 123),(R (R Z2221 u111 111) u123 123),Z3449⟩,⟨(R u18 (R u1 Z840 1) 18),(R u127 (R u95 Z1586 95) 127),(R u63 Z2399 63),Z3654⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3873,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1095 18),(R (R Z1900 u97 97) u103 103),(R u56 Z2883 56)⟩,⟨⟨(R u65 Z441 65),Z3991,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1274,Z2106,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u15 Z633 15),Z4081,(R u15 Z633 15),(R u15 Z633 15)⟩,(R u124 Z1438 124),(R Z2271 u112 112),Z3498⟩,⟨(R u82 Z914 82),(R u95 Z1637 95),(R u34 (R u18 Z2557 18) 34),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z982 18),Z1764,(R u124 Z2693 124)⟩,⟨⟨Z293,Z3907,Z293,Z293⟩,(R Z1153 u31 31),Z1959,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u15 Z524 15),Z4020,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u82 Z1323 82),(R u98 Z2157 98),Z3321⟩,⟨⟨Z701,Z4121,Z701,Z701⟩,Z1502,Z2333,Z3579⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1025,(R u34 Z1813 34),(R Z2751 u125 125)⟩,⟨⟨Z332,(R Z3931 u112 112),Z332,Z332⟩,(R u56 Z1192 56),Z2016,(R u124 Z3007 124)⟩,⟨⟨Z574,(R Z4041 u112 112),Z574,Z574⟩,Z1361,Z2191,Z3385⟩,⟨⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z4148,(R (R (R u15 Z748 15) u16 16) u31 31),(R (R (R u15 Z748 15) u16 16) u31 31)⟩,Z1534,(R Z2376 u112 112),Z3619⟩⟩,⟨⟨⟨Z173,Z3847,Z173,Z173⟩,Z1065,Z1866,(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨Z406,Z3954,Z406,Z406⟩,Z1236,Z2077,Z3194⟩,⟨⟨Z617,Z4064,Z617,Z617⟩,Z1400,Z2228,Z3460⟩,⟨(R u82 (R u65 Z866 65) 82),(R u127 (R u95 Z1597 95) 127),Z2456,Z3670⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3878,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1113 82),(R u34 Z1910 34),Z2915⟩,⟨⟨(R u65 Z449 65),Z3996,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1283,(R Z2115 u97 97),(R u63 Z3233 63)⟩,⟨⟨Z643,Z4093,Z643,Z643⟩,Z1447,Z2294,Z3517⟩,⟨Z934,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2583 82) 98),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3774,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z997 82),Z1781,Z2710⟩,⟨⟨(R u15 Z302 15),Z3913,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1161,Z1968,Z2965⟩,⟨⟨(R u15 Z531 15),(R Z4025 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u82 Z1332 82),(R u98 Z2163 98),Z3328⟩,⟨⟨Z713,Z4126,Z713,Z713⟩,Z1507,Z2343,Z3593⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R u98 Z1827 98),(R u56 Z2756 56)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3939,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R u56 Z1202 56),(R u56 Z2021 56),(R u63 Z3037 63)⟩,⟨⟨(R Z588 u16 16),Z4047,(R Z588 u16 16),(R Z588 u16 16)⟩,(R Z1366 u31 31),Z2196,Z3405⟩,⟨⟨Z815,Z4161,Z815,Z815⟩,Z1539,(R Z2381 u112 112),Z3635⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3852,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1076,Z1874,(R u63 Z2821 63)⟩,⟨⟨(R u1 Z420 1),Z3981,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1248,Z2088,(R Z3199 u61 61)⟩,⟨⟨(R u15 Z621 15),Z4069,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u124 Z1424 124),(R Z2247 u60 60),Z3465⟩,⟨(R u18 Z891 18),(R (R Z1627 u16 16) u31 31),(R Z2460 u16 16),Z3686⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3882,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1120 82),(R u34 Z1918 34),Z2926⟩,⟨⟨(R Z484 u2 2),(R Z4000 u112 112),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1288,(R u34 Z2125 34),(R u63 Z3242 63)⟩,⟨⟨Z653,(R Z4104 u103 103),Z653,Z653⟩,(R (R Z1470 u31 31) u61 61),(R Z2302 u61 61),Z3525⟩,⟨(R u115 Z952 115),(R u34 Z1720 34),(R u115 Z2624 115),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3800,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1007 82),Z1799,(R Z2724 u61 61)⟩,⟨⟨Z310,Z3922,Z310,Z310⟩,(R Z1178 u119 119),Z1977,(R Z2991 u60 60)⟩,⟨⟨Z547,Z4031,Z547,Z547⟩,Z1344,Z2173,Z3339⟩,⟨⟨Z718,(R Z4133 u112 112),Z718,Z718⟩,Z1513,Z2354,Z3602⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1046,(R u98 Z1837 98),(R u56 Z2768 56)⟩,⟨⟨(R Z378 u16 16),Z3945,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1222,Z2029,(R u124 Z3113 124)⟩,⟨⟨Z597,(R Z4053 u103 103),Z597,Z597⟩,Z1370,Z2211,Z3434⟩,⟨(R (R Z828 u79 79) u112 112),Z1545,(R u63 (R u15 Z2392 15) 63),Z3642⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3857,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1087 18),Z1887,(R u56 Z2869 56)⟩,⟨⟨(R u1 Z426 1),Z3985,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1260,Z2094,Z3221⟩,⟨⟨Z628,Z4074,Z628,Z628⟩,Z1432,Z2258,Z3491⟩,⟨(R u82 Z907 82),(R (R Z1631 u16 16) u31 31),(R u115 Z2525 115),Z3706⟩⟩,⟨⟨⟨Z244,Z3886,Z244,Z244⟩,Z1130,(R u98 Z1937 98),(R Z2934 u61 61)⟩,⟨⟨(R Z509 u66 66),Z4008,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1299 18),(R u34 Z2134 34),(R u63 Z3267 63)⟩,⟨⟨(R Z665 u79 79),(R Z4109 u103 103),(R Z665 u79 79),(R Z665 u79 79)⟩,(R u95 Z1476 95),(R Z2324 u111 111),Z3542⟩,⟨(R u115 Z963 115),(R u98 Z1737 98),(R (R u115 Z2644 115) u123 123),Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3761,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z973 18),Z1746,(R (R Z2671 u51 51) u60 60)⟩,⟨⟨Z287,Z3902,Z287,Z287⟩,Z1141,(R u98 Z1949 98),Z2947⟩,⟨⟨(R u15 Z518 15),Z4017,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u82 Z1316 82),(R u98 Z2151 98),Z3317⟩,⟨⟨(R Z694 u16 16),Z4116,(R Z694 u16 16),(R Z694 u16 16)⟩,(R Z1498 u125 125),Z2330,Z3574⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3808,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1012 82),(R u34 Z1810 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u15 Z320 15),(R Z3928 u103 103),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u56 Z1189 56),Z2011,Z2998⟩,⟨⟨(R Z564 u79 79),(R Z4038 u103 103),(R Z564 u79 79),(R Z564 u79 79)⟩,Z1355,Z2184,Z3359⟩,⟨⟨Z723,Z4143,Z723,Z723⟩,Z1530,Z2365,Z3616⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3837,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1058,Z1852,Z2799⟩,⟨⟨Z403,Z3951,Z403,Z403⟩,(R Z1233 u120 120),Z2064,(R u124 (R Z3121 u123 123) 124)⟩,⟨⟨Z614,Z4058,Z614,Z614⟩,Z1394,(R (R Z2222 u111 111) u123 123),Z3452⟩,⟨(R u82 (R u65 Z859 65) 82),(R u127 (R u95 Z1588 95) 127),(R u63 (R u15 Z2401 15) 63),Z3661⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3874,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1103 82),(R (R Z1901 u97 97) u103 103),(R u56 Z2884 56)⟩,⟨⟨(R u65 Z443 65),(R Z3993 u103 103),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1277,Z2109,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u15 Z634 15),Z4083,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u124 Z1439 124),Z2276,Z3500⟩,⟨(R u82 (R Z916 u66 66) 82),(R u95 Z1640 95),(R u34 (R u18 Z2560 18) 34),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z983 18),(R Z1769 u51 51),Z2700⟩,⟨⟨(R Z296 u66 66),Z3908,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1154 u31 31),Z1961,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u15 Z525 15),(R Z4022 u103 103),(R u15 Z525 15),(R u15 Z525 15)⟩,(R u82 Z1325 82),(R u98 Z2158 98),Z3323⟩,⟨⟨Z702,Z4123,Z702,Z702⟩,Z1503,Z2339,Z3582⟩⟩,⟨⟨⟨Z113,Z3816,Z113,Z113⟩,Z1027,(R u34 Z1814 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3933,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1196,(R u56 Z2017 56),Z3016⟩,⟨⟨Z575,Z4042,Z575,Z575⟩,(R Z1362 u31 31),Z2192,Z3395⟩,⟨⟨(R (R (R u15 Z749 15) u16 16) u31 31),Z4151,(R (R (R u15 Z749 15) u16 16) u31 31),(R (R (R u15 Z749 15) u16 16) u31 31)⟩,Z1535,(R Z2377 u112 112),Z3620⟩⟩,⟨⟨⟨Z184,Z3848,Z184,Z184⟩,Z1069,Z1867,(R u63 (R u56 Z2814 56) 63)⟩,⟨⟨(R u1 Z408 1),Z3956,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1239,Z2080,Z3195⟩,⟨⟨Z618,Z4065,Z618,Z618⟩,Z1406,Z2230,Z3462⟩,⟨(R u18 Z886 18),(R u95 (R Z1600 u79 79) 95),(R Z2457 u16 16),Z3680⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3879,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1114 82),(R u34 Z1911 34),Z2916⟩,⟨⟨(R u65 Z450 65),Z3997,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1285,Z2117,(R u63 Z3234 63)⟩,⟨⟨Z650,Z4097,Z650,Z650⟩,Z1453,(R Z2297 u61 61),Z3519⟩,⟨(R Z940 u51 51),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2586 82) 98),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z998 82),(R u115 Z1782 115),Z2719⟩,⟨⟨(R u15 Z305 15),Z3915,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u95 Z1166 95),Z1970,Z2971⟩,⟨⟨Z536,Z4026,Z536,Z536⟩,(R u82 Z1334 82),Z2166,Z3333⟩,⟨⟨Z714,Z4128,Z714,Z714⟩,Z1509,Z2344,Z3594⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3827,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,(R u98 Z1828 98),(R u56 Z2757 56)⟩,⟨⟨Z353,Z3941,Z353,Z353⟩,Z1210,(R u56 Z2025 56),(R (R Z3042 u51 51) u60 60)⟩,⟨⟨(R Z590 u16 16),Z4049,(R Z590 u16 16),(R Z590 u16 16)⟩,(R Z1367 u31 31),Z2198,Z3417⟩,⟨⟨Z817,Z4166,Z817,Z817⟩,Z1540,(R u63 Z2385 63),Z3637⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3854,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1077 18),Z1875,(R u63 Z2826 63)⟩,⟨⟨(R u1 Z421 1),Z3982,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1251,Z2089,(R Z3200 u61 61)⟩,⟨⟨(R u15 Z622 15),(R Z4070 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u124 Z1427 124),(R u124 Z2252 124),Z3467⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1628 u31 31),Z2488,Z3688⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3883,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1121 82),(R u34 Z1922 34),Z2927⟩,⟨⟨Z486,Z4002,Z486,Z486⟩,(R u18 Z1290 18),(R u34 Z2128 34),(R u63 Z3244 63)⟩,⟨⟨Z654,(R (R Z4105 u103 103) u112 112),Z654,Z654⟩,(R (R Z1471 u31 31) u61 61),Z2307,Z3536⟩,⟨(R u115 Z953 115),(R u34 (R Z1729 u2 2) 34),(R u115 Z2630 115),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3801,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1008 82),(R u34 Z1800 34),(R Z2726 u61 61)⟩,⟨⟨(R u15 Z314 15),Z3923,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1182,Z1979,(R u124 Z2992 124)⟩,⟨⟨Z548,Z4033,Z548,Z548⟩,Z1345,Z2174,Z3341⟩,⟨⟨Z719,(R Z4134 u112 112),Z719,Z719⟩,Z1515,Z2361,Z3604⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1048,(R u98 Z1838 98),Z2778⟩,⟨⟨Z391,Z3946,Z391,Z391⟩,Z1225,(R u56 Z2031 56),(R u124 Z3117 124)⟩,⟨⟨Z599,Z4054,Z599,Z599⟩,(R u95 Z1372 95),(R (R Z2217 u111 111) u123 123),Z3437⟩,⟨(R u18 (R u1 Z833 1) 18),Z1546,(R u63 Z2394 63),Z3644⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3861,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1088 18),Z1888,(R u56 Z2875 56)⟩,⟨⟨Z429,Z3986,Z429,Z429⟩,Z1265,Z2096,Z3222⟩,⟨⟨(R u15 Z630 15),Z4076,(R u15 Z630 15),(R u15 Z630 15)⟩,(R u124 Z1433 124),(R u124 Z2259 124),Z3493⟩,⟨(R u82 Z909 82),(R u95 Z1633 95),(R Z2539 u97 97),Z3716⟩⟩,⟨⟨⟨Z247,Z3896,Z247,Z247⟩,Z1132,(R u98 Z1938 98),(R Z2935 u61 61)⟩,⟨⟨(R Z510 u66 66),Z4011,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1302 18),(R u34 Z2135 34),(R u63 Z3268 63)⟩,⟨⟨(R Z667 u79 79),(R Z4111 u103 103),(R Z667 u79 79),(R Z667 u79 79)⟩,Z1478,(R (R Z2325 u111 111) u125 125),Z3543⟩,⟨Z964,(R u98 Z1739 98),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3756⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
